import ShortSumLimit

/-! # The theorem on short ballots -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- Short lengths: the formula is close to `m / (t + 1)`. -/
theorem sumTarget_small {m t : ℕ} (hm : 2 ≤ m) {ρ : ℝ}
    (h : (t:ℝ) + 1 ≤ ρ * √(m / Real.log m)) :
    sumTarget m t ≤ m / (t + 1) * (1 + ρ ^ 2 / 2) := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have ht : (0:ℝ) < (t:ℝ) + 1 := by positivity
  rw [sumTarget_eq hm]
  have h₁ := root_le_div (δ := 1 / ((t:ℝ) + 1)) (by positivity)
    (by positivity : 0 ≤ Real.log m / (2 * m))
  have h₂ : ((t:ℝ) + 1) ^ 2 * Real.log m ≤ ρ ^ 2 * m := by
    have h₃ := pow_le_pow_left₀ ht.le h 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h₃
    calc _ ≤ ρ ^ 2 * (m / Real.log m) * Real.log m := by gcongr
      _ = _ := by field_simp
  have h₃ : Real.log m / (2 * m) / (1 / ((t:ℝ) + 1)) ≤ 1 / (t + 1) * (ρ ^ 2 / 2) := by
    rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_div_mul_eq_div, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc m * rootOf (1 / ((t:ℝ) + 1)) (Real.log m / (2 * m)) ≤
        m * (1 / (t + 1) + 1 / (t + 1) * (ρ ^ 2 / 2)) := by gcongr; linarith
    _ = _ := by ring

/-- Long lengths: the formula is close to `√(m log m / 2)`. -/
theorem sumTarget_large {m t : ℕ} (hm : 2 ≤ m) {R : ℝ} (hR : 0 < R)
    (h : R * √(m / Real.log m) ≤ t + 1) :
    sumTarget m t ≤ (1 / √2 + 1 / R) * √(m * Real.log m) := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  set L := Real.log m
  have h₁ := root_le (δ := 1 / ((t:ℝ) + 1)) (by positivity) (by positivity : 0 ≤ L / (2 * m))
  have hu : 0 < √((m:ℝ) / L) := by positivity
  have h₂ : √((m:ℝ) / L) * √(m * L) = m := by
    rw [← Real.sqrt_mul (by positivity)]
    have : m / L * (m * L) = (m:ℝ) ^ 2 := by field_simp
    rw [this, Real.sqrt_sq hmr.le]
  have h₃ : m * √(L / (2 * m)) = 1 / √2 * √(m * L) := by
    have : √(L / (2 * m)) = √(m * L) / (√2 * m) := by
      rw [eq_div_iff (by positivity), ← Real.sqrt_sq hmr.le, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity), Real.sqrt_sq hmr.le]
      congr 1; field_simp
    rw [this]; field_simp
  have h₄ : m * (1 / ((t:ℝ) + 1)) ≤ 1 / R * √(m * L) := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    calc (m:ℝ) = 1 / R * √(m * L) * (R * √((m:ℝ) / L)) := by
          have h₅ : 1 / R * √(m * L) * (R * √((m:ℝ) / L)) = √((m:ℝ) / L) * √(m * L) := by
            field_simp
          rw [h₅, h₂]
      _ ≤ _ := by gcongr
  rw [sumTarget_eq hm]
  calc _ ≤ m * (1 / ((t:ℝ) + 1) + √(L / (2 * m))) := by gcongr
    _ = m * (1 / ((t:ℝ) + 1)) + m * √(L / (2 * m)) := by ring
    _ ≤ _ := by rw [h₃]; linarith

theorem sumTarget_nonneg (m t : ℕ) : 0 ≤ sumTarget m t := by
  unfold sumTarget; positivity

/-- **Short ballots, unit sum.** For every `ε > 0` and all large `m`, the least distortion of a
strategyproof rule that sees the first `t` names is within a factor `1 ± ε` of the formula, for
all `1 ≤ t ≤ m` at once. -/
theorem short_sum {D₀ : ∀ m, Domain m} (hD₀ : ∀ m, Rich (D₀ m)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ t, 1 ≤ t → t ≤ m →
      ENNReal.ofReal ((1 - ε) * sumTarget m t) ≤
        optimalIn (fun f => Truthful f (D₀ m) ∧ Short t f) (unitSum m) ∧
      optimalIn (fun f => Truthful f (D₀ m) ∧ Short t f) (unitSum m) ≤
        ENNReal.ofReal ((1 + ε) * sumTarget m t) := by
  obtain ⟨δ, hδ, hδε, hδ₁⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 / 2 :=
    ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨η, hη⟩ : ∃ η, η = δ / 11 := ⟨_, rfl⟩
  have hη₀ : 0 < η := by rw [hη]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = 4 / δ := ⟨_, rfl⟩
  have hR₁ : 1 ≤ R := by rw [hR, le_div_iff₀ hδ]; linarith
  obtain ⟨K, hK₁, hK₂, hK₃, hK₄⟩ : ∃ K, 8 / (η ^ 2 * δ) ≤ K ∧ 4 * (1 / δ + 1) / η ≤ K ∧
      8 * R ≤ K ∧ 64 / η ≤ K := by
    have h₁ : 0 ≤ 8 / (η ^ 2 * δ) := by positivity
    have h₂ : 0 ≤ 4 * (1 / δ + 1) / η := by positivity
    have h₃ : 0 ≤ 8 * R := by positivity
    have h₄ : 0 ≤ 64 / η := by positivity
    exact ⟨8 / (η ^ 2 * δ) + 4 * (1 / δ + 1) / η + 8 * R + 64 / η, by linarith, by linarith,
      by linarith, by linarith⟩
  have hlarge : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop := Real.tendsto_log_atTop.comp hlarge
  have hsqrt : Tendsto (fun m : ℕ => √(Real.log m)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hquot : Tendsto (fun m : ℕ => √m / Real.log m) atTop atTop := by
    have h₁ : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
    have h₂ : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h₁, by
        filter_upwards [eventually_gt_atTop 1] with x hx
        have := Real.log_pos hx
        have : 0 < x := by linarith
        exact Set.mem_Ioi.mpr (by positivity)⟩
    refine (h₂.inv_tendsto_nhdsGT_zero.comp hlarge).congr fun m => ?_
    simp only [Function.comp_apply, Pi.inv_apply, inv_div, Real.sqrt_eq_rpow]
  have hloglog : ∀ᶠ m : ℕ in atTop, Real.log (Real.log m) ≤ η * (Real.log m / 2) := by
    have h₁ := (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < η / 2))
    filter_upwards [hlog.eventually h₁, hlog.eventually_gt_atTop 0] with m h₂ h₃
    simp only [id, Real.norm_eq_abs, abs_of_pos h₃] at h₂
    linarith [le_abs_self (Real.log (Real.log m))]
  have hfull : ∀ᶠ m : ℕ in atTop, ENNReal.ofReal ((1 - δ / 2) * (1 / √2 * √(m * Real.log m))) ≤
      optimalIn (fun f => Truthful f (D₀ m)) (unitSum m) := by
    have h₁ := restricted_unit_sum (between_truthful D₀ hD₀)
    have hc : (0:ℝ) < 1 / √2 := by positivity
    have h₂ := h₁.eventually_const_le (by nlinarith : (1 - δ / 2) * (1 / √2) < 1 / √2)
    filter_upwards [h₂, eventually_ge_atTop 2] with m h₂ hm
    have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
    have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [le_div_iff₀ (by positivity)] at h₂
    rwa [← mul_assoc]
  filter_upwards [hfull, hloglog, eventually_ge_atTop 2, hsqrt.eventually_ge_atTop K,
    hquot.eventually_ge_atTop K, hlog.eventually_ge_atTop (2 / (δ / 2)),
    hlog.eventually_ge_atTop (2 / (δ / 2) ^ 2)] with m hfull hloglog hm hLK hqK hl₁ hl₂ t ht htm
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hS := sumTarget_nonneg m t
  constructor
  · refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith : 1 - ε ≤ 1 - δ) hS)).trans ?_
    rcases le_or_gt ((t:ℝ) + 1) (δ * √(m / Real.log m)) with h₁ | h₁
    · -- short lengths
      refine le_optimalIn fun f hf hC c hc₀ hM => ?_
      have htm' : t + 1 < m := by
        have h₂ : √((m:ℝ) / Real.log m) ≤ m := by
          rw [Real.sqrt_le_left hmr.le, div_le_iff₀ hl]
          have h₃ : 1 ≤ Real.log m := by
            refine le_trans ?_ hl₁
            rw [le_div_iff₀ (by positivity)]; linarith
          have h₄ : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
          have h₅ : (m:ℝ) ≤ m ^ 2 := by nlinarith
          calc (m:ℝ) ≤ m ^ 2 * 1 := by linarith
            _ ≤ _ := by gcongr
        have h₃ : ((t + 1 : ℕ) : ℝ) < m := by
          push_cast
          nlinarith
        exact_mod_cast h₃
      have h₂ := short_common hf hC.1 (hD₀ m) (fun σ u hu => (Equiv.sum_comp σ u).trans hu)
        unitSum_rich hC.2 htm' hc₀.le hM
      refine le_trans ?_ h₂
      have h₃ := sumTarget_small hm h₁
      have h₄ : 0 ≤ (m:ℝ) / (t + 1) := by positivity
      calc (1 - δ) * sumTarget m t ≤ (1 - δ) * (m / (t + 1) * (1 + δ ^ 2 / 2)) := by
            gcongr; linarith
        _ = m / (t + 1) * ((1 - δ) * (1 + δ ^ 2 / 2)) := by ring
        _ ≤ m / (t + 1) * 1 := by gcongr; nlinarith
        _ = _ := mul_one _
    rcases le_or_gt (R * √(m / Real.log m)) ((t:ℝ) + 1) with h₂ | h₂
    · -- long lengths
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (hfull.trans (optimalIn_mono subset_rfl fun _ h => h.1))
      have h₃ := sumTarget_large hm (by linarith) h₂
      have h₄ : 1 / 2 ≤ 1 / √2 := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h₅ : 1 / R = δ / 4 := by rw [hR]; field_simp
      calc (1 - δ) * sumTarget m t ≤ (1 - δ) * ((1 / √2 + 1 / R) * √(m * Real.log m)) := by
            gcongr; linarith
        _ = ((1 - δ) * (1 / √2 + δ / 4)) * √(m * Real.log m) := by rw [h₅]; ring
        _ ≤ ((1 - δ / 2) * (1 / √2)) * √(m * Real.log m) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
        _ = _ := by ring
    · -- lengths of the critical order
      refine le_optimalIn fun f hf hC c hc₀ hM => ?_
      obtain ⟨k, W, x₀, y, hk₁, hkt, hW, hgap, hx₀, hy, hxy, e₁, e₂, e₃, e₄, e₅, hlow⟩ :=
        middle_facts hη₀ (by linarith) hδ hK₁ hK₂ hK₃ hK₄ hm hLK hqK hloglog
          h₁.le h₂.le
      have key := sum_lower hf hC.1 (hD₀ m) hC.2 hk₁ hkt hW hgap (by omega : 0 < m) hc₀.le hM
        hη₀ (by linarith) hx₀ hy hxy e₁ e₂ e₃ e₄ e₅
      have h₃ : (1 - η) * sumTarget m t ≤ c * (1 + 10 * η) := by
        refine le_trans ?_ key
        rw [sumTarget_eq hm]
        calc _ = m * ((1 - η) * rootOf (1 / (t + 1)) (Real.log m / (2 * m))) := by ring
          _ ≤ _ := by gcongr
      refine le_of_mul_le_mul_right (a := 1 + 10 * η) ?_ (by positivity)
      refine le_trans ?_ h₃
      have h₄ : δ = 11 * η := by rw [hη]; ring
      have h₅ : (1 - δ) * (1 + 10 * η) ≤ 1 - η := by rw [h₄]; nlinarith [sq_nonneg η]
      calc _ = (1 - δ) * (1 + 10 * η) * sumTarget m t := by ring
        _ ≤ _ := by gcongr
  · obtain ⟨f, hf, hs, hshort, hM⟩ := sum_upper_target hm ht htm (by positivity : 0 < δ / 2) hl₁ hl₂
    have h₁ : 0 < sumTarget m t := lt_of_lt_of_le (by positivity) (sumTarget_low hm t)
    refine (optimalIn_le (C := fun f => Truthful f (D₀ m) ∧ Short t f) hf
      ⟨hs.truthful.mono (Set.subset_univ _), hshort⟩ (by positivity) hM).trans
      (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    linarith

end Voting

#print axioms Voting.short_sum
