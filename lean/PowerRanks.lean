import NormOne

/-! # The two reference ranks and power norms

`log L / log m → 1/2` at both reference ranks of Theorem 20, so the total utility of a flat prefix is
stable, uniformly over all powers. -/

noncomputable section
open Filter Topology
namespace Voting

theorem loglog_small : Tendsto (fun m : ℕ => Real.log (2 * Real.log m ^ 3) / Real.log m) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h₂ : Tendsto (fun x : ℝ => Real.log 2 / x + 3 * (Real.log x / x)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add (h₁.const_mul 3)
  refine (h₂.comp log_tendsto).congr' ?_
  filter_upwards [log_tendsto.eventually_gt_atTop 0] with m hm
  simp only [Function.comp]
  rw [Real.log_mul two_ne_zero (pow_pos hm 3).ne', Real.log_pow]
  push_cast; ring

theorem sqrt_large : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (m:ℝ) ∧ 2 * Real.log (m:ℝ) ^ 3 ≤ √(m:ℝ) ∧
    1 ≤ √(m:ℝ) := by
  filter_upwards [log_tendsto.eventually_ge_atTop 1, log_cube_small (show (0:ℝ) < 1 / 2 by norm_num),
    sqrt_tendsto.eventually_ge_atTop 1] with m h₁ h₂ h₃
  exact ⟨h₁, by linarith, h₃⟩

theorem log_sqrt_ratio {m : ℕ} (hm : 1 ≤ Real.log (m:ℝ)) :
    Real.log (√(m:ℝ)) / Real.log m = 1 / 2 := by
  rw [Real.log_sqrt (Nat.cast_nonneg m)]; field_simp

theorem log_longLen : Tendsto (fun m : ℕ => Real.log (longLen m) / Real.log m) atTop (𝓝 (1 / 2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by have := loglog_small.const_add (1 / 2 : ℝ); rwa [add_zero] at this) ?_ ?_
  · filter_upwards [sqrt_large] with m hm
    obtain ⟨h₁, h₂, h₃⟩ := hm
    rw [← log_sqrt_ratio h₁]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by linarith) ?_) (by linarith)
    exact (le_mul_of_one_le_right (by linarith) (one_le_pow₀ h₁)).trans (Nat.le_ceil _)
  · filter_upwards [sqrt_large] with m hm
    obtain ⟨h₁, h₂, h₃⟩ := hm
    rw [← log_sqrt_ratio h₁, ← add_div]
    have hw := one_le_pow₀ (n := 3) h₁
    have h₄ : 1 ≤ √(m:ℝ) * Real.log m ^ 3 := one_le_mul_of_one_le_of_one_le h₃ hw
    rw [← Real.log_mul (by linarith) (by positivity)]
    refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (by linarith)
    · exact lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
    · have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ √(m:ℝ) * Real.log m ^ 3)).le
      unfold longLen
      linarith

theorem log_shortLen : Tendsto (fun m : ℕ => Real.log (shortLen m) / Real.log m) atTop (𝓝 (1 / 2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by have := loglog_small.const_sub (1 / 2 : ℝ); rwa [sub_zero] at this) tendsto_const_nhds ?_ ?_
  · filter_upwards [sqrt_large] with m hm
    obtain ⟨h₁, h₂, h₃⟩ := hm
    have hw := one_le_pow₀ (n := 3) h₁
    rw [← log_sqrt_ratio h₁, ← sub_div, ← Real.log_div (by linarith) (by positivity)]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (by linarith)
    have h₄ : 2 ≤ √(m:ℝ) / Real.log m ^ 3 := by rw [le_div_iff₀ (by positivity)]; exact h₂
    have h₅ := Nat.lt_floor_add_one (√(m:ℝ) / Real.log m ^ 3)
    have h₆ : √(m:ℝ) / (2 * Real.log m ^ 3) = √(m:ℝ) / Real.log m ^ 3 / 2 := by field_simp
    rw [h₆]
    unfold shortLen
    linarith
  · filter_upwards [sqrt_large] with m hm
    obtain ⟨h₁, h₂, h₃⟩ := hm
    have hw := one_le_pow₀ (n := 3) h₁
    rw [← log_sqrt_ratio h₁]
    have h₄ : 2 ≤ √(m:ℝ) / Real.log m ^ 3 := by rw [le_div_iff₀ (by positivity)]; exact h₂
    have h₅ : 1 ≤ shortLen m := Nat.le_floor (by push_cast; linarith)
    refine div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast h₅) ?_) (by linarith)
    exact (Nat.floor_le (by positivity)).trans (div_le_self (by linarith) hw)

/-- The reciprocal total utility of a flat prefix for the exponent `β`. -/
def powRatio (β : ℝ) (L : ℕ) : ℝ := (L:ℝ) ^ β / L

theorem powRatio_eq {L : ℕ} (hL : 0 < L) (β : ℝ) :
    powRatio β L = Real.exp (-((1 - β) * Real.log L)) := by
  have h : (0:ℝ) < L := by exact_mod_cast hL
  rw [powRatio, Real.rpow_def_of_pos h]
  nth_rw 2 [← Real.exp_log h]
  rw [← Real.exp_sub]; ring_nf

theorem powRatio_pos {L : ℕ} (hL : 0 < L) (β : ℝ) : 0 < powRatio β L := by
  rw [powRatio_eq hL]; exact Real.exp_pos _

theorem powRatio_le_one {L : ℕ} (hL : 0 < L) {β : ℝ} (hβ : β ≤ 1) : powRatio β L ≤ 1 := by
  rw [powRatio_eq hL]
  refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith) (Real.log_nonneg ?_)))
  exact_mod_cast hL

/-- **Equation (stable) for all powers at once.** -/
theorem powRatio_stable {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ m : ℕ in atTop, 1 ≤ shortLen m ∧ 1 ≤ longLen m ∧
    ∀ β ≤ (1:ℝ), powRatio β (shortLen m) ≤ powRatio β (longLen m) + δ := by
  have h : Tendsto (fun m : ℕ => Real.log (longLen m) / Real.log m /
      (Real.log (shortLen m) / Real.log m)) atTop (𝓝 1) := by
    have := log_longLen.div log_shortLen (by norm_num)
    rwa [div_self (by norm_num)] at this
  filter_upwards [h.eventually (gt_mem_nhds (by linarith : (1:ℝ) < 1 + δ)),
    log_shortLen.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2)),
    log_longLen.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2)), sqrt_large] with m h₁ h₂ h₃ h₄
  have hw : 0 < Real.log (m:ℝ) := by linarith [h₄.1]
  have hS : 0 < Real.log (shortLen m) := by
    have := mul_pos h₂ hw; rwa [div_mul_cancel₀ _ hw.ne'] at this
  have hL : 0 < Real.log (longLen m) := by
    have := mul_pos h₃ hw; rwa [div_mul_cancel₀ _ hw.ne'] at this
  have hS₁ : 1 ≤ shortLen m := by
    by_contra hn
    have : shortLen m = 0 := by omega
    rw [this] at hS; simp at hS
  have hL₁ : 1 ≤ longLen m := by
    by_contra hn
    have : longLen m = 0 := by omega
    rw [this] at hL; simp at hL
  refine ⟨hS₁, hL₁, fun β hβ => ?_⟩
  rw [powRatio_eq hS₁, powRatio_eq hL₁]
  have hr : Real.log (longLen m) ≤ (1 + δ) * Real.log (shortLen m) := by
    rw [div_div_div_cancel_right₀ hw.ne', div_lt_iff₀ hS] at h₁
    exact h₁.le
  set t := (1 - β) * Real.log (shortLen m) with ht
  have ht₀ : 0 ≤ t := mul_nonneg (by linarith) hS.le
  have h₅ : (1 - β) * Real.log (longLen m) ≤ t + δ * t := by
    have := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 1 - β)
    rw [ht]; linarith
  have h₆ : Real.exp (-(t + δ * t)) ≤ Real.exp (-((1 - β) * Real.log (longLen m))) :=
    Real.exp_le_exp.mpr (by linarith)
  have h₇ : Real.exp (-(t + δ * t)) = Real.exp (-t) * Real.exp (-(δ * t)) := by
    rw [← Real.exp_add]; ring_nf
  have h₈ : 1 - δ * t ≤ Real.exp (-(δ * t)) := by linarith [Real.add_one_le_exp (-(δ * t))]
  have h₉ : t * Real.exp (-t) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t)
      (Real.exp_pos (-t)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have h₁₀ := mul_le_mul_of_nonneg_left h₈ (Real.exp_pos (-t)).le
  have h₁₁ := mul_le_mul_of_nonneg_left h₉ hδ.le
  linarith

/-- If `(1 - 1/p) log m → z` then the ratio tends to `exp (-z/2)`. -/
theorem powRatio_tendsto {β : ℕ → ℝ} {z : ℝ}
    (h : Tendsto (fun m : ℕ => (1 - β m) * Real.log m) atTop (𝓝 z)) :
    Tendsto (fun m => powRatio (β m) (longLen m)) atTop (𝓝 (Real.exp (-(z / 2)))) := by
  have h₁ : Tendsto (fun m : ℕ => Real.exp (-((1 - β m) * Real.log m *
      (Real.log (longLen m) / Real.log m)))) atTop (𝓝 (Real.exp (-(z * (1 / 2))))) :=
    (Real.continuous_exp.tendsto _).comp (h.mul log_longLen).neg
  rw [mul_one_div] at h₁
  refine h₁.congr' ?_
  filter_upwards [sqrt_large, (powRatio_stable one_pos)] with m hm hs
  rw [powRatio_eq hs.2.1]
  have : Real.log (m:ℝ) ≠ 0 := by linarith [hm.1]
  congr 2
  field_simp

/-- The exponents themselves tend to one. -/
theorem exponent_tendsto {β : ℕ → ℝ} {z : ℝ}
    (h : Tendsto (fun m : ℕ => (1 - β m) * Real.log m) atTop (𝓝 z)) : Tendsto β atTop (𝓝 1) := by
  have h₁ := (h.div_atTop log_tendsto).const_sub 1
  rw [sub_zero] at h₁
  refine h₁.congr' ?_
  filter_upwards [log_tendsto.eventually_gt_atTop 0] with m hm
  field_simp; ring

/-! ### Values of one power near one -/

theorem capped_values {β : ℕ → ℝ} (hβ₀ : ∀ m, 0 ≤ β m) (hβ : ∀ m, β m ≤ 1)
    (h : Tendsto β atTop (𝓝 1)) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (s : ℕ) {V : ℝ}
    (hV : Tendsto (fun k => back recip k s) atTop (𝓝 V)) :
    Tendsto (fun m => back (powCap (β m)) (k m) s) atTop (𝓝 V) := by
  have hle : ∀ m k, back recip k s ≤ back (powCap (β m)) k s := fun m k => by
    rw [← powCap_one]
    exact back_cap_mono (powCap_pos 1) (powCap_antitone zero_le_one) (powCap_pos _)
      (powCap_antitone (hβ₀ m)) (powCap_anti (hβ m)) k s
  have hVk : ∀ k, back recip k s ≤ V := fun k => by
    refine ge_of_tendsto hV ?_
    filter_upwards [eventually_ge_atTop k] with l hl
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
    exact back_mono recip_pos recip_antitone k s i
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [(hV.comp hk).eventually (lt_mem_nhds ha)] with m hm
    exact lt_of_lt_of_le hm (hle m _)
  · obtain ⟨r, hr⟩ := exists_nat_gt (2 / (a - V))
    have hav : 0 < a - V := by linarith
    have hcap : ∀ j, Tendsto (fun m => powCap (β m) j) atTop (𝓝 (recip j)) := fun j => by
      rw [← powCap_one]
      refine tendsto_const_nhds.div (tendsto_const_nhds.rpow h (Or.inl (by positivity)))
        (by positivity)
    have hb := back_tendsto recip_pos recip_antitone hcap r s
    filter_upwards [hb.eventually (gt_mem_nhds (show back recip r s < V + (a - V) / 2 by
      linarith [hVk r])), hk.eventually_ge_atTop r] with m h₁ h₂
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h₂
    have h₃ := back_close (powCap_pos (β m)) (powCap_antitone (hβ₀ m)) (powCap_le_one (hβ₀ m)) r s l
    rw [← hl] at h₃
    have hr₀ : (0:ℝ) < r := lt_trans (by positivity) hr
    rw [div_lt_iff₀ hav] at hr
    have h₄ : back (powCap (β m)) (k m) s - back (powCap (β m)) r s < (a - V) / 2 := by
      by_contra hn
      push Not at hn
      have := mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ 2 * (r + 1))
      linarith
    linarith

end Voting
