import AnyPrice
import PriceSmall

/-! # The target of a single unknown power -/

noncomputable section
open Filter Topology
namespace Voting

/-- `log m` tends to infinity. -/
theorem log_large : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `x ^ x` is close to one near zero, with a constant factor in the base. -/
theorem self_power {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ q₁, 0 < q₁ ∧ q₁ ≤ 1 / 16 ∧ ∀ q, 0 < q → q ≤ q₁ → 1 - ε ≤ (δ * √q) ^ q := by
  have h₁ : Tendsto (fun q : ℝ => q * Real.log δ + 1 / 2 * (Real.log q * q)) (𝓝[>] 0) (𝓝 0) := by
    have h₂ : Tendsto (fun q : ℝ => q * Real.log δ) (𝓝[>] 0) (𝓝 (0 * Real.log δ)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    have h₃ : Tendsto (fun q : ℝ => Real.log q * q) (𝓝[>] 0) (𝓝 0) := by
      have := tendsto_log_mul_rpow_nhdsGT_zero one_pos
      simpa using this
    have := h₂.add (h₃.const_mul (1 / 2))
    simpa using this
  have h₂ := h₁.eventually_const_lt (neg_lt_zero.mpr hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h₂
  obtain ⟨r, hr, h₂⟩ := h₂
  refine ⟨min (r / 2) (1 / 16), by positivity, min_le_right _ _, fun q hq hqr => ?_⟩
  have h₃ : q ≤ r / 2 := hqr.trans (min_le_left _ _)
  have h₄ := h₂ (y := q) (by rw [Real.dist_eq, sub_zero, abs_of_pos hq]; linarith)
    (Set.mem_Ioi.mpr hq)
  have h₅ : (δ * √q) ^ q = Real.exp (q * Real.log δ + 1 / 2 * (Real.log q * q)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hδ.ne' (Real.sqrt_pos.mpr hq).ne',
      Real.log_sqrt hq.le]
    congr 1; ring
  rw [h₅]
  linarith [Real.add_one_le_exp (q * Real.log δ + 1 / 2 * (Real.log q * q))]

variable {L : Type*} {m : ℕ} {q c : L → ℝ} {l : L}

theorem span_decay {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ r r' : ℝ, 0 ≤ r → r ≤ 1 →
    qmin (Real.log m) ≤ r' → span m r ^ (-r') ≤ ε := by
  have h₁ : Tendsto (fun m : ℕ => Real.exp (-(qmin (Real.log m) * Real.log m / 3))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((qmin_mul_tendsto.comp log_large).atTop_div_const (by norm_num))
  filter_upwards [h₁.eventually_le_const hε, eventually_ge_atTop 2] with m h₂ hm r r' hr hr₁ hr'
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hq := qmin_pos hl
  refine (span_small (by omega) hr hr₁ (hq.le.trans hr')).trans (le_trans ?_ h₂)
  refine Real.exp_le_exp.mpr ?_
  have : qmin (Real.log m) * Real.log m ≤ r' * Real.log m := by gcongr
  linarith

theorem fam_unit_scales {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : Scales (famNorm fun _ : Unit => r) :=
  famNorm_scales fun _ => ⟨h₀, h₁⟩

/-- From a bound on the price sum for `B ≤ 1` to a bound on the least total. -/
theorem unit_frontier {r a x : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (hx : x ≤ 1)
    (h : ∀ B, 0 < B → B ≤ 1 → x ≤ B + ∑ j ∈ Finset.Icc 1 (Nat.sqrt m),
      price m (famNorm fun _ : Unit => r) (famTarget m (fun _ => r) fun _ => a) B () j) :
    x ≤ frontier m (famNorm fun _ : Unit => r) (famTarget m (fun _ => r) fun _ => a) := by
  refine le_frontier fun B hB => ?_
  rcases le_total B 1 with hB₁ | hB₁
  · refine (h B hB hB₁).trans ?_
    unfold totalPrice
    gcongr with j hj
    exact attained_of_finite.le_top hB (Finset.mem_Icc.mp hj).1 ()
  · exact hx.trans (hB₁.trans (attained_of_finite.total_ge (fam_unit_scales h₀ h₁) hB))

/-- Powers close to one: the target is at most of order `√qmin`. -/
theorem single_near : ∀ᶠ m : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ qmin (Real.log m) →
    1 ≤ frontier m (famNorm fun _ : Unit => r)
      (famTarget m (fun _ => r) fun _ => 8 * √(qmin (Real.log m))) := by
  obtain ⟨q₁, hq₁, hq₁', hself⟩ := self_power (δ := 1) (ε := 1 / 4) one_pos (by norm_num)
  filter_upwards [span_decay (by norm_num : (0:ℝ) < 1 / 4), eventually_ge_atTop 2,
    (qmin_tendsto.comp log_large).eventually_le_const hq₁] with m hdec hm hsmall r hr hr'
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hq := qmin_pos hl
  simp only [Function.comp_apply] at hsmall
  set Q := qmin (Real.log m) with hQ
  have hs : √Q ≤ 1 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hs₀ : 0 < √Q := Real.sqrt_pos.mpr hq
  refine unit_frontier hr (by linarith) le_rfl fun B hB hB₁ => ?_
  have h₁ := price_sum_ge (q := fun _ : Unit => r) (c := fun _ => 8 * √Q) (l := ()) (δ := 1 / 2)
    (κ := √Q) (q' := Q) (by omega : 0 < m) hr hB hB₁ (by norm_num) (by positivity) hr' hq
    (by linarith) hs₀ (by linarith) (by linarith)
  have h₂ := hself Q hq hsmall
  rw [one_mul] at h₂
  have h₃ := hdec r Q hr (by linarith) le_rfl
  have h₄ : 1 ≤ 1 / (4 * B) * ((1 - 1 / 2) ^ 2 * (8 * √Q) ^ 2) *
      ((√Q ^ Q - span m r ^ (-Q)) / Q) := by
    rw [mul_pow, Real.sq_sqrt hq.le]
    have h₅ : 1 / (4 * B) * ((1 - 1 / 2) ^ 2 * (8 ^ 2 * Q)) * ((√Q ^ Q - span m r ^ (-Q)) / Q) =
        4 / B * (√Q ^ Q - span m r ^ (-Q)) := by field_simp; ring
    rw [h₅]
    have h₆ : 4 ≤ 4 / B := by rw [le_div_iff₀ hB]; linarith
    nlinarith
  linarith

/-- Powers bounded away from one: the target is bounded. -/
theorem single_far {q₁ : ℝ} (hq₁ : 0 < q₁) : ∀ᶠ m : ℕ in atTop, ∀ r : ℝ, q₁ ≤ r → r ≤ 1 →
    1 ≤ frontier m (famNorm fun _ : Unit => r) (famTarget m (fun _ => r) fun _ => 8) := by
  filter_upwards [span_decay (by norm_num : (0:ℝ) < 1 / 2), eventually_ge_atTop 2,
    (qmin_tendsto.comp log_large).eventually_le_const hq₁] with m hdec hm hsmall r hr hr'
  simp only [Function.comp_apply] at hsmall
  have hr₀ : 0 < r := by linarith
  refine unit_frontier hr₀.le hr' le_rfl fun B hB hB₁ => ?_
  have h₁ := price_sum_ge (q := fun _ : Unit => r) (c := fun _ => 8) (l := ()) (δ := 1 / 8)
    (κ := 1) (q' := r) (by omega : 0 < m) hr₀.le hB hB₁ (by norm_num) (by norm_num) le_rfl hr₀
    hr' one_pos le_rfl (by norm_num)
  have h₃ := hdec r r hr₀.le hr' (by linarith)
  have h₄ : 1 ≤ 1 / (4 * B) * ((1 - 1 / 8) ^ 2 * 8 ^ 2) *
      (((1:ℝ) ^ r - span m r ^ (-r)) / r) := by
    rw [Real.one_rpow]
    have h₅ : 1 ≤ 1 / B := by rw [le_div_iff₀ hB]; linarith
    have h₆ : 1 / 2 ≤ (1 - span m r ^ (-r)) / r := by
      rw [le_div_iff₀ hr₀]; nlinarith
    calc (1:ℝ) ≤ 1 / 4 * 1 * ((1 - 1 / 8) ^ 2 * 8 ^ 2) * (1 / 2) := by norm_num
      _ ≤ 1 / 4 * (1 / B) * ((1 - 1 / 8) ^ 2 * 8 ^ 2) * ((1 - span m r ^ (-r)) / r) := by gcongr
      _ = _ := by ring
  linarith

/-- The powers that matter: the squared target is asymptotic to `q`. -/
theorem single_middle {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) : ∃ q₁, 0 < q₁ ∧ q₁ ≤ 1 / 16 ∧
    ∀ᶠ m : ℕ in atTop, ∀ r : ℝ, qmin (Real.log m) ≤ r → r ≤ q₁ →
      1 - ε ≤ frontier m (famNorm fun _ : Unit => r) (famTarget m (fun _ => r) fun _ => √r) ∧
      frontier m (famNorm fun _ : Unit => r) (famTarget m (fun _ => r) fun _ => √r) ≤ 1 := by
  obtain ⟨q₁, hq₁, hq₁', hself⟩ := self_power (δ := ε / 4) (ε := ε / 4) (by positivity)
    (by positivity)
  refine ⟨q₁, hq₁, hq₁', ?_⟩
  filter_upwards [span_decay (by positivity : (0:ℝ) < ε / 4),
    span_decay (by norm_num : (0:ℝ) < 1 / 2), eventually_ge_atTop 2] with m hdec hdec' hm r hr hr'
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hr₀ : 0 < r := (qmin_pos hl).trans_le hr
  have hr₁ : r ≤ 1 := by linarith
  have hs₀ : 0 < √r := Real.sqrt_pos.mpr hr₀
  have hs₁ : √r ≤ 1 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  constructor
  · refine unit_frontier hr₀.le hr₁ (by linarith) fun B hB hB₁ => ?_
    have h₁ := price_sum_ge (q := fun _ : Unit => r) (c := fun _ => √r) (l := ()) (δ := ε / 4)
      (κ := ε / 4 * √r) (q' := r) (by omega : 0 < m) hr₀.le hB hB₁ (by linarith) hs₀.le le_rfl hr₀
      hr₁ (by positivity) (by nlinarith) le_rfl
    have h₂ := hself r hr₀ hr'
    have h₃ := hdec r r hr₀.le hr₁ hr
    have h₄ : 1 / (4 * B) * (1 - ε) ≤ 1 / (4 * B) * ((1 - ε / 4) ^ 2 * √r ^ 2) *
        (((ε / 4 * √r) ^ r - span m r ^ (-r)) / r) := by
      rw [Real.sq_sqrt hr₀.le]
      have h₅ : 1 / (4 * B) * ((1 - ε / 4) ^ 2 * r) *
          (((ε / 4 * √r) ^ r - span m r ^ (-r)) / r) =
          1 / (4 * B) * ((1 - ε / 4) ^ 2 * ((ε / 4 * √r) ^ r - span m r ^ (-r))) := by field_simp
      rw [h₅]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h₆ : 1 - ε / 2 ≤ (ε / 4 * √r) ^ r - span m r ^ (-r) := by linarith
      have h₇ : 1 - ε / 2 ≤ (1 - ε / 4) ^ 2 := by nlinarith [sq_nonneg ε]
      have h₈ : 0 ≤ 1 - ε / 2 := by linarith
      calc 1 - ε ≤ (1 - ε / 2) * (1 - ε / 2) := by nlinarith [sq_nonneg ε]
        _ ≤ _ := mul_le_mul h₇ h₆ h₈ (sq_nonneg _)
    have h₅ : 1 - ε ≤ B + 1 / (4 * B) * (1 - ε) := by
      have h₆ : B + 1 / (4 * B) * (1 - ε) - (1 - ε) =
          ((2 * B - (1 - ε)) ^ 2 + ε * (1 - ε)) / (4 * B) := by field_simp; ring
      have h₇ : 0 ≤ ((2 * B - (1 - ε)) ^ 2 + ε * (1 - ε)) / (4 * B) := by
        have : 0 ≤ ε * (1 - ε) := mul_nonneg hε.le (by linarith)
        positivity
      linarith
    linarith
  · have h₁ := price_sum_le (q := fun _ : Unit => r) (c := fun _ => √r) (l := ())
      (by omega : 0 < m) hr₀ (by linarith) rfl (hdec' r r hr₀.le hr₁ hr)
    refine (attained_of_finite.frontier_le (fam_unit_scales hr₀.le hr₁)
      (by norm_num : (0:ℝ) < 1 / 2)).trans ?_
    have h₂ : ∀ j, topPrice m (famNorm fun _ : Unit => r) (famTarget m (fun _ => r) fun _ => √r)
        (1 / 2) j = price m (famNorm fun _ : Unit => r) (famTarget m (fun _ => r) fun _ => √r)
          (1 / 2) () j := fun j => ciSup_unique
    unfold totalPrice
    simp only [h₂]
    linarith

end Voting

#print axioms Voting.single_near
#print axioms Voting.single_far
#print axioms Voting.single_middle
