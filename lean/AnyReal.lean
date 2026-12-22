import Mathlib

/-! # Real estimates for the theorem on an unknown power -/

noncomputable section
open Filter Topology
namespace Voting

/-- The tail `∫_x^∞ s exp (-s) ds`. -/
def expTail (x : ℝ) : ℝ := (1 + x) * Real.exp (-x)

theorem expTail_deriv (x : ℝ) : HasDerivAt expTail (-(x * Real.exp (-x))) x := by
  have h₁ : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
  have h₂ : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * -1) x :=
    (hasDerivAt_neg x).exp
  refine (h₁.mul h₂).congr_deriv ?_
  ring

theorem expTail_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : expTail y ≤ expTail x := by
  have h₁ : Real.exp (-x) = Real.exp (y - x) * Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₂ : 1 + y ≤ (1 + x) * Real.exp (y - x) := by
    have := Real.add_one_le_exp (y - x)
    nlinarith
  unfold expTail
  rw [h₁, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le

theorem expTail_zero : expTail 0 = 1 := by simp [expTail]
theorem expTail_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expTail x := by unfold expTail; positivity
theorem expTail_le {x : ℝ} (hx : 0 ≤ x) : expTail x ≤ 1 := expTail_zero ▸ expTail_anti le_rfl hx

theorem expTail_tendsto : Tendsto expTail atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h₂ : Tendsto (fun x : ℝ => x ^ 0 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have := h₂.add h₁
  rw [add_zero] at this
  refine this.congr fun x => ?_
  unfold expTail; ring

/-- The cumulated bound, as a function of the logarithm of a rank. -/
def cumul (L t s κ y : ℝ) : ℝ := κ / t ^ 2 * expTail (t * (L / (y + s) - 2))

theorem cumul_deriv {L t s κ y : ℝ} (ht : 0 < t) (hy : 0 < y + s) :
    HasDerivAt (cumul L t s κ) (κ * ((L / (y + s) - 2) * Real.exp (-(t * (L / (y + s) - 2)))) *
      (L / (y + s) ^ 2)) y := by
  have h₁ : HasDerivAt (fun y => t * (L / (y + s) - 2)) (t * (-(L * 1) / (y + s) ^ 2)) y := by
    have h₂ : HasDerivAt (fun y : ℝ => y + s) 1 y := (hasDerivAt_id y).add_const s
    have h₃ := (h₂.fun_inv hy.ne').const_mul L
    refine ((h₃.sub_const 2).const_mul t).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · ring
    · exact Eventually.of_forall fun y => by simp only [div_eq_mul_inv]
  have h₄ := ((expTail_deriv (t * (L / (y + s) - 2))).comp y h₁).const_mul (κ / t ^ 2)
  refine h₄.congr_deriv ?_
  field_simp

/-- One rank in the upper estimate. -/
theorem step_upper {L t W q w y y' d : ℝ} (hL : 0 < L) (ht : 0 < t) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hw : t ≤ w) (hwW : w ≤ W) (hy : y = L / (2 + q) - w) (hd : 0 ≤ d) (hyy : y' + d ≤ y)
    (hyy' : y ≤ y' + 1) (hy' : L / 5 ≤ y') :
    d * (q * Real.exp (-(q * w))) ≤
      Real.exp (15 * t * (W + 1) / L) * (cumul L t 0 (L / 4) y - cumul L t 0 (L / 4) y') := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [zero_mul]
    refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)
    have h₀ : 0 < y' := by linarith [div_pos hL (by norm_num : (0:ℝ) < 5)]
    have h₁ : 0 ≤ L / (y + 0) - 2 := by
      rw [sub_nonneg, add_zero, le_div_iff₀ (by linarith), hy]
      have : L / (2 + q) ≤ L / 2 := div_le_div_of_nonneg_left hL.le (by norm_num) (by linarith)
      linarith
    unfold cumul
    refine mul_le_mul_of_nonneg_left (expTail_anti (by positivity) ?_) (by positivity)
    have : L / (y + 0) ≤ L / (y' + 0) :=
      div_le_div_of_nonneg_left hL.le (by linarith) (by linarith)
    gcongr
  have hy₀ : 0 < y' := by linarith [div_pos hL (by norm_num : (0:ℝ) < 5)]
  have hlt : y' < y := by linarith
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (cumul L t 0 (L / 4)) _ hlt
    (fun x hx => (cumul_deriv ht (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => cumul_deriv ht (by linarith [hx.1]))
  simp only [add_zero] at he
  have hξ₀ : 0 < ξ := hy₀.trans hξ.1
  have hs : L / (2 + q) = y + w := by linarith
  have hs₀ : 0 < y + w := by linarith
  have hq' : q = L / (y + w) - 2 := by rw [← hs]; field_simp; ring
  set Q := L / ξ - 2 with hQ
  have hyL : y + w ≤ L / 2 := by
    rw [← hs]; exact div_le_div_of_nonneg_left hL.le (by norm_num) (by linarith)
  have hyL' : L / 3 ≤ y + w := by
    rw [← hs]; exact div_le_div_of_nonneg_left hL.le (by linarith) (by linarith)
  have hQq : q ≤ Q := by
    rw [hq', hQ]
    have : L / (y + w) ≤ L / ξ := div_le_div_of_nonneg_left hL.le hξ₀ (by linarith [hξ.2])
    linarith
  have hdiff : Q - q ≤ 15 * (W + 1) / L := by
    have h₁ : Q - q = L * (y + w - ξ) / (ξ * (y + w)) := by rw [hq', hQ]; field_simp; ring
    rw [h₁, div_le_div_iff₀ (by positivity) hL]
    have h₂ : L / 5 * (L / 3) ≤ ξ * (y + w) :=
      mul_le_mul (by linarith [hξ.1]) hyL' (by positivity) hξ₀.le
    have h₃ : y + w - ξ ≤ W + 1 := by linarith [hξ.1]
    have h₄ : 0 ≤ W + 1 := by linarith
    calc L * (y + w - ξ) * L ≤ L * (W + 1) * L := by gcongr
      _ = 15 * (W + 1) * (L / 5 * (L / 3)) := by ring
      _ ≤ _ := by gcongr
  have hslope : Q * Real.exp (-(t * Q)) ≤
      (cumul L t 0 (L / 4) y - cumul L t 0 (L / 4) y') / (y - y') := by
    rw [← he]
    have h₁ : 1 ≤ L / 4 * (L / ξ ^ 2) := by
      have : ξ ≤ L / 2 := by linarith [hξ.2]
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    have h₂ : 0 ≤ Q * Real.exp (-(t * Q)) := mul_nonneg (hq.trans hQq) (Real.exp_pos _).le
    calc _ ≤ L / 4 * (L / ξ ^ 2) * (Q * Real.exp (-(t * Q))) := le_mul_of_one_le_left h₂ h₁
      _ = _ := by ring
  rw [le_div_iff₀ (by linarith)] at hslope
  have hexp : Real.exp (-(q * w)) ≤ Real.exp (15 * t * (W + 1) / L) * Real.exp (-(t * Q)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h₁ : t * (Q - q) ≤ t * (15 * (W + 1) / L) := by gcongr
    have h₂ : t * (15 * (W + 1) / L) = 15 * t * (W + 1) / L := by ring
    have h₃ : q * t ≤ q * w := by gcongr
    linarith
  calc d * (q * Real.exp (-(q * w))) ≤
        (y - y') * (Q * (Real.exp (15 * t * (W + 1) / L) * Real.exp (-(t * Q)))) := by
        have : 0 ≤ Q := hq.trans hQq
        gcongr
        linarith
    _ = Real.exp (15 * t * (W + 1) / L) * (Q * Real.exp (-(t * Q)) * (y - y')) := by ring
    _ ≤ _ := by gcongr

/-- One rank in the lower estimate. -/
theorem step_lower {L t s q Q₁ y y' d : ℝ} (hL : 0 < L) (ht : 0 < t) (hQ₁ : Q₁ ≤ 1)
    (hy : q = L / (y + s) - 2) (hqQ : q ≤ Q₁) (hyy : y < y') (hyd : y' ≤ y + d) (hd : d ≤ 1)
    (hs : y' + s ≤ L / 2) (hs' : 0 < y + s) :
    cumul L t s (L / (2 + Q₁) ^ 2) y' - cumul L t s (L / (2 + Q₁) ^ 2) y ≤
      Real.exp (9 * t / L) * (d * (q * Real.exp (-(t * q)))) := by
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (cumul L t s (L / (2 + Q₁) ^ 2)) _ hyy
    (fun x hx => (cumul_deriv ht (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => cumul_deriv ht (by linarith [hx.1]))
  have hξ₀ : 0 < ξ + s := by linarith [hξ.1]
  set Q := L / (ξ + s) - 2 with hQ
  have hQ₀ : 0 ≤ Q := by
    rw [hQ, sub_nonneg, le_div_iff₀ hξ₀]; linarith [hξ.2]
  have hQq : Q ≤ q := by
    rw [hy, hQ]
    have : L / (ξ + s) ≤ L / (y + s) := div_le_div_of_nonneg_left hL.le hs' (by linarith [hξ.1])
    linarith
  have hq₀ : 0 ≤ q := hQ₀.trans hQq
  have hyL : L / 3 ≤ y + s := by
    have h₁ : L / (y + s) ≤ 3 := by linarith
    rw [div_le_iff₀ hs'] at h₁
    linarith
  have hdiff : q - Q ≤ 9 / L := by
    have h₁ : q - Q = L * (ξ - y) / ((ξ + s) * (y + s)) := by rw [hy, hQ]; field_simp; ring
    rw [h₁, div_le_div_iff₀ (by positivity) hL]
    have h₂ : L / 3 * (L / 3) ≤ (ξ + s) * (y + s) :=
      mul_le_mul (by linarith [hξ.1]) hyL (by positivity) hξ₀.le
    have h₃ : ξ - y ≤ 1 := by linarith [hξ.2]
    calc L * (ξ - y) * L ≤ L * 1 * L := by gcongr
      _ = 9 * (L / 3 * (L / 3)) := by ring
      _ ≤ _ := by gcongr
  have h₁ : L / (2 + Q₁) ^ 2 * (Q * Real.exp (-(t * Q))) * (L / (ξ + s) ^ 2) ≤
      Q * Real.exp (-(t * Q)) := by
    have h₂ : L / (2 + Q₁) ^ 2 * (L / (ξ + s) ^ 2) ≤ 1 := by
      have h₃ : L / (ξ + s) = 2 + Q := by rw [hQ]; ring
      have h₄ : L / (2 + Q₁) ^ 2 * (L / (ξ + s) ^ 2) = (L / (ξ + s)) ^ 2 / (2 + Q₁) ^ 2 := by
        field_simp
      rw [h₄, h₃, div_le_one (by nlinarith)]
      gcongr
      linarith
    calc _ = L / (2 + Q₁) ^ 2 * (L / (ξ + s) ^ 2) * (Q * Real.exp (-(t * Q))) := by ring
      _ ≤ 1 * (Q * Real.exp (-(t * Q))) := by gcongr
      _ = _ := one_mul _
  rw [he, div_le_iff₀ (by linarith)] at h₁
  have hexp : Real.exp (-(t * Q)) ≤ Real.exp (9 * t / L) * Real.exp (-(t * q)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h₂ : t * (q - Q) ≤ t * (9 / L) := by gcongr
    have h₃ : t * (9 / L) = 9 * t / L := by ring
    linarith
  refine h₁.trans ?_
  calc Q * Real.exp (-(t * Q)) * (y' - y) ≤
        q * (Real.exp (9 * t / L) * Real.exp (-(t * q))) * d := by
        gcongr
        linarith
    _ = _ := by ring

/-! ## Limits in terms of `x = log m` -/

/-- The scale of the loss. -/
def gam (x : ℝ) : ℝ := Real.log x / √x
/-- Its logarithm. -/
def tlog (x : ℝ) : ℝ := -Real.log (gam x)
/-- The threshold below which powers are negligible. -/
def qmin (x : ℝ) : ℝ := x ^ (-(1 / 3) : ℝ)
/-- The window of logarithms that matters. -/
def logWindow (x : ℝ) : ℝ := 2 * Real.log x / qmin x

theorem log_pow_small (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => Real.log x ^ n * x ^ (-s)) atTop (𝓝 0) := by
  have h₁ := (isLittleO_log_rpow_rpow_atTop (n:ℝ) hs).tendsto_div_nhds_zero
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_natCast, Real.rpow_neg hx.le, div_eq_mul_inv]

theorem gam_eq {x : ℝ} (hx : 0 < x) : gam x = Real.log x * x ^ (-(1 / 2) : ℝ) := by
  rw [gam, Real.sqrt_eq_rpow, Real.rpow_neg hx.le, div_eq_mul_inv]

theorem gam_pos {x : ℝ} (hx : 1 < x) : 0 < gam x :=
  div_pos (Real.log_pos hx) (Real.sqrt_pos.mpr (by linarith))

theorem gam_sq {x : ℝ} (hx : 0 < x) : gam x ^ 2 * x = Real.log x ^ 2 := by
  rw [gam, div_pow, Real.sq_sqrt hx.le]; field_simp

theorem gam_tendsto : Tendsto gam atTop (𝓝 0) := by
  refine (log_pow_small 1 (by norm_num : (0:ℝ) < 1 / 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [gam_eq hx, pow_one]

theorem tlog_eq {x : ℝ} (hx : 1 < x) : tlog x = Real.log x / 2 - Real.log (Real.log x) := by
  have h₁ : 0 < x := by linarith
  rw [tlog, gam, Real.log_div (Real.log_pos hx).ne' (Real.sqrt_pos.mpr h₁).ne',
    Real.log_sqrt h₁.le]
  ring

theorem exp_tlog {x : ℝ} (hx : 1 < x) : Real.exp (-tlog x) = gam x := by
  rw [tlog, neg_neg, Real.exp_log (gam_pos hx)]

theorem tlog_ratio : Tendsto (fun x => tlog x / Real.log x) atTop (𝓝 (1 / 2)) := by
  have h₁ : Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp Real.tendsto_log_atTop
  have h₂ : Tendsto (fun x : ℝ => 1 / 2 - Real.log (Real.log x) / Real.log x) atTop
      (𝓝 (1 / 2 - 0)) := tendsto_const_nhds.sub h₁
  rw [sub_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have := Real.log_pos hx
  rw [tlog_eq hx]; field_simp

theorem tlog_tendsto : Tendsto tlog atTop atTop := by
  have h := tlog_ratio.pos_mul_atTop (by norm_num) Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have := Real.log_pos hx
  field_simp

/-- The main constant: `γ² x / t² → 4`. -/
theorem main_ratio : Tendsto (fun x => gam x ^ 2 * x / tlog x ^ 2) atTop (𝓝 4) := by
  have h₁ := (tlog_ratio.inv₀ (by norm_num)).pow 2
  norm_num at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [gam_sq (by linarith), div_pow]

theorem qmin_pos {x : ℝ} (hx : 0 < x) : 0 < qmin x := Real.rpow_pos_of_pos hx _

theorem qmin_tendsto : Tendsto qmin atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)

theorem qmin_mul {x : ℝ} (hx : 0 < x) : qmin x * x = x ^ (2 / 3 : ℝ) := by
  rw [qmin, ← Real.rpow_add_one hx.ne']; congr 1; norm_num

theorem qmin_mul_tendsto : Tendsto (fun x => qmin x * x) atTop atTop := by
  refine (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2 / 3)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [qmin_mul hx]

/-- Any fixed power of `γ` beats the squared logarithm. -/
theorem log_sq_gam {q K : ℝ} (hq : 0 < q) (hK : 0 < K) :
    Tendsto (fun x => Real.log x ^ 2 * (K * gam x) ^ q) atTop (𝓝 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q ≤ n := exists_nat_ge q
  have h₁ := (log_pow_small (2 + n) (by positivity : 0 < q / 2)).const_mul (K ^ q)
  rw [mul_zero] at h₁
  refine squeeze_zero' ?_ ?_ h₁
  · filter_upwards [eventually_gt_atTop 1] with x hx
    have := gam_pos hx
    positivity
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx₁ : 1 < x := lt_of_lt_of_le (by simp) hx
    have hx₀ : 0 < x := by linarith
    have hl : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx₀]
    rw [gam_eq hx₀, Real.mul_rpow hK.le (by positivity), Real.mul_rpow (by linarith) (by positivity),
      ← Real.rpow_mul hx₀.le]
    have h₂ : Real.log x ^ q ≤ Real.log x ^ n := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hl hn
    have h₃ : -(1 / 2) * q = -(q / 2) := by ring
    rw [h₃, pow_add]
    calc _ ≤ Real.log x ^ 2 * (K ^ q * (Real.log x ^ n * x ^ (-(q / 2)))) := by gcongr
      _ = _ := by ring

theorem log_sq_qmin : Tendsto (fun x => Real.log x ^ 2 * qmin x) atTop (𝓝 0) :=
  log_pow_small 2 (by norm_num)

/-- The window is short compared with `x / t`. -/
theorem logWindow_small : Tendsto (fun x => 15 * tlog x * (logWindow x + 1) / x) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => 45 * (Real.log x ^ 2 * x ^ (-(2 / 3) : ℝ))) atTop (𝓝 0) := by
    have := (log_pow_small 2 (by norm_num : (0:ℝ) < 2 / 3)).const_mul 45
    rwa [mul_zero] at this
  refine squeeze_zero' ?_ ?_ h₁
  · filter_upwards [eventually_gt_atTop 1, tlog_tendsto.eventually_ge_atTop 0] with x hx ht
    have := qmin_pos (by linarith : 0 < x)
    have := Real.log_pos hx
    have : 0 < x := by linarith
    unfold logWindow; positivity
  · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)), qmin_tendsto.eventually_le_const
      (by norm_num : (0:ℝ) < 1), tlog_tendsto.eventually_ge_atTop 0] with x hx hqx ht
    have hx₀ : 0 < x := (Real.exp_pos _).trans_le hx
    have hl' : Real.exp 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx₀]
    have hl : 1 ≤ Real.log x := le_trans (by simp) hl'
    have hx₁ : 1 < x := by
      by_contra h
      have := Real.log_nonpos hx₀.le (not_lt.mp h)
      linarith
    have hq := qmin_pos hx₀
    have h₂ : 1 ≤ Real.log (Real.log x) := by rwa [Real.le_log_iff_exp_le (by linarith)]
    have h₃ : tlog x ≤ Real.log x := by rw [tlog_eq hx₁]; linarith
    have h₄ : logWindow x + 1 ≤ 3 * Real.log x / qmin x := by
      unfold logWindow
      rw [div_add_one hq.ne', div_le_div_iff_of_pos_right hq]; linarith
    have h₅ : 0 ≤ logWindow x + 1 := by unfold logWindow; positivity
    calc 15 * tlog x * (logWindow x + 1) / x ≤ 15 * Real.log x * (3 * Real.log x / qmin x) / x := by
          gcongr
      _ = 45 * (Real.log x ^ 2 * (qmin x * x)⁻¹) := by field_simp; ring
      _ = _ := by rw [qmin_mul hx₀, ← Real.rpow_neg hx₀.le]

end Voting

#print axioms Voting.step_upper
#print axioms Voting.step_lower
#print axioms Voting.logWindow_small
