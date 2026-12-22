import ShortSumLow

/-! # The positive root that gives the cost of short ballots under unit sum -/

noncomputable section
namespace Voting

/-- The positive root of `x ^ 2 = δ x + h`. -/
def rootOf (δ h : ℝ) : ℝ := (√(δ ^ 2 + 4 * h) + δ) / 2

theorem root_sq {δ h : ℝ} (hh : 0 ≤ h) : rootOf δ h ^ 2 = δ * rootOf δ h + h := by
  have h₁ : √(δ ^ 2 + 4 * h) ^ 2 = δ ^ 2 + 4 * h := Real.sq_sqrt (by positivity)
  unfold rootOf
  linear_combination (1 / 4 : ℝ) * h₁

theorem root_ge {δ h : ℝ} (hh : 0 ≤ h) : δ ≤ rootOf δ h := by
  have : δ ≤ √(δ ^ 2 + 4 * h) := Real.le_sqrt_of_sq_le (by linarith)
  unfold rootOf; linarith

theorem sqrt_le_root {δ h : ℝ} (hδ : 0 ≤ δ) (hh : 0 ≤ h) : √h ≤ rootOf δ h := by
  have : 2 * √h ≤ √(δ ^ 2 + 4 * h) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hh]
    nlinarith [sq_nonneg δ]
  unfold rootOf; linarith

theorem root_le {δ h : ℝ} (hδ : 0 ≤ δ) (hh : 0 ≤ h) : rootOf δ h ≤ δ + √h := by
  have : √(δ ^ 2 + 4 * h) ≤ δ + 2 * √h := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have := Real.sq_sqrt hh
    nlinarith [mul_nonneg hδ (Real.sqrt_nonneg h)]
  unfold rootOf; linarith

theorem root_le_div {δ h : ℝ} (hδ : 0 < δ) (hh : 0 ≤ h) : rootOf δ h ≤ δ + h / δ := by
  have : √(δ ^ 2 + 4 * h) ≤ δ + 2 * (h / δ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : (δ + 2 * (h / δ)) ^ 2 = δ ^ 2 + 4 * h + 4 * (h / δ) ^ 2 := by field_simp; ring
    rw [this]
    nlinarith [sq_nonneg (h / δ)]
  unfold rootOf; linarith

theorem root_mono {δ δ' h h' : ℝ} (hδ : 0 ≤ δ) (h₁ : δ ≤ δ') (h₂ : h ≤ h') :
    rootOf δ h ≤ rootOf δ' h' := by
  unfold rootOf
  have : √(δ ^ 2 + 4 * h) ≤ √(δ' ^ 2 + 4 * h') := Real.sqrt_le_sqrt (by gcongr)
  linarith

theorem root_scale_low {δ h θ : ℝ} (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    θ * rootOf δ h ≤ rootOf δ (θ * h) := by
  have : θ * √(δ ^ 2 + 4 * h) ≤ √(δ ^ 2 + 4 * (θ * h)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h₁ : θ ^ 2 ≤ θ := by nlinarith
    have h₂ : θ ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg δ), mul_le_mul_of_nonneg_right h₁ hh]
  unfold rootOf
  nlinarith [mul_le_mul_of_nonneg_right hθ₁ hδ]

theorem root_scale_high {δ h θ : ℝ} (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hθ₁ : 1 ≤ θ) :
    rootOf δ (θ * h) ≤ θ * rootOf δ h := by
  have hθ : 0 ≤ θ := by linarith
  have : √(δ ^ 2 + 4 * (θ * h)) ≤ θ * √(δ ^ 2 + 4 * h) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h₁ : θ ≤ θ ^ 2 := by nlinarith
    have h₂ : 1 ≤ θ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg δ), mul_le_mul_of_nonneg_right h₁ hh]
  unfold rootOf
  nlinarith [mul_le_mul_of_nonneg_right hθ₁ hδ]

theorem root_shift {δ e h : ℝ} (he : 0 ≤ e) (hh : 0 ≤ h) :
    rootOf (δ + e) h ≤ rootOf δ h + e := by
  have : √((δ + e) ^ 2 + 4 * h) ≤ √(δ ^ 2 + 4 * h) + e := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h₁ : √(δ ^ 2 + 4 * h) ^ 2 = δ ^ 2 + 4 * h := Real.sq_sqrt (by positivity)
    have h₂ : δ ≤ √(δ ^ 2 + 4 * h) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h₂ he]
  unfold rootOf; linarith

/-- The formula of the theorem on short ballots for unit sum. -/
def sumTarget (m t : ℕ) : ℝ :=
  (√((√(m / Real.log m) / (t + 1)) ^ 2 + 2) + √(m / Real.log m) / (t + 1)) / 2 *
    √(m * Real.log m)

theorem sumTarget_eq {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    sumTarget m t = m * rootOf (1 / (t + 1)) (Real.log m / (2 * m)) := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  set L := Real.log m
  have h₁ : √(m / L) * √(m * L) = m := by
    rw [← Real.sqrt_mul (by positivity)]
    have : m / L * (m * L) = (m:ℝ) ^ 2 := by field_simp
    rw [this, Real.sqrt_sq hmr.le]
  have h₂ : √((√(m / L) / (t + 1)) ^ 2 + 2) * √(m * L) =
      m * √((1 / ((t:ℝ) + 1)) ^ 2 + 4 * (L / (2 * m))) := by
    have h₃ : m * √((1 / ((t:ℝ) + 1)) ^ 2 + 4 * (L / (2 * m))) =
        √((m:ℝ) ^ 2) * √((1 / ((t:ℝ) + 1)) ^ 2 + 4 * (L / (2 * m))) := by
      rw [Real.sqrt_sq hmr.le]
    rw [h₃, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), div_pow,
      Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
    ring
  unfold sumTarget rootOf
  calc _ = (√((√(m / L) / (t + 1)) ^ 2 + 2) * √(m * L) + √(m / L) * √(m * L) / (t + 1)) / 2 := by
        ring
    _ = _ := by rw [h₁, h₂]; ring

end Voting

#print axioms Voting.sumTarget_eq
