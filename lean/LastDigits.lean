import FullPrice
import Weights
import Endpoints

/-! # Remaining displayed numbers and the curve in the figure of Section 1 -/

noncomputable section
namespace Voting

/-- **The constant `1.03710577…` of Theorem 21.** -/
theorem allPowersConst_digits : 1.03710577 < allPowersConst ∧ allPowersConst < 1.03710578 := by
  obtain ⟨h₁, h₂⟩ := second_fine
  have hs := slope_sq
  have hC := expConst_pos
  set D := secondConst with hD
  set s := critSlope with hsdef
  have d₁ : (0.1615624859:ℝ) ≤ D := le_trans (by norm_num) h₁
  have d₂ : D ≤ 0.1615624860 := h₂.trans (by norm_num)
  have s₀ : 0 < s := crit_pos
  have s₁ : 0.7360979528 ≤ s := by
    refine le_of_sq_le_sq ?_ s₀.le
    rw [hs]; nlinarith
  have s₂ : s ≤ 0.7360979531 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hs]; nlinarith
  have q₁ : 0.11892581512 ≤ s * D := le_trans (by norm_num) (mul_le_mul s₁ d₁ (by norm_num) s₀.le)
  have q₂ : s * D ≤ 0.11892581525 :=
    (mul_le_mul s₂ d₂ (by linarith) (by norm_num)).trans (by norm_num)
  have t₁ : 0.08754104904 ≤ s ^ 2 * D := by
    have := mul_le_mul s₁ q₁ (by norm_num) s₀.le
    refine le_trans (by norm_num) (this.trans (le_of_eq (by ring)))
  have t₂ : s ^ 2 * D ≤ 0.08754104918 := by
    have := mul_le_mul s₂ q₂ (by linarith) (by norm_num)
    refine le_trans (le_of_eq (by ring)) (this.trans (by norm_num))
  have hden : 0 < 4 * (1 - s ^ 2 * D) := by linarith
  have k₁ : 0.15914966271 ≤ (1 - 2 * s * D) ^ 2 / (4 * (1 - s ^ 2 * D)) := by
    rw [le_div_iff₀ hden]
    have := pow_le_pow_left₀ (by norm_num) (by linarith : 1 - 2 * 0.11892581525 ≤ 1 - 2 * s * D) 2
    linarith
  have k₂ : (1 - 2 * s * D) ^ 2 / (4 * (1 - s ^ 2 * D)) ≤ 0.15914966285 := by
    rw [div_le_iff₀ hden]
    have := pow_le_pow_left₀ (by linarith) (by linarith : 1 - 2 * s * D ≤ 1 - 2 * 0.11892581512) 2
    linarith
  have e : criticalValue s D / expConst = criticalValue s D * (4 * (1 - D)) := by
    rw [expConst_eq, div_div_eq_mul_div, div_one]
  rw [allPowersConst, ← hsdef, ← hD, e]
  unfold criticalValue
  constructor
  · refine Real.lt_sqrt_of_sq_lt (lt_of_lt_of_le ?_
      (mul_le_mul (add_le_add d₁ k₁) (by linarith : 4 * (1 - 0.1615624860) ≤ 4 * (1 - D))
        (by norm_num) (by linarith)))
    norm_num
  · refine (Real.sqrt_lt' (by norm_num)).mpr (lt_of_le_of_lt
      (mul_le_mul (add_le_add d₂ k₂) (by linarith : 4 * (1 - D) ≤ 4 * (1 - 0.1615624859))
        (by linarith) (by norm_num)) ?_)
    norm_num

/-- The best common fraction `.7441…` in the figure, and the two-candidate constant `1.06066…` of
earlier work. -/
theorem figure_digits :
    (∃ ρ₀ : ℝ, (∀ ρ, Common ρ ↔ ρ₀ ≤ ρ) ∧ 0.7441 < 1 / ρ₀ ∧ 1 / ρ₀ < 0.7442) ∧
      1.06066 < 3 / (2 * √2) ∧ 3 / (2 * √2) < 1.06067 := by
  obtain ⟨ρ₀, h₁, h₂, hC, -⟩ := common_threshold
  have hρ : 0 < ρ₀ := lt_trans (by norm_num) h₁
  have s₁ : 1.414213 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s₂ : √2 < 1.4142137 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨⟨ρ₀, hC, ?_, ?_⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hρ]; linarith
  · rw [div_lt_iff₀ hρ]; linarith
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- **The curve in the figure.** For `1/2 ≤ B ≤ 2/3` the plotted point `(x, y)` lies on the frontier:
the least cost over all splits is one, and it is attained at `B`. -/
theorem frontier_curve {B x y : ℝ} (hB : 1 / 2 ≤ B) (hB' : B ≤ 2 / 3)
    (hx : x ^ 2 = 4 * B * (2 - 3 * B)) (hy : y ^ 3 = 27 / 4 * B ^ 2 * (2 * B - 1)) :
    B + x ^ 2 / (4 * B) + 4 * y ^ 3 / (27 * B ^ 2) = 1 ∧
      ∀ b, 0 < b → 1 ≤ b + x ^ 2 / (4 * b) + 4 * y ^ 3 / (27 * b ^ 2) := by
  have hB₀ : 0 < B := by linarith
  rw [hx, hy]
  constructor
  · field_simp; ring
  · intro b hb
    have e : b + 4 * B * (2 - 3 * B) / (4 * b) + 4 * (27 / 4 * B ^ 2 * (2 * B - 1)) / (27 * b ^ 2) -
        1 = (B - b) ^ 2 * ((2 - 3 * B) * b + (2 * B - 1) * (B + 2 * b)) / (b ^ 2 * B) := by
      field_simp; ring
    have : 0 ≤ (B - b) ^ 2 * ((2 - 3 * B) * b + (2 * B - 1) * (B + 2 * b)) / (b ^ 2 * B) := by
      have h₁ : 0 ≤ (2 - 3 * B) * b := mul_nonneg (by linarith) hb.le
      have h₂ : 0 ≤ (2 * B - 1) * (B + 2 * b) := mul_nonneg (by linarith) (by linarith)
      positivity
    linarith

end Voting
#print axioms Voting.allPowersConst_digits
#print axioms Voting.figure_digits
#print axioms Voting.frontier_curve
