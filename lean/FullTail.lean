import FullList

/-! # The tail inequality for two normalizations (Lemma 10)

Positions are counted from zero after the first rank has been removed, so position
`i` is rank `i + 2` of the ballot. -/

noncomputable section
namespace Voting

theorem flat_tail (k : ℕ) (d : ℝ) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ i ∈ Finset.range k, x i * max (d - cum x i) 0 ≤ (max d 0) ^ 2 / 2 := by
  have h := score_le_back (g := fun _ => 1) (fun _ => one_pos) antitone_const k 0 d x hx
  rw [back_one] at h
  simp only [score, capReward, one_mul] at h
  refine h.trans ?_
  rw [div_eq_mul_inv ((max d 0) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The purely algebraic step where the first scale overtakes the second. -/
theorem overtake {a b s T Y x : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hab : b ≤ a) (h2 : a ^ 2 ≤ 2 * b ^ 2)
    (hY : 0 ≤ Y) (hT : Y ^ 2 ≤ s * T) (hT0 : 0 ≤ T)
    (h : (s + 2) * (b - (Y + x)) < a - (Y + x)) :
    (a - Y) ^ 2 - x ^ 2 ≤ (s + 2) * ((b - Y) ^ 2 + T) := by
  set δ := a - b with hδ
  have hδ0 : 0 ≤ δ := by linarith
  have ha : a = b + δ := by rw [hδ]; ring
  have hs1 : 0 < s + 1 := by linarith
  -- the endpoint is beyond `b - δ`, hence its square is at least `2δ²`
  have h₁ : (s + 1) * (b - δ) ≤ (s + 1) * (Y + x) := by
    rw [ha] at h
    nlinarith only [h, mul_nonneg hs hδ0]
  have h₂ : b - δ ≤ Y + x := le_of_mul_le_mul_left h₁ hs1
  have h₃ : 0 ≤ b - δ := by
    by_contra hn
    push Not at hn
    rw [ha] at h2
    nlinarith only [h2, hn, hb]
  have h₄ : 2 * δ ^ 2 ≤ (Y + x) ^ 2 := by
    have := pow_le_pow_left₀ h₃ h₂ 2
    rw [ha] at h2
    nlinarith only [this, h2]
  -- Cauchy--Schwarz over the previous steps and this one
  have h₅ : (s + 2) * (Y + x) ^ 2 ≤ 2 * (s + 1) * (x ^ 2 + (s + 2) * T) := by
    rcases hs.eq_or_lt with h0 | hp
    · subst h0
      have hY0 : Y = 0 := by
        have : Y ^ 2 ≤ 0 := by linarith
        exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
      subst hY0
      nlinarith only [hT0]
    · refine le_of_mul_le_mul_left ?_ hp
      have h₆ : 2 * (s + 1) * (s + 2) * Y ^ 2 ≤ 2 * (s + 1) * (s + 2) * (s * T) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      nlinarith only [h₆, sq_nonneg (s * x - (s + 2) * Y)]
  have h₆ : (s + 2) * δ ^ 2 ≤ (s + 1) * (x ^ 2 + (s + 2) * T) := by
    have := mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ s + 2)
    linarith
  -- weighted square
  have h₇ : (s + 1) * (a - Y) ^ 2 ≤ (s + 2) * ((s + 1) * (b - Y) ^ 2 + δ ^ 2) := by
    rw [ha]
    nlinarith only [sq_nonneg ((s + 1) * (b - Y) - δ)]
  refine le_of_mul_le_mul_left ?_ hs1
  linarith

/-- The induction behind Lemma 10. After `s` steps the cumulative weight is `Y` and the
steps have total square `T`. -/
theorem tail_state {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (h2 : a ^ 2 ≤ 2 * b ^ 2) (k s : ℕ)
    {Y T : ℝ} (hY : 0 ≤ Y) (hYb : Y ≤ b) (hT0 : 0 ≤ T) (hT : Y ^ 2 ≤ s * T)
    (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ i ∈ Finset.range k, x i * max (max ((a - (Y + cum x i)) / (s + i + 2)) (b - (Y + cum x i))) 0
      ≤ ((b - Y) ^ 2 + T) / 2 := by
  induction k generalizing s Y T x with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ k ih =>
    have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    have hs2 : (0:ℝ) < s + 2 := by linarith
    by_cases hw : (s + 2) * (b - (Y + x 0)) < a - (Y + x 0) ∧ Y + x 0 < a
    · -- the first scale is larger here, and it stays larger
      have hle : ∀ i ∈ Finset.range (k + 1),
          x i * max (max ((a - (Y + cum x i)) / (s + i + 2)) (b - (Y + cum x i))) 0 ≤
            (s + 2 : ℝ)⁻¹ * (x i * max (a - Y - cum x i) 0) := by
        intro i _
        have hc : x 0 ≤ cum x i := by rw [← cum_zero x]; exact cum_mono hx (Nat.zero_le i)
        have h₁ : max (max ((a - (Y + cum x i)) / (s + i + 2)) (b - (Y + cum x i))) 0 ≤
            (s + 2 : ℝ)⁻¹ * max (a - Y - cum x i) 0 := by
          have h₀ : 0 ≤ (s + 2 : ℝ)⁻¹ * max (a - Y - cum x i) 0 :=
            mul_nonneg (inv_nonneg.mpr hs2.le) (le_max_right _ _)
          refine max_le (max_le ?_ ?_) h₀
          · rcases le_total (a - (Y + cum x i)) 0 with h | h
            · exact (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans h₀
            · rw [inv_mul_eq_div]
              refine div_le_div₀ (le_max_right _ _) ?_ hs2 (by linarith [Nat.cast_nonneg (α := ℝ) i])
              exact le_trans (by linarith) (le_max_left _ _)
          · rw [inv_mul_eq_div, le_div_iff₀ hs2]
            refine le_trans ?_ (le_max_left _ _)
            have := mul_nonneg (by linarith : (0:ℝ) ≤ s + 1) (sub_nonneg.mpr hc)
            nlinarith only [hw.1, this]
        calc _ ≤ x i * ((s + 2 : ℝ)⁻¹ * max (a - Y - cum x i) 0) :=
              mul_le_mul_of_nonneg_left h₁ (hx i)
          _ = _ := by ring
      refine (Finset.sum_le_sum hle).trans ?_
      rw [← Finset.mul_sum, Finset.sum_range_succ', cum_zero]
      have h₂ : ∑ i ∈ Finset.range k, x (i + 1) * max (a - Y - cum x (i + 1)) 0 ≤
          (a - Y - x 0) ^ 2 / 2 := by
        have := flat_tail k (a - Y - x 0) (fun i => x (i + 1)) fun i => hx _
        rw [max_eq_left (by linarith [hw.2])] at this
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
        rw [cum_shift, sub_sub (a - Y)]
      rw [max_eq_left (by linarith [hw.2]), inv_mul_eq_div, div_le_iff₀ hs2]
      have := overtake hs0 hb hab h2 hY hT hT0 hw.1
      nlinarith only [this, h₂]
    · by_cases hz : Y + x 0 ≤ b
      · -- the second scale is used, and its loss is stored in `T`
        have hle : (s + 2) * (b - (Y + x 0)) ≥ a - (Y + x 0) := by
          by_contra hn
          push Not at hn
          refine hw ⟨hn, ?_⟩
          have := mul_nonneg hs2.le (by linarith : 0 ≤ b - (Y + x 0))
          linarith
        have h := ih (s + 1) (Y := Y + x 0) (T := T + x 0 ^ 2) (add_nonneg hY (hx 0)) hz
          (by positivity) (by
            push_cast
            rcases hs0.eq_or_lt with h0 | hp
            · rw [← h0] at hT ⊢
              have : Y = 0 := pow_eq_zero_iff two_ne_zero |>.mp
                (le_antisymm (by linarith) (sq_nonneg _))
              rw [this]; nlinarith only [hT0]
            · refine le_of_mul_le_mul_left ?_ hp
              nlinarith only [mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ s + 1),
                sq_nonneg (s * x 0 - Y)]) (fun i => x (i + 1)) fun i => hx _
        rw [Finset.sum_range_succ', cum_zero]
        have h₁ : max (max ((a - (Y + x 0)) / (s + (0:ℕ) + 2)) (b - (Y + x 0))) 0 = b - (Y + x 0) := by
          have h₃ : (a - (Y + x 0)) / (s + (0:ℕ) + 2) ≤ b - (Y + x 0) := by
            rw [Nat.cast_zero, add_zero, div_le_iff₀ hs2]
            linarith
          rw [max_eq_right h₃, max_eq_left (by linarith)]
        rw [h₁]
        have h₂ : ∑ i ∈ Finset.range k, x (i + 1) *
            max (max ((a - (Y + cum x (i + 1))) / (s + (i + 1 : ℕ) + 2)) (b - (Y + cum x (i + 1)))) 0 ≤
            ((b - (Y + x 0)) ^ 2 + (T + x 0 ^ 2)) / 2 := by
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
          rw [cum_shift, ← add_assoc Y]
          push_cast
          rw [show (s:ℝ) + (i + 1) + 2 = s + 1 + i + 2 by ring]
        nlinarith only [h₂]
      · -- past both targets
        push Not at hz
        have ha : a ≤ Y + x 0 := by
          by_contra hn
          push Not at hn
          refine hw ⟨?_, hn⟩
          have := mul_neg_of_pos_of_neg hs2 (by linarith : b - (Y + x 0) < 0)
          linarith
        refine le_trans (le_of_eq (Finset.sum_eq_zero fun i _ => ?_)) (by positivity)
        have hc : x 0 ≤ cum x i := by rw [← cum_zero x]; exact cum_mono hx (Nat.zero_le i)
        rw [max_eq_right, mul_zero]
        exact max_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by linarith)

/-- **Lemma 10 (tail inequality).** For `b ≤ a ≤ √2 b` and nonnegative weights on the ranks
from two onward, `∑ x_j max{(a - X_j)/j, b - X_j, 0} ≤ b²/2`. -/
theorem tail_inequality {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (h2 : a ≤ √2 * b) (k : ℕ)
    (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ i ∈ Finset.range k, x i * max (max ((a - cum x i) / (i + 2)) (b - cum x i)) 0 ≤ b ^ 2 / 2 := by
  have h2' : a ^ 2 ≤ 2 * b ^ 2 := by
    have := pow_le_pow_left₀ (hb.trans hab) h2 2
    rwa [mul_pow, Real.sq_sqrt two_pos.le] at this
  simpa using tail_state hb hab h2' k 0 (Y := 0) (T := 0) le_rfl hb le_rfl (by simp) x hx

end Voting
#print axioms Voting.tail_inequality
