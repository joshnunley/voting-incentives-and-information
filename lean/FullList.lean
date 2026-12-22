import Mathlib

/-! # Lists of rank weights and their value

Positions are counted from zero, so position `j` here is rank `j+1` in the paper.
`score φ m x` is the objective of equation (4): the weight `x j` is paid at the
rate `φ j` evaluated at the cumulative weight through `j`. -/

noncomputable section
namespace Voting

/-- Cumulative weight through position `j`. -/
def cum (x : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), x i

/-- The list objective with reward `φ j` at position `j`. -/
def score (φ : ℕ → ℝ → ℝ) (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, x j * φ j (cum x j)

/-- The number `F` bounds the objective over all nonnegative lists. -/
def ListBound (φ : ℕ → ℝ → ℝ) (m : ℕ) (F : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, (∀ j, 0 ≤ x j) → score φ m x ≤ F

/-- Reward with rank caps `g` and target `d`. -/
def capReward (g : ℕ → ℝ) (d : ℝ) (j : ℕ) (X : ℝ) : ℝ := g j * max (d - X) 0

theorem cum_nonneg {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (j : ℕ) : 0 ≤ cum x j :=
  Finset.sum_nonneg fun i _ => hx i

theorem cum_zero (x : ℕ → ℝ) : cum x 0 = x 0 := by simp [cum]

theorem cum_succ (x : ℕ → ℝ) (j : ℕ) : cum x (j + 1) = cum x j + x (j + 1) :=
  Finset.sum_range_succ x (j + 1)

theorem cum_shift (x : ℕ → ℝ) (j : ℕ) : cum x (j + 1) = x 0 + cum (fun i => x (i + 1)) j := by
  unfold cum
  rw [Finset.sum_range_succ', add_comm]

theorem cum_mono {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) : Monotone (cum x) :=
  monotone_nat_of_le_succ fun j => by rw [cum_succ]; linarith [hx (j + 1)]

theorem le_cum {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (j : ℕ) : x j ≤ cum x j :=
  Finset.single_le_sum (fun i _ => hx i) (Finset.mem_range.mpr (Nat.lt_succ_self j))

/-- The backward recursion (10) on `k` positions beginning at `s`. -/
def back (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, s => g s ^ 2 / (4 * (g s - back g k (s + 1)))

/-- The value `C_m(g)` of a list of caps. -/
def capValue (g : ℕ → ℝ) (m : ℕ) : ℝ := back g m 0

section
variable {g : ℕ → ℝ} (hg : ∀ j, 0 < g j) (ha : Antitone g)
include hg ha

theorem back_bounds (k s : ℕ) : 0 ≤ back g k s ∧ back g k s ≤ g s / 2 := by
  induction k generalizing s with
  | zero => exact ⟨le_rfl, by have := hg s; simp only [back]; linarith⟩
  | succ k ih =>
    have h₁ := ih (s + 1)
    have h₂ : g (s + 1) ≤ g s := ha (Nat.le_succ s)
    have h₃ := hg s
    have h₄ : 0 < 4 * (g s - back g k (s + 1)) := by linarith
    refine ⟨div_nonneg (sq_nonneg _) h₄.le, ?_⟩
    simp only [back]
    rw [div_le_iff₀ h₄]
    nlinarith only [h₁.2, h₂, h₃]

theorem back_pos (k s : ℕ) : 0 < back g (k + 1) s := by
  have h₁ := back_bounds hg ha k (s + 1)
  have h₂ : g (s + 1) ≤ g s := ha (Nat.le_succ s)
  have h₃ := hg s
  exact div_pos (pow_pos h₃ 2) (by linarith)

omit hg ha in
/-- One backward step in the scale of the remaining target. -/
theorem one_step {G V z x : ℝ} (hG : 0 < G) (hV : V ≤ G / 2) :
    x * (G * max (z - x) 0) + (max (z - x) 0) ^ 2 * V ≤ (max z 0) ^ 2 * (G ^ 2 / (4 * (G - V))) ∨
      x < 0 := by
  by_cases hx : 0 ≤ x
  · left
    have hd : 0 < 4 * (G - V) := by linarith
    have hr : 0 ≤ (max z 0) ^ 2 * (G ^ 2 / (4 * (G - V))) :=
      mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hd.le)
    rcases le_total (z - x) 0 with h | h
    · rw [max_eq_right h]
      simpa using hr
    · have hz : 0 ≤ z := by linarith
      rw [max_eq_left h, max_eq_left hz, ← mul_div_assoc, le_div_iff₀ hd]
      nlinarith only [sq_nonneg (2 * (G - V) * (z - x) - G * z)]
  · right; linarith

theorem score_le_back (k s : ℕ) (z : ℝ) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    score (fun j => capReward (fun i => g (s + i)) z j) k x ≤ (max z 0) ^ 2 * back g k s := by
  induction k generalizing s z x with
  | zero => simp [score, back]
  | succ k ih =>
    have h := ih (s + 1) (z - x 0) (fun j => x (j + 1)) (fun j => hx _)
    have hb := back_bounds hg ha k (s + 1)
    have hs := (one_step (z := z) (x := x 0) (hg s)
      (hb.2.trans (div_le_div_of_nonneg_right (ha (Nat.le_succ s)) two_pos.le))).resolve_right
        (not_lt.mpr (hx 0))
    refine le_trans ?_ hs
    unfold score at h ⊢
    rw [Finset.sum_range_succ', add_comm]
    refine add_le_add (le_of_eq (by simp [capReward, cum_zero])) (le_trans (le_of_eq ?_) h)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [capReward, cum_shift]
    rw [show s + (j + 1) = s + 1 + j by ring, sub_sub]

/-- A maximizing list, supported on the first `k` positions. -/
theorem back_attained (k s : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ∃ x : ℕ → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ j, cum x j ≤ z) ∧ (∀ j, k ≤ j → x j = 0) ∧
      ∑ j ∈ Finset.range k, x j * (g (s + j) * (z - cum x j)) = z ^ 2 * back g k s := by
  induction k generalizing s z with
  | zero => exact ⟨0, fun _ => le_rfl, fun j => by simpa [cum] using hz, fun _ _ => rfl,
      by simp [back]⟩
  | succ k ih =>
    have hb := back_bounds hg ha k (s + 1)
    have h₂ : g (s + 1) ≤ g s := ha (Nat.le_succ s)
    have h₃ := hg s
    set V := back g k (s + 1) with hV
    have hd : 0 < 2 * (g s - V) := by linarith
    set w := g s * z / (2 * (g s - V)) with hw
    have hw0 : 0 ≤ w := div_nonneg (mul_nonneg h₃.le hz) hd.le
    have hwz : w ≤ z := by
      rw [hw, div_le_iff₀ hd]
      nlinarith only [hb.2, h₂, hz]
    obtain ⟨y, hy, hc, hs, he⟩ := ih (s + 1) w hw0
    let x : ℕ → ℝ := fun j => if j = 0 then z - w else y (j - 1)
    have hx0 : x 0 = z - w := rfl
    have hxs : (fun i => x (i + 1)) = y := by funext i; simp [x]
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · intro j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [hx0]; linarith
      · simpa [x, hj.ne'] using hy (j - 1)
    · intro j
      rcases j with _ | j
      · rw [cum_zero, hx0]; linarith
      · rw [cum_shift, hxs, hx0]; linarith [hc j]
    · intro j hj
      have : j ≠ 0 := by omega
      simpa [x, this] using hs (j - 1) (by omega)
    · rw [Finset.sum_range_succ', cum_zero, hx0]
      have h₅ : ∀ j ∈ Finset.range k, x (j + 1) * (g (s + (j + 1)) * (z - cum x (j + 1))) =
          y j * (g (s + 1 + j) * (w - cum y j)) := by
        intro j _
        rw [cum_shift, hxs, hx0, show s + (j + 1) = s + 1 + j by ring]
        simp only [x, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
        ring
      rw [Finset.sum_congr rfl h₅, he]
      simp only [back, add_zero, ← hV]
      have hd' : g s - V ≠ 0 := by linarith
      rw [hw]
      field_simp
      ring

/-- **Lemma 4, first part.** The recursion bounds every list. -/
theorem capValue_bound (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    ListBound (capReward g d) m (d ^ 2 * capValue g m) := by
  intro x hx
  have := score_le_back hg ha m 0 d x hx
  simpa [max_eq_left hd, capValue] using this

/-- **Lemma 4, first part.** The recursion value is attained by a list. -/
theorem capValue_attained (m : ℕ) : ∃ x : ℕ → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ j, cum x j ≤ 1) ∧
    (∀ j, m ≤ j → x j = 0) ∧ score (capReward g 1) m x = capValue g m := by
  obtain ⟨x, hx, hc, hs, he⟩ := back_attained hg ha m 0 1 zero_le_one
  refine ⟨x, hx, hc, hs, ?_⟩
  simp only [zero_add, one_pow, one_mul] at he
  rw [capValue, ← he]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [capReward, max_eq_left (by linarith [hc j])]

/-- `C_m(g)` is the maximum of the list objective. -/
theorem capValue_isGreatest (m : ℕ) :
    IsGreatest {F | ∃ x : ℕ → ℝ, (∀ j, 0 ≤ x j) ∧ score (capReward g 1) m x = F}
      (capValue g m) := by
  obtain ⟨x, hx, _, _, he⟩ := capValue_attained hg ha m
  refine ⟨⟨x, hx, he⟩, ?_⟩
  rintro F ⟨y, hy, rfl⟩
  simpa using capValue_bound hg ha m zero_le_one y hy

omit hg ha in
/-- Comparison of two tail values through one step of the recursion. -/
theorem step_close {G V W : ℝ} (hG : 0 < G) (hG' : G ≤ 1) (hVW : V ≤ W) (hW : W ≤ G / 2)
    {N : ℝ} (h : (W - V) * N ≤ 1) :
    0 ≤ G ^ 2 / (4 * (G - W)) - G ^ 2 / (4 * (G - V)) ∧
      (G ^ 2 / (4 * (G - W)) - G ^ 2 / (4 * (G - V))) * (N + 2) ≤ 1 := by
  have h₁ : 0 < G - W := by linarith
  have h₂ : 0 < G - V := by linarith
  have he : G ^ 2 / (4 * (G - W)) - G ^ 2 / (4 * (G - V)) =
      G ^ 2 * (W - V) / (4 * (G - W) * (G - V)) := by
    field_simp
    ring
  rw [he]
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  -- with Δ = W - V: G²Δ(N+2) ≤ 4(G-W)(G-V), where G-W ≥ G/2 and G-V ≥ G/2+Δ
  have h₃ : G / 2 ≤ G - W := by linarith
  have h₄ : G / 2 + (W - V) ≤ G - V := by linarith
  have h₅ : G * (G / 2 + (W - V)) ≤ 2 * ((G - W) * (G - V)) := by
    have := mul_le_mul h₃ h₄ (by linarith) h₁.le
    linarith
  have h₆ : G ^ 2 * ((W - V) * N) ≤ G ^ 2 * 1 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have h₇ : G ^ 2 * (W - V) ≤ G * (W - V) := by
    have := mul_le_mul_of_nonneg_right hG' (mul_nonneg hG.le (sub_nonneg.mpr hVW))
    linarith
  nlinarith only [h₅, h₆, h₇]

theorem back_mono (k s l : ℕ) : back g k s ≤ back g (k + l) s := by
  induction k generalizing s with
  | zero => simpa [back] using (back_bounds hg ha (0 + l) s).1
  | succ k ih =>
    rw [show k + 1 + l = k + l + 1 by ring]
    have h₁ := back_bounds hg ha (k + l) (s + 1)
    have h₂ : g (s + 1) ≤ g s := ha (Nat.le_succ s)
    have h₃ := hg s
    simp only [back]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [ih (s + 1)])

theorem back_close (h₁ : ∀ j, g j ≤ 1) (k s l : ℕ) :
    (back g (k + l) s - back g k s) * (2 * (k + 1)) ≤ 1 := by
  induction k generalizing s with
  | zero =>
    have := (back_bounds hg ha (0 + l) s).2
    have := h₁ s
    simp only [back, Nat.cast_zero]
    linarith
  | succ k ih =>
    rw [show k + 1 + l = k + l + 1 by ring]
    have h₂ : g (s + 1) ≤ g s := ha (Nat.le_succ s)
    have hb := (back_bounds hg ha (k + l) (s + 1)).2
    have := (step_close (hg s) (h₁ s) (back_mono hg ha k (s + 1) l)
      (by linarith) (ih (s + 1))).2
    simp only [back]
    push_cast
    linarith

/-- **Lemma 4, second part.** Truncating to `r` positions loses at most `1/(2(r+1))`. -/
theorem capValue_truncate (h₁ : ∀ j, g j ≤ 1) {r m : ℕ} (hr : r ≤ m) :
    0 ≤ capValue g m - capValue g r ∧ capValue g m - capValue g r ≤ 1 / (2 * (r + 1)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨sub_nonneg.mpr (back_mono hg ha r 0 l), ?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact back_close hg ha h₁ r 0 l

end

/-- The value for constant caps, equation (8). -/
theorem back_one (k s : ℕ) : back (fun _ => 1) k s = k / (2 * (k + 1)) := by
  induction k generalizing s with
  | zero => simp [back]
  | succ k ih =>
    simp only [back, ih]
    have h : (0:ℝ) < k + 1 := by positivity
    have h₂ : (0:ℝ) < k + 1 + 1 := by positivity
    have h₃ : (1:ℝ) - k / (2 * (k + 1)) = (k + 2) / (2 * (k + 1)) := by
      field_simp
      ring
    rw [h₃]
    push_cast
    field_simp
    ring

theorem capValue_one (m : ℕ) : capValue (fun _ => 1) m = m / (2 * (m + 1)) := back_one m 0

/-- Constant caps in general: no list beats half the squared target. -/
theorem flat_bound (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    ListBound (capReward (fun _ => 1) d) m (d ^ 2 / 2) := by
  intro x hx
  refine (capValue_bound (fun _ => one_pos) antitone_const m hd x hx).trans ?_
  rw [capValue_one, div_eq_mul_inv (d ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg d)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem score_mono {φ ψ : ℕ → ℝ → ℝ} {m : ℕ} {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h : ∀ j < m, φ j (cum x j) ≤ ψ j (cum x j)) : score φ m x ≤ score ψ m x :=
  Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j (Finset.mem_range.mp hj)) (hx j)

end Voting
#print axioms Voting.capValue_isGreatest
#print axioms Voting.capValue_truncate
#print axioms Voting.capValue_one
