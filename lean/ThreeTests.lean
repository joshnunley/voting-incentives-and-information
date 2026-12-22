import SPCredit

/-! # Three candidates under unit range: three tests decide a profile -/

noncomputable section
open scoped ENNReal
namespace Voting
namespace Triple
variable {n : ℕ}

/-- First- and second-place counts. -/
def first (P : Profile n 3) (x : Fin 3) : ℕ := positions P x 0
def second (P : Profile n 3) (x : Fin 3) : ℕ := positions P x 1

theorem first_eq (P : Profile n 3) (x : Fin 3) :
    (first P x : ℝ) = ∑ i, if P i x = 0 then (1:ℝ) else 0 := by simp [first, positions]
theorem second_eq (P : Profile n 3) (x : Fin 3) :
    (second P x : ℝ) = ∑ i, if P i x = 1 then (1:ℝ) else 0 := by simp [second, positions]

theorem sum_first (P : Profile n 3) : ∑ x, (first P x : ℝ) = n := by
  simp only [first_eq]
  rw [Finset.sum_comm]
  have : ∀ i, ∑ x, (if P i x = 0 then (1:ℝ) else 0) = 1 := fun i => by
    rw [Equiv.sum_comp (P i) fun j => if j = 0 then (1:ℝ) else 0]; simp
  simp [this]

theorem sum_second (P : Profile n 3) : ∑ x, (second P x : ℝ) = n := by
  simp only [second_eq]
  rw [Finset.sum_comm]
  have : ∀ i, ∑ x, (if P i x = 1 then (1:ℝ) else 0) = 1 := fun i => by
    rw [Equiv.sum_comp (P i) fun j => if j = 1 then (1:ℝ) else 0]; simp
  simp [this]

/-- Under unit range only the value of the middle name is free. -/
theorem middle {p : Ballot 3} {u : Util 3} (hu : u ∈ unitRange 3) (hc : Consistent p u) :
    0 ≤ u (p.symm 1) ∧ u (p.symm 1) ≤ 1 ∧ ∀ x, u x =
      (if p x = 0 then 1 else 0) + u (p.symm 1) * if p x = 1 then 1 else 0 := by
  obtain ⟨h₁, ⟨a, ha⟩, b, hb⟩ := hu
  refine ⟨hc.1 _, h₁ _, fun x => ?_⟩
  have hx : p x = 0 ∨ p x = 1 ∨ p x = 2 := by
    have := (p x).isLt
    rcases (p x) with ⟨k, hk⟩
    interval_cases k <;> simp
  rcases hx with h | h | h
  · rw [h, if_pos rfl, if_neg (by decide), mul_zero, add_zero]
    exact le_antisymm (h₁ x) (ha ▸ hc.2 x a (h ▸ Fin.zero_le _))
  · have : x = p.symm 1 := by rw [← h, Equiv.symm_apply_apply]
    rw [h, if_neg (by decide), if_pos rfl, ← this]; ring
  · rw [h, if_neg (by decide), if_neg (by decide), mul_zero, add_zero]
    exact le_antisymm (hb ▸ hc.2 b x (h ▸ Fin.le_last _)) (hc.1 x)

/-- The utility that gives the middle name one exactly when it is `a`. -/
def testUtil (p : Ballot 3) (a : Fin 3) : Util 3 :=
  fun x => (if p x = 0 then 1 else 0) + if p x = 1 ∧ x = a then 1 else 0

theorem testUtil_admissible (p : Ballot 3) (a : Fin 3) :
    testUtil p a ∈ unitRange 3 ∧ Consistent p (testUtil p a) := by
  have hle : ∀ x, testUtil p a x ≤ 1 := fun x => by
    unfold testUtil
    by_cases h : p x = 0
    · simp [h]
    · rw [if_neg h, zero_add]; split_ifs <;> norm_num
  have hnn : ∀ x, 0 ≤ testUtil p a x := fun x => by unfold testUtil; positivity
  refine ⟨⟨hle, ⟨p.symm 0, by simp [testUtil]⟩, p.symm 2, by simp [testUtil]⟩, hnn, ?_⟩
  intro x y hxy
  rcases eq_or_ne x y with rfl | hne
  · exact le_rfl
  by_cases hx : p x = 0
  · have : testUtil p a x = 1 := by simp [testUtil, hx]
    rw [this]; exact hle y
  · have hy : testUtil p a y = 0 := by
      have h₁ : p x ≠ p y := fun h => hne (p.injective h)
      have h₂ : p y ≠ 0 := by intro h; rw [h] at hxy; exact hx (Fin.le_zero_iff.mp hxy)
      have h₃ : p y ≠ 1 := by
        intro h
        rw [h] at hxy h₁
        rcases Fin.exists_fin_succ.mp ⟨p x, rfl⟩ with h' | ⟨j, h'⟩
        · exact hx h'
        · omega
      simp [testUtil, h₂, h₃]
    rw [hy]; exact hnn x

/-- **Three tests decide a profile.** A lottery guarantees `1 / c` of the best welfare for every
unit-range utility consistent with the profile exactly when it passes one test for each name. The
tests use only the first- and second-place counts. -/
theorem tests_iff (hn : 0 < n) (P : Profile n 3) {q : Fin 3 → ℝ} (hq : Lottery q) {c : ℝ}
    (hc : 0 < c) :
    (∀ u : Fin n → Util 3, Admissible (unitRange 3) P u → ∀ a, welfare u a ≤ c * expected q u) ↔
      ∀ a, (first P a : ℝ) + second P a ≤ c * (∑ x, q x * first P x + q a * second P a) := by
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · intro h a
    have h₁ := h (fun i => testUtil (P i) a) (fun i => testUtil_admissible (P i) a) a
    have h₂ : ∀ x, welfare (fun i => testUtil (P i) a) x =
        ((first P x : ℝ) + if x = a then (second P a : ℝ) else 0) / n := by
      intro x
      unfold welfare testUtil
      rw [Finset.sum_add_distrib, first_eq]
      congr 2
      by_cases hx : x = a
      · subst hx; simp [second_eq]
      · simp [hx]
    unfold expected at h₁
    simp only [h₂, if_true] at h₁
    have h₃ : ∑ x, q x * (((first P x : ℝ) + if x = a then (second P a : ℝ) else 0) / n) =
        (∑ x, q x * first P x + q a * second P a) / n := by
      simp only [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib, mul_ite,
        mul_zero]
      simp
    rw [h₃, mul_div_assoc', div_le_div_iff_of_pos_right hnr] at h₁
    exact h₁
  · intro h u hu a
    -- total middle value of each name
    set y : Fin 3 → ℝ := fun x => ∑ i, u i ((P i).symm 1) * if P i x = 1 then 1 else 0 with hy
    have hmid := fun i => middle (hu i).1 (hu i).2
    have hy₀ : ∀ x, 0 ≤ y x := fun x => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hmid i).1 (by split_ifs <;> norm_num)
    have hys : ∀ x, y x ≤ second P x := fun x => by
      rw [second_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · rw [mul_one]; exact (hmid i).2.1
      · rw [mul_zero]
    have hw : ∀ x, welfare u x = ((first P x : ℝ) + y x) / n := fun x => by
      unfold welfare
      rw [first_eq, hy, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (hmid i).2.2 x
    unfold expected
    simp only [hw]
    rw [show ∑ x, q x * (((first P x : ℝ) + y x) / n) = (∑ x, q x * ((first P x : ℝ) + y x)) / n by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring, mul_div_assoc',
      div_le_div_iff_of_pos_right hnr]
    have h₁ : ∑ x, q x * (first P x : ℝ) + q a * y a ≤ ∑ x, q x * ((first P x : ℝ) + y x) := by
      simp only [mul_add, Finset.sum_add_distrib]
      have := Finset.single_le_sum (f := fun x => q x * y x) (fun x _ => mul_nonneg (hq.1 x) (hy₀ x))
        (Finset.mem_univ a)
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hc.le)
    have h₂ := h a
    have hf : 0 ≤ (first P a : ℝ) := Nat.cast_nonneg _
    rcases le_total (c * q a) 1 with hca | hca
    · nlinarith [hys a]
    · have h₃ : q a * (first P a : ℝ) ≤ ∑ x, q x * (first P x : ℝ) :=
        Finset.single_le_sum (f := fun x => q x * (first P x : ℝ))
          (fun x _ => mul_nonneg (hq.1 x) (Nat.cast_nonneg _)) (Finset.mem_univ a)
      have h₄ := mul_le_mul_of_nonneg_left h₃ hc.le
      nlinarith [hy₀ a]

end Triple
end Voting

#print axioms Voting.Triple.tests_iff
