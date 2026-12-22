import GenLists
import GenMix
import GenSample

/-! # Fractions of averages over ballot types -/

noncomputable section
open Finset
namespace Voting.Gen
open Mix Sample

/-- The part of a list of numbers that belongs to scenario `l`. -/
def row {Λ : Type*} [DecidableEq Λ] (m : ℕ) (y : ℕ → ℝ) (c : ℕ → Λ) (l : Λ) : ℝ :=
  ∑ j ∈ range m, if c j = l then y j else 0

section row
variable {Λ : Type*} [DecidableEq Λ] {m : ℕ} {y z : ℕ → ℝ} {c : ℕ → Λ}

theorem sum_row [Fintype Λ] (f : Λ → ℝ) : ∑ l, row m y c l * f l = ∑ j ∈ range m, y j * f (c j) := by
  simp only [row, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq]; simp

theorem row_mono (h : ∀ j < m, y j ≤ z j) (l : Λ) : row m y c l ≤ row m z c l :=
  sum_le_sum fun j hj => by
    split_ifs
    · exact h j (mem_range.mp hj)
    · exact le_rfl

theorem row_nonneg (h : ∀ j < m, 0 ≤ y j) (l : Λ) : 0 ≤ row m y c l :=
  sum_nonneg fun j hj => by
    split_ifs
    · exact h j (mem_range.mp hj)
    · exact le_rfl

theorem row_sub (t : ℝ) (l : Λ) : row m y c l - row m z c l * t = row m (fun j => y j - z j * t) c l := by
  simp only [row, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

end row

section norm
variable {A Λ : Type*} [Fintype A] [Fintype Λ] (c : A → ℝ) (α₀ α₁ β₀ β₁ : A → Λ → ℝ)
  {C U : Λ → ℝ} (hC : ∀ l, C l ≠ 0) {t : ℝ}

/-- Weighted totals over the types. -/
def tot (x : A → Λ → ℝ) (l : Λ) : ℝ := ∑ e, c e * x e l

omit [Fintype Λ] in
theorem tot_div (x : A → Λ → ℝ) (l : Λ) : tot c x l / C l = ∑ e, c e * (x e l / C l) := by
  rw [tot, sum_div]; exact sum_congr rfl fun e _ => mul_div_assoc _ _ _

omit [Fintype Λ] in
theorem tot_affine (x y : A → Λ → ℝ) (t : ℝ) (l : Λ) :
    tot c x l + tot c y l * t = tot c (fun e l => x e l + y e l * t) l := by
  simp only [tot, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring

omit [Fintype Λ] in
theorem tot_affine' (x y : A → Λ → ℝ) (t : ℝ) (l : Λ) :
    tot c x l - tot c y l * t = tot c (fun e l => x e l - y e l * t) l := by
  simp only [tot, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun e _ => by ring

include hC

/-- The value after dividing every type by reference denominators. -/
theorem val_norm (hU : ∀ l, U l = ∑ e, c e * ((β₀ e l + β₁ e l * t) / C l)) :
    Mix.val (tot c α₀) (tot c α₁) (tot c β₀) (tot c β₁) t =
      t + ∑ e, c e * ∑ l, (α₀ e l - α₁ e l * t) / C l / U l := by
  unfold Mix.val
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  have h₁ : tot c β₀ l + tot c β₁ l * t = C l * U l := by
    rw [tot_affine, hU, ← tot_div c (fun e l => β₀ e l + β₁ e l * t), mul_div_cancel₀ _ (hC l)]
  rw [h₁, tot_affine', ← div_div, tot_div, sum_div]
  exact sum_congr rfl fun e _ => by ring

theorem slope_norm (hU : ∀ l, U l = ∑ e, c e * ((β₀ e l + β₁ e l * t) / C l)) :
    Mix.slope (tot c α₀) (tot c α₁) (tot c β₀) (tot c β₁) t =
      1 - ∑ e, c e * ∑ l, (α₁ e l / C l / U l +
        (α₀ e l - α₁ e l * t) / C l * (∑ e, c e * (β₁ e l / C l)) / U l ^ 2) := by
  unfold Mix.slope
  obtain ⟨W, hW⟩ : ∃ W : Λ → ℝ, ∀ l, ∑ e, c e * (β₁ e l / C l) = W l := ⟨_, fun _ => rfl⟩
  congr 1
  simp only [hW, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  have h₁ : tot c β₀ l + tot c β₁ l * t = C l * U l := by
    rw [tot_affine, hU, ← tot_div c (fun e l => β₀ e l + β₁ e l * t), mul_div_cancel₀ _ (hC l)]
  have h₂ : tot c β₁ l = C l * W l := by
    rw [← hW, ← tot_div, mul_div_cancel₀ _ (hC l)]
  have h₃ : tot c α₀ l - tot c α₁ l * t = C l * ∑ e, c e * ((α₀ e l - α₁ e l * t) / C l) := by
    rw [tot_affine', ← tot_div c (fun e l => α₀ e l - α₁ e l * t), mul_div_cancel₀ _ (hC l)]
  have h₄ : tot c α₁ l = C l * ∑ e, c e * (α₁ e l / C l) := by
    rw [← tot_div, mul_div_cancel₀ _ (hC l)]
  rw [h₁, h₂, h₃, h₄]
  have hc := hC l
  simp only [mul_add, sum_add_distrib]
  congr 1
  · rw [mul_div_mul_left _ _ hc, sum_div]
    exact sum_congr rfl fun e _ => by ring
  · rw [show ∀ x y : ℝ, C l * x * (C l * y) / (C l * U l) ^ 2 = x * y / U l ^ 2 by
      intro x y; rw [mul_pow, show C l * x * (C l * y) = C l ^ 2 * (x * y) by ring,
        mul_div_mul_left _ _ (pow_ne_zero 2 hc)], mul_div_assoc, sum_mul]
    exact sum_congr rfl fun e _ => by ring

end norm

/-- A mixture of two families is a family over pairs. -/
theorem mix_tot {I Λ : Type*} [Fintype I] (w : I → ℝ) (θ : ℝ) (x : Bool → I → Λ → ℝ) :
    mix θ (tot w (x true)) (tot w (x false)) =
      tot (fun e : I × Bool => w e.1 * if e.2 then θ else 1 - θ) fun e => x e.2 e.1 := by
  funext l
  simp only [mix, tot, Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
    sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun i _ => by ring

theorem mix_weights {I : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    (∀ e : I × Bool, 0 ≤ w e.1 * if e.2 then θ else 1 - θ) ∧
      ∑ e : I × Bool, w e.1 * (if e.2 then θ else 1 - θ) = 1 := by
  constructor
  · rintro ⟨i, _ | _⟩
    · simpa using mul_nonneg (hw i) (sub_nonneg.mpr hθ.2)
    · simpa using mul_nonneg (hw i) hθ.1
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, sum_add_distrib, ← sum_mul, hw₁]
    ring

end Voting.Gen
