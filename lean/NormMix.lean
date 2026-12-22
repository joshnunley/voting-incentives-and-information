import NormList
import SymNorm

/-! # The program for symmetric norms

A share `ρ` of the ballots has a favorite that is ranked first often. The two list programs start
at the first and at the second rank, and the caps are divided by the utility of the baseline. -/

noncomputable section
namespace Voting

section
variable {Λ : Type*} [Fintype Λ] [Nonempty Λ]

theorem manyReward_reward {g : Λ → ℕ → ℝ} {d : Λ → ℝ} (hg₀ : ∀ l j, 0 ≤ g l j)
    (hg₁ : ∀ l j, g l j ≤ 1) (hg : ∀ l j, g l (j + 1) ≤ g l j) (hd : ∀ l, d l ≤ 1) :
    Reward (manyReward g d) 1 where
  nonneg j X := by
    obtain ⟨l⟩ := ‹Nonempty Λ›
    exact (mul_nonneg (hg₀ l j) (le_max_right _ _)).trans (manyReward_ge g d l j X)
  rank j X := Finset.sup'_le _ _ fun l _ =>
    (mul_le_mul_of_nonneg_right (hg l j) (le_max_right _ _)).trans (manyReward_ge g d l j X)
  anti j X Y hXY := Finset.sup'_le _ _ fun l _ =>
    (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (hg₀ l j)).trans
      (manyReward_ge g d l j X)
  lip j X Y hXY := Finset.sup'_le _ _ fun l _ => by
    have h₁ : max (d l - X) 0 ≤ max (d l - Y) 0 + (Y - X) :=
      max_le (by linarith [le_max_left (d l - Y) 0]) (by linarith [le_max_right (d l - Y) 0])
    have h₂ := mul_le_mul_of_nonneg_left h₁ (hg₀ l j)
    have h₃ := mul_le_mul_of_nonneg_right (hg₁ l j) (sub_nonneg.mpr hXY)
    have h₄ := manyReward_ge g d l j Y
    unfold capReward at *
    linarith
  zero j X hX := by
    obtain ⟨l, hl⟩ := manyReward_attained g d j X
    rw [hl, capReward, max_eq_right (by linarith [hd l]), mul_zero]

/-- Utility of the baseline when a share `ρ` of the ballots receives `1/α`, the others one. -/
def blend (α ρ : ℝ) : ℝ := 1 - ρ + ρ / α

/-- Rank caps divided by the utility of the baseline. -/
def mixCap (a : Λ → ℕ → ℝ) (α : Λ → ℝ) (ρ : ℝ) (l : Λ) (j : ℕ) : ℝ :=
  1 / a l (j + 1) / blend (α l) ρ

def mixReward (a : Λ → ℕ → ℝ) (d α : Λ → ℝ) (ρ : ℝ) : ℕ → ℝ → ℝ := manyReward (mixCap a α ρ) d

/-- The value of the two lists at the share `ρ`. -/
def mixAt (a : Λ → ℕ → ℝ) (d α : Λ → ℝ) (m : ℕ) (ρ : ℝ) : ℝ :=
  ρ * listValue (mixReward a d α ρ) m +
    (1 - ρ) * listValue (fun j => mixReward a d α ρ (j + 1)) (m - 1)

/-- The quantity `W_m` of Section 10. -/
def mixValue (a : Λ → ℕ → ℝ) (d α : Λ → ℝ) (m : ℕ) : ℝ := sSup (mixAt a d α m '' Set.Icc 0 1)

theorem one_le_blend {α ρ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 ≤ ρ) : 1 ≤ blend α ρ := by
  have h : ρ ≤ ρ / α := by
    rw [le_div_iff₀ hα]; exact mul_le_of_le_one_right hρ hα₁
  unfold blend; linarith

/-- The hypotheses on the data of the program. -/
structure Mixed (a : Λ → ℕ → ℝ) (d α : Λ → ℝ) : Prop where
  scales : Scales a
  pos : ∀ l, 0 ≤ d l
  le_one : ∀ l, d l ≤ 1
  ratio_pos : ∀ l, 0 < α l
  ratio_le : ∀ l, α l ≤ 1

namespace Mixed
variable {a : Λ → ℕ → ℝ} {d α : Λ → ℝ} (h : Mixed a d α) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
include h hρ

omit [Fintype Λ] [Nonempty Λ] in
theorem cap_nonneg (l : Λ) (j : ℕ) : 0 ≤ mixCap a α ρ l j :=
  div_nonneg (one_div_nonneg.mpr (h.scales.pos l (Nat.succ_pos j)).le)
    (zero_le_one.trans (one_le_blend (h.ratio_pos l) (h.ratio_le l) hρ.1))

omit [Fintype Λ] [Nonempty Λ] in
theorem cap_le_one (l : Λ) (j : ℕ) : mixCap a α ρ l j ≤ 1 :=
  div_le_one_of_le₀ (((div_le_one (h.scales.pos l (Nat.succ_pos j))).mpr
    (h.scales.one_le l (Nat.succ_pos j))).trans
      (one_le_blend (h.ratio_pos l) (h.ratio_le l) hρ.1))
    (zero_le_one.trans (one_le_blend (h.ratio_pos l) (h.ratio_le l) hρ.1))

theorem reward : Reward (mixReward a d α ρ) 1 :=
  manyReward_reward (h.cap_nonneg hρ) (h.cap_le_one hρ) (fun l j =>
    div_le_div_of_nonneg_right (one_div_le_one_div_of_le (h.scales.pos l (Nat.succ_pos j))
      (h.scales.mono l (j + 1) (Nat.succ_pos j)))
        (zero_le_one.trans (one_le_blend (h.ratio_pos l) (h.ratio_le l) hρ.1))) h.le_one

theorem at_nonneg (m : ℕ) : 0 ≤ mixAt a d α m ρ :=
  add_nonneg (mul_nonneg hρ.1 ((h.reward hρ).value_nonneg le_rfl m))
    (mul_nonneg (by linarith [hρ.2]) ((h.reward hρ).skip.value_nonneg le_rfl _))

theorem at_le_half (m : ℕ) : mixAt a d α m ρ ≤ 1 / 2 := by
  have h₁ := mul_le_mul_of_nonneg_left ((h.reward hρ).value_le_half le_rfl m) hρ.1
  have h₂ := mul_le_mul_of_nonneg_left ((h.reward hρ).skip.value_le_half le_rfl (m - 1))
    (sub_nonneg.mpr hρ.2)
  unfold mixAt
  linarith

omit hρ in
theorem bdd (m : ℕ) : BddAbove (mixAt a d α m '' Set.Icc 0 1) :=
  ⟨1 / 2, by rintro _ ⟨ρ, hρ, rfl⟩; exact h.at_le_half hρ m⟩

theorem at_le (m : ℕ) : mixAt a d α m ρ ≤ mixValue a d α m := le_csSup (h.bdd m) ⟨ρ, hρ, rfl⟩

omit h hρ in
theorem value_le {m : ℕ} {W : ℝ} (hW : ∀ ρ ∈ Set.Icc (0:ℝ) 1, mixAt a d α m ρ ≤ W) :
    mixValue a d α m ≤ W :=
  csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (by rintro _ ⟨ρ, hρ, rfl⟩; exact hW ρ hρ)

omit hρ in
theorem value_nonneg (m : ℕ) : 0 ≤ mixValue a d α m :=
  (h.at_nonneg ⟨le_rfl, zero_le_one⟩ m).trans (h.at_le ⟨le_rfl, zero_le_one⟩ m)

omit hρ in
theorem value_le_half (m : ℕ) : mixValue a d α m ≤ 1 / 2 := value_le fun _ hρ => h.at_le_half hρ m

end Mixed

/-- Lists that may not use the first rank. -/
theorem skip_bound {φ : ℕ → ℝ → ℝ} (h : Reward φ 1) (m : ℕ) :
    ListBound (fun j X => if j = 0 then 0 else φ j X) m
      (listValue (fun j => φ (j + 1)) (m - 1)) := by
  intro x hx
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [score] using h.skip.value_nonneg le_rfl 0
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  refine le_trans ?_ (h.skip.le_value le_rfl t (fun i => x (i + 1)) fun i => hx _)
  unfold score
  rw [Finset.sum_range_succ']
  simp only [if_true, mul_zero, add_zero, Nat.succ_ne_zero, if_false]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h.anti _ ?_) (hx _)
  rw [cum_shift]
  linarith [hx 0]

end

end Voting
