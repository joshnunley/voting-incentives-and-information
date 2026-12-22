import ThreeRational
import EightTickets
import Paper

/-! # Exactly eight voters, equally likely tickets, and the strict separation -/

noncomputable section
open scoped ENNReal
namespace Voting
namespace Triple
open Three.LP
variable {n : ℕ} {r : ℝ}

theorem ne01 : (0 : Fin 3) ≠ 1 := by decide
theorem ne02 : (0 : Fin 3) ≠ 2 := by decide
theorem ne12 : (1 : Fin 3) ≠ 2 := by decide

/-- First and second counts of a profile with given numbers of each order. -/
theorem made_counts {a b c d f k : ℕ} (h : a + b + c + d + f + k = n) :
    first (made a b c d f k h) 0 = a + b ∧ first (made a b c d f k h) 1 = c + d ∧
    first (made a b c d f k h) 2 = f + k ∧ second (made a b c d f k h) 0 = c + f ∧
    second (made a b c d f k h) 1 = a + k ∧ second (made a b c d f k h) 2 = b + d := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := made_both h
  rw [first_both _ ne01 ne02 ne12, first_both _ ne01.symm ne12 ne02,
    first_both _ ne02.symm ne12.symm ne01, second_both _ ne01 ne02 ne12,
    second_both _ ne01.symm ne12 ne02, second_both _ ne02.symm ne12.symm ne01,
    h₁, h₂, h₃, h₄, h₅, h₆]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All probabilities are multiples of `1 / L`. -/
def Ticketed (L : ℕ) (g : Profile n 3 → Fin 3 → ℝ) : Prop := ∀ P x, ∃ t : ℕ, g P x * L = t

/-- The rule for `n` voters sees only how often each name is at each rank. -/
def SeesRanks (g : Profile n 3 → Fin 3 → ℝ) : Prop :=
  ∀ P Q, positions P = positions Q → g P = g Q

/-- Ticket counts that pass the three tests on every profile give a rule from rank counts. -/
theorem tickets_rule {L : ℕ} (hL : 0 < L) (h : Three.Eight.enough L) :
    ∃ g : Profile 8 3 → Fin 3 → ℝ, (∀ P, Lottery (g P)) ∧ Secures g (2 / 3) ∧ Ticketed L g ∧
      SeesRanks g := by
  classical
  have hLr : (0:ℝ) < L := Nat.cast_pos.mpr hL
  let good : (Fin 3 → Fin 3 → ℕ) → (Fin 3 → ℕ) → Prop := fun T t => t 0 + t 1 + t 2 = L ∧
    ∀ a, 2 * L * (T a 0 + T a 1) ≤ 3 * (t 0 * T 0 0 + t 1 * T 1 0 + t 2 * T 2 0 + t a * T a 1)
  have hex : ∀ P : Profile 8 3, ∃ t, good (positions P) t := by
    intro P
    obtain ⟨i, j, k, ht, h₁, h₂, h₃⟩ := h (both P 0 1) (both P 0 2) (both P 1 0) (both P 1 2)
      (both P 2 0) (both P 2 1) (six_counts P ne01 ne02 ne12)
    have f₀ : positions P 0 0 = _ := first_both P ne01 ne02 ne12
    have f₁ : positions P 1 0 = _ := first_both P ne01.symm ne12 ne02
    have f₂ : positions P 2 0 = _ := first_both P ne02.symm ne12.symm ne01
    have s₀ : positions P 0 1 = _ := second_both P ne01 ne02 ne12
    have s₁ : positions P 1 1 = _ := second_both P ne01.symm ne12 ne02
    have s₂ : positions P 2 1 = _ := second_both P ne02.symm ne12.symm ne01
    refine ⟨![i, j, k], ht, fun a => ?_⟩
    fin_cases a
    · change 2 * L * (positions P 0 0 + positions P 0 1) ≤ 3 * (i * positions P 0 0 +
        j * positions P 1 0 + k * positions P 2 0 + i * positions P 0 1)
      rw [f₀, f₁, f₂, s₀]; linarith
    · change 2 * L * (positions P 1 0 + positions P 1 1) ≤ 3 * (i * positions P 0 0 +
        j * positions P 1 0 + k * positions P 2 0 + j * positions P 1 1)
      rw [f₀, f₁, f₂, s₁]; linarith
    · change 2 * L * (positions P 2 0 + positions P 2 1) ≤ 3 * (i * positions P 0 0 +
        j * positions P 1 0 + k * positions P 2 0 + k * positions P 2 1)
      rw [f₀, f₁, f₂, s₂]; linarith
  let pick : (Fin 3 → Fin 3 → ℕ) → Fin 3 → ℕ := fun T =>
    if h : ∃ t, good T t then h.choose else 0
  have hpick : ∀ P : Profile 8 3, good (positions P) (pick (positions P)) := fun P => by
    simp only [pick, dif_pos (hex P)]; exact (hex P).choose_spec
  have hlot : ∀ P : Profile 8 3, Lottery fun x => (pick (positions P) x : ℝ) / L := by
    intro P
    refine ⟨fun x => by positivity, ?_⟩
    rw [← Finset.sum_div, Fin.sum_univ_three, div_eq_one_iff_eq hLr.ne']
    exact_mod_cast (hpick P).1
  refine ⟨fun P x => pick (positions P) x / L, hlot, ?_,
    fun P x => ⟨pick (positions P) x, div_mul_cancel₀ _ hLr.ne'⟩, fun P Q hPQ => by simp only [hPQ]⟩
  refine (secures_iff (by norm_num) hlot).mpr fun P a => ?_
  have h₁ := (hpick P).2 a
  have h₂ : (2 * L * (positions P a 0 + positions P a 1) : ℝ) ≤ 3 * (pick (positions P) 0 *
      positions P 0 0 + pick (positions P) 1 * positions P 1 0 + pick (positions P) 2 *
      positions P 2 0 + pick (positions P) a * positions P a 1) := by exact_mod_cast h₁
  rw [Fin.sum_univ_three]
  unfold first second
  have h₃ : ∀ v w x y t₀ t₁ t₂ t₃ : ℝ, t₀ / L * v + t₁ / L * w + t₂ / L * x + t₃ / L * y =
      (t₀ * v + t₁ * w + t₂ * x + t₃ * y) / L := fun _ _ _ _ _ _ _ _ => by ring
  rw [h₃, le_div_iff₀ hLr]
  linarith

/-- Any rule with equally likely tickets gives ticket counts that pass the tests. -/
theorem enough_of_rule {L : ℕ} {g : Profile 8 3 → Fin 3 → ℝ} (hg : ∀ P, Lottery (g P))
    (hr : Secures g (2 / 3)) (ht : Ticketed L g) : Three.Eight.enough L := by
  intro a b c d f k h
  have h₁ := (secures_iff (by norm_num) hg).mp hr (made a b c d f k h)
  have h₂ := (hg (made a b c d f k h)).2
  obtain ⟨f₀, f₁, f₂, s₀, s₁, s₂⟩ := made_counts h
  obtain ⟨i, hi⟩ := ht (made a b c d f k h) 0
  obtain ⟨j, hj⟩ := ht (made a b c d f k h) 1
  obtain ⟨l, hl⟩ := ht (made a b c d f k h) 2
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
  rw [Fin.sum_univ_three] at h₂
  have t₀ := mul_le_mul_of_nonneg_right (h₁ 0) hL
  have t₁ := mul_le_mul_of_nonneg_right (h₁ 1) hL
  have t₂ := mul_le_mul_of_nonneg_right (h₁ 2) hL
  rw [Fin.sum_univ_three, f₀, f₁, f₂] at t₀ t₁ t₂
  rw [s₀] at t₀
  rw [s₁] at t₁
  rw [s₂] at t₂
  have e : ∀ q₀ q₁ q₂ q₃ v w x y : ℝ, (q₀ * v + q₁ * w + q₂ * x + q₃ * y) * L =
      q₀ * L * v + q₁ * L * w + q₂ * L * x + q₃ * L * y := fun _ _ _ _ _ _ _ _ => by ring
  rw [e, hi, hj, hl] at t₀ t₁ t₂
  refine ⟨i, j, l, ?_, ?_, ?_, ?_⟩
  · have : (i + j + l : ℝ) = L := by rw [← hi, ← hj, ← hl, ← add_mul, ← add_mul, h₂, one_mul]
    exact_mod_cast this
  · have : (2 * L * (a + b + c + f) : ℝ) ≤ 3 * (i * (a + b) + j * (c + d) + l * (f + k) +
        i * (c + f)) := by push_cast at t₀; linarith
    exact_mod_cast this
  · have : (2 * L * (c + d + a + k) : ℝ) ≤ 3 * (i * (a + b) + j * (c + d) + l * (f + k) +
        j * (a + k)) := by push_cast at t₁; linarith
    exact_mod_cast this
  · have : (2 * L * (f + k + b + d) : ℝ) ≤ 3 * (i * (a + b) + j * (c + d) + l * (f + k) +
        l * (b + d)) := by push_cast at t₂; linarith
    exact_mod_cast this

/-- **Eight voters, complete ballots or rank counts.** The best fraction is `2 / 3`. -/
theorem eight_all : IsGreatest {r | ∃ g : Profile 8 3 → Fin 3 → ℝ, (∀ P, Lottery (g P)) ∧
      Secures g r} (2 / 3) ∧
    IsGreatest {r | ∃ g : Profile 8 3 → Fin 3 → ℝ, (∀ P, Lottery (g P)) ∧ Secures g r ∧
      SeesRanks g} (2 / 3) := by
  have hup : ∀ (r : ℝ) (g : Profile 8 3 → Fin 3 → ℝ), (∀ P, Lottery (g P)) → Secures g r →
      r ≤ 2 / 3 := by
    intro r g hg hr
    have e : 0 + 0 + 4 + 0 + 4 + 0 = 8 := rfl
    have h₁ := (secures_iff (by norm_num) hg).mp hr (made 0 0 4 0 4 0 e)
    have h₂ := (hg (made 0 0 4 0 4 0 e)).2
    obtain ⟨f₀, f₁, f₂, s₀, s₁, s₂⟩ := made_counts e
    have t₀ := h₁ 0
    have t₁ := h₁ 1
    rw [Fin.sum_univ_three] at h₂ t₀ t₁
    rw [f₀, f₁, f₂] at t₀ t₁
    rw [s₀] at t₀
    rw [s₁] at t₁
    push_cast at t₀ t₁
    linarith
  obtain ⟨g, hg, hr, _, hs⟩ := tickets_rule (by norm_num) (Three.Eight.usable Three.Eight.covers9)
  exact ⟨⟨⟨g, hg, hr⟩, fun r ⟨g, hg, hr⟩ => hup r g hg hr⟩,
    ⟨g, hg, hr, hs⟩, fun r ⟨g, hg, hr, _⟩ => hup r g hg hr⟩

/-- **Corollary 18, rank counts and complete ballots.** -/
theorem tickets_all {L : ℕ} (hL : 0 < L) :
    ((∃ g : Profile 8 3 → Fin 3 → ℝ, (∀ P, Lottery (g P)) ∧ Secures g (2 / 3) ∧ Ticketed L g ∧
      SeesRanks g) ↔ 3 ∣ L ∧ 9 ≤ L) ∧
    ((∃ g : Profile 8 3 → Fin 3 → ℝ, (∀ P, Lottery (g P)) ∧ Secures g (2 / 3) ∧ Ticketed L g) ↔
      3 ∣ L ∧ 9 ≤ L) := by
  rw [← Three.Eight.classify L hL]
  exact ⟨⟨fun ⟨g, hg, hr, ht, _⟩ => enough_of_rule hg hr ht, tickets_rule hL⟩,
    fun ⟨g, hg, hr, ht⟩ => enough_of_rule hg hr ht, fun h => by
      obtain ⟨g, hg, hr, ht, _⟩ := tickets_rule hL h
      exact ⟨g, hg, hr, ht⟩⟩

end Triple
end Voting

#print axioms Voting.Triple.eight_all
#print axioms Voting.Triple.tickets_all
