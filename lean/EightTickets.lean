import EightMenus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Three.Eight

theorem plus {m n : ℕ} (hm : enough m) (hn : enough n) : enough (m+n) := by
  intro a b c d e f h
  obtain ⟨i,j,k,hi,h₁,h₂,h₃⟩ := hm a b c d e f h
  obtain ⟨i',j',k',hi',h₁',h₂',h₃'⟩ := hn a b c d e f h
  refine ⟨i+i',j+j',k+k',by omega,?_,?_,?_⟩
  · linarith only [h₁,h₁']
  · linarith only [h₂,h₂']
  · linarith only [h₃,h₃']

theorem below_six : ¬enough 6 := by
  intro h
  obtain ⟨i,j,k,ht,h₁,h₂,h₃⟩ := h 3 0 1 1 1 2 rfl
  norm_num at h₁ h₂ h₃
  omega

theorem multiple {m : ℕ} (h : enough m) : 3 ∣ m := by
  obtain ⟨i,j,k,ht,h₁,h₂,_⟩ := h 0 0 4 0 4 0 rfl
  norm_num at h₁ h₂
  exact ⟨i,by omega⟩

theorem classify (m : ℕ) (hp : 0 < m) :
    enough m ↔ 3 ∣ m ∧ 9 ≤ m := by
  have hn : ¬enough 3 := fun h => below_six (plus h h)
  constructor
  · intro h
    have hd := multiple h
    refine ⟨hd,?_⟩
    have h₃ : m ≠ 3 := fun he => hn (he ▸ h)
    have h₆ : m ≠ 6 := fun he => below_six (he ▸ h)
    omega
  rintro ⟨hd,hl⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases ht : m < 18
    · have h₀ : m = 9 ∨ m = 12 ∨ m = 15 := by omega
      rcases h₀ with rfl|rfl|rfl
      · exact usable covers9
      · exact usable covers12
      · exact usable covers15
    have hg := ih (m-9) (by omega) (by omega) (by omega) (by omega)
    have he := plus hg (usable covers9)
    rwa [Nat.sub_add_cancel (by omega : 9 ≤ m)] at he

/-- On the second binding profile the achieved welfare is exactly 60/19.
Multiplying by 19 times the common ticket count avoids real division. -/
theorem truthful_denominator {m i j k : ℕ} (h : i+j+k=m)
    (he : 19*(5*i+j+3*k) = 60*m) : 38 ∣ m := by
  omega

end Three.Eight
#print axioms Three.Eight.classify
#print axioms Three.Eight.truthful_denominator
