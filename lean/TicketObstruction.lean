import EightTickets
import VotingWitness
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace Three
variable {U : ℝ} {G : ℝ → ℝ}

/-- Both comparisons bind when the symmetrized rule attains the
eight-voter guarantee. -/
theorem Contest.binding (p : Contest 8 U (12/19) G) :
    slack U (12/19) G 0 0 4 0 4 0 = 0 ∧ slack U (12/19) G 4 0 1 0 0 3 = 0 := by
  have h₁ := p.counts (by decide) 0 0 4 0 4 0 rfl
  have h₂ := p.counts (by decide) 4 0 1 0 0 3 rfl
  norm_num [slack,score] at h₁ h₂ ⊢
  simp only [p.odd,p.tied] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

/-- With a common denominator m, tightness *before* averaging is
forced by tightness after averaging. The finite index set represents
the relabelings; use positive weights for all of them. -/
theorem all_bind {ι : Type*} [Fintype ι] {F w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hF : ∀ i, 0 ≤ F i) (h : ∑ i, w i * F i = 0) : ∀ i, F i = 0 := by
  intro i
  have hm := Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j).le (hF j)) |>.mp h
  exact (mul_eq_zero.mp (hm i (Finset.mem_univ _))).resolve_left (hw i).ne'

/-- Integer tickets are placed on the three candidates after relabeling
back to the fixed comparison profile. No integrality of the average is
used. The mean identity is the linearity of the slack under symmetrization. -/
theorem ticket_obstruction {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : Contest 8 U (12/19) G)
    {m : ℕ} (hm : 0 < m) {i j k : ι → ℕ} {w : ι → ℝ}
    (hw : ∀ a, 0 < w a) (ht : ∀ a, i a + j a + k a = m)
    (he : ∀ a, 60*m ≤ 19*(5*i a+j a+3*k a))
    (hav : ∑ a, w a * ((19:ℝ)*(5*i a+j a+3*k a) - 60*m) =
        m * slack U (12/19) G 4 0 1 0 0 3) :
    38 ∣ m ∧ 38 ≤ m := by
  rw [p.binding.2,mul_zero] at hav
  have hz (a) : 0 ≤ (19:ℝ)*(5*i a+j a+3*k a) - 60*m := by
    rw [sub_nonneg]
    exact_mod_cast he a
  let a : ι := Classical.arbitrary ι
  have h := sub_eq_zero.mp (all_bind hw hz hav a)
  have h₁ := Eight.truthful_denominator (ht a) (by exact_mod_cast h)
  exact ⟨h₁,Nat.le_of_dvd hm h₁⟩

end Three
#print axioms Three.Contest.binding
#print axioms Three.ticket_obstruction
