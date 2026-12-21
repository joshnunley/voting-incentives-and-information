import Necessary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-! A finite orbit interface, without any assumption of ticket
integrality after averaging. Use the fixed ballot order
BAC, ABC, ACB, BCA, CBA, CAB before applying a voter permutation. -/
noncomputable section
namespace Three
variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {r : ℝ} {T : ι → Table}

def mean (u : ι → ℝ) := (∑ i, u i) / (Fintype.card ι : ℝ)
def average (T : ι → Table) : Table := fun a b c => mean (fun i => T i a b c)

theorem mean_mono {u v : ι → ℝ} (h : ∀ i, u i ≤ v i) : mean u ≤ mean v :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem mean_const (r : ℝ) : mean (fun _ : ι => r) = r := by
  simp [mean,nsmul_eq_mul,mul_div_cancel_left₀, Fintype.card_ne_zero]

omit [Nonempty ι] in theorem mean_swap (u : ι → ℝ) (σ : Equiv.Perm ι) :
    mean (fun i => u (σ i)) = mean u := by rw [mean,mean,Equiv.sum_comp σ]

omit [Nonempty ι] in theorem mean_add (u v : ι → ℝ) :
    mean (fun i => u i + v i) = mean u + mean v := by rw [mean,mean,mean,Finset.sum_add_distrib,add_div]

theorem mean_affine (u : ι → ℝ) (b c : ℝ) :
    mean (fun i => (u i - b)*c) = (mean u - b)*c := by
  rw [mean,← Finset.sum_mul,Finset.sum_sub_distrib,mean]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn : (Fintype.card ι:ℝ) ≠ 0 := by positivity
  field_simp

/-- Reindexing data for one profile. X, Y, Z are the three scores
in the same relabeling. Permuting the orbit lets us read Y,Z in
terms of the first-candidate table alone. -/
structure Panel (T : ι → Table) (r : ℝ) (a b c d f g : ℕ) where
  p : Equiv.Perm ι
  q : Equiv.Perm ι
  total : ∀ i, T i (a+b) c f + T (p i) (c+d) a g + T (q i) (f+g) b d = 19
  welfare : ∀ i,
    0 ≤ (T i (a+b) c f - 19*r)*(a+b+c+f : ℕ) +
      T (p i) (c+d) a g*(c+d : ℕ) + T (q i) (f+g) b d*(f+g : ℕ)

structure Orbit (n : ℕ) (r : ℝ) (T : ι → Table) where
  panels : ∀ a b c d f g, a+b+c+d+f+g=n → Panel T r a b c d f g
  reverse : ∀ t c f, t+c+f ≤ n → ∃ σ : Equiv.Perm ι, ∀ i, T i t c f = T (σ i) t f c
  bottom : ∀ i, 0 ≤ T i 0 0 0
  top : ∀ i, T i 0 n 0 ≤ T i n 0 0
  raise : ∀ i j k, j ≤ k → k ≤ n → T i 0 0 j ≤ T i 0 0 k

theorem Orbit.symmetric (o : Orbit n r T) : Symmetric n r (average T) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro t c f ht
    obtain ⟨σ,h⟩ := o.reverse t c f ht
    unfold average
    simp_rw [h]
    exact mean_swap (fun i => T i t f c) σ
  · intro a b c d f g ht
    let z := o.panels a b c d f g ht
    have h := congrArg mean (funext z.total)
    simp only [mean_add,mean_const] at h
    rw [mean_swap (fun i => T i (c+d) a g) z.p,mean_swap (fun i => T i (f+g) b d) z.q] at h
    exact h
  · exact (mean_const (ι:=ι) 0).symm.le.trans (mean_mono o.bottom)
  · exact mean_mono o.top
  · intro j k hj hk
    exact mean_mono (fun i => o.raise i j k hj hk)
  intro a b c d f g ht
  let z := o.panels a b c d f g ht
  have h := mean_mono z.welfare
  simp only [mean_const,mean_add] at h
  have mm (u : ι → ℝ) (c : ℝ) : mean (fun i => u i*c) = mean u*c := by
    simpa using mean_affine u 0 c
  rw [mean_affine, mm (fun i => T (z.p i) (c+d) a g),mm (fun i => T (z.q i) (f+g) b d),
    mean_swap (fun i => T i (c+d) a g) z.p,mean_swap (fun i => T i (f+g) b d) z.q] at h
  exact h

theorem Orbit.contest (o : Orbit n r T) (hn : 0 < n) :
    Contest n (Balanced.bonus (average T) n) r (Balanced.lift (average T) n) :=
  o.symmetric.contest hn

end Three
#print axioms Three.Orbit.contest
