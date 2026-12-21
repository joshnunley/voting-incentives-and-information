import Orbit
import TicketObstruction

noncomputable section
namespace Three
open Balanced
variable {ι : Type*} [Fintype ι] [Nonempty ι] {T : ι → Table}

/-- The tight second test without averaging score denominators. -/
theorem Symmetric.equal {Q : Table} (s : Symmetric 8 (12/19) Q) :
    (Q 4 1 0 - 19*(12/19))*5 + Q 1 4 3*1 + Q 3 0 0*3 = 0 := by
  have h := (s.contest (by decide)).binding.2
  dsimp only [slack] at h
  have ha := s.toBalanced.score_eq (by decide) 4 1 0 (by decide) (x:=0) (y:=1)
    (by norm_num) (by norm_num)
  have hb := s.toBalanced.score_eq (by decide) 1 4 3 (by decide) (x:=0) (y:=1)
    (by norm_num) (by norm_num)
  have hc := s.toBalanced.score_eq (by decide) 3 0 0 (by decide) (x:= -1) (y:= -1)
    (by norm_num) (by norm_num)
  norm_num at h ha hb hc ⊢
  linarith only [ha,hb,hc,h]

theorem Orbit.bind (o : Orbit 8 (12/19) T) (z : Panel T (12/19) 4 0 1 0 0 3)
    (i : ι) : (T i 4 1 0 - 19*(12/19))*5 + T (z.p i) 1 4 3*1 + T (z.q i) 3 0 0*3 = 0 := by
  let F := fun j => (T j 4 1 0 - 19*(12/19))*5 + T (z.p j) 1 4 3*1 + T (z.q j) 3 0 0*3
  have h (j : ι) : 0 ≤ F j := by
    simpa [F] using z.welfare j
  have hz : mean F = 0 := by
    have mm (u : ι → ℝ) (c : ℝ) : mean (fun j => u j*c) = mean u*c := by
      simpa using mean_affine u 0 c
    unfold F
    rw [mean_add,mean_add,mean_affine,mm (fun j => T (z.p j) 1 4 3),
      mm (fun j => T (z.q j) 3 0 0),mean_swap (fun j => T j 1 4 3) z.p,
      mean_swap (fun j => T j 3 0 0) z.q]
    exact o.symmetric.equal
  have hn : (Fintype.card ι:ℝ) ≠ 0 := by positivity
  unfold mean at hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp
    ((div_eq_zero_iff.mp hz).resolve_right hn) i (Finset.mem_univ _)

/-- It suffices for a single relabeling of the second profile to use
integer tickets. In particular one may choose the identity relabeling. -/
theorem Orbit.denominator (o : Orbit 8 (12/19) T) (z : Panel T (12/19) 4 0 1 0 0 3)
    (i : ι) {m a b c : ℕ} (hm : 0 < m)
    (ha : T i 4 1 0 * m = 19*a)
    (hb : T (z.p i) 1 4 3 * m = 19*b)
    (hc : T (z.q i) 3 0 0 * m = 19*c) :
    38 ∣ m ∧ 38 ≤ m := by
  have h₁ := congrArg (fun x : ℝ => x*m) (z.total i)
  have h₂ := congrArg (fun x : ℝ => x*m) (o.bind z i)
  dsimp at h₁ h₂
  have hs : (a:ℝ)+b+c=m := by linarith only [h₁,ha,hb,hc]
  have ht : 19*(5*(a:ℝ)+b+3*c)=60*m := by linarith only [h₂,ha,hb,hc]
  have hd : 38 ∣ m := Eight.truthful_denominator (i:=a) (j:=b) (k:=c)
    (by exact_mod_cast hs) (by exact_mod_cast ht)
  exact ⟨hd,Nat.le_of_dvd hm hd⟩

end Three
#print axioms Three.Orbit.bind
#print axioms Three.Orbit.denominator
