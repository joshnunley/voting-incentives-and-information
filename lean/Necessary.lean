import Anonymous

noncomputable section
namespace Three

/-- Necessary conditions on an anonymous neutral lottery in counts.
The party whose welfare is tested is A. Probabilities scaled by 19. -/
structure Symmetric (n : ℕ) (r : ℝ) (Q : Table) : Prop extends Balanced n Q where
  bottom : 0 ≤ Q 0 0 0
  top : Q 0 n 0 ≤ Q n 0 0
  raise : ∀ j k, j ≤ k → k ≤ n → Q 0 0 j ≤ Q 0 0 k
  test : ∀ a b c d f g, a+b+c+d+f+g=n →
    0 ≤ (Q (a+b) c f - 19*r)*(a+b+c+f : ℕ) + Q (c+d) a g*(c+d : ℕ) + Q (f+g) b d*(f+g : ℕ)

namespace Balanced
variable {n : ℕ} {Q : Table} {x y : ℝ}

def lift (Q : Table) (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : Grid n x then G Q n (Classical.choose h.1) else 0

theorem scale {j k : ℕ} (hn : 0 < n) (h : (8/(n:ℝ))*j = (8/n)*k) : j=k := by
  have h₁ := mul_left_cancel₀ (show (8:ℝ)/n ≠ 0 by positivity) h
  exact_mod_cast h₁

theorem grid_count (hn : 0 < n) (h : Grid n x) :
    ∃ j k : ℕ, 4+x = (8/(n:ℝ))*j ∧ 4-x = (8/(n:ℝ))*k ∧ j+k=n := by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := h
  refine ⟨j,k,hj,hk,scale hn ?_⟩
  rw [Nat.cast_add,mul_add,←hj,←hk,div_mul_cancel₀ _ (by positivity)]
  ring

theorem at_count (Q : Table) (hn : 0 < n) {j k : ℕ} (hj : 4+x=(8/(n:ℝ))*j)
    (hk : j+k=n) : lift Q n x = G Q n j := by
  have hp : (8/(n:ℝ))*n=8 := div_mul_cancel₀ _ (by positivity)
  have hs : (j:ℝ)+k=n := by exact_mod_cast hk
  have h : Grid n x := ⟨⟨j,hj⟩,⟨k,by linarith only [hj,hp,congrArg (fun z : ℝ => 8/n*z) hs]⟩⟩
  rw [lift,dif_pos h,scale hn ((Classical.choose_spec h.1).symm.trans hj)]

theorem odd (p : Balanced n Q) (hn : 0 < n) (x : ℝ) : lift Q n (-x) = -lift Q n x := by
  by_cases h : Grid n x
  · obtain ⟨j,k,hj,hk,hs⟩ := grid_count hn h
    rw [at_count Q hn hj hs,at_count Q hn (j:=k) (k:=j) (by rwa [←sub_eq_add_neg]) (by omega)]
    linarith only [p.complement hs]
  have h' : ¬Grid n (-x) := fun hh => h (by simpa using hh.neg)
  simp [lift,h,h']

theorem score_eq (p : Balanced n Q) (hn : 0 < n) (t c f : ℕ) (h : t+c+f ≤ n)
    (hv : 4+x = (8/(n:ℝ))*(t+f : ℕ)) (hl : 4+y = (8/(n:ℝ))*(t+c : ℕ)) :
    score (bonus Q n) (lift Q n) (8/n*t) x y = Q t c f := by
  rw [score,at_count Q hn hv (k:=n-(t+f)) (by omega),
    at_count Q hn hl (k:=n-(t+c)) (by omega)]
  exact (p.formula hn t c f h).symm

end Balanced

open Balanced
variable {n : ℕ} {Q : Table} {r : ℝ}

theorem Symmetric.contest (s : Symmetric n r Q) (hn : 0 < n) :
    Contest n (bonus Q n) r (lift Q n) := by
  have hc := s.toBalanced
  have hp : 8/(n:ℝ)*n=8 := div_mul_cancel₀ _ (by positivity)
  refine ⟨hc.odd hn,?_,?_,?_,?_⟩
  · intro x y hx hy hxy
    obtain ⟨j,k,hj,_,hs⟩ := grid_count hn hx
    obtain ⟨u,v,hu,_,ht⟩ := grid_count hn hy
    rw [at_count Q hn hj hs,at_count Q hn hu ht]
    have hj' : (j:ℝ) ≤ u := le_of_mul_le_mul_left
      (by linarith only [hj,hu,hxy] : 8/(n:ℝ)*j ≤ 8/n*u) (by positivity)
    unfold G
    linarith only [s.raise j u (by exact_mod_cast hj') (by omega)]
  · have h := hc.score_eq hn 0 0 0 (by omega) (x:= -4) (y:= -4) (by norm_num) (by norm_num)
    simp only [Nat.cast_zero,mul_zero] at h
    exact s.bottom.trans_eq h.symm
  · have h₁ := hc.score_eq hn 0 n 0 (by omega) (x:= -4) (y:=4) (by norm_num)
      (by norm_num; linarith only [hp])
    have h₂ := hc.score_eq hn n 0 0 (by omega) (x:=4) (y:=4)
      (by simp only [Nat.add_zero,hp]; norm_num) (by simp only [Nat.add_zero,hp]; norm_num)
    simp only [Nat.cast_zero,mul_zero] at h₁
    rw [hp] at h₂
    rw [h₁,h₂]
    exact s.top
  rintro _ _ _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨d,rfl⟩ ⟨f,rfl⟩ ⟨g,rfl⟩ ht
  have hs : a+b+c+d+f+g=n := scale hn (by push_cast; linarith only [ht,hp])
  dsimp only [slack]
  have ht' (i j : ℕ) : 8/(n:ℝ)*i+8/n*j = 8/n*(i+j : ℕ) := by push_cast; ring
  rw [ht' a b,ht' c d,ht' f g]
  rw [hc.score_eq hn (a+b) c f (by omega) (by push_cast; ring) (by push_cast; ring),
    hc.score_eq hn (c+d) a g (by omega) (by push_cast; linarith only [ht]) (by push_cast; ring),
    hc.score_eq hn (f+g) b d (by omega) (by push_cast; linarith only [ht])
      (by push_cast; linarith only [ht])]
  have hh := mul_nonneg (show 0 ≤ (8:ℝ)/n by positivity) (s.test a b c d f g hs)
  push_cast at hh ⊢
  linarith only [hh]

end Three
#print axioms Three.Symmetric.contest
