import WelfareTests

/-! A three-name representation from normalization and common prefixes.
All probabilities here are scaled by 19. For the focal candidate the
arguments of Q are first count and the two counts at second place. -/
noncomputable section
namespace Three

abbrev Table := ℕ → ℕ → ℕ → ℝ

structure Balanced (n : ℕ) (Q : Table) : Prop where
  symm : ∀ t c f, t+c+f ≤ n → Q t c f = Q t f c
  sum : ∀ a b c d f g, a+b+c+d+f+g = n →
    Q (a+b) c f + Q (c+d) a g + Q (f+g) b d = 19

namespace Balanced
variable {n : ℕ} {Q : Table}

def G (Q : Table) (n j : ℕ) := Q 0 0 j - (Q 0 0 0 + Q 0 0 n)/2

def B (Q : Table) (n t : ℕ) := Q t 0 0 - 2*G Q n t

theorem complement (p : Balanced n Q) {j k : ℕ} (h : j+k=n) :
    G Q n j + G Q n k = 0 := by
  have h₁ := p.sum 0 0 0 0 j k (by omega)
  have h₂ := p.sum 0 0 0 0 0 n (by omega)
  simp only [Nat.zero_add,h] at h₁ h₂
  unfold G
  linarith only [h₁,h₂]

/-- Switch a whole block from CBA to CAB. The score of C is unchanged.
In a second experiment replace all other ballots by CAB or BCA, preserving
the change to B. This yields a finite difference of the same 1D table. -/
theorem shift (p : Balanced n Q) (t c f : ℕ) (h : t+c+f ≤ n) :
    Q t c f - Q t c 0 = G Q n (t+f) - G Q n t := by
  let d := n-(t+c+f)
  have hd : t+c+d+f = n := by unfold d; omega
  have h₁ := p.sum 0 t c d f 0 (by omega)
  have h₂ := p.sum 0 t c d 0 f (by omega)
  have h₃ := p.sum 0 0 0 (c+d) (t+f) 0 (by omega)
  have h₄ := p.sum 0 0 0 (c+d) t f (by omega)
  simp only [Nat.zero_add,Nat.add_zero] at h₁ h₂ h₃ h₄
  unfold G
  linarith only [h₁,h₂,h₃,h₄]

theorem separate (p : Balanced n Q) (t c f : ℕ) (h : t+c+f ≤ n) :
    Q t c f = B Q n t + G Q n (t+f) + G Q n (t+c) := by
  unfold B
  linarith only [p.shift t c f h,p.shift t 0 c (by omega),p.symm t c 0 (by omega)]

theorem sumB (p : Balanced n Q) (a j k : ℕ) (h : a+j+k = n) :
    B Q n a + B Q n j + B Q n k = 19 := by
  have h₁ := p.sum a 0 j 0 k 0 (by omega)
  simp only [Nat.add_zero] at h₁
  rw [p.separate a j k (by omega),p.separate j a 0 (by omega),
    p.separate k 0 0 (by omega)] at h₁
  simp only [Nat.add_zero] at h₁
  linarith only [h₁,p.complement (j:=a+k) (k:=j) (by omega),
    p.complement (j:=a+j) (k:=k) (by omega),p.complement (j:=j+a) (k:=k) (by omega)]

def step (Q : Table) (n : ℕ) := B Q n 1 - B Q n 0

theorem linear (p : Balanced n Q) (t : ℕ) (h : t ≤ n) :
    B Q n t = B Q n 0 + step Q n * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₁ := p.sumB (t+1) 0 (n-(t+1)) (by omega)
    have h₂ := p.sumB t 1 (n-(t+1)) (by omega)
    specialize ih (by omega)
    rw [Nat.cast_succ]
    unfold step at ih ⊢
    linarith only [ih,h₁,h₂]

def bonus (Q : Table) (n : ℕ) := step Q n * n

theorem formula (p : Balanced n Q) (hn : 0 < n) (t c f : ℕ) (h : t+c+f ≤ n) :
    Q t c f = (19-bonus Q n)/3 + bonus Q n * (8/n*t)/8 + G Q n (t+f) + G Q n (t+c) := by
  have h₁ := p.sumB n 0 0 (by omega)
  rw [p.linear n le_rfl] at h₁
  rw [p.separate t c f h,p.linear t (by omega)]
  have h₂ : bonus Q n * (8/n*t)/8 = step Q n*t := by
    unfold bonus
    have hp : (n:ℝ) ≠ 0 := by positivity
    field_simp
  rw [h₂]
  unfold bonus
  linarith only [h₁]

end Balanced
end Three
#print axioms Three.Balanced.formula
