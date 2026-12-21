import Mathlib.Tactic.Basic

namespace Three.Eight

def every (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && every f n

theorem each {f : Nat → Bool} {n k : Nat} (h : every f n = true) (hk : k ≤ n) :
    f k = true := by
  induction n with
  | zero =>
    have he : k = 0 := by omega
    subst k
    exact h
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases ht : k = n+1
    · exact ht.symm ▸ h.1
    exact ih h.2 (by omega)

def check (p : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  every (fun a => every (fun b => every (fun c => every (fun d =>
    every (fun e => p a b c d e (8-a-b-c-d-e)) (8-a-b-c-d)) (8-a-b-c))
    (8-a-b)) (8-a)) 8

theorem sound {p : Nat → Nat → Nat → Nat → Nat → Nat → Bool} (hc : check p = true)
    {a b c d e f : Nat} (ht : a+b+c+d+e+f = 8) : p a b c d e f = true := by
  unfold check at hc
  have ha := each (k:=a) hc (by omega)
  have hb := each (k:=b) ha (by omega)
  have h₁ := each (k:=c) hb (by omega)
  have h₂ := each (k:=d) h₁ (by omega)
  have h₃ := each (k:=e) h₂ (by omega)
  rwa [show 8-a-b-c-d-e=f by omega] at h₃

/-- Clipped centered count plus five, with natural subtraction. -/
def adjust (k : Nat) := min 10 (2*k-3)
def ticket (f p r : Nat) := 10+f+adjust p-adjust r

def passes (a b c d e f : Nat) : Bool :=
  let X := a+b
  let Y := c+d
  let Z := e+f
  let P := a+b+e
  let Q := a+c+d
  let R := d+e+f
  let i := ticket X P R
  let j := ticket Y Q P
  let k := ticket Z R Q
  let w := i*X+j*Y+k*Z
  decide (i+j+k = 38) && decide (24*(X+c+e) ≤ w+i*(c+e)) &&
    decide (24*(Y+a+f) ≤ w+j*(a+f)) && decide (24*(Z+b+d) ≤ w+k*(b+d))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem table : check passes = true := by decide +kernel

theorem truthful_ticket {a b c d e f : Nat} (h : a+b+c+d+e+f = 8) :
    passes a b c d e f = true := sound table h

end Three.Eight
#print axioms Three.Eight.table
#print axioms Three.Eight.truthful_ticket
