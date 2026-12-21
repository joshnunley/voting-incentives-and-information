import EightVoters

namespace Three.Eight

def serves (m a b c d e f i j k : Nat) : Prop :=
  i+j+k = m ∧
  2*m*(a+b+c+e) ≤ 3*(i*(a+b)+j*(c+d)+k*(e+f)+i*(c+e)) ∧
  2*m*(c+d+a+f) ≤ 3*(i*(a+b)+j*(c+d)+k*(e+f)+j*(a+f)) ∧
  2*m*(e+f+b+d) ≤ 3*(i*(a+b)+j*(c+d)+k*(e+f)+k*(b+d))

def verify (m a b c d e f : Nat) (t : Nat × Nat × Nat) : Bool :=
  let i := t.1
  let j := t.2.1
  let k := t.2.2
  let w := i*(a+b)+j*(c+d)+k*(e+f)
  decide (i+j+k = m) && decide (2*m*(a+b+c+e) ≤ 3*(w+i*(c+e))) &&
    decide (2*m*(c+d+a+f) ≤ 3*(w+j*(a+f))) && decide (2*m*(e+f+b+d) ≤ 3*(w+k*(b+d)))

def covers (m : Nat) (options : List (Nat × Nat × Nat)) :=
  check (fun a b c d e f => options.any (verify m a b c d e f))

def enough (m : Nat) : Prop := ∀ a b c d e f : Nat, a+b+c+d+e+f=8 →
  ∃ i j k, serves m a b c d e f i j k

theorem usable {m : Nat} {options : List (Nat × Nat × Nat)}
    (h : covers m options = true) : enough m := by
  intro a b c d e f h₁
  unfold covers at h
  have h₂ := sound h h₁
  obtain ⟨⟨i,j,k⟩,_,h₃⟩ := List.any_eq_true.mp h₂
  refine ⟨i,j,k,?_⟩
  simpa only [verify, Bool.and_eq_true,decide_eq_true_eq, and_assoc,serves] using h₃

def tests9 : List (Nat × Nat × Nat) := [
    (0,3,6), (6,3,0), (3,0,6), (6,0,3), (0,6,3), (3,6,0), (3,3,3), (3,2,4),
    (2,3,4), (4,3,2), (1,4,4), (4,1,4), (4,2,3), (4,4,1), (2,4,3), (3,4,2),
    (0,4,5), (0,5,4), (4,0,5), (4,5,0), (5,0,4), (5,4,0), (2,2,5), (2,5,2),
    (5,2,2)]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem covers9 : covers 9 tests9 = true := by decide +kernel

def tests12 : List (Nat × Nat × Nat) := [
    (0,4,8), (8,4,0), (0,12,0), (4,0,8), (8,0,4), (0,8,4), (4,4,4), (2,5,5),
    (5,2,5), (5,5,2), (0,0,12), (12,0,0), (0,6,6), (6,0,6), (6,6,0), (2,4,6),
    (2,6,4), (6,2,4), (4,8,0)]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem covers12 : covers 12 tests12 = true := by decide +kernel

def tests15 : List (Nat × Nat × Nat) := [
    (0,5,10), (10,5,0), (5,0,10), (10,0,5), (0,10,5), (5,10,0), (5,5,5),
    (6,3,6), (3,6,6), (6,6,3), (0,7,8), (6,2,7), (6,7,2), (7,2,6), (7,6,2),
    (2,6,7), (2,7,6), (7,0,8), (7,8,0), (0,8,7), (8,0,7), (8,7,0)]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem covers15 : covers 15 tests15 = true := by decide +kernel

end Three.Eight
#print axioms Three.Eight.covers9
#print axioms Three.Eight.covers12
#print axioms Three.Eight.covers15
