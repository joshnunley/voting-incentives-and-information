import CertData

/-! # The box cover in integer arithmetic

Coordinates and responses are integers in units of `10 ^ (-10)`. The function `cover` bisects a box
until every part is empty, lies in one of the regions with a separate proof, or passes a test at its
eight corners. -/

namespace Three.Cert

local infixl:65 " ⊹ " => Int.add
local infixl:70 " ⊗ " => Int.mul

/-- Difference. -/
def sb (a b : ℤ) : ℤ := Int.add a (Int.neg b)
local infixl:65 " ⊖ " => sb

def nng : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

def le (a b : ℤ) : Bool := nng (b ⊖ a)

/-- `(v, d)` with `ev l (n / 10 ^ 10) * d = v * 10 ^ 10`. -/
def hom (n : ℤ) : List ℤ → ℤ × ℤ
  | [] => (Int.ofNat 0, Int.ofNat 1)
  | c :: l => (c ⊗ (hom n l).2 ⊹ n ⊗ (hom n l).1, Int.ofNat 10000000000 ⊗ (hom n l).2)

/-- The value of a polynomial with 15 decimals at `n / 10 ^ 10`, rounded down. -/
def fl (c : List ℤ) (n : ℤ) : ℤ :=
  Int.ediv ((hom n c).1 ⊗ Int.ofNat 100000) (hom n c).2

/-- The response at `n / 10 ^ 10` for `n ≥ 0`. -/
def rp (n : ℤ) : ℤ :=
  bif le n (Int.ofNat 6392219986) then fl A₀.c n else
  bif le n (Int.ofNat 9016529960) then fl B₀.c (n ⊖ Int.ofNat 8000000000) else
  bif le n (Int.ofNat 11000000000) then fl C₀.c (n ⊖ Int.ofNat 10000000000) else
  bif le n (Int.ofNat 20000000000) then
    fl C₀.c (Int.ofNat 1000000000) ⊹ Int.ediv (Int.ofNat 13 ⊗ (n ⊖ Int.ofNat 11000000000)) (Int.ofNat 20) else
  fl C₀.c (Int.ofNat 1000000000) ⊹ Int.ofNat 5850000000

def resp (n : ℤ) : ℤ := bif nng n then rp n else Int.neg (rp (Int.neg n))

/-- The part of the cost without the two middle masses. -/
def base (f t VL : ℤ) : ℤ :=
  t ⊗ (Int.ofNat 240000000000 ⊗ VL ⊹ Int.ofNat 120004541943 ⊗ f ⊖
    Int.ofNat 28799939440760000000000) ⊹
  Int.ofNat 11999878881520000000000 ⊗ (Int.ofNat 80000000000 ⊹ t ⊖ f)

def side (j k RV LR : ℤ) : ℤ :=
  Int.ofNat 120004541943 ⊗ (j ⊗ j ⊹ k ⊗ k) ⊹ Int.ofNat 240000000000 ⊗ (j ⊗ RV ⊖ k ⊗ LR)

/-- A convex quadratic function is above `T`, from its values at the ends. -/
def quad (A B G T : ℤ) : Bool :=
  le T A && le T B && (le G (A ⊖ B) || le G (B ⊖ A) ||
    le ((G ⊹ A ⊖ B) ⊗ (G ⊹ A ⊖ B)) (Int.ofNat 4 ⊗ G ⊗ (A ⊖ T)))

/-- The least and the greatest mass. -/
def mm (i : Bool) (l r : ℤ) : ℤ := bif i then l ⊖ r else Int.ofNat 0
def MM (j : Bool) (v r : ℤ) : ℤ := bif j then Int.ofNat 40000000000 ⊖ r else Int.ofNat 40000000000 ⊹ v

/-- The corner test for all masses between the least and the greatest. -/
def edge (i j : Bool) (T v l r V L R : ℤ) : Bool :=
  (fun g m M u h RV LR => quad (g ⊹ side (u ⊹ m) (h ⊖ m) RV LR) (g ⊹ side (u ⊹ M) (h ⊖ M) RV LR)
      (Int.ofNat 240009083886 ⊗ ((M ⊖ m) ⊗ (M ⊖ m))) T)
    (base (Int.ofNat 40000000000 ⊹ v) (Int.ofNat 40000000000 ⊹ l) (V ⊹ L)) (mm i l r) (MM j v r)
    (r ⊖ v) (Int.ofNat 40000000000 ⊖ r) (R ⊖ V) (L ⊹ R)

/-- The corner test for the least mass and the remaining mass on the diagonal. -/
def diag (i j : Bool) (T v l r V L R : ℤ) : Bool :=
  (fun m M => (fun z => le T (base (Int.ofNat 40000000000 ⊹ v ⊖ z) (Int.ofNat 40000000000 ⊹ l ⊹ z)
      (V ⊹ L) ⊹ side (r ⊖ v ⊹ M) (Int.ofNat 40000000000 ⊖ r ⊖ m) (R ⊖ V) (L ⊹ R))) (M ⊖ m))
    (mm i l r) (MM j v r)

/-- The eight corners. -/
def corners (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool) (v v' l l' r r' V V' L L' R R' : ℤ) : Bool :=
  F v l r V L R && F v' l r V' L R && F v l' r V L' R && F v' l' r V' L' R &&
  F v l r' V L R' && F v' l r' V' L R' && F v l' r' V L' R' && F v' l' r' V' L' R'

/-- The required lower bound at the corners, for widths `a`, `b` and `c`. -/
def level (a b c : ℤ) : ℤ := Int.ofNat 26400000000000000000000000 ⊹
  Int.ofNat 1200000000000 ⊗ (a ⊗ a ⊹ b ⊗ b ⊹ c ⊗ c)

/-- The response changes by at most `2.51` times the width. -/
def rise (v v' V V' : ℤ) : Bool :=
  le V V' && le (Int.ofNat 100 ⊗ (V' ⊖ V)) (Int.ofNat 251 ⊗ (v' ⊖ v))

/-- No point of the box is admissible. -/
def void (i j : Bool) (v v' l l' r r' : ℤ) : Bool :=
  !le v l' || (bif i then !le r l' else !le l r') ||
    (bif j then !nng (v' ⊹ r') else nng (v ⊹ r) && !le (v ⊹ r) (Int.ofNat 0)) ||
    !le (l ⊖ r') (Int.ofNat 40000000000 ⊹ v') || !le (l ⊖ r') (Int.ofNat 40000000000 ⊖ r)

/-- The box lies in a region with its own proof. -/
def chart (i d : Bool) (v v' l l' r r' V' R' : ℤ) : Bool :=
  bif d then
    le (Int.ofNat 0) (v ⊹ Int.ofNat 40000000) && le v' (Int.ofNat 40000000) &&
    le (Int.ofNat 0) (l ⊹ Int.ofNat 40000000) && le l' (Int.ofNat 40000000) &&
    le (Int.ofNat 0) (r ⊹ Int.ofNat 40000000) && le r' (Int.ofNat 40000000)
  else
    nng v && le v' (Int.ofNat 1800000000) && le (Int.ofNat 6500000000) l &&
      le l' (Int.ofNat 8000000000) && le (Int.ofNat 8400000000) r && le r' (Int.ofNat 12000000000) ||
    le (Int.ofNat 7500000000) l && le l' (Int.ofNat 11000000000) && le (Int.ofNat 8000000000) r &&
      le r' (Int.ofNat 11000000000) &&
      (nng (v ⊹ Int.ofNat 11000000000) && le v' (Int.ofNat 0) ||
        nng v && le v' (Int.ofNat 500000000) && le (Int.ofNat 9900000000) r &&
          le r' (Int.ofNat 10200000000)) &&
      (i || le ((bif le v' (Int.ofNat 0) then Int.ofNat 50 else Int.ofNat 51) ⊗ v' ⊹
        Int.ofNat 100 ⊗ (V' ⊹ R') ⊹
          (bif le (Int.ofNat 9030000000) l then Int.ofNat 284 else Int.ofNat 490) ⊗ r')
        (Int.ofNat 4999900000000))

/-- All tests at the corners of a box. -/
def leaf (i j d : Bool) (v v' l l' r r' V V' L L' R R' : ℤ) : Bool :=
  corners ((bif d then diag i j else edge i j) (level (v' ⊖ v) (l' ⊖ l) (r' ⊖ r)))
    v v' l l' r r' V V' L L' R R' && rise v v' V V' && rise l l' L L' && rise r r' R R'

def mid (a b : ℤ) : ℤ := Int.ediv (a ⊹ b) (Int.ofNat 2)

/-- Bisection along the longest side, at most `n` times in a row. -/
def cover (i j d : Bool) (n : ℕ) : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool :=
  Nat.rec (fun _ _ _ _ _ _ _ _ _ _ _ _ => false)
    (fun _ ih v v' l l' r r' V V' L L' R R' =>
      void i j v v' l l' r r' || (chart i d v v' l l' r r' V' R' ||
      (leaf i j d v v' l l' r r' V V' L L' R R' ||
        bif le (v' ⊖ v) (r' ⊖ r) && le (l' ⊖ l) (r' ⊖ r) then
          (fun m => (fun W => ih v v' l l' r m V V' L L' R W && ih v v' l l' m r' V V' L L' W R')
            (resp m)) (mid r r')
        else bif le (v' ⊖ v) (l' ⊖ l) then
          (fun m => (fun W => ih v v' l m r r' V V' L W R R' && ih v v' m l' r r' V V' W L' R R')
            (resp m)) (mid l l')
        else
          (fun m => (fun W => ih v m l l' r r' V W L L' R R' && ih m v' l l' r r' W V' L L' R R')
            (resp m)) (mid v v')))) n

/-- The ends of the initial intervals. -/
def ends : ℕ → ℤ
  | 0 => -40000000000
  | 1 => -20000000000
  | 2 => -11000000000
  | 3 => -9016529960
  | 4 => -8400000000
  | 5 => -6392219986
  | 6 => 0
  | 7 => 6392219986
  | 8 => 8400000000
  | 9 => 9016529960
  | 10 => 11000000000
  | 11 => 20000000000
  | _ => 40000000000

/-- All boxes for one interval of `v`. -/
def slab (i j d : Bool) (a : ℕ) : Bool :=
  (List.range 12).all fun b => (List.range 12).all fun c =>
    cover i j d 60 (ends a) (ends (a + 1)) (ends b) (ends (b + 1)) (ends c) (ends (c + 1))
      (resp (ends a)) (resp (ends (a + 1))) (resp (ends b)) (resp (ends (b + 1)))
      (resp (ends c)) (resp (ends (c + 1)))

end Three.Cert
