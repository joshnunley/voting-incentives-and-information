import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Three

def c (e : ℝ) := 1/2 + e/8

def beta (e : ℝ) (H : ℝ → ℝ) (y : ℝ) :=
  (y-1)*(y-8) + e*(y^2/4 - 2*y/3 + 2) + (4*y-4)*H y

def slope (e : ℝ) (H : ℝ → ℝ) (y : ℝ) :=
  3 - 5*e/6 + c e * y + H y

def E (v l r : ℝ) :=
  l*v/8 + l/3 + r^2/4 - r*v/4 - r + v^2/8 + 5*v/6 + 2

def K (e v l r : ℝ) :=
  8 - 3*v - 5*l - 4*r + v^2/2 + r^2 - r*v + l*v/2 + e*E v l r

/-- The slack on the four-order face. U is 19 times the positional
coefficient, W is 19 times the target welfare fraction. -/
def F (U W : ℝ) (H : ℝ → ℝ) (v l r : ℝ) :=
  (19-U)*((4+l)+(r-v)+(4-r))/3 + U*((4+v)*(4+l)+(r-v)^2+(4-r)^2)/8
    - W*(4+l) + (4+l-r+v)*H v + (l+r)*H l - (4+v-2*r)*H r

def opt (e : ℝ) := (12-e/6)/19

def Dgap (e : ℝ) (H : ℝ → ℝ) (x y : ℝ) :=
  beta e H y + x*slope e H y + c e*x^2 - (4-x)*H x

def Jgap (e : ℝ) (H : ℝ → ℝ) (x v l : ℝ) :=
  K e v l x + (4+l-x+v)*H v + (l+x)*H l - (4+v-2*x)*H x

theorem decompose (U r₀ e : ℝ) (G : ℝ → ℝ) (v l r : ℝ) :
    F U (19*r₀) G v l r = Jgap e G r v l + (U-4-e)*(E v l r-(4+l)/6)
      - 19*(r₀-opt e)*(4+l) := by
  unfold F Jgap K E opt
  ring

theorem negative (e x y : ℝ) (H : ℝ → ℝ) (ho : H (-x) = -H x) :
    Jgap e H y (-x) y = Dgap e H x y := by
  unfold Dgap Jgap K E beta slope c
  rw [ho]
  ring

theorem positive (e x y : ℝ) (H : ℝ → ℝ) :
    Jgap e H y x y =
      beta e H y - x*slope e H y + c e*x^2 + (4+x)*H x := by
  unfold Jgap K E beta slope c
  ring

structure Regime (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  small : e ≤ 0.01

theorem Regime.bounds {e : ℝ} (he : Regime e) : 0 ≤ c e ∧ c e ≤ 0.51 := by
  unfold c
  constructor <;> linarith only [he.nonneg,he.small]

/-- A closed interval, including a buffer at a minimizing argument. -/
structure Band (a b x : ℝ) : Prop where
  lo : a ≤ x
  hi : x ≤ b

def inner (a b x : ℝ) := Band (a+0.001) (b-0.001) x

theorem inner.center {a b x : ℝ} (h : inner a b x) : Band a b x :=
  ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem inner.move {a b x z : ℝ} (h : inner a b x) (hz : |z| ≤ 0.001) :
    Band a b (x+z) :=
  ⟨by linarith only [h.1,(abs_le.mp hz).1],by linarith only [h.2,(abs_le.mp hz).2]⟩

inductive Region where
  | one | two | three | four
  deriving DecidableEq

open Region

def left : Region → ℝ
  | one => 0.05
  | two => 0.69
  | three => 0.84
  | four => 0.99

def right : Region → ℝ
  | one => 0.09
  | two => 0.76
  | three => 0.90
  | four => 1.02

def width : Region → ℝ
  | one => 0.16
  | two => 0.225
  | three => 1
  | four => 1

def cell (i : Region) := Band (left i) (right i)
def inside (i : Region) := inner (left i) (right i)
def child : Region → Region
  | one => four
  | _ => three

theorem width_lo (i : Region) : 0.16 ≤ width i := by cases i <;> norm_num [width]
theorem width_pos (i : Region) : 0 < width i := lt_of_lt_of_le (by norm_num) (width_lo i)

theorem cell.range {i : Region} {x : ℝ} (hx : cell i x) : Band 0 1.02 x := by
  cases i <;> simp only [cell,left,right] at hx <;>
    constructor <;> linarith only [hx.1,hx.2]

/-- Local data at the proposed root. The active sets are exactly the
restricted sets in the paper. No regularity is assumed of H. -/
structure LocalData (e : ℝ) (H : ℝ → ℝ) : Prop where
  param : Regime e
  zero : H 0 = 0
  small : ∀ i x, cell i x → Band 0 2 (H x)
  d_lower : ∀ i, i ≠ four → ∀ x, cell i x → ∀ y, cell (child i) y → 0 ≤ Dgap e H x y
  d_touch : ∀ i, i ≠ four → ∀ x, cell i x →
    ∃ y, inside (child i) y ∧ Dgap e H x y = 0
  j_lower : ∀ x, cell four x → ∀ v l, cell one v → cell two l → 0 ≤ Jgap e H x v l
  j_touch : ∀ x, cell four x →
    ∃ v l, inside one v ∧ inside two l ∧ Jgap e H x v l = 0
  critical : ∃ y, inner 1 1.01 y ∧ beta e H y = 0
  nonneg : ∀ y, Band 1 1.01 y → 0 ≤ beta e H y

end Three
#print axioms Three.decompose
#print axioms Three.negative
