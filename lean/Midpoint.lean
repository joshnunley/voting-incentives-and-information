import Optimizer
import Freeze

/-! Second differences at pairs of contacts. No derivatives of the
fixed point, smooth-choice theorem, or uniqueness of minimizers. -/
noncomputable section
namespace Three.Bellman
open Region

def mid (x y : ℝ) := (x+y)/2
def diff (H : ℝ → ℝ) (x y : ℝ) := H x + H y - 2*H (mid x y)

def low : Region → ℝ
  | one => 1.3
  | two => 2
  | three => 2.2
  | four => 1.05

def high : Region → ℝ
  | one => 1.45
  | two => 2.3
  | three => 2.5
  | four => 1.4

def curve : Region → ℝ
  | one => 0.1875
  | two => 0.3
  | _ => 0

def Slopes (H : ℝ → ℝ) := ∀ i, rate H (left i) (right i) (low i) (high i)
def Defect (H : ℝ → ℝ) (M : ℝ) := ∀ i x y, cell i x → cell i y →
  curve i*(x-y)^2 - width i*M ≤ diff H x y

variable {i : Region} {x y x' y' v l v' l' e M : ℝ} {H : ℝ → ℝ}

theorem midpoint_mem (hx : cell i x) (hy : cell i y) : cell i (mid x y) := by
  unfold mid
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem secant {a b L U : ℝ} (hs : rate H a b L U) (h : L ≤ U)
    (hx : Band a b x) (hy : Band a b y) :
    ∃ u, Band L U u ∧ H x - H y = u*(x-y) := by
  rcases lt_trichotomy x y with h₁|h₁|h₁
  · have ht := hs _ _ hx hy h₁.le
    have hp := sub_pos.mpr h₁
    refine ⟨(H y-H x)/(y-x),⟨(le_div_iff₀ hp).mpr ht.1,(div_le_iff₀ hp).mpr ht.2⟩,?_⟩
    rw [show x-y = -(y-x) by ring,mul_neg,div_mul_cancel₀ _ hp.ne']
    ring
  · exact ⟨L,⟨le_rfl,h⟩,by rw [h₁]; ring⟩
  have ht := hs _ _ hy hx h₁.le
  have hp := sub_pos.mpr h₁
  exact ⟨(H x-H y)/(x-y),⟨(le_div_iff₀ hp).mpr ht.1,(div_le_iff₀ hp).mpr ht.2⟩,
    (div_mul_cancel₀ _ hp.ne').symm⟩

theorem Slopes.atPair (hs : Slopes H) (hx : cell i x) (hy : cell i y) :
    ∃ u, Band (low i) (high i) u ∧ H x-H y = u*(x-y) :=
  secant (hs i) (by cases i <;> norm_num [low,high]) hx hy

def dQuad (C s t X Y : ℝ) :=
  (C+s)*X^2 + (2*C+4*t)*Y^2 + (C+t)*X*Y

def jQuad (C s u t X V L : ℝ) :=
  (C+u)*V^2 + t*L^2 + (2*C+2*s)*X^2 + (C+u)*V*L -
    (2*C+u+s)*V*X + t*L*X

theorem d_mid (e : ℝ) {s t : ℝ} (hs : H x-H x'=s*(x-x')) (ht : H y-H y'=t*(y-y')) :
    2*(Dgap e H x y + Dgap e H x' y' - 2*Dgap e H (mid x x') (mid y y')) =
    dQuad (c e) s t (x-x') (y-y') + 2*(4*mid y y'+mid x x'-4)*diff H y y' -
      2*(4-mid x x')*diff H x x' := by
  have ha := congrArg (fun z => (x-x')*z) hs
  have hb := congrArg (fun z => (4*(y-y')+(x-x'))*z) ht
  unfold Dgap dQuad beta slope diff mid c
  linarith only [ha,hb]

theorem j_mid (e : ℝ) {s u t : ℝ} (hs : H x-H x'=s*(x-x'))
    (hu : H v-H v'=u*(v-v')) (ht : H l-H l'=t*(l-l')) :
    2*(Jgap e H x v l + Jgap e H x' v' l' - 2*Jgap e H (mid x x') (mid v v') (mid l l')) =
    jQuad (c e) s u t (x-x') (v-v') (l-l') +
      2*(4+mid l l'-mid x x'+mid v v')*diff H v v' + 2*(mid l l'+mid x x')*diff H l l' -
      2*(4+mid v v'-2*mid x x')*diff H x x' := by
  have ha := congrArg (fun z => (2*(x-x')-(v-v'))*z) hs
  have hb := congrArg (fun z => ((l-l')-(x-x')+(v-v'))*z) hu
  have hc := congrArg (fun z => ((l-l')+(x-x'))*z) ht
  unfold Jgap jQuad K E diff mid c
  linarith only [ha,hb,hc]

theorem crossTerm {z A : ℝ} (hz : Band 0 A z) (X Y : ℝ) :
    |z*X*Y| ≤ A*(X^2+Y^2)/2 := by
  rw [mul_assoc,abs_mul,abs_of_nonneg hz.1]
  have h : |X*Y| ≤ (X^2+Y^2)/2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (X+Y),sq_nonneg (X-Y)]
  exact (mul_le_mul hz.2 h (abs_nonneg _) (hz.1.trans hz.2)).trans_eq (by ring)

theorem c_bounds (he : Regime e) : Band 0.5 0.51 (c e) :=
  ⟨by unfold c; linarith only [he.1],he.bounds.2⟩

theorem d_square (he : Regime e) (hi : i ≠ four) (hx : cell i x) {s t : ℝ}
    (hs : Band (low i) (high i) s) (ht : Band (low (child i)) (high (child i)) t)
    (X Y : ℝ) : 2*(4-x)*curve i*X^2 ≤ dQuad (c e) s t X Y := by
  have hc := c_bounds he
  have h₁ := mul_le_mul_of_nonneg_right (add_le_add hc.1 hs.1) (sq_nonneg X)
  have h₂ := mul_le_mul_of_nonneg_right (show 1+4*low (child i) ≤ 2*c e+4*t by
    linarith only [hc.1,ht.1]) (sq_nonneg Y)
  have h₃ := mul_le_mul_of_nonneg_right hx.1 (sq_nonneg X)
  unfold dQuad
  cases i <;> simp only [left,low,high,child,curve] at hs ht h₁ h₂ h₃ ⊢
  · have hh := (abs_le.mp (crossTerm (show Band 0 1.91 (c e+t) from
      ⟨by linarith only [hc.1,ht.1],by linarith only [hc.2,ht.2]⟩) X (4*Y))).1
    linarith only [hh,h₁,h₂,h₃,sq_nonneg X,sq_nonneg Y]
  · have hh := (abs_le.mp (crossTerm (show Band 0 3.01 (c e+t) from
      ⟨by linarith only [hc.1,ht.1],by linarith only [hc.2,ht.2]⟩) X (4*Y))).1
    linarith only [hh,h₁,h₂,h₃,sq_nonneg X,sq_nonneg Y]
  · have hh := (abs_le.mp (crossTerm (show Band 0 3.01 (c e+t) from
      ⟨by linarith only [hc.1,ht.1],by linarith only [hc.2,ht.2]⟩) X (4*Y))).1
    linarith only [hh,h₁,h₂,h₃,sq_nonneg X,sq_nonneg Y]
  contradiction

theorem j_square (he : Regime e) (hx : cell four x) (hv : cell one v) (hl : cell two l)
    {s u t : ℝ} (hs : Band 1.05 1.4 s) (hu : Band 1.3 1.45 u) (ht : Band 2 2.3 t)
    (X V L : ℝ) :
    0 ≤ jQuad (c e) s u t X V L + 2*(4+l-x+v)*curve one*V^2 + 2*(l+x)*curve two*L^2 := by
  have hc := c_bounds he
  simp only [cell,left,right] at hx hv hl
  have h₁ := mul_le_mul_of_nonneg_right (show 3.195 ≤ c e+u+2*(4+l-x+v)*0.1875 by
    linarith only [hc.1,hu.1,hl.1,hx.2,hv.1]) (sq_nonneg V)
  have h₂ := mul_le_mul_of_nonneg_right (show 3.008 ≤ t+2*(l+x)*0.3 by
    linarith only [ht.1,hl.1,hx.1]) (sq_nonneg L)
  have h₃ := mul_le_mul_of_nonneg_right (show 3.1 ≤ 2*c e+2*s by
    linarith only [hc.1,hs.1]) (sq_nonneg X)
  have h₄ := (abs_le.mp (crossTerm (show Band 0 1.96 (c e+u) from
    ⟨by linarith only [hc.1,hu.1],by linarith only [hc.2,hu.2]⟩) V L)).1
  have h₅ := (abs_le.mp (crossTerm (show Band 0 3.87 (2*c e+u+s) from
    ⟨by linarith only [hc.1,hu.1,hs.1],by linarith only [hc.2,hu.2,hs.2]⟩) V X)).2
  have h₆ := (abs_le.mp (crossTerm (show Band 0 2.3 t from
    ⟨by linarith only [ht.1],ht.2⟩) L X)).1
  simp only [jQuad,curve]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg X,sq_nonneg V,sq_nonneg L]

end Three.Bellman
#print axioms Three.Bellman.j_square
#print axioms Three.Bellman.d_square
