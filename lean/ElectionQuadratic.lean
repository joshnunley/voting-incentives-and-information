import Freeze

noncomputable section
namespace Three
open Region

theorem abs_sq {x h : ℝ} (hx : |x| ≤ h) : x^2 ≤ h^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem neg_quarter {z h : ℝ} (hz : |z| ≤ h) : |-(z/4)| ≤ h/4 := by
  rw [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact div_le_div_of_nonneg_right hz (by norm_num)

theorem remainder {u a z h B : ℝ} (ha : Band 0 B a) (hz : |z| ≤ h)
    (hu : u ≤ 6*z^2) : a*u ≤ B*(6*h^2) :=
  mul_le_mul_of_nonneg_left hu ha.lo |>.trans
    (mul_le_mul ha.hi (mul_le_mul_of_nonneg_left (abs_sq hz) (by norm_num))
      (by positivity) (ha.lo.trans ha.hi))

theorem reflect {S L T h : ℝ}
    (ht : 0 ≤ T) (ha : S ≤ L + 50*h^2) (hb : T ≤ -(L/4)+50*(h/4)^2) :
    S ≤ 64*h^2 := by
  linarith only [ht,ha,hb,sq_nonneg h]

theorem reflectD {S L T h : ℝ}
    (ht : 0 ≤ T) (ha : S ≤ L + 20.1*h^2) (hb : T ≤ -(L/4)+20.1*(h/4)^2) :
    S ≤ 26*h^2 := by
  linarith only [ht,ha,hb,sq_nonneg h]

def dLin (e : ℝ) (H : ℝ → ℝ) (x y s : ℝ) :=
  2*y - 9 + e*(y/2-2/3) + 4*H y + x*c e + (4*y+x-4)*s

theorem moveD {e x y z h s : ℝ} {H : ℝ → ℝ}
    (he : Regime e) (hs : |s| ≤ 4) (hz : |z| ≤ h)
    (ha : Band 0 0.5 (4*(y+z)+x-4))
    (hu : H (y+z) ≤ H y + s*z + 6*z^2) :
    Dgap e H x (y+z) ≤ Dgap e H x y + dLin e H x y s*z + 20.1*h^2 := by
  have hi : Dgap e H x (y+z) = Dgap e H x y + dLin e H x y s*z +
      (2*c e + 4*s)*z^2 + (4*(y+z)+x-4)*(H (y+z)-(H y+s*z)) := by
    unfold Dgap beta slope dLin c
    ring
  rw [hi]
  have hf := remainder ha hz (sub_le_iff_le_add'.mpr hu)
  have hp := mul_le_mul_of_nonneg_right (show 2*c e+4*s ≤ 17.1 by
    linarith only [he.bounds.2,(abs_le.mp hs).2]) (sq_nonneg z)
  linarith only [hf,hp,abs_sq hz,sq_nonneg h]

def jLin (e : ℝ) (H : ℝ → ℝ) (x v l s t z w : ℝ) :=
  (-3 + v - x + l/2 + e*(l/8-x/4+v/4+5/6) + H v + (4+l-x+v)*s - H x)*z
    + (-5 + v/2 + e*(v/8+1/3) + H v + H l + (l+x)*t)*w

theorem moveJ {e x v l z w h s t : ℝ} {H : ℝ → ℝ}
    (he : Regime e) (hs : |s| ≤ 4) (ht : |t| ≤ 4) (hz : |z| ≤ h) (hw : |w| ≤ h)
    (ha : Band 0 4 (4+(l+w)-x+(v+z))) (hb : Band 0 2 (l+w+x))
    (hu : H (v+z) ≤ H v + s*z + 6*z^2) (hv : H (l+w) ≤ H l + t*w + 6*w^2) :
    Jgap e H x (v+z) (l+w) ≤ Jgap e H x v l + jLin e H x v l s t z w + 50*h^2 := by
  have hi : Jgap e H x (v+z) (l+w) = Jgap e H x v l + jLin e H x v l s t z w
      + (c e+s)*(z^2+z*w) + t*w^2 + (4+(l+w)-x+(v+z))*(H (v+z)-(H v+s*z))
      + (l+w+x)*(H (l+w)-(H l+t*w)) := by
    unfold Jgap K E jLin c
    ring
  rw [hi]
  have hf := remainder ha hz (sub_le_iff_le_add'.mpr hu)
  have hg := remainder hb hw (sub_le_iff_le_add'.mpr hv)
  have hu' : |c e+s| ≤ 5 := by
    rw [abs_le]
    constructor <;> linarith only [he.bounds.1,he.bounds.2,(abs_le.mp hs).1,(abs_le.mp hs).2]
  have hw' : |z*w| ≤ h^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hz hw (abs_nonneg _) ((abs_nonneg _).trans hz)
  have hz' : |z^2+z*w| ≤ 2*h^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sq_nonneg _),two_mul]
    exact add_le_add (abs_sq hz) hw'
  have hp : (c e+s)*(z^2+z*w) ≤ 5*(2*h^2) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hu' hz' (abs_nonneg _) (by norm_num)
  have hq := mul_le_mul_of_nonneg_right (abs_le.mp ht).2 (sq_nonneg w)
  linarith only [hf,hg,hp,hq,abs_sq hw]

end Three
#print axioms Three.moveD
#print axioms Three.moveJ
