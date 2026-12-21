import ElectionData

noncomputable section
namespace Three
open Region

/-- A bound from above at every point of a single active interval. -/
def Support (H : ℝ → ℝ) (i : Region) (x : ℝ) :=
  ∃ s : ℝ, |s| ≤ 4 ∧ ∀ z : ℝ, cell i (x+z) → H (x+z) ≤ H x + s*z + 6*z^2

theorem quotient_support {D m k p x y s z : ℝ}
    (hd : 1.8 ≤ D-m*z) (hm : k+m*s ≤ 10)
    (hs : s*D = p+m*x) (h : (D-m*z)*y ≤ D*x + p*z + k*z^2) :
    y ≤ x + s*z + 6*z^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < D-m*z by linarith only [hd])
  have hu := mul_le_mul_of_nonneg_right
    (show k+m*s ≤ 6*(D-m*z) by linarith only [hm,hd]) (sq_nonneg z)
  linarith only [h,hu,congrArg (fun t => t*z) hs]

theorem d_expand (e x y z : ℝ) (H : ℝ → ℝ) :
    Dgap e H (x+z) y = Dgap e H x y + (4-x)*H x
      + (slope e H y+2*c e*x)*z + c e*z^2 - (4-x-1*z)*H (x+z) := by
  unfold Dgap
  ring

def jp (e : ℝ) (H : ℝ → ℝ) (x v l : ℝ) :=
  2*x - 4 - v + e*(x/2-v/4-1) - H v + H l

theorem j_expand (e x v l z : ℝ) (H : ℝ → ℝ) :
    Jgap e H (x+z) v l = Jgap e H x v l + (4+v-2*x)*H x
      + jp e H x v l*z + (2*c e)*z^2 - (4+v-2*x-2*z)*H (x+z) := by
  unfold Jgap K E jp c
  ring

variable {e x : ℝ} {H : ℝ → ℝ} {i : Region}

theorem LocalData.fromD (p : LocalData e H) (hi : i ≠ four) (hx : cell i x) :
    Support H i x := by
  obtain ⟨y,hy,he⟩ := p.d_touch i hi x hx
  have hy' : cell (child i) y := inner.center hy
  have hd : 0 < 4-x := by linarith only [hx.range.2]
  let s := (slope e H y+2*c e*x + 1*H x)/(4-x)
  have hs : |s| ≤ 4 := by
    have h₁ := p.small i x hx
    have h₂ := p.small _ y hy'
    have hb (u) (hu : Band 0 1.02 u) : Band 0 1 (c e*u) :=
      ⟨mul_nonneg p.param.bounds.1 hu.1,by
        have hh := mul_le_mul p.param.bounds.2 hu.2 hu.1 (by norm_num)
        linarith only [hh]⟩
    dsimp [s,slope]
    rw [abs_le,le_div_iff₀ hd,div_le_iff₀ hd]
    constructor <;> linarith only [hx.range.1,hx.range.2,h₁.1,h₁.2,h₂.1,h₂.2,
      (hb x hx.range).1,(hb x hx.range).2,(hb y hy'.range).1,(hb y hy'.range).2,
      p.param.nonneg,p.param.small]
  refine ⟨s,hs,?_⟩
  intro z hz
  apply quotient_support (D:=4-x) (m:=1) (k:=c e) (p:=slope e H y+2*c e*x)
  · linarith only [hz.range.2]
  · linarith only [p.param.bounds.2,(abs_le.mp hs).2]
  · exact div_mul_cancel₀ _ hd.ne'
  have h := p.d_lower i hi (x+z) hz y hy'
  rw [d_expand,he,zero_add] at h
  exact sub_nonneg.mp h

theorem LocalData.fromJ (p : LocalData e H) (hx : cell four x) :
    Support H four x := by
  obtain ⟨v,l,hv,hl,he⟩ := p.j_touch x hx
  have hv' : cell one v := inner.center hv
  have hl' : cell two l := inner.center hl
  have hd : 1.8 ≤ 4+v-2*x := by linarith only [hx.range.2,hv'.range.1]
  have hd' : 0 < 4+v-2*x := by linarith only [hd]
  let s := (jp e H x v l + 2*H x)/(4+v-2*x)
  have hs : |s| ≤ 4 := by
    have h₁ := p.small four x hx
    have h₂ := p.small one v hv'
    have h₃ := p.small two l hl'
    have h₄ := mul_le_mul_of_nonneg_left (show x/2-v/4-1 ≤ 0 by
      linarith only [hx.range.2,hv'.range.1]) p.param.nonneg
    have h₅ := mul_le_mul_of_nonneg_left (show -2 ≤ x/2-v/4-1 by
      linarith only [hx.range.1,hv'.range.2]) p.param.nonneg
    simp only [cell,left,right] at hv' hx
    dsimp [s,jp]
    rw [abs_le,le_div_iff₀ hd',div_le_iff₀ hd']
    constructor <;> linarith only [hd,hx.1,hx.2,hv'.1,hv'.2,h₁.1,h₁.2,h₂.1,h₂.2,
      h₃.1,h₃.2,h₄,h₅,p.param.small]
  refine ⟨s,hs,?_⟩
  intro z hz
  apply quotient_support (D:=4+v-2*x) (m:=2) (k:=2*c e) (p:=jp e H x v l)
  · linarith only [hz.range.2,hv'.range.1]
  · linarith only [p.param.bounds.2,(abs_le.mp hs).2]
  · exact div_mul_cancel₀ _ hd'.ne'
  have h := p.j_lower (x+z) hz v l hv' hl'
  rw [j_expand,he,zero_add] at h
  exact sub_nonneg.mp h

theorem LocalData.support (p : LocalData e H) (hx : cell i x) : Support H i x := by
  by_cases h : i = four
  · subst i
    exact p.fromJ hx
  exact p.fromD h hx

end Three
#print axioms Three.LocalData.support
