import ResponseFixedPoint
import VotingCosts

noncomputable section
namespace Three.Bellman
open Region
variable {x y v l e d : ℝ} {i : Region}

theorem domain (hx : cell i x) : Domain x :=
  ⟨hx.range.1,by linarith only [hx.range.2]⟩

theorem optimalD (e : ℝ) (hx : Domain x) (hy : Band 0.8 1.1 y) :
    0 ≤ Dgap e (solution e) x y := by
  rw [← dID e (solution e) hx]
  have hh := (limited (solved e)).upper e hx (a:=.D y) hy
  change update e (solution e) x ≤ _ at hh
  rw [solution_eq e hx] at hh
  exact mul_nonneg (sub_nonneg.mpr hh) (by linarith only [hx.2])

theorem optimalJ (e : ℝ) (hx : cell four x) (hv : cell one v) (hl : cell two l) :
    0 ≤ Jgap e (solution e) x v l := by
  rw [← jID e (solution e) (domain hx) hv.range.1]
  have hs : valid x (.J v l) := by
    simp only [cell,left,right] at hx hv hl
    exact ⟨by linarith only [hx.1],⟨by linarith only [hv.1],by linarith only [hv.2]⟩,
      ⟨by linarith only [hl.1],by linarith only [hl.2]⟩⟩
  have hh := (limited (solved e)).upper e (domain hx) hs
  change update e (solution e) x ≤ _ at hh
  rw [solution_eq e (domain hx)] at hh
  exact mul_nonneg (sub_nonneg.mpr hh) (by linarith only [hx.range.2,hv.range.1])

theorem child_domain (i : Region) (hy : cell (child i) y) : Band 0.8 1.1 y := by
  cases i <;> simp only [cell,child,left,right] at hy <;>
    constructor <;> linarith only [hy.1,hy.2]

/-- What the minimizer localization has to supply to determine the root. -/
structure Located (e : ℝ) : Prop where
  d_touch : ∀ i, i ≠ four → ∀ x, cell i x →
    ∃ y, inside (child i) y ∧ Dgap e (solution e) x y = 0
  j_touch : ∀ x, cell four x →
    ∃ v l, inside one v ∧ inside two l ∧ Jgap e (solution e) x v l = 0
  critical : ∃ y, inner 1 1.01 y ∧ Dgap e (solution e) 0 y = 0

theorem Located.localData (h : Located e) (he : Regime e)
    (hs : ∀ i x, cell i x → Band 0 2 (solution e x)) (hz : solution e 0 = 0) :
    LocalData e (solution e) := by
  have hc (y : ℝ) : Dgap e (solution e) 0 y = beta e (solution e) y := by
    simp [Dgap,hz]
  refine ⟨he,hz,hs,fun i _ _ hx _ hy => optimalD e (domain hx) (child_domain i hy),
    h.d_touch,fun _ hx _ _ hv hl => optimalJ e hx hv hl,h.j_touch,?_,?_⟩
  · obtain ⟨y,hy,ht⟩ := h.critical
    exact ⟨y,hy,by rwa [hc] at ht⟩
  intro y hy
  rw [← hc]
  exact optimalD e (show Domain 0 from ⟨le_rfl,by norm_num⟩) ⟨by linarith only [hy.1],by linarith only [hy.2]⟩

theorem paramD (e d x y : ℝ) (G H : ℝ → ℝ) :
    Dgap e G x y - Dgap d H x y + (4-x)*(G x-H x) =
      (4*y+x-4)*(G y-H y) + (e-d)*E (-x) y y := by
  unfold Dgap beta slope c E
  ring

theorem paramJ (e d x v l : ℝ) (G H : ℝ → ℝ) :
    Jgap e G x v l - Jgap d H x v l + (4+v-2*x)*(G x-H x) =
      (4+l-x+v)*(G v-H v) + (l+x)*(G l-H l) + (e-d)*E v l x := by
  unfold Jgap K
  ring

end Three.Bellman
#print axioms Three.Bellman.Located.localData
