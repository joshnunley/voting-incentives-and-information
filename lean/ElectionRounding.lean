import ElectionQuadratic
noncomputable section
namespace Three
open Region

variable {H : ℝ → ℝ} {e x y h v l : ℝ} {i : Region} {grid : ℝ → Prop}

structure Mesh (h : ℝ) (grid : ℝ → Prop) : Prop where
  nonneg : 0 ≤ h
  fine : h ≤ 0.001
  nearest : ∀ u : ℝ, Band 0 1.02 u → ∃ z, |z| ≤ h ∧ grid (u+z)

theorem small_shift {z : ℝ} (hf : h ≤ 0.001) (hz : |z| ≤ h) :
    |-(z/4)| ≤ 0.001 :=
  (neg_quarter hz).trans (by linarith only [hf])

theorem dCoeff (hi : i ≠ four) (hx : cell i x) (hy : cell (child i) y) :
    Band 0 0.5 (4*y+x-4) := by
  cases i <;> first | contradiction | (
    simp only [cell,left,right,child] at hx hy
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2])

theorem jCoeff (hx : cell four x) (hv : cell one v) (hl : cell two l) :
    Band 0 4 (4+l-x+v) ∧ Band 0 2 (l+x) := by
  simp only [cell,left,right] at hx hv hl
  constructor <;> constructor <;> linarith only [hx.1,hx.2,hv.1,hv.2,hl.1,hl.2]

theorem LocalData.approxD (p : LocalData e H) (m : Mesh h grid)
    {a b : ℝ} (hy : inner a b y) (ht : Dgap e H x y = 0)
    (hc : ∀ u, Band a b u → cell i u)
    (hp : ∀ u, Band a b u → Band 0 0.5 (4*u+x-4))
    (hlow : ∀ u, Band a b u → 0 ≤ Dgap e H x u) :
    ∃ u, grid u ∧ Band a b u ∧ Dgap e H x u ≤ 26*h^2 := by
  obtain ⟨s,hs,hu⟩ := p.support (hc y hy.center)
  obtain ⟨z,hz,hg⟩ := m.nearest y (hc y hy.center).range
  have h₁ := hy.move (hz.trans m.fine)
  have h₂ := hy.move (small_shift m.fine hz)
  refine ⟨_,hg,h₁,?_⟩
  have h₃ := moveD p.param hs hz (hp _ h₁) (hu _ (hc _ h₁))
  have h₄ := moveD p.param hs (neg_quarter hz) (hp _ h₂) (hu _ (hc _ h₂))
  rw [ht,zero_add] at h₃ h₄
  apply reflectD (hlow _ h₂) h₃
  linarith only [h₄]

theorem LocalData.roundD (p : LocalData e H) (m : Mesh h grid)
    (hi : i ≠ four) (hx : cell i x) :
    ∃ y, grid y ∧ cell (child i) y ∧ Dgap e H x y ≤ 26*h^2 := by
  obtain ⟨u,hu,ht⟩ := p.d_touch i hi x hx
  exact p.approxD (i:=child i) m hu ht (fun _ h => h)
    (fun _ h => dCoeff hi hx h) (p.d_lower i hi x hx)

theorem LocalData.roundZero (p : LocalData e H) (m : Mesh h grid) :
    ∃ y, grid y ∧ Band 1 1.01 y ∧ beta e H y ≤ 26*h^2 := by
  obtain ⟨u,hu,ht⟩ := p.critical
  have he (y : ℝ) : Dgap e H 0 y = beta e H y := by simp [Dgap,p.zero]
  obtain ⟨y,hg,hy,hz⟩ := p.approxD (i:=four) m hu ((he u).trans ht)
    (fun _ h => ⟨by simp only [left]; linarith only [h.1],by simp only [right]; linarith only [h.2]⟩)
    (fun _ h => by constructor <;> linarith only [h.1,h.2])
    (fun t h => by rw [he]; exact p.nonneg t h)
  exact ⟨_,hg,hy,by rwa [he] at hz⟩

theorem LocalData.roundJ (p : LocalData e H) (m : Mesh h grid) (hx : cell four x) :
    ∃ v l, grid v ∧ grid l ∧ cell one v ∧ cell two l ∧ Jgap e H x v l ≤ 64*h^2 := by
  obtain ⟨v,l,hv,hl,ht⟩ := p.j_touch x hx
  have hv₀ : cell one v := inner.center hv
  have hl₀ : cell two l := inner.center hl
  obtain ⟨s,hs,hu⟩ := p.support hv₀
  obtain ⟨t,ht',hw⟩ := p.support hl₀
  obtain ⟨z,hz,hg⟩ := m.nearest v hv₀.range
  obtain ⟨w,hw',hi⟩ := m.nearest l hl₀.range
  have h₁ : cell one (v+z) := inner.move hv (hz.trans m.fine)
  have h₂ : cell two (l+w) := inner.move hl (hw'.trans m.fine)
  have h₃ : cell one (v+ -(z/4)) := inner.move hv (small_shift m.fine hz)
  have h₄ : cell two (l+ -(w/4)) := inner.move hl (small_shift m.fine hw')
  refine ⟨_,_,hg,hi,h₁,h₂,?_⟩
  have hd := jCoeff hx h₁ h₂
  have hd' := jCoeff hx h₃ h₄
  have ha := moveJ p.param hs ht' hz hw' hd.1 hd.2 (hu _ h₁) (hw _ h₂)
  have hb := moveJ p.param hs ht' (neg_quarter hz) (neg_quarter hw')
    hd'.1 hd'.2 (hu _ h₃) (hw _ h₄)
  rw [ht,zero_add] at ha hb
  apply reflect (p.j_lower x hx _ _ h₃ h₄) ha
  have he : jLin e H x v l s t (-(z/4)) (-(w/4)) =
      -(jLin e H x v l s t z w/4) := by unfold jLin; ring
  rwa [he] at hb

end Three
#print axioms Three.LocalData.roundD
#print axioms Three.LocalData.roundZero
#print axioms Three.LocalData.roundJ
