import Sides

noncomputable section
namespace Three.Bellman
open Region

variable {H : ℝ → ℝ} {e v l r b x y : ℝ}

def SlopeCheck (H : ℝ → ℝ) (v l r : ℝ) :=
  ∃ V R X Y a L : ℝ, v ≤ V ∧ r ≤ R ∧ H V ≤ X + 2/10^8 ∧ H R ≤ Y + 2/10^8 ∧
    ((a = 0.5 ∧ V ≤ 0) ∨ (a = 0.51 ∧ 0 ≤ V)) ∧
    (L = 2.45 ∨ (L = 1.42 ∧ 0.903 ≤ l)) ∧
    a*V+X+Y-5+2*R*L+0.0001 ≤ 0

theorem Chart.wide (p : Chart e H) (hx : 0.75 ≤ x) (hy : y ≤ 1.1) (hxy : x ≤ y) :
    H y-H x ≤ 2.45*(y-x) := by
  rcases le_total y 0.90 with h₁|h₁
  · exact (p.leftRate x y ⟨hx,hxy.trans h₁⟩ ⟨hx.trans hxy,h₁⟩ hxy).2
  rcases le_total 0.90 x with h₂|h₂
  · exact (p.rightRate x y ⟨h₂,hxy.trans hy⟩ ⟨h₁,hy⟩ hxy).2
  have h₃ := (p.leftRate x 0.90 ⟨hx,h₂⟩ ⟨by norm_num,le_rfl⟩ h₂).2
  have h₄ := (p.rightRate 0.90 y ⟨le_rfl,by norm_num⟩ ⟨h₁,hy⟩ h₁).2
  linarith only [h₃,h₄]

theorem Chart.left (p : Chart e H) (he : e ≤ 0.0002) (hv : v ≤ 0.05)
    (hl : 0.75 ≤ l) (hr : Band 0.8 1.1 r) (h : l ≤ r) (hb : 0 ≤ b)
    (hz : 0 ≤ Jgap e H r v r) (hs : SlopeCheck H v l r) :
    0 ≤ cost e H v l r b 0 := by
  apply le_trans _ (p.minimum (p.positive (by linarith only [hv]) (by linarith only [hl]) hr.1) le_rfl hb)
  simp [cost]
  obtain ⟨V,R,X,Y,a,L,hv',hr',hx,hy,ha,hL,hc⟩ := hs
  have h₁ : c e*v ≤ a*V := by
    apply (mul_le_mul_of_nonneg_left hv' p.param.bounds.1).trans
    rcases ha with ⟨rfl,hV⟩|⟨rfl,hV⟩
    · exact mul_le_mul_of_nonpos_right (c_bounds p.param).1 hV
    exact mul_le_mul_of_nonneg_right p.param.bounds.2 hV
  have h₂ : H r-H l ≤ L*(r-l) := by
    rcases hL with rfl | ⟨rfl,hm⟩
    · exact p.wide hl hr.2 h
    exact (p.tail l r ⟨hm,h.trans hr.2⟩ ⟨hm.trans h,hr.2⟩ h).2
  have hp : 0 ≤ L := by rcases hL with rfl|⟨rfl,_⟩ <;> norm_num
  have h₃ : c e*v+H v+H l-5+e/3+2*r*L ≤ 0 := by
    linarith only [h₁,p.resp.mono hv',p.resp.mono (h.trans hr'),hx,hy,hc,he,
      mul_le_mul_of_nonneg_right hr' hp]
  have h₄ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) h₃
  have h₅ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ r by linarith only [hr.1])
  unfold Jgap K E at hz ⊢
  unfold c at h₄
  linarith only [hz,h₄,h₅]

def Diagonal (v l r : ℝ) := Band 0.75 1.1 l ∧ Band 0.8 1.1 r ∧
  (Band (-1.1) 0 v ∨ (Band 0 0.05 v ∧ cell four r))

theorem Chart.diagonal (p : Chart e H) (he : e ≤ 0.0002) (hd : Diagonal v l r)
    (hb : max 0 (l-r) ≤ b) (hs : r ≤ l ∨ SlopeCheck H v l r) :
    0 ≤ cost e H v l r b 0 := by
  obtain ⟨hl,hr,hv⟩ := hd
  have hz : 0 ≤ Jgap e H r v r := by
    rcases hv with h|⟨h,h'⟩
    · simpa using p.first (-v) r ⟨by linarith only [h.2],by linarith only [h.1]⟩ hr
    exact p.opposite v r h h'
  have hv' : v ≤ 0.05 := hv.elim (fun h => by linarith only [h.2]) (fun h => h.1.2)
  rcases le_total r l with h|h
  · exact p.right hv' hr.1 hl.2 h (max_le_iff.mp hb).2 hz
  rcases hs with h'|h'
  · exact p.right hv' hr.1 hl.2 h' (max_le_iff.mp hb).2 hz
  exact p.left he hv' hl.1 hr h (max_le_iff.mp hb).1 hz h'

end Three.Bellman
#print axioms Three.Bellman.Chart.diagonal
