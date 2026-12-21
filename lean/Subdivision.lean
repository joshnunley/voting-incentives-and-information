import Tie
import Left

/-! The external box predicates below mention the polynomial guide and
arithmetic on real boxes. They have no reference to an unknown fixed point. -/
noncomputable section
namespace Three.Bellman
open Cover

def proxy (P : ℝ → ℝ) (x : ℝ) :=
  let y := |x|
  let t := P (min y 1.1) + 0.65*max 0 (min y 2-1.1)
  if x < 0 then -t else t

def chord (P : ℝ → ℝ) (v w V : ℝ) :=
  |V-proxy P v| ≤ 1/10^8 + 2.5*w^2/8

/-- At the desired point the mass coordinates agree exactly, the three
response coordinates are the chords of the rounded guide. -/
def Regular (P : ℝ → ℝ) (e v l r b z : ℝ) :=
  ∃ a d g p x y t, Box e a d g p ∧ unit x ∧ unit y ∧ unit t ∧
    ∃ V L R, p x y t = raw v l r b z V L R ∧
      chord P v a V ∧ chord P l d L ∧ chord P r g R

def Guard (P : ℝ → ℝ) (v l r : ℝ) :=
  ∃ V R X Y a L : ℝ, v ≤ V ∧ r ≤ R ∧ proxy P V ≤ X + 1/10^8 ∧ proxy P R ≤ Y + 1/10^8 ∧
    ((a = 0.5 ∧ V ≤ 0) ∨ (a = 0.51 ∧ 0 ≤ V)) ∧
    (L = 2.45 ∨ (L = 1.42 ∧ 0.903 ≤ l)) ∧
    a*V+X+Y-5+2*R*L+0.0001 ≤ 0

def Subdivision (P : ℝ → ℝ) :=
  ∀ e, insideRange e → ∀ v l r, -4 ≤ v → v ≤ l → l ≤ 4 → -4 ≤ r → r ≤ 4 →
    let m := max 0 (l-r)
    let M := min (4+v) (4-r)
    m ≤ M →
    (∀ b, m ≤ b → b ≤ M →
      (Band 0 0.18 v ∧ Band 0.65 0.8 l ∧ Band 0.84 1.2 r) ∨
      (Diagonal v l r ∧ (r ≤ l ∨ Guard P v l r)) ∨ Regular P e v l r b 0) ∧
    ((|v| ≤ 0.004 ∧ |l| ≤ 0.004 ∧ |r| ≤ 0.004) ∨ Regular P e v l r m (M-m))

variable {P : ℝ → ℝ} {e v l r b z w V : ℝ}

theorem Guide.extension (g : Guide P) (h : Zero e) (v : ℝ) :
    |proxy P v - rule e v| ≤ 1/10^8 := by
  have hb := g.close h.1 (show Domain (min |v| 1.1) from
    ⟨le_min (abs_nonneg _) (by norm_num),min_le_right _ _⟩)
  simp only [proxy,rule,parent]
  split_ifs with hv
  · rw [abs_of_neg hv] at hb ⊢
    rw [abs_le] at hb ⊢
    constructor <;> linarith only [hb.1,hb.2]
  rw [abs_of_nonneg (not_lt.mp hv)] at hb ⊢
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb.1,hb.2]

theorem chord.transfer (hc : chord P v w V) (g : Guide P) (h : Zero e) :
    |V-rule e v| ≤ Cover.error w := by
  unfold chord at hc
  unfold Cover.error
  linarith only [abs_sub_le V (proxy P v) (rule e v),hc,g.extension h v]

theorem Guard.transfer (hc : Guard P v l r) (g : Guide P) (h : Zero e) :
    SlopeCheck (rule e) v l r := by
  obtain ⟨V,R,X,Y,a,L,hv,hr,h₁,h₂,ha,hL,hc⟩ := hc
  exact ⟨V,R,X,Y,a,L,hv,hr,by linarith only [h₁,(abs_le.mp (g.extension h V)).1],
    by linarith only [h₂,(abs_le.mp (g.extension h R)).1],ha,hL,hc⟩

theorem Regular.transfer (hc : Regular P e v l r b z) (g : Guide P) (h : Zero e)
    (hv : -4 ≤ v) (hvl : v ≤ l) (hl : l ≤ 4) (hr : -4 ≤ r) (hr' : r ≤ 4)
    (hb : max 0 (l-r) ≤ b) (hz : 0 ≤ z) (hm : b+z ≤ min (4+v) (4-r)) :
    0 ≤ cost e (rule e) v l r b z := by
  obtain ⟨a,d,g',p,x,y,t,hp,hx,hy,ht,V,L,R,he,h₁,h₂,h₃⟩ := hc
  rw [cost_eq]
  apply hp.transfer (bracket_regime h.1) hx hy ht
  rw [he]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,h₁.transfer g h,h₂.transfer g h,h₃.transfer g h⟩
  all_goals
    simp only [raw,abs_le]
    constructor <;> linarith only [hv,hvl,hl,hr,hr',hz,(max_le_iff.mp hb).1,
      (max_le_iff.mp hb).2,(le_min_iff.mp hm).1,(le_min_iff.mp hm).2]

theorem Tests.edges (p : Tests P) (hc : Subdivision P) (h : Zero e) : EdgeTests e (rule e) := by
  intro v l r hv hvl hl hr hr' lo hi hm
  obtain ⟨h₁,h₂⟩ := hc e h.1 v l r hv hvl hl hr hr' hm
  have ht := p.chart h
  constructor
  · intro b hb hb'
    rcases h₁ b hb hb' with ⟨ha,hb₁,hc₁⟩|⟨hd,hs⟩|hg
    · exact ht.second_wide ha hb₁ hc₁ (max_le_iff.mp hb).1
    · have hu := h.1.2
      unfold center radius at hu
      exact ht.diagonal (by linarith only [hu]) hd hb (hs.imp_right fun hw => hw.transfer p.toGuide h)
    exact hg.transfer p.toGuide h hv hvl hl hr hr' hb le_rfl (by rw [add_zero]; exact hb')
  rcases h₂ with ⟨h₃,h₄,h₅⟩|hg
  · exact ht.tie h₃ h₄ h₅
  exact hg.transfer p.toGuide h hv hvl hl hr hr' le_rfl (sub_nonneg.mpr hm) (by linarith)

end Three.Bellman
#print axioms Three.Bellman.Tests.edges
