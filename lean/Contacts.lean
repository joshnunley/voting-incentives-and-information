import Rates
import Mathlib.Topology.Order.Compact

noncomputable section
namespace Three.Bellman
open Region Set

variable {e b t x y : ℝ} {P H : ℝ → ℝ}

theorem continuous_rate (h : rate H 0 1.1 0 4) :
    ContinuousOn H (Icc 0 1.1) := by
  apply LipschitzOnWith.continuousOn (K:=4)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : Domain x := ⟨hx.1,hx.2⟩
  have hy' : Domain y := ⟨hy.1,hy.2⟩
  rw [Real.dist_eq,Real.dist_eq]
  change _ ≤ (4:ℝ)*|x-y|
  rw [abs_le]
  rcases le_total x y with hxy | hxy
  · have hs := h x y hx' hy' hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    constructor <;> linarith only [hs.1,hs.2,hxy]
  have hs := h y x hy' hx' hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  constructor <;> linarith only [hs.1,hs.2,hxy]

theorem Guide.contactD (h : Guide P) (he : insideRange e)
    (hc : ContinuousOn (solution e) (Icc 0 1.1)) (hx : Domain x)
    (hb : 0.8 ≤ b) (ht : t ≤ 1.1) (hne : b ≤ t)
    (hd : ∀ y, Window x (.D y) → Band b t y)
    (hj : ∀ v l, ¬ Window x (.J v l)) :
    ∃ y, Window x (.D y) ∧ Dgap e (solution e) x y = 0 := by
  have hcont : ContinuousOn (fun y => fee e (solution e) x (.D y)) (Icc b t) := by
    have hh := hc.mono (show Icc b t ⊆ Icc 0 1.1 from fun y hy =>
      ⟨by linarith only [hb,hy.1],hy.2.trans ht⟩)
    simp only [fee,K,E]
    fun_prop (disch := linarith only [hx.2])
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hne) hcont
  have hv : valid x (.D y) := ⟨hb.trans hy.1,hy.2.trans ht⟩
  have hu : ∀ i, valid x i → Window x i →
      fee e (solution e) x (.D y) ≤ fee e (solution e) x i := by
    intro i _ hw
    cases i with
    | D z => exact hm (show z ∈ Icc b t from ⟨(hd z hw).1,(hd z hw).2⟩)
    | J v l => exact (hj v l hw).elim
  have ha := h.touch he hx hv hu
  exact ⟨y,ha.2,ha.1⟩

set_option maxHeartbeats 400000 in
theorem Guide.contactJ (h : Guide P) (he : insideRange e)
    (hc : ContinuousOn (solution e) (Icc 0 1.1)) (hx : cell four x) :
    ∃ v l, inside one v ∧ inside two l ∧ Jgap e (solution e) x v l = 0 := by
  have hx' := domain hx
  change Band 0.99 1.02 x at hx
  let S : Set (ℝ × ℝ) := Icc 0.05 0.09 ×ˢ Icc 0.69 0.76
  have hcont : ContinuousOn (fun p : ℝ × ℝ => fee e (solution e) x (.J p.1 p.2)) S := by
    have hv : ContinuousOn (fun p : ℝ × ℝ => solution e p.1) S :=
      hc.comp continuous_fst.continuousOn (fun p hp =>
        ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩)
    have hl : ContinuousOn (fun p : ℝ × ℝ => solution e p.2) S :=
      hc.comp continuous_snd.continuousOn (fun p hp =>
        ⟨by linarith only [hp.2.1],by linarith only [hp.2.2]⟩)
    simp only [fee,K,E]
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    intro p hp
    linarith only [hp.1.1,hx.2]
  have hne : S.Nonempty := ⟨(0.05,0.69),by norm_num [S]⟩
  obtain ⟨⟨v,l⟩,hp,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hcont
  have hv : valid x (.J v l) := by
    change (v ∈ Icc (0.05:ℝ) 0.09) ∧ l ∈ Icc (0.69:ℝ) 0.76 at hp
    exact ⟨by linarith only [hx.1],⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩,
      ⟨by linarith only [hp.2.1],by linarith only [hp.2.2]⟩⟩
  have hu : ∀ i, valid x i → Window x i →
      fee e (solution e) x (.J v l) ≤ fee e (solution e) x i := by
    intro i _ hw
    cases i with
    | D _ => exact (hw.2.2.1 hx).elim
    | J v' l' =>
      obtain ⟨h₁,h₂⟩ := hw.1 hx
      have hv' : Band 0.05 0.09 v' := inner.center h₁
      have hl' : Band 0.69 0.76 l' := inner.center h₂
      have mem : (v',l') ∈ S := ⟨⟨hv'.1,hv'.2⟩,⟨hl'.1,hl'.2⟩⟩
      exact @hm (v',l') mem
  have ha := h.touch he hx' hv hu
  exact ⟨v,l,(ha.2.1 hx).1,(ha.2.1 hx).2,ha.1⟩

theorem Guide.certificate (h : Guide P) (z : Tube P 0 1.1 0 4) : Certificate P := by
  refine ⟨h.residual,?_,h.active⟩
  intro e he
  have hc := continuous_rate (z.rates h he)
  refine ⟨?_,fun _ hx => h.contactJ he hc hx,?_⟩
  · intro i hi x hx
    have hx' : x ≤ 0.90 := by
      cases i <;> first | contradiction | simp only [cell,left,right] at hx; linarith only [hx.2]
    have hb : 0.8 ≤ left (child i) := by cases i <;> norm_num [child,left]
    have ht : right (child i) ≤ 1.1 := by cases i <;> norm_num [child,right]
    have hn : left (child i) ≤ right (child i) := by cases i <;> norm_num [child,left,right]
    obtain ⟨y,hy,hg⟩ := h.contactD he hc (domain hx) hb ht hn
      (fun _ hw => (hw.1 i hi hx).center) (fun _ _ hw => hw.2.not_ge hx')
    exact ⟨y,hy.1 i hi hx,hg⟩
  obtain ⟨y,hy,hg⟩ := h.contactD he hc at_zero (b:=1) (t:=1.01)
    (by norm_num) (by norm_num) (by norm_num) (fun _ hw => (hw.2.1 rfl).center)
    (fun _ _ hw => hw.2.not_ge (by norm_num))
  exact ⟨y,hy.2.1 rfl,hg⟩

theorem Guide.small (h : Guide P) (z : Tube P 0 1.1 0 4)
    (he : insideRange e) (hx : Band 0 0.05 x) :
    ∃ y, cell four y ∧ Dgap e (solution e) x y = 0 := by
  obtain ⟨y,hy,hg⟩ := h.contactD he (continuous_rate (z.rates h he))
    (show Domain x from ⟨hx.1,by linarith only [hx.2]⟩) (b:=0.99) (t:=1.02)
    (by norm_num) (by norm_num) (by norm_num) (fun _ hw => hw.2.2.2 hx.2)
    (fun _ _ hw => hw.2.not_ge (by linarith only [hx.2]))
  exact ⟨y,hy.2.2.2 hx.2,hg⟩

end Three.Bellman
#print axioms Three.Bellman.Guide.certificate
#print axioms Three.Bellman.Guide.small
