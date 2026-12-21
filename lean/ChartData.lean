import Opposite
import Corner

noncomputable section
namespace Three.Bellman
open Region

structure Tests (P : ℝ → ℝ) : Prop extends Active P where
  short : Tube P 0 0.004 1.30 1.36
  leftRate : Tube P 0.75 0.90 2.1 2.45
  rightRate : Tube P 0.90 1.1 1 2.45
  tail : Tube P 0.903 1.1 1 1.42
  at18 : P 0.18 ≤ 0.2599
  at65 : 1.0601 ≤ P 0.65
  at75 : 1.27 + 1/10^8 ≤ P 0.75
  at80 : 1.38 + 1/10^8 ≤ P 0.8
  at84 : 1.4701 ≤ P 0.84
  at90 : 1.61 + 1/10^8 ≤ P 0.90
  at11 : 1.8601 ≤ P 1.1

structure Chart (e : ℝ) (H : ℝ → ℝ) : Prop where
  param : Regime e
  resp : Response (4+e) H
  at18 : H 0.18 ≤ 0.26
  at65 : 1.06 ≤ H 0.65
  at75 : 1.27 ≤ H 0.75
  at80 : 1.38 ≤ H 0.8
  at84 : 1.47 ≤ H 0.84
  at90 : 1.61 ≤ H 0.90
  at11 : 1.86 ≤ H 1.1
  short : rate H 0 0.004 1.30 1.36
  leftRate : rate H 0.75 0.90 2.1 2.45
  rightRate : rate H 0.90 1.1 1 2.45
  tail : rate H 0.903 1.1 1 1.42
  line : ∀ x, 1.1 ≤ x → x ≤ 1.2 → H x = H 1.1 + 0.65*(x-1.1)
  first : ∀ x y, Domain x → Band 0.8 1.1 y → 0 ≤ Jgap e H y (-x) y
  opposite : ∀ v r, Band 0 0.05 v → cell four r → 0 ≤ Jgap e H r v r
  second : ∀ x v l, Band 0.84 1.1 x → Band 0 0.18 v → Band 0.65 0.8 l → 0 ≤ Jgap e H x v l

variable {P : ℝ → ℝ} {e x v l r : ℝ}

theorem Tests.chart (p : Tests P) (he : Zero e) : Chart e (rule e) := by
  have close (z) (hz : Domain z) : |P z-rule e z| ≤ 1/100000000 := by
    rw [rule_eq e hz]; exact p.toGuide.close he.1 hz
  have rates (a b L U) (h : Tube P a b L U) : rate (rule e) a b L U := by
    intro x y hx hy hxy
    rw [rule_eq e (h.domain hx),rule_eq e (h.domain hy)]
    exact h.rates p.toGuide he.1 x y hx hy hxy
  have hp := p.toCore.response he
  refine ⟨bracket_regime he.1,hp,?_,?_,?_,?_,?_,?_,?_,rates _ _ _ _ p.short,
    rates _ _ _ _ p.leftRate,rates _ _ _ _ p.rightRate,rates _ _ _ _ p.tail,?_,?_,
    fun _ _ hv hr => p.toActive.opposite he hv hr,?_⟩
  · linarith only [p.at18,(abs_le.mp (close 0.18 (by constructor <;> norm_num))).1]
  · linarith only [p.at65,(abs_le.mp (close 0.65 (by constructor <;> norm_num))).2]
  · linarith only [p.at75,(abs_le.mp (close 0.75 (by constructor <;> norm_num))).2]
  · linarith only [p.at80,(abs_le.mp (close 0.8 (by constructor <;> norm_num))).2]
  · linarith only [p.at84,(abs_le.mp (close 0.84 (by constructor <;> norm_num))).2]
  · linarith only [p.at90,(abs_le.mp (close 0.90 (by constructor <;> norm_num))).2]
  · linarith only [p.at11,(abs_le.mp (close 1.1 (by constructor <;> norm_num))).2]
  · intro x hx hx'
    rw [rule_eq e (show Domain 1.1 from ⟨by norm_num,le_rfl⟩),rule,if_neg (by linarith only [hx]),
      parent,min_eq_right hx,min_eq_left (by linarith only [hx']),max_eq_right (sub_nonneg.mpr hx)]
  · intro x y hx hy
    have hy' : Domain y := ⟨by linarith only [hy.1],hy.2⟩
    rw [negative _ _ _ _ (hp.odd x)]
    unfold Dgap beta slope
    rw [rule_eq e hx,rule_eq e hy']
    exact optimalD e hx hy
  intro x v l hx hv hl
  have hx' : Domain x := ⟨by linarith only [hx.1],hx.2⟩
  have hv' : Domain v := ⟨hv.1,by linarith only [hv.2]⟩
  have hl' : Domain l := ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
  unfold Jgap
  rw [rule_eq e hx',rule_eq e hv',rule_eq e hl']
  exact actual_gap e hx' (a:=.J v l) ⟨hx.1,hv,hl⟩

end Three.Bellman
#print axioms Three.Bellman.Tests.chart
