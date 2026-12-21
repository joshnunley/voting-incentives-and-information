import Curvature

noncomputable section
namespace Three.Bellman
open Region
variable {P H : ℝ → ℝ} {x y r v e : ℝ}

theorem beta_midpoint (e : ℝ) (H : ℝ → ℝ) (x y : ℝ) :
    beta e H x + beta e H y - 2*beta e H (mid x y) =
      c e*(x-y)^2 + 2*(x-y)*(H x-H y) + (4*mid x y-4)*diff H x y := by
  unfold beta c diff mid
  ring

theorem beta_pair (p : LocalData e H) (s : Slopes H)
    (hx : cell four x) (hy : cell four y) (hm : 0 ≤ beta e H (mid x y)) :
    2*(x-y)^2 ≤ beta e H x + beta e H y := by
  have hd := diff_bounds p s hx hy
  obtain ⟨u,hu,ht⟩ := s.atPair hx hy
  have hb := midpoint_mem hx hy
  change Band 0.99 1.02 (mid x y) at hb
  have h₁ := mul_le_mul_of_nonneg_right (show -0.04 ≤ 4*mid x y-4 by linarith only [hb.1]) hd.1
  have h₂ := mul_le_mul_of_nonneg_right (c_bounds p.param).1 (sq_nonneg (x-y))
  have h₃ := mul_le_mul_of_nonneg_right (show 1.05 ≤ u from hu.1) (sq_nonneg (x-y))
  have h₄ := beta_midpoint e H x y
  rw [ht] at h₄
  linarith only [h₁,h₂,h₃,h₄,hd.2,hm,sq_nonneg (x-y)]

theorem reverse_sign (p : LocalData e H) (s : Slopes H)
    (hv : 0 ≤ v) (hh : 0 ≤ H v) (hr : cell four r) (hy : cell four y)
    (hm : 0 ≤ beta e H (mid r y)) (hg : Dgap e H v y = 0) :
    0 ≤ Jgap e H r v r := by
  obtain ⟨u,hu,ht⟩ := s.atPair hr hy
  have hc := c_bounds p.param
  change Band 1.05 1.4 u at hu
  have hh' := (abs_le.mp (crossTerm (show Band 0 2 (c e+u) from
    ⟨by linarith only [hc.1,hu.1],by linarith only [hc.2,hu.2]⟩) v (r-y))).2
  have hd : slope e H r - slope e H y = (c e+u)*(r-y) := by
    unfold slope; linarith only [ht]
  rw [positive]
  unfold Dgap at hg
  linarith only [beta_pair p s hr hy hm,hh',hg,congrArg (fun z => v*z) hd,
    mul_nonneg hv hh,mul_le_mul_of_nonneg_right hc.1 (sq_nonneg v),sq_nonneg (r-y)]

structure Active (P : ℝ → ℝ) : Prop extends Core P where
  bands : ∀ i, Tube P (left i) (right i) (low i) (high i)

theorem Active.slopes (p : Active P) (he : Zero e) : Slopes (solution e) :=
  fun i => (p.bands i).rates p.toGuide he.1

theorem Active.opposite (p : Active P) (he : Zero e) (hv : Band 0 0.05 v)
    (hr : cell four r) : 0 ≤ Jgap e (rule e) r v r := by
  have hc := (p.toGuide.certificate p.full).toLocal he
  obtain ⟨y,hy,hg⟩ := p.toGuide.small p.full he.1 hv
  have hm := midpoint_mem hr hy
  have hz := optimalD e at_zero (show Band 0.8 1.1 (mid r y) by
    change Band 0.99 1.02 _ at hm
    constructor <;> linarith only [hm.1,hm.2])
  simp [Dgap,he.2] at hz
  have hd : Domain v := ⟨hv.1,by linarith only [hv.2]⟩
  have h := (p.full.rates p.toGuide he.1 _ _ at_zero hd hv.1).1
  simp only [he.2,sub_zero,zero_mul] at h
  have hh := reverse_sign hc (p.slopes he) hv.1 h hr hy hz hg
  unfold Jgap at hh ⊢
  rwa [rule_eq e hd,rule_eq e (domain hr)]

end Three.Bellman
#print axioms Three.Bellman.Active.opposite
