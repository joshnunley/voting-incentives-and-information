import ResponseLocal
import ResponseStability

noncomputable section
namespace Three.Bellman
open Region

variable {x y v l M e d : ℝ} {i : Region}

def Down (e d M : ℝ) :=
  ∀ i x, cell i x → solution e x - solution d x ≤ width i*M

theorem d_sign (hi : i ≠ four) (hx : cell i x) (hy : cell (child i) y) :
    0 ≤ E (-x) y y := by
  obtain ⟨ha,hb⟩ := arcD hi hx hy
  linarith only [(priceD ha hb).lo,hb.lo]

theorem j_sign (hx : cell four x) (hv : cell one v) (hl : cell two l) :
    0 ≤ E v l x := by
  linarith only [(priceJ hx hv hl).lo,hl.range.lo]

theorem Located.improve (hp : Located d) (he : e ≤ d)
    (hm : 0 ≤ M) (hc : Down e d M) : Down e d (0.52*M) := by
  intro i x hx
  by_cases hi : i = four
  · subst i
    obtain ⟨v,l,hv,hl,ht⟩ := hp.j_touch x hx
    have hv' : cell one v := inner.center hv
    have hl' : cell two l := inner.center hl
    have h₁ := optimalJ e hx hv' hl'
    have h₂ := paramJ e d x v l (solution e) (solution d)
    have h₃ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (j_sign hx hv' hl')
    have hw := mul_le_mul_of_nonneg_right (weightsJ hx hv' hl').2 hm
    obtain ⟨ha,hb⟩ := jCoeff hx hv' hl'
    have hv₁ := mul_le_mul_of_nonneg_left (hc one v hv') ha.lo
    have hl₁ := mul_le_mul_of_nonneg_left (hc two l hl') hb.lo
    apply le_of_mul_le_mul_left _ (show 0 < 4+v-2*x by linarith only [hv'.range.1,hx.range.2])
    linarith only [h₁,h₂,h₃,hw,hv₁,hl₁,ht]
  obtain ⟨y,hy,ht⟩ := hp.d_touch i hi x hx
  have hy' : cell (child i) y := inner.center hy
  have h₁ := optimalD e (domain hx) (child_domain i hy')
  have h₂ := paramD e d x y (solution e) (solution d)
  have h₃ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (d_sign hi hx hy')
  have hw := mul_le_mul_of_nonneg_right (weightsD hi hx hy').2 hm
  have hy₁ := mul_le_mul_of_nonneg_left (hc _ _ hy') (dCoeff hi hx hy').lo
  apply le_of_mul_le_mul_left _ (show 0 < 4-x by linarith only [hx.range.2])
  linarith only [h₁,h₂,h₃,hw,hy₁,ht]

/-- Shrink the best *one-sided* bound, using the active comparisons at d.
No order-preservation claim for the unrestricted operator is needed. -/
theorem Located.order (hp : Located d) (he : e ≤ d) : Down e d 0 := by
  let S := {m : ℝ | 0 ≤ m ∧ Down e d m}
  have hr : 0 ≤ 6* |e-d|/(1-0.93) := by positivity
  have he' : S.Nonempty := by
    refine ⟨(6* |e-d|/(1-0.93))/0.16,by positivity,?_⟩
    intro i x hx
    apply (le_abs_self _).trans
    apply (point_bound e d (domain hx)).trans
    have hh := mul_le_of_le_one_left hr (weight_bounds x).hi
    apply hh.trans
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 0.16)]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (width_lo i) hr)
  have hb : BddBelow S := ⟨0,fun _ h => h.1⟩
  have hs : 0 ≤ sInf S := le_csInf he' (fun _ h => h.1)
  have hc : Down e d (sInf S) := by
    intro i x hx
    rw [mul_comm, ← div_le_iff₀ (width_pos i)]
    apply le_csInf he'
    intro m hm
    rw [div_le_iff₀ (width_pos i),mul_comm]
    exact hm.2 _ _ hx
  have ht : 0.52*sInf S ∈ S := ⟨by positivity,hp.improve he hs hc⟩
  have hz : sInf S = 0 := by linarith only [hs,csInf_le hb ht]
  rwa [hz] at hc

theorem critical_slope (hy : Band 1 1.01 y) : 1 ≤ E (-0) y y := by
  unfold E
  linarith only [hy.hi,sq_nonneg y]

theorem Located.slope (hp : Located d) (he : e ≤ d) :
    (d-e)/4 ≤ solution d 0 - solution e 0 := by
  obtain ⟨y,hy,ht⟩ := hp.critical
  have hy' := hy.center
  have hb : cell four y := ⟨by simp only [left]; linarith only [hy'.lo],by simp only [right]; linarith only [hy'.hi]⟩
  have h₁ := optimalD e at_zero (show Band 0.8 1.1 y from
    ⟨by linarith only [hy'.lo],by linarith only [hy'.hi]⟩)
  have h₂ := paramD e d 0 y (solution e) (solution d)
  have h₃ := mul_le_mul_of_nonpos_left (critical_slope hy') (sub_nonpos.mpr he)
  have hu := hp.order he four y hb
  rw [mul_zero] at hu
  have hw := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*y+0-4 by linarith only [hy'.lo]) hu
  linarith only [h₁,h₂,h₃,hw,ht]

end Three.Bellman
#print axioms Three.Bellman.Located.order
#print axioms Three.Bellman.Located.slope
