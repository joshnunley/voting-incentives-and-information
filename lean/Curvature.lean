import Midpoint

noncomputable section
namespace Three.Bellman
open Region

variable {i : Region} {x y e M : ℝ} {H : ℝ → ℝ}

theorem Defect.improveD (p : LocalData e H) (s : Slopes H) (hm : 0 ≤ M)
    (h : Defect H M) (hi : i ≠ four) (hx : cell i x) (hy : cell i y) :
    curve i*(x-y)^2 - width i*(0.52*M) ≤ diff H x y := by
  obtain ⟨v,hv,h₁⟩ := p.d_touch i hi x hx
  obtain ⟨w,hw,h₂⟩ := p.d_touch i hi y hy
  have hv' : cell (child i) v := inner.center hv
  have hw' : cell (child i) w := inner.center hw
  have ha := midpoint_mem hx hy
  have hb := midpoint_mem hv' hw'
  have h₃ := p.d_lower i hi _ ha _ hb
  obtain ⟨u,hu,h₄⟩ := s.atPair hx hy
  obtain ⟨t,ht,h₅⟩ := s.atPair hv' hw'
  have he := d_mid e h₄ h₅
  have hs := d_square p.param hi ha hu ht (x-y) (v-w)
  have hz := mul_le_mul_of_nonneg_right (weightsD hi ha hb).2 hm
  have hc := mul_le_mul_of_nonneg_left (h _ _ _ hv' hw') (dCoeff hi ha hb).1
  rw [show curve (child i) = 0 by cases i <;> rfl] at hc
  apply le_of_mul_le_mul_left _ (show 0 < 4-mid x y by linarith only [ha.range.2])
  linarith only [he,h₁,h₂,h₃,hs,hz,hc]

theorem Defect.improveJ (p : LocalData e H) (s : Slopes H) (hm : 0 ≤ M)
    (h : Defect H M) (hx : cell four x) (hy : cell four y) :
    curve four*(x-y)^2 - width four*(0.52*M) ≤ diff H x y := by
  obtain ⟨v,l,hv,hl,h₁⟩ := p.j_touch x hx
  obtain ⟨w,k,hw,hk,h₂⟩ := p.j_touch y hy
  have hv' : cell one v := inner.center hv
  have hw' : cell one w := inner.center hw
  have hl' : cell two l := inner.center hl
  have hk' : cell two k := inner.center hk
  have ha := midpoint_mem hx hy
  have hb := midpoint_mem hv' hw'
  have hc := midpoint_mem hl' hk'
  have h₃ := p.j_lower _ ha _ _ hb hc
  obtain ⟨u,hu,h₄⟩ := s.atPair hx hy
  obtain ⟨t,ht,h₅⟩ := s.atPair hv' hw'
  obtain ⟨a,hd,h₆⟩ := s.atPair hl' hk'
  have he := j_mid e h₄ h₅ h₆
  have hs := j_square p.param ha hb hc hu ht hd (x-y) (v-w) (l-k)
  have hz := mul_le_mul_of_nonneg_right (weightsJ ha hb hc).2 hm
  obtain ⟨hp,hq⟩ := jCoeff ha hb hc
  have hv₁ := mul_le_mul_of_nonneg_left (h _ _ _ hv' hw') hp.1
  have hv₂ := mul_le_mul_of_nonneg_left (h _ _ _ hl' hk') hq.1
  rw [show curve four = 0 by rfl]
  apply le_of_mul_le_mul_left _ (show 0 < 4+mid v w-2*mid x y by linarith only [hb.range.1,ha.range.2])
  linarith only [he,h₁,h₂,h₃,hs,hz,hv₁,hv₂]

theorem Defect.improve (p : LocalData e H) (s : Slopes H) (hm : 0 ≤ M)
    (h : Defect H M) : Defect H (0.52*M) := by
  intro i x y hx hy
  by_cases hi : i = four
  · subst i
    exact h.improveJ p s hm hx hy
  exact h.improveD p s hm hi hx hy

theorem curvature (p : LocalData e H) (s : Slopes H) : Defect H 0 := by
  let S := {m : ℝ | 0 ≤ m ∧ Defect H m}
  have hne : S.Nonempty := by
    refine ⟨60,by norm_num,?_⟩
    intro i x y hx hy
    have hb : |x-y| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hx.range.1,hx.range.2,hy.range.1,hy.range.2]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hs
    have ha := mul_le_mul_of_nonneg_right (show curve i ≤ 1 by cases i <;> norm_num [curve])
      (sq_nonneg (x-y))
    unfold diff
    linarith only [width_lo i,ha,hs,(p.small _ _ hx).1,(p.small _ _ hy).1,
      (p.small _ _ (midpoint_mem hx hy)).2]
  have hb : BddBelow S := ⟨0,fun _ h => h.1⟩
  have hm : 0 ≤ sInf S := le_csInf hne (fun _ h => h.1)
  have h : Defect H (sInf S) := by
    intro i x y hx hy
    rw [sub_le_comm,mul_comm (width i),←div_le_iff₀ (width_pos i)]
    apply le_csInf hne
    intro m mS
    rw [div_le_iff₀ (width_pos i),mul_comm m,sub_le_comm]
    exact mS.2 _ _ _ hx hy
  have h' : 0.52*sInf S ∈ S := ⟨by positivity,h.improve p s hm⟩
  have hz : sInf S = 0 := by linarith only [hm,csInf_le hb h']
  rwa [hz] at h

theorem diff_bounds (p : LocalData e H) (s : Slopes H)
    (hx : cell four x) (hy : cell four y) : Band 0 (3*(x-y)^2) (diff H x y) := by
  have hh := curvature p s four _ _ hx hy
  rw [show curve four = 0 by rfl] at hh
  obtain ⟨a,_,ha⟩ := p.support (midpoint_mem hx hy)
  have hx' : mid x y + (x-mid x y) = x := by ring
  have hy' : mid x y + (y-mid x y) = y := by ring
  have h₁ := ha (x-mid x y) (by rwa [hx'])
  have h₂ := ha (y-mid x y) (by rwa [hy'])
  rw [hx'] at h₁
  rw [hy'] at h₂
  refine ⟨by linarith only [hh],?_⟩
  unfold diff mid
  unfold mid at h₁ h₂
  linarith only [h₁,h₂]

end Three.Bellman
#print axioms Three.Bellman.curvature
#print axioms Three.Bellman.diff_bounds
