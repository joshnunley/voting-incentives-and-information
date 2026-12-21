import ChartData

noncomputable section
namespace Three.Bellman

variable {H : ℝ → ℝ} {e v l r b m x y : ℝ}

def U (e : ℝ) (H : ℝ → ℝ) (v l r : ℝ) :=
  2*H r-H v+H l + 2*c e*(2*r-v-4)

theorem Chart.positive (p : Chart e H) (hv : v ≤ 0.18)
    (hl : 0.65 ≤ l) (hr : 0.8 ≤ r) : 0 ≤ U e H v l r := by
  have hm := mul_le_mul_of_nonneg_left
    (show -2.58 ≤ 2*r-v-4 by linarith only [hv,hr]) p.param.bounds.1
  unfold U
  linarith only [hm,p.param.bounds.2,p.resp.mono hv,p.resp.mono hl,p.resp.mono hr,p.at18,p.at65,p.at80]

theorem Chart.minimum (p : Chart e H) (hu : 0 ≤ U e H v l r)
    (hm : 0 ≤ m) (hb : m ≤ b) :
    cost e H v l r m 0 ≤ cost e H v l r b 0 := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hb 2) p.param.bounds.1
  have hs := mul_le_mul_of_nonneg_right hb hu
  unfold U at hs
  simp only [cost,zero_mul,add_zero]
  linarith only [hs,hh]

theorem Chart.second_wide (p : Chart e H) (hv : Band 0 0.18 v)
    (hl : Band 0.65 0.8 l) (hr : Band 0.84 1.2 r) (hb : 0 ≤ b) :
    0 ≤ cost e H v l r b 0 := by
  apply le_trans _ (p.minimum (p.positive hv.2 hl.1 (by linarith only [hr.1])) le_rfl hb)
  simp [cost]
  rcases le_total r 1.1 with h|h
  · exact p.second _ _ _ ⟨hr.1,h⟩ hv hl
  have hs := p.second _ _ _ (show Band 0.84 1.1 1.1 from ⟨by norm_num,le_rfl⟩) hv hl
  have he := gap_move e H 1.1 r (.J v l)
  simp only [gap,gain,coeff,denom] at he
  rw [p.line _ h hr.2,add_sub_cancel_left] at he
  have hr' := sub_nonneg.mpr h
  have hz := mul_nonneg p.param.bounds.1 hr'
  have ht := mul_le_mul_of_nonneg_left (show -1 ≤ (1.1:ℝ)/2-v/4-1 by
    linarith only [hv.2]) p.param.1
  have hu : 0 ≤ gain e H 1.1 (.J v l)+2*c e*(r-1.1) - (4+v-2*r)*0.65 := by
    rw [gain]
    linarith only [p.at18,p.at65,p.at11,p.resp.mono hv.2,p.resp.mono hl.1,ht,hz,p.param.2,hv.2,h]
  unfold gain at hu
  linarith only [he,hs,mul_nonneg hr' hu]

/-- Secant formula on the side b = l-r. -/
theorem right_difference (e r v x y s : ℝ) (H : ℝ → ℝ) (hs : H y-H x = s*(y-x)) :
    cost e H v y r (y-r) 0 - cost e H v x r (x-r) 0 =
    (y-x)*(-c e*v-5+e/3+2*(H x+H r)+2*c e*(x+y-4)+2*y*s) := by
  simp only [cost,Jgap,K,E,c]
  linarith only [congrArg (fun z => 2*y*z) hs]

theorem Chart.right_part (p : Chart e H) (hv : v ≤ 0.05) (hr : 0.8 ≤ r)
    (hxy : x ≤ y) (h : (0.8 ≤ x ∧ y ≤ 0.90) ∨ (0.90 ≤ x ∧ y ≤ 1.1)) :
    cost e H v x r (x-r) 0 ≤ cost e H v y r (y-r) 0 := by
  have hc := mul_le_mul_of_nonneg_left hv p.param.bounds.1
  have ha := (p.at80.trans (p.resp.mono hr))
  rw [← sub_nonneg]
  rcases h with h|h
  · obtain ⟨s,hs,ht⟩ := secant p.leftRate (by norm_num)
      (show Band 0.75 0.90 y from ⟨by linarith only [h.1,hxy],h.2⟩)
      (show Band 0.75 0.90 x from ⟨by linarith only [h.1],hxy.trans h.2⟩)
    rw [right_difference _ _ _ _ _ _ _ ht]
    apply mul_nonneg (sub_nonneg.mpr hxy)
    have h₁ := mul_le_mul_of_nonneg_left
      (show -2.4 ≤ x+y-4 by linarith only [h.1,hxy]) p.param.bounds.1
    have h₂ := mul_le_mul (h.1.trans hxy) hs.1 (by norm_num) (by linarith only [h.1,hxy])
    linarith only [h₁,h₂,hc,ha,p.at80,p.resp.mono h.1,p.param.bounds.2,p.param.1]
  obtain ⟨s,hs,ht⟩ := secant p.rightRate (by norm_num)
    (show Band 0.90 1.1 y from ⟨h.1.trans hxy,h.2⟩)
    (show Band 0.90 1.1 x from ⟨h.1,hxy.trans h.2⟩)
  rw [right_difference _ _ _ _ _ _ _ ht]
  apply mul_nonneg (sub_nonneg.mpr hxy)
  have h₁ := mul_le_mul_of_nonneg_left
    (show -2.2 ≤ x+y-4 by linarith only [h.1,hxy]) p.param.bounds.1
  have h₂ := mul_le_mul (h.1.trans hxy) hs.1 (by norm_num) (by linarith only [h.1,hxy])
  linarith only [h₁,h₂,hc,ha,p.at90,p.resp.mono h.1,p.param.bounds.2,p.param.1]

theorem Chart.right (p : Chart e H) (hv : v ≤ 0.05) (hr : 0.8 ≤ r) (hl : l ≤ 1.1)
    (h : r ≤ l) (hb : l-r ≤ b) (hz : 0 ≤ Jgap e H r v r) :
    0 ≤ cost e H v l r b 0 := by
  apply le_trans _ (p.minimum (p.positive (by linarith only [hv])
    (by linarith only [hr,h]) hr) (sub_nonneg.mpr h) hb)
  have ht : 0 ≤ cost e H v r r (r-r) 0 := by simpa [cost] using hz
  apply ht.trans
  rcases le_total l 0.90 with h₁|h₁
  · exact p.right_part hv hr h (Or.inl ⟨hr,h₁⟩)
  rcases le_total 0.90 r with h₂|h₂
  · exact p.right_part hv hr h (Or.inr ⟨h₂,hl⟩)
  exact (p.right_part hv hr h₂ (Or.inl ⟨hr,le_rfl⟩)).trans
    (p.right_part hv hr h₁ (Or.inr ⟨le_rfl,hl⟩))

end Three.Bellman
#print axioms Three.Bellman.Chart.second_wide
#print axioms Three.Bellman.Chart.right
