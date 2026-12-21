import ElectionRounding
noncomputable section
namespace Three
open Region

variable {x v y l : ℝ} {i : Region}

/-- Price of changing the positional coefficient, at a fixed target. -/
theorem priceD (hv : Band (-0.90) 0.001 v) (hy : Band 0.84 1.02 y) :
    Band 0 1 (E v y y - (4+y)/6) := by
  let a := -v
  have hx : Band (-0.001) 0.9 a := by
    unfold a
    constructor <;> linarith only [hv.1,hv.2]
  have hid (b t : ℝ) : E v y y - (4+y)/6 =
      4/3 + t^2/4 - 5*t/6 + b*t/8 + b^2/8 - 5*b/6 +
      (a-b)*((a+b)/8-5/6+y/8) + (y-t)*((y+t)/4-5/6+b/8) := by
    unfold E a
    ring
  have h₁ := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.2)
    (show (a+0.9)/8-5/6+y/8 ≤ 0 by linarith only [hx.2,hy.2])
  have h₂ := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.2)
    (show (y+1.02)/4-5/6+0.9/8 ≤ 0 by linarith only [hy.2])
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1)
    (show (a+ -0.001)/8-5/6+y/8 ≤ 0 by linarith only [hx.2,hy.2])
  have h₄ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1)
    (show (y+0.84)/4-5/6+ -0.001/8 ≤ 0 by linarith only [hy.2])
  constructor
  · rw [hid 0.9 1.02]
    linarith only [h₁,h₂]
  · rw [hid (-0.001) 0.84]
    linarith only [h₃,h₄]

theorem priceJ (hx : cell four x) (hv : cell one v) (hl : cell two l) :
    Band 0 1 (E v l x - (4+l)/6) := by
  have h₁ := hx.range.1
  have h₂ := hv.range.1
  have h₃ := hl.range.1
  have hu := mul_le_mul hx.range.2 (show v ≤ 0.09 from hv.2) h₂ (by norm_num)
  have ha := mul_le_mul hx.range.2 hx.range.2 h₁ (by norm_num)
  have hb := mul_le_mul (show v ≤ 0.09 from hv.2) (show v ≤ 0.09 from hv.2) h₂ (by norm_num)
  have hc := mul_le_mul (show l ≤ 0.76 from hl.2) (show v ≤ 0.09 from hv.2) h₂ (by norm_num)
  unfold E
  constructor
  · linarith only [h₁,h₂,h₃,hu,hx.range.2,sq_nonneg x,sq_nonneg v,mul_nonneg h₃ h₂]
  · linarith only [h₁,ha,hb,hc,show l ≤ 0.76 from hl.2,show v ≤ 0.09 from hv.2,show 0.99 ≤ x from hx.1,mul_nonneg h₁ h₂]

theorem arcD (hi : i ≠ four) (hx : cell i x) (hy : cell (child i) y) :
    Band (-0.90) 0.001 (-x) ∧ Band 0.84 1.02 y := by
  cases i <;> first | contradiction | (
    simp only [cell,left,right,child] at hx hy
    constructor <;> constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2])

theorem weightsD (hi : i ≠ four) (hx : cell i x) (hy : cell (child i) y) :
    0.62 ≤ (4-x)*width i ∧
      (4*y+x-4)*width (child i) ≤ 0.52*((4-x)*width i) := by
  cases i <;> first | contradiction | (
    simp only [cell,left,right,child,width] at hx hy ⊢
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2])

theorem weightsJ (hx : cell four x) (hv : cell one v) (hl : cell two l) :
    0.62 ≤ (4+v-2*x)*width four ∧
      (4+l-x+v)*width one + (l+x)*width two ≤ 0.52*((4+v-2*x)*width four) := by
  simp only [cell,left,right,width] at hx hv hl ⊢
  constructor <;> linarith only [hx.1,hx.2,hv.1,hv.2,hl.1,hl.2]

end Three
#print axioms Three.priceD
#print axioms Three.priceJ
#print axioms Three.weightsJ
