import TruthfulRule
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Three.Rank
variable {a b c x y z f j k M t : ℝ}

def value := 10 - 6*Real.sqrt 2

theorem scalar (h : 1+t ≤ 3*M) :
    M + t*(1-t) ≤ value*M := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn : 0 ≤ value-1 := by unfold value; nlinarith only [hs]
  have ha := mul_le_mul_of_nonneg_right h hn
  unfold value at *
  linarith only [ha,hs,sq_nonneg (t-(Real.sqrt 2-1))]

/-- a,b,c are a dual lottery; x,y,z the second-place masses. The
finite minimax theorem and passage to rational profiles are external. -/
theorem upper (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : a+b+c=1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z=1)
    (hf : f+j+k=1) (h₁ : f+a*x ≤ M) (h₂ : j+b*y ≤ M) (h₃ : k+c*z ≤ M) :
    a*(f+x)+b*(j+y)+c*(k+z) ≤ value*M := by
  let T := a*x+b*y+c*z
  have h : 1+T ≤ 3*M := by unfold T; linarith only [hf,h₁,h₂,h₃]
  apply le_trans _ (scalar h)
  have ht : x*a^2+y*b^2+z*c^2 ≥ T^2 := by
    have he : T^2*(x+y+z) = T^2 := by rw [hs,mul_one]
    have hm : T*(a*x+b*y+c*z) = T^2 := by unfold T; ring
    linarith only [he,hm,mul_nonneg hx (sq_nonneg (a-T)),mul_nonneg hy (sq_nonneg (b-T)),
      mul_nonneg hz (sq_nonneg (c-T))]
  have hh : M*(a+b+c)=M := by rw [hw,mul_one]
  have htt : T = a*x + b*y + c*z := rfl
  linarith only [hh,htt,ht,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
    mul_le_mul_of_nonneg_left h₃ hc]

theorem equality :
    let r := Real.sqrt 2 - 1
    let u := (1+r)/3
    0 < r ∧ 0 < 1-2*r ∧ 0 < u ∧ u < 1 ∧ (1-u)/2+r/2 = u ∧
    r*((1-u)/2+1/2) + r*((1-u)/2+1/2) + (1-2*r)*u = value*u := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h₁ : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h₂ : Real.sqrt 2 < 3/2 := by nlinarith
  dsimp only [value]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by ring,?_⟩
  linarith only [h]

end Three.Rank
#print axioms Three.Rank.upper
#print axioms Three.Rank.equality
