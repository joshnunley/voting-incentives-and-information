import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Three

/-- M controls the positive error on the four active intervals.
A is the positive excess of the scaled positional coefficient over the
optimal one, R the excess scaled target. The mesh radius h is 4/n.
The middle comparison also allows the half-step d on an odd electorate. -/
structure Evidence (h d A M R u b a c : ℝ) : Prop where
  radius : 0 ≤ h
  fine : h ≤ 1/1000
  low : 0 ≤ d
  high : d ≤ h
  pos : 0 ≤ A
  target : 0 ≤ R
  slope : a ≤ 9
  curve : c ≤ 1
  sign : 0 ≤ u
  anchor : A ≤ h^2 + 3*h*u + 0.001*A
  transfer : M ≤ 52/100*M + (64*h^2 + A)/(62/100)
  contact : b ≤ 26*h^2 + 4/100*M
  minus : 5*R ≤ b + d*a + c*d^2 - (4-d)*u + A
  plus : 5*R ≤ b - d*a + c*d^2 + (4+d)*u + A

namespace Evidence
variable {h d A M R u b a c : ℝ}

theorem weighted (p : Evidence h d A M R u b a c) :
    M ≤ 3.5*(64*h^2 + A) := by
  linarith only [p.transfer,p.pos,sq_nonneg h]

theorem small_margin (p : Evidence h d A M R u b a c) :
    3.99*u ≤ 36*h^2 + 2*A + 9*h := by
  have hd : d^2 ≤ h^2 := pow_le_pow_left₀ p.low p.high 2
  have hc : c*d^2 ≤ h^2 := (mul_le_of_le_one_left (sq_nonneg _) p.curve).trans hd
  have hu : d*u ≤ 1/1000*u := mul_le_mul_of_nonneg_right (p.high.trans p.fine) p.sign
  have ha : d*a ≤ d*9 := mul_le_mul_of_nonneg_left p.slope p.low
  linarith only [p.weighted,p.contact,p.minus,p.target,p.pos,p.high,
    hc,hu,ha,p.sign,sq_nonneg h]

theorem positional (p : Evidence h d A M R u b a c) : A ≤ 8*h^2 := by
  have h₁ := mul_le_mul_of_nonneg_left p.small_margin p.radius
  have h₂ := mul_le_mul_of_nonneg_right p.fine (show 0 ≤ 36*h^2 + 2*A
    by have := p.pos; positivity)
  linarith only [h₁,h₂,p.anchor,p.pos,sq_nonneg h]

/-- Opposite margins remove all dependence on the unknown value u. -/
theorem paired (p : Evidence h d A M R u b a c) :
    5*R ≤ b + (c + a/4)*d^2 + A := by
  have hm := mul_le_mul_of_nonneg_left p.minus (show 0 ≤ 4+d by linarith only [p.low])
  have hp := mul_le_mul_of_nonneg_left p.plus (show 0 ≤ 4-d by linarith only [p.high,p.fine])
  linarith only [hm,hp]

theorem scaled (p : Evidence h d A M R u b a c) : R ≤ 9.5*h^2 := by
  have hd : d^2 ≤ h^2 := pow_le_pow_left₀ p.low p.high 2
  have hf := mul_le_mul_of_nonneg_right
    (show c+a/4 ≤ 13/4 by linarith only [p.curve,p.slope]) (sq_nonneg d)
  linarith only [p.positional,p.weighted,p.paired,p.contact,hd,hf,sq_nonneg h]

/-- A per-electorate welfare bound. No compatibility across sizes. -/
theorem finite_rate {n r opt : ℝ} (hn : 4000 ≤ n)
    (p : Evidence (4/n) d A M (19*(r-opt)) u b a c) : r ≤ opt + 8/n^2 := by
  have hh : 0 < n := by linarith
  have he := p.scaled
  have hi : 9.5*(4/n)^2 ≤ 19*(8/n^2) := by
    field_simp
    norm_num
  linarith only [he,hi]

end Evidence
end Three
#print axioms Three.Evidence.positional
#print axioms Three.Evidence.paired
#print axioms Three.Evidence.finite_rate
