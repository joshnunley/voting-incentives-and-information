import ThreeCheck

/-! # Feasible coefficients for 24 voters, checked on every profile -/

namespace Voting
namespace Triple

set_option maxRecDepth 100000 in
theorem checks24 : lists 24
    [0, 31655, 31655, 31655, 31655, 31655, 55510, 96915, 96915, 100555, 168259, 253295, 300300,
    347305, 432341, 500045, 503685, 503685, 545090, 568945, 568945, 568945, 568945, 568945,
    600600] 480480 2282280 300300 = true ∧
    rows 24
    [0, 31655, 31655, 31655, 31655, 31655, 55510, 96915, 96915, 100555, 168259, 253295, 300300,
    347305, 432341, 500045, 503685, 503685, 545090, 568945, 568945, 568945, 568945, 568945,
    600600]
      43243200 1441440 72 147026880 43243200 = true := by
  decide +kernel

theorem reaches24 : Achieves 24 (12 / 19) := by
  have h := feasible_of_checks (n := 24) (A := 480480) (D := 2282280) (M := 300300) (R := 1441440)
    (by norm_num) (by norm_num) checks24.1 checks24.2
  have e : ((1441440 : ℕ) : ℝ) / (2282280 : ℕ) = 12 / 19 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

end Triple
end Voting

#print axioms Voting.Triple.reaches24
