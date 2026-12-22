import ThreeCheck

/-! # Feasible coefficients for 22 voters, checked on every profile -/

namespace Voting
namespace Triple

set_option maxRecDepth 100000 in
theorem checks22 : lists 22
    [0, 8826, 8826, 8826, 8826, 9002, 21399, 24045, 24045, 48741, 79515, 99435, 119355, 150129,
    174825, 174825, 177471, 189868, 190044, 190044, 190044, 190044, 198870] 157080 753690 99435 = true ∧
    rows 22
    [0, 8826, 8826, 8826, 8826, 9002, 21399, 24045, 24045, 48741, 79515, 99435, 119355, 150129,
    174825, 174825, 177471, 189868, 190044, 190044, 190044, 190044, 198870]
      13125420 471240 66 44559900 13125420 = true := by
  decide +kernel

theorem reaches22 : Achieves 22 (2268 / 3589) := by
  have h := feasible_of_checks (n := 22) (A := 157080) (D := 753690) (M := 99435) (R := 476280)
    (by norm_num) (by norm_num) checks22.1 checks22.2
  have e : ((476280 : ℕ) : ℝ) / (753690 : ℕ) = 2268 / 3589 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

end Triple
end Voting

#print axioms Voting.Triple.reaches22
