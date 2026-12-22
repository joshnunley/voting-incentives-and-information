import ThreeCheck

/-! # Feasible coefficients for 20 to 21 voters, checked on every profile -/

namespace Voting
namespace Triple

set_option maxRecDepth 100000 in
theorem checks20 : lists 20
    [0, 26910, 26910, 26910, 29575, 43407, 62790, 62790, 132405, 219450, 285285, 351120, 438165,
    507780, 507780, 527163, 540995, 543660, 543660, 543660, 570570] 436800 2148510 285285 = true ∧
    rows 20
    [0, 26910, 26910, 26910, 29575, 43407, 62790, 62790, 132405, 219450, 285285, 351120, 438165,
    507780, 507780, 527163, 540995, 543660, 543660, 543660, 570570]
      34234200 1310400 60 115806600 34234200 = true := by
  decide +kernel

theorem reaches20 : Achieves 20 (498 / 787) := by
  have h := feasible_of_checks (n := 20) (A := 436800) (D := 2148510) (M := 285285) (R := 1359540)
    (by norm_num) (by norm_num) checks20.1 checks20.2
  have e : ((1359540 : ℕ) : ℝ) / (2148510 : ℕ) = 498 / 787 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks21 : lists 21
    [0, 313346, 313346, 313346, 341847, 548937, 669141, 669141, 1043394, 1511037, 1857735,
    2270565, 2617263, 3084906, 3459159, 3459159, 3579363, 3786453, 3814954, 3814954, 3814954,
    4128300] 3355506 15740406 2064150 = true ∧
    rows 21
    [0, 313346, 313346, 313346, 341847, 548937, 669141, 669141, 1043394, 1511037, 1857735,
    2270565, 2617263, 3084906, 3459159, 3459159, 3579363, 3786453, 3814954, 3814954, 3814954,
    4128300]
      260082900 10066518 63 887425308 260082900 = true := by
  decide +kernel

theorem reaches21 : Achieves 21 (508 / 803) := by
  have h := feasible_of_checks (n := 21) (A := 3355506) (D := 15740406) (M := 2064150) (R := 9957816)
    (by norm_num) (by norm_num) checks21.1 checks21.2
  have e : ((9957816 : ℕ) : ℝ) / (15740406 : ℕ) = 508 / 803 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

end Triple
end Voting

#print axioms Voting.Triple.reaches20
#print axioms Voting.Triple.reaches21
