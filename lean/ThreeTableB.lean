import ThreeCheck

/-! # Feasible coefficients for 17 to 19 voters, checked on every profile -/

namespace Voting
namespace Triple

set_option maxRecDepth 100000 in
theorem checks17 : lists 17
    [0, 4890, 4890, 4890, 6094, 6094, 14421, 30426, 51315, 66495, 87384, 103389, 111716, 111716,
    112920, 112920, 112920, 117810] 94248 447678 58905 = true ∧
    rows 17
    [0, 4890, 4890, 4890, 6094, 6094, 14421, 30426, 51315, 66495, 87384, 103389, 111716, 111716,
    112920, 112920, 112920, 117810]
      6008310 282744 51 20482110 6008310 = true := by
  decide +kernel

theorem reaches17 : Achieves 17 (4300 / 6783) := by
  have h := feasible_of_checks (n := 17) (A := 94248) (D := 447678) (M := 58905) (R := 283800)
    (by norm_num) (by norm_num) checks17.1 checks17.2
  have e : ((283800 : ℕ) : ℝ) / (447678 : ℕ) = 4300 / 6783 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks18 : lists 18
    [0, 919, 919, 919, 1218, 1838, 1838, 3570, 5170, 6862, 8554, 10154, 11886, 11886, 12506,
    12805, 12805, 12805, 13724] 10440 51612 6862 = true ∧
    rows 18
    [0, 919, 919, 919, 1218, 1838, 1838, 3570, 5170, 6862, 8554, 10154, 11886, 11886, 12506,
    12805, 12805, 12805, 13724]
      741096 31320 54 2505168 741096 = true := by
  decide +kernel

theorem reaches18 : Achieves 18 (8167 / 12903) := by
  have h := feasible_of_checks (n := 18) (A := 10440) (D := 51612) (M := 6862) (R := 32668)
    (by norm_num) (by norm_num) checks18.1 checks18.2
  have e : ((32668 : ℕ) : ℝ) / (51612 : ℕ) = 8167 / 12903 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks19 : lists 19
    [0, 1889748, 1889748, 1889748, 1889748, 3995288, 5829912, 5829912, 11537559, 17352720,
    21690900, 27506061, 33213708, 33213708, 35048332, 37153872, 37153872, 37153872, 37153872,
    39043620] 31856616 148987476 19521810 = true ∧
    rows 19
    [0, 1889748, 1889748, 1889748, 1889748, 3995288, 5829912, 5829912, 11537559, 17352720,
    21690900, 27506061, 33213708, 33213708, 35048332, 37153872, 37153872, 37153872, 37153872,
    39043620]
      2225486340 95569848 57 7599902112 2225486340 = true := by
  decide +kernel

theorem reaches19 : Achieves 19 (238101 / 376231) := by
  have h := feasible_of_checks (n := 19) (A := 31856616) (D := 148987476) (M := 19521810) (R := 94287996)
    (by norm_num) (by norm_num) checks19.1 checks19.2
  have e : ((94287996 : ℕ) : ℝ) / (148987476 : ℕ) = 238101 / 376231 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

end Triple
end Voting

#print axioms Voting.Triple.reaches17
#print axioms Voting.Triple.reaches18
#print axioms Voting.Triple.reaches19
