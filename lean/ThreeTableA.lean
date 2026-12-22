import ThreeCheck

/-! # Feasible coefficients for 1 to 16 voters, checked on every profile -/

namespace Voting
namespace Triple

set_option maxRecDepth 100000 in
theorem checks1 : lists 1
    [0, 0] 1 1 0 = true ∧
    rows 1
    [0, 0]
      0 3 3 3 0 = true := by
  decide +kernel

theorem reaches1 : Achieves 1 (1) := by
  have h := feasible_of_checks (n := 1) (A := 1) (D := 1) (M := 0) (R := 1)
    (by norm_num) (by norm_num) checks1.1 checks1.2
  have e : ((1 : ℕ) : ℝ) / (1 : ℕ) = 1 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks2 : lists 2
    [0, 1, 2] 0 6 1 = true ∧
    rows 2
    [0, 1, 2]
      12 0 6 36 12 = true := by
  decide +kernel

theorem reaches2 : Achieves 2 (2 / 3) := by
  have h := feasible_of_checks (n := 2) (A := 0) (D := 6) (M := 1) (R := 4)
    (by norm_num) (by norm_num) checks2.1 checks2.2
  have e : ((4 : ℕ) : ℝ) / (6 : ℕ) = 2 / 3 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks3 : lists 3
    [0, 1, 5, 6] 6 24 3 = true ∧
    rows 3
    [0, 1, 5, 6]
      54 18 9 198 54 = true := by
  decide +kernel

theorem reaches3 : Achieves 3 (2 / 3) := by
  have h := feasible_of_checks (n := 3) (A := 6) (D := 24) (M := 3) (R := 16)
    (by norm_num) (by norm_num) checks3.1 checks3.2
  have e : ((16 : ℕ) : ℝ) / (24 : ℕ) = 2 / 3 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks4 : lists 4
    [0, 0, 1, 2, 2] 0 6 1 = true ∧
    rows 4
    [0, 0, 1, 2, 2]
      24 0 12 72 24 = true := by
  decide +kernel

theorem reaches4 : Achieves 4 (2 / 3) := by
  have h := feasible_of_checks (n := 4) (A := 0) (D := 6) (M := 1) (R := 4)
    (by norm_num) (by norm_num) checks4.1 checks4.2
  have e : ((4 : ℕ) : ℝ) / (6 : ℕ) = 2 / 3 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks5 : lists 5
    [0, 0, 1, 3, 4, 4] 5 17 2 = true ∧
    rows 5
    [0, 0, 1, 3, 4, 4]
      60 15 15 225 60 = true := by
  decide +kernel

theorem reaches5 : Achieves 5 (11 / 17) := by
  have h := feasible_of_checks (n := 5) (A := 5) (D := 17) (M := 2) (R := 11)
    (by norm_num) (by norm_num) checks5.1 checks5.2
  have e : ((11 : ℕ) : ℝ) / (17 : ℕ) = 11 / 17 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks6 : lists 6
    [0, 0, 0, 5, 10, 10, 10] 6 36 5 = true ∧
    rows 6
    [0, 0, 0, 5, 10, 10, 10]
      180 18 18 594 180 = true := by
  decide +kernel

theorem reaches6 : Achieves 6 (23 / 36) := by
  have h := feasible_of_checks (n := 6) (A := 6) (D := 36) (M := 5) (R := 23)
    (by norm_num) (by norm_num) checks6.1 checks6.2
  have e : ((23 : ℕ) : ℝ) / (36 : ℕ) = 23 / 36 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks7 : lists 7
    [0, 2, 10, 30, 60, 80, 88, 90] 70 340 45 = true ∧
    rows 7
    [0, 2, 10, 30, 60, 80, 88, 90]
      1890 210 21 6510 1890 = true := by
  decide +kernel

theorem reaches7 : Achieves 7 (11 / 17) := by
  have h := feasible_of_checks (n := 7) (A := 70) (D := 340) (M := 45) (R := 220)
    (by norm_num) (by norm_num) checks7.1 checks7.2
  have e : ((220 : ℕ) : ℝ) / (340 : ℕ) = 11 / 17 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks8 : lists 8
    [0, 27, 47, 81, 130, 179, 213, 233, 260] 208 988 130 = true ∧
    rows 8
    [0, 27, 47, 81, 130, 179, 213, 233, 260]
      6240 624 24 21216 6240 = true := by
  decide +kernel

theorem reaches8 : Achieves 8 (12 / 19) := by
  have h := feasible_of_checks (n := 8) (A := 208) (D := 988) (M := 130) (R := 624)
    (by norm_num) (by norm_num) checks8.1 checks8.2
  have e : ((624 : ℕ) : ℝ) / (988 : ℕ) = 12 / 19 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks9 : lists 9
    [0, 0, 0, 46, 531, 1033, 1518, 1564, 1564, 1564] 1332 6024 782 = true ∧
    rows 9
    [0, 0, 0, 46, 531, 1033, 1518, 1564, 1564, 1564]
      42228 3996 27 146394 42228 = true := by
  decide +kernel

theorem reaches9 : Achieves 9 (643 / 1004) := by
  have h := feasible_of_checks (n := 9) (A := 1332) (D := 6024) (M := 782) (R := 3858)
    (by norm_num) (by norm_num) checks9.1 checks9.2
  have e : ((3858 : ℕ) : ℝ) / (6024 : ℕ) = 643 / 1004 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks10 : lists 10
    [0, 435, 536, 804, 1740, 2892, 4044, 4980, 5248, 5349, 5784] 4080 21432 2892 = true ∧
    rows 10
    [0, 435, 536, 804, 1740, 2892, 4044, 4980, 5248, 5349, 5784]
      173520 12240 30 581760 173520 = true := by
  decide +kernel

theorem reaches10 : Achieves 10 (567 / 893) := by
  have h := feasible_of_checks (n := 10) (A := 4080) (D := 21432) (M := 2892) (R := 13608)
    (by norm_num) (by norm_num) checks10.1 checks10.2
  have e : ((13608 : ℕ) : ℝ) / (21432 : ℕ) = 567 / 893 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks11 : lists 11
    [0, 0, 0, 0, 952, 3004, 4506, 6558, 7510, 7510, 7510, 7510] 6402 28932 3755 = true ∧
    rows 11
    [0, 0, 0, 0, 952, 3004, 4506, 6558, 7510, 7510, 7510, 7510]
      247830 19206 33 854502 247830 = true := by
  decide +kernel

theorem reaches11 : Achieves 11 (1532 / 2411) := by
  have h := feasible_of_checks (n := 11) (A := 6402) (D := 28932) (M := 3755) (R := 18384)
    (by norm_num) (by norm_num) checks11.1 checks11.2
  have e : ((18384 : ℕ) : ℝ) / (28932 : ℕ) = 1532 / 2411 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks12 : lists 12
    [0, 27, 27, 46, 54, 174, 306, 438, 558, 566, 585, 585, 612] 432 2268 306 = true ∧
    rows 12
    [0, 27, 27, 46, 54, 174, 306, 438, 558, 566, 585, 585, 612]
      22032 1296 36 73872 22032 = true := by
  decide +kernel

theorem reaches12 : Achieves 12 (40 / 63) := by
  have h := feasible_of_checks (n := 12) (A := 432) (D := 2268) (M := 306) (R := 1440)
    (by norm_num) (by norm_num) checks12.1 checks12.2
  have e : ((1440 : ℕ) : ℝ) / (2268 : ℕ) = 40 / 63 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks13 : lists 13
    [0, 74249, 74249, 103983, 154077, 265251, 370755, 519057, 624561, 735735, 785829, 815563,
    815563, 889812] 750750 3420186 444906 = true ∧
    rows 13
    [0, 74249, 74249, 103983, 154077, 265251, 370755, 519057, 624561, 735735, 785829, 815563,
    815563, 889812]
      34702668 2252250 39 119279160 34702668 = true := by
  decide +kernel

theorem reaches13 : Achieves 13 (4694 / 7403) := by
  have h := feasible_of_checks (n := 13) (A := 750750) (D := 3420186) (M := 444906) (R := 2168628)
    (by norm_num) (by norm_num) checks13.1 checks13.2
  have e : ((2168628 : ℕ) : ℝ) / (3420186 : ℕ) = 4694 / 7403 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks14 : lists 14
    [0, 15, 15, 15, 41, 41, 121, 199, 277, 357, 357, 383, 383, 383, 398] 308 1502 199 = true ∧
    rows 14
    [0, 15, 15, 15, 41, 41, 121, 199, 277, 357, 357, 383, 383, 383, 398]
      16716 924 42 56616 16716 = true := by
  decide +kernel

theorem reaches14 : Achieves 14 (475 / 751) := by
  have h := feasible_of_checks (n := 14) (A := 308) (D := 1502) (M := 199) (R := 950)
    (by norm_num) (by norm_num) checks14.1 checks14.2
  have e : ((950 : ℕ) : ℝ) / (1502 : ℕ) = 475 / 751 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks15 : lists 15
    [0, 394422, 394422, 415184, 793386, 845460, 1807806, 3111570, 4148760, 5452524, 6414870,
    6466944, 6845146, 6865908, 6865908, 7260330] 5682600 27463590 3630165 = true ∧
    rows 15
    [0, 394422, 394422, 415184, 793386, 845460, 1807806, 3111570, 4148760, 5452524, 6414870,
    6466944, 6845146, 6865908, 6865908, 7260330]
      326714850 17047800 45 1111682880 326714850 = true := by
  decide +kernel

theorem reaches15 : Achieves 15 (37757 / 59445) := by
  have h := feasible_of_checks (n := 15) (A := 5682600) (D := 27463590) (M := 3630165) (R := 17443734)
    (by norm_num) (by norm_num) checks15.1 checks15.2
  have e : ((17443734 : ℕ) : ℝ) / (27463590 : ℕ) = 37757 / 59445 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

set_option maxRecDepth 100000 in
theorem checks16 : lists 16
    [0, 25600, 25600, 28224, 43365, 47040, 76800, 102360, 134400, 166440, 192000, 221760, 225435,
    240576, 243200, 243200, 268800] 215040 1021440 134400 = true ∧
    rows 16
    [0, 25600, 25600, 28224, 43365, 47040, 76800, 102360, 134400, 166440, 192000, 221760, 225435,
    240576, 243200, 243200, 268800]
      12902400 645120 48 43868160 12902400 = true := by
  decide +kernel

theorem reaches16 : Achieves 16 (12 / 19) := by
  have h := feasible_of_checks (n := 16) (A := 215040) (D := 1021440) (M := 134400) (R := 645120)
    (by norm_num) (by norm_num) checks16.1 checks16.2
  have e : ((645120 : ℕ) : ℝ) / (1021440 : ℕ) = 12 / 19 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

end Triple
end Voting

#print axioms Voting.Triple.reaches1
#print axioms Voting.Triple.reaches2
#print axioms Voting.Triple.reaches3
#print axioms Voting.Triple.reaches4
#print axioms Voting.Triple.reaches5
#print axioms Voting.Triple.reaches6
#print axioms Voting.Triple.reaches7
#print axioms Voting.Triple.reaches8
#print axioms Voting.Triple.reaches9
#print axioms Voting.Triple.reaches10
#print axioms Voting.Triple.reaches11
#print axioms Voting.Triple.reaches12
#print axioms Voting.Triple.reaches13
#print axioms Voting.Triple.reaches14
#print axioms Voting.Triple.reaches15
#print axioms Voting.Triple.reaches16
