import ThreeCheck

/-! # Feasible coefficients for 23 voters, checked on every profile -/

namespace Voting
namespace Triple

set_option maxRecDepth 100000 in
theorem checks23 : lists 23
    [0, 6728150, 6728150, 6728150, 6728150, 7822980, 12364560, 12364560, 15391090, 27370200,
    44140954, 58078020, 69696770, 83633836, 100404590, 112383700, 115410230, 115410230,
    119951810, 121046640, 121046640, 121046640, 121046640, 127774790] 100972300 484296670 63887395 = true ∧
    rows 23
    [0, 6728150, 6728150, 6728150, 6728150, 7822980, 12364560, 12364560, 15391090, 27370200,
    44140954, 58078020, 69696770, 83633836, 100404590, 112383700, 115410230, 115410230,
    119951810, 121046640, 121046640, 121046640, 121046640, 127774790]
      8816460510 302916900 69 29974367280 8816460510 = true := by
  decide +kernel

theorem reaches23 : Achieves 23 (214431 / 338669) := by
  have h := feasible_of_checks (n := 23) (A := 100972300) (D := 484296670) (M := 63887395) (R := 306636330)
    (by norm_num) (by norm_num) checks23.1 checks23.2
  have e : ((306636330 : ℕ) : ℝ) / (484296670 : ℕ) = 214431 / 338669 := by norm_num
  rw [e] at h
  exact (finite_program (by norm_num)).mpr ⟨_, _, h⟩

end Triple
end Voting

#print axioms Voting.Triple.reaches23
