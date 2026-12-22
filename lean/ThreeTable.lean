import ThreeDuals
import ThreeTableA
import ThreeTableB
import ThreeTableC
import ThreeTableD
import ThreeTableE
import ThreeTableF

/-! # The exact strategyproof optimum for one to twenty-four voters -/

noncomputable section
namespace Voting
namespace Triple

/-- The displayed table. -/
def fraction : ℕ → ℝ
  | 1 => 1
  | 2 => 2 / 3
  | 3 => 2 / 3
  | 4 => 2 / 3
  | 5 => 11 / 17
  | 6 => 23 / 36
  | 7 => 11 / 17
  | 8 => 12 / 19
  | 9 => 643 / 1004
  | 10 => 567 / 893
  | 11 => 1532 / 2411
  | 12 => 40 / 63
  | 13 => 4694 / 7403
  | 14 => 475 / 751
  | 15 => 37757 / 59445
  | 16 => 12 / 19
  | 17 => 4300 / 6783
  | 18 => 8167 / 12903
  | 19 => 238101 / 376231
  | 20 => 498 / 787
  | 21 => 508 / 803
  | 22 => 2268 / 3589
  | 23 => 214431 / 338669
  | 24 => 12 / 19
  | _ => 0

/-- **The table of Section 9.** With three candidates under unit range, the largest welfare
fraction that a strategyproof rule secures is the displayed number for each size up to 24. -/
theorem finite_table {n : ℕ} (h₁ : 1 ≤ n) (h₂ : n ≤ 24) :
    IsGreatest {r | Achieves n r} (fraction n) := by
  have key : ∀ {n : ℕ} {v : ℝ}, 0 < n → Achieves n v →
      (∀ {α r : ℝ} {g : ℕ → ℝ}, Three.LP.Feasible n α g r → r ≤ v) →
      IsGreatest {r | Achieves n r} v := fun hn h hd => ⟨h, fun r hr => by
    obtain ⟨α, g, p⟩ := (finite_program hn).mp hr
    exact hd p⟩
  interval_cases n
  · exact key (by norm_num) reaches1 dual1
  · exact key (by norm_num) reaches2 dual2
  · exact key (by norm_num) reaches3 dual3
  · exact key (by norm_num) reaches4 dual4
  · exact key (by norm_num) reaches5 dual5
  · exact key (by norm_num) reaches6 dual6
  · exact key (by norm_num) reaches7 dual7
  · exact key (by norm_num) reaches8 dual8
  · exact key (by norm_num) reaches9 dual9
  · exact key (by norm_num) reaches10 dual10
  · exact key (by norm_num) reaches11 dual11
  · exact key (by norm_num) reaches12 dual12
  · exact key (by norm_num) reaches13 dual13
  · exact key (by norm_num) reaches14 dual14
  · exact key (by norm_num) reaches15 dual15
  · exact key (by norm_num) reaches16 dual16
  · exact key (by norm_num) reaches17 dual17
  · exact key (by norm_num) reaches18 dual18
  · exact key (by norm_num) reaches19 dual19
  · exact key (by norm_num) reaches20 dual20
  · exact key (by norm_num) reaches21 dual21
  · exact key (by norm_num) reaches22 dual22
  · exact key (by norm_num) reaches23 dual23
  · exact key (by norm_num) reaches24 dual24

end Triple
end Voting

#print axioms Voting.Triple.finite_table
