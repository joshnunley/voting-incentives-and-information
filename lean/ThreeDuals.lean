import ThreeProgram

/-! # Upper bounds for one to twenty-four voters from a few profiles each -/

noncomputable section
namespace Voting
namespace Triple
open Three.LP
variable {α r : ℝ} {g : ℕ → ℝ}

theorem dual1 (p : Feasible 1 α g r) : r ≤ 1 := by
  have h1 := p.compare 0 0 1 0 0 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  linarith only [p.bottom, h1, p.odd 1 0 rfl]

theorem dual2 (p : Feasible 2 α g r) : r ≤ 2 / 3 := by
  have h1 := p.compare 0 0 1 0 1 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 1 1 0 0 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  linarith only [p.bottom, h1, h2, p.odd 1 1 rfl, p.odd 2 0 rfl]

theorem dual3 (p : Feasible 3 α g r) : r ≤ 2 / 3 := by
  have h0 := p.compare 0 1 0 1 1 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  linarith only [h0, p.odd 2 1 rfl, p.odd 3 0 rfl]

theorem dual4 (p : Feasible 4 α g r) : r ≤ 2 / 3 := by
  have h0 := p.compare 0 1 1 1 1 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  linarith only [h0, p.odd 2 2 rfl, p.odd 3 1 rfl, p.odd 4 0 rfl]

theorem dual5 (p : Feasible 5 α g r) : r ≤ 11 / 17 := by
  have h0 := p.compare 0 1 1 1 2 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 1 2 0 2 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 2 0 2 1 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  linarith only [h0, h1, h2, p.odd 3 2 rfl, p.odd 4 1 rfl, p.odd 5 0 rfl]

theorem dual6 (p : Feasible 6 α g r) : r ≤ 23 / 36 := by
  have h1 := p.lower 0 (by norm_num)
  norm_num at h1
  have h2 := p.compare 0 0 3 0 3 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 3 0 2 1 0 rfl
  norm_num [Three.LP.welfare, q] at h3
  have h4 := p.compare 0 3 2 0 0 1 rfl
  norm_num [Three.LP.welfare, q] at h4
  linarith only [p.bottom, h1, h2, h3, h4, p.odd 3 3 rfl, p.odd 4 2 rfl, p.odd 5 1 rfl, p.odd 6
    0 rfl]

theorem dual7 (p : Feasible 7 α g r) : r ≤ 11 / 17 := by
  have h0 := p.compare 0 0 3 0 4 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 2 1 2 2 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 4 0 2 0 1 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 4 0 2 1 0 rfl
  norm_num [Three.LP.welfare, q] at h3
  linarith only [h0, h1, h2, h3, p.odd 4 3 rfl, p.odd 5 2 rfl, p.odd 6 1 rfl, p.odd 7 0 rfl]

theorem dual8 (p : Feasible 8 α g r) : r ≤ 12 / 19 := by
  have h0 := p.compare 0 0 4 0 4 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 4 0 3 1 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  linarith only [h0, h1, p.odd 4 4 rfl, p.odd 5 3 rfl, p.odd 6 2 rfl, p.odd 7 1 rfl, p.odd 8 0
    rfl]

theorem dual9 (p : Feasible 9 α g r) : r ≤ 643 / 1004 := by
  have h1 := p.lower 0 (by norm_num)
  norm_num at h1
  have h2 := p.lower 1 (by norm_num)
  norm_num at h2
  have h3 := p.compare 0 0 4 0 5 0 rfl
  norm_num [Three.LP.welfare, q] at h3
  have h4 := p.compare 0 4 0 3 2 0 rfl
  norm_num [Three.LP.welfare, q] at h4
  have h5 := p.compare 0 4 3 0 0 2 rfl
  norm_num [Three.LP.welfare, q] at h5
  have h6 := p.compare 0 5 0 3 0 1 rfl
  norm_num [Three.LP.welfare, q] at h6
  linarith only [p.bottom, h1, h2, h3, h4, h5, h6, p.odd 5 4 rfl, p.odd 6 3 rfl, p.odd 7 2 rfl,
    p.odd 8 1 rfl, p.odd 9 0 rfl]

theorem dual10 (p : Feasible 10 α g r) : r ≤ 567 / 893 := by
  have h0 := p.compare 0 0 5 0 5 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 5 0 3 2 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 5 0 4 1 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 6 0 3 0 1 rfl
  norm_num [Three.LP.welfare, q] at h3
  linarith only [h0, h1, h2, h3, p.odd 5 5 rfl, p.odd 6 4 rfl, p.odd 7 3 rfl, p.odd 8 2 rfl,
    p.odd 9 1 rfl, p.odd 10 0 rfl]

theorem dual11 (p : Feasible 11 α g r) : r ≤ 1532 / 2411 := by
  have h0 := p.compare 0 0 5 0 6 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 1 5 0 5 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 5 0 4 2 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 6 0 4 0 1 rfl
  norm_num [Three.LP.welfare, q] at h3
  linarith only [h0, h1, h2, h3, p.odd 6 5 rfl, p.odd 7 4 rfl, p.odd 8 3 rfl, p.odd 9 2 rfl,
    p.odd 10 1 rfl, p.odd 11 0 rfl]

theorem dual12 (p : Feasible 12 α g r) : r ≤ 40 / 63 := by
  have h0 := p.compare 0 0 6 0 6 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 5 0 5 2 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 6 0 4 1 1 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 6 0 4 2 0 rfl
  norm_num [Three.LP.welfare, q] at h3
  linarith only [h0, h1, h2, h3, p.odd 6 6 rfl, p.odd 7 5 rfl, p.odd 8 4 rfl, p.odd 9 3 rfl,
    p.odd 10 2 rfl, p.odd 11 1 rfl, p.odd 12 0 rfl]

theorem dual13 (p : Feasible 13 α g r) : r ≤ 4694 / 7403 := by
  have h0 := p.compare 0 0 6 0 7 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 1 6 0 6 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 6 0 5 2 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  linarith only [h0, h1, h2, p.odd 7 6 rfl, p.odd 8 5 rfl, p.odd 9 4 rfl, p.odd 10 3 rfl, p.odd
    11 2 rfl, p.odd 12 1 rfl, p.odd 13 0 rfl]

theorem dual14 (p : Feasible 14 α g r) : r ≤ 475 / 751 := by
  have h0 := p.compare 0 0 7 0 7 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 6 0 5 3 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 7 0 5 1 1 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 7 0 5 2 0 rfl
  norm_num [Three.LP.welfare, q] at h3
  linarith only [h0, h1, h2, h3, p.odd 7 7 rfl, p.odd 8 6 rfl, p.odd 9 5 rfl, p.odd 10 4 rfl,
    p.odd 11 3 rfl, p.odd 12 2 rfl, p.odd 13 1 rfl, p.odd 14 0 rfl]

theorem dual15 (p : Feasible 15 α g r) : r ≤ 37757 / 59445 := by
  have h0 := p.compare 0 0 7 0 8 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 1 7 0 7 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 7 0 6 2 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 8 0 5 1 1 rfl
  norm_num [Three.LP.welfare, q] at h3
  have h4 := p.compare 0 8 0 5 2 0 rfl
  norm_num [Three.LP.welfare, q] at h4
  linarith only [h0, h1, h2, h3, h4, p.odd 8 7 rfl, p.odd 9 6 rfl, p.odd 10 5 rfl, p.odd 11 4
    rfl, p.odd 12 3 rfl, p.odd 13 2 rfl, p.odd 14 1 rfl, p.odd 15 0 rfl]

theorem dual16 (p : Feasible 16 α g r) : r ≤ 12 / 19 := by
  have h0 := p.compare 0 0 8 0 8 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 8 0 6 2 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  linarith only [h0, h1, p.odd 8 8 rfl, p.odd 9 7 rfl, p.odd 10 6 rfl, p.odd 11 5 rfl, p.odd 12
    4 rfl, p.odd 13 3 rfl, p.odd 14 2 rfl, p.odd 15 1 rfl, p.odd 16 0 rfl]

theorem dual17 (p : Feasible 17 α g r) : r ≤ 4300 / 6783 := by
  have h0 := p.compare 0 0 8 0 9 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 7 0 7 3 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 8 0 6 3 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 9 0 6 1 1 rfl
  norm_num [Three.LP.welfare, q] at h3
  have h4 := p.compare 0 9 0 6 2 0 rfl
  norm_num [Three.LP.welfare, q] at h4
  linarith only [h0, h1, h2, h3, h4, p.odd 9 8 rfl, p.odd 10 7 rfl, p.odd 11 6 rfl, p.odd 12 5
    rfl, p.odd 13 4 rfl, p.odd 14 3 rfl, p.odd 15 2 rfl, p.odd 16 1 rfl, p.odd 17 0 rfl]

theorem dual18 (p : Feasible 18 α g r) : r ≤ 8167 / 12903 := by
  have h0 := p.compare 0 0 9 0 9 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 8 0 7 3 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 9 0 6 3 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 9 0 7 2 0 rfl
  norm_num [Three.LP.welfare, q] at h3
  have h4 := p.compare 0 10 0 6 1 1 rfl
  norm_num [Three.LP.welfare, q] at h4
  linarith only [h0, h1, h2, h3, h4, p.odd 9 9 rfl, p.odd 10 8 rfl, p.odd 11 7 rfl, p.odd 12 6
    rfl, p.odd 13 5 rfl, p.odd 14 4 rfl, p.odd 15 3 rfl, p.odd 16 2 rfl, p.odd 17 1 rfl, p.odd 18
    0 rfl]

theorem dual19 (p : Feasible 19 α g r) : r ≤ 238101 / 376231 := by
  have h0 := p.compare 0 0 9 0 10 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 1 9 0 9 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 8 0 7 4 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 9 0 7 3 0 rfl
  norm_num [Three.LP.welfare, q] at h3
  have h4 := p.compare 0 10 0 7 1 1 rfl
  norm_num [Three.LP.welfare, q] at h4
  linarith only [h0, h1, h2, h3, h4, p.odd 10 9 rfl, p.odd 11 8 rfl, p.odd 12 7 rfl, p.odd 13 6
    rfl, p.odd 14 5 rfl, p.odd 15 4 rfl, p.odd 16 3 rfl, p.odd 17 2 rfl, p.odd 18 1 rfl, p.odd 19
    0 rfl]

theorem dual20 (p : Feasible 20 α g r) : r ≤ 498 / 787 := by
  have h0 := p.compare 0 0 10 0 10 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 8 0 8 4 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 10 0 7 2 1 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 10 0 7 3 0 rfl
  norm_num [Three.LP.welfare, q] at h3
  linarith only [h0, h1, h2, h3, p.odd 10 10 rfl, p.odd 11 9 rfl, p.odd 12 8 rfl, p.odd 13 7
    rfl, p.odd 14 6 rfl, p.odd 15 5 rfl, p.odd 16 4 rfl, p.odd 17 3 rfl, p.odd 18 2 rfl, p.odd 19
    1 rfl, p.odd 20 0 rfl]

theorem dual21 (p : Feasible 21 α g r) : r ≤ 508 / 803 := by
  have h0 := p.compare 0 0 10 0 11 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 1 10 0 10 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 10 0 8 3 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  linarith only [h0, h1, h2, p.odd 11 10 rfl, p.odd 12 9 rfl, p.odd 13 8 rfl, p.odd 14 7 rfl,
    p.odd 15 6 rfl, p.odd 16 5 rfl, p.odd 17 4 rfl, p.odd 18 3 rfl, p.odd 19 2 rfl, p.odd 20 1
    rfl, p.odd 21 0 rfl]

theorem dual22 (p : Feasible 22 α g r) : r ≤ 2268 / 3589 := by
  have h0 := p.compare 0 0 11 0 11 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 9 0 9 4 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 11 0 8 2 1 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 11 0 8 3 0 rfl
  norm_num [Three.LP.welfare, q] at h3
  linarith only [h0, h1, h2, h3, p.odd 11 11 rfl, p.odd 12 10 rfl, p.odd 13 9 rfl, p.odd 14 8
    rfl, p.odd 15 7 rfl, p.odd 16 6 rfl, p.odd 17 5 rfl, p.odd 18 4 rfl, p.odd 19 3 rfl, p.odd 20
    2 rfl, p.odd 21 1 rfl, p.odd 22 0 rfl]

theorem dual23 (p : Feasible 23 α g r) : r ≤ 214431 / 338669 := by
  have h0 := p.compare 0 0 11 0 12 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 10 0 9 4 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  have h2 := p.compare 0 11 0 9 3 0 rfl
  norm_num [Three.LP.welfare, q] at h2
  have h3 := p.compare 0 12 0 8 1 2 rfl
  norm_num [Three.LP.welfare, q] at h3
  have h4 := p.compare 0 12 0 8 2 1 rfl
  norm_num [Three.LP.welfare, q] at h4
  have h5 := p.compare 0 12 0 8 3 0 rfl
  norm_num [Three.LP.welfare, q] at h5
  linarith only [h0, h1, h2, h3, h4, h5, p.odd 12 11 rfl, p.odd 13 10 rfl, p.odd 14 9 rfl,
    p.odd 15 8 rfl, p.odd 16 7 rfl, p.odd 17 6 rfl, p.odd 18 5 rfl, p.odd 19 4 rfl, p.odd 20 3
    rfl, p.odd 21 2 rfl, p.odd 22 1 rfl, p.odd 23 0 rfl]

theorem dual24 (p : Feasible 24 α g r) : r ≤ 12 / 19 := by
  have h0 := p.compare 0 0 12 0 12 0 rfl
  norm_num [Three.LP.welfare, q] at h0
  have h1 := p.compare 0 12 0 9 3 0 rfl
  norm_num [Three.LP.welfare, q] at h1
  linarith only [h0, h1, p.odd 12 12 rfl, p.odd 13 11 rfl, p.odd 14 10 rfl, p.odd 15 9 rfl,
    p.odd 16 8 rfl, p.odd 17 7 rfl, p.odd 18 6 rfl, p.odd 19 5 rfl, p.odd 20 4 rfl, p.odd 21 3
    rfl, p.odd 22 2 rfl, p.odd 23 1 rfl, p.odd 24 0 rfl]

end Triple
end Voting

#print axioms Voting.Triple.dual1
#print axioms Voting.Triple.dual24
