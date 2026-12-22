import GenOne

/-! # Lists that pay for their mass

The function `F` of the corollary on the convention that the `k` largest utilities sum to one. -/

noncomputable section
open Finset Filter Topology
namespace Voting

/-- The reward of the first `n` steps with caps `1/j` and price `z` on the mass. -/
def topGain (z : ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range n, x j * ((1 - mass x (j + 1)) / (j + 1) - z)

/-- Finite nonnegative lists of total at most one. -/
def TopLists : Type := {p : ℕ × (ℕ → ℝ) // (∀ j, 0 ≤ p.2 j) ∧ mass p.2 p.1 ≤ 1}

/-- The function `F`. -/
def topF (z : ℝ) : ℝ := ⨆ p : TopLists, topGain z p.1.1 p.1.2

theorem topGain_split (z : ℝ) (n : ℕ) (x : ℕ → ℝ) : topGain z n x = topGain 0 n x - z * mass x n := by
  unfold topGain mass
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem topGain_zero_nonneg {n : ℕ} {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (hs : mass x n ≤ 1) :
    0 ≤ topGain 0 n x := by
  refine sum_nonneg fun j hj => mul_nonneg (hx j) ?_
  rw [sub_zero]
  exact div_nonneg (by linarith [mass_mono hx (Nat.succ_le_of_lt (mem_range.mp hj))]) (by positivity)

/-- Positions after the first `q` give at most `1 / (q + 1)`. -/
theorem topGain_tail {z : ℝ} (hz : 0 ≤ z) {n : ℕ} {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (hs : mass x n ≤ 1)
    (q : ℕ) : topGain z n x ≤ topGain z (min n q) x + 1 / (q + 1) := by
  rcases le_total n q with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]
    have h₁ : topGain z n x = topGain z q x + ∑ j ∈ Ico q n, x j * ((1 - mass x (j + 1)) / (j + 1) - z) :=
      (sum_range_add_sum_Ico _ h).symm
    rw [h₁]
    refine add_le_add le_rfl ?_
    calc _ ≤ ∑ j ∈ Ico q n, x j * (1 / (q + 1)) := sum_le_sum fun j hj => by
          refine mul_le_mul_of_nonneg_left ?_ (hx j)
          have h₂ := mass_nonneg hx (j + 1)
          have h₃ : (1 - mass x (j + 1)) / (j + 1) ≤ 1 / ((j:ℝ) + 1) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h₄ : 1 / ((j:ℝ) + 1) ≤ 1 / (q + 1) := one_div_le_one_div_of_le (by positivity) (by
            have : (q:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
            linarith)
          linarith
      _ = (∑ j ∈ Ico q n, x j) * (1 / (q + 1)) := (sum_mul _ _ _).symm
      _ ≤ 1 * (1 / (q + 1)) := mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun j _ _ => hx j).trans hs) (by positivity)
      _ = _ := one_mul _

/-- Lists with caps `1/j` have value at most `C`. -/
theorem topGain_le_const {n : ℕ} {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (hs : mass x n ≤ 1) :
    topGain 0 n x ≤ expConst := by
  have h := capValue_bound recip_pos recip_antitone n zero_le_one x hx
  rw [one_pow, one_mul] at h
  refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (h.trans (capValue_recip n).1)
  have h₁ := mass_mono hx (Nat.succ_le_of_lt (mem_range.mp hj))
  have h₂ : cum x j = mass x (j + 1) := rfl
  rw [capReward, h₂, max_eq_left (by linarith), recip]
  ring

/-- The empty list. -/
def noTop : TopLists := ⟨(0, fun _ => 0), fun _ => le_rfl, by simp [mass]⟩

instance : Nonempty TopLists := ⟨noTop⟩

theorem topGain_le {z : ℝ} {n : ℕ} {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (hs : mass x n ≤ 1) :
    topGain z n x ≤ expConst + |z| := by
  rw [topGain_split]
  have h₁ := topGain_le_const hx hs
  have h₂ := mass_nonneg hx n
  have h₃ : -(z * mass x n) ≤ |z| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg h₂]
    exact mul_le_of_le_one_right (abs_nonneg z) hs
  linarith

theorem topF_bdd (z : ℝ) : BddAbove (Set.range fun p : TopLists => topGain z p.1.1 p.1.2) :=
  ⟨expConst + |z|, by rintro _ ⟨p, rfl⟩; exact topGain_le p.2.1 p.2.2⟩

theorem le_topF {z : ℝ} {n : ℕ} {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (hs : mass x n ≤ 1) :
    topGain z n x ≤ topF z := le_ciSup (topF_bdd z) (⟨(n, x), hx, hs⟩ : TopLists)

theorem topF_le {z c : ℝ} (h : ∀ (n : ℕ) (x : ℕ → ℝ), (∀ j, 0 ≤ x j) → mass x n ≤ 1 →
    topGain z n x ≤ c) : topF z ≤ c := ciSup_le fun p => h _ _ p.2.1 p.2.2

theorem topF_nonneg (z : ℝ) : 0 ≤ topF z := by
  have := le_topF (z := z) (n := 0) (x := fun _ => 0) (fun _ => le_rfl) (by simp [mass])
  simpa [topGain] using this

theorem topF_anti : Antitone topF := fun z z' h => topF_le fun n x hx hs => by
  refine le_trans ?_ (le_topF hx hs)
  rw [topGain_split z, topGain_split z']
  have := mul_le_mul_of_nonneg_right h (mass_nonneg hx n)
  linarith

theorem topF_shift {z z' : ℝ} (h : z ≤ z') : topF z ≤ topF z' + (z' - z) := topF_le fun n x hx hs => by
  have h₁ := le_topF (z := z') hx hs
  rw [topGain_split] at h₁ ⊢
  have := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)
  linarith

theorem topF_continuous : Continuous topF := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun z z' => ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total z z' with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (topF_anti h)), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [topF_shift h]
  · rw [abs_of_nonpos (sub_nonpos.mpr (topF_anti h)), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [topF_shift h]

/-- `F(0) = C`. -/
theorem topF_zero : topF 0 = expConst := by
  refine le_antisymm (topF_le fun n x hx hs => topGain_le_const hx hs) ?_
  refine le_of_tendsto' capValue_recip_tendsto fun n => ?_
  obtain ⟨x, hx, hc, _, he⟩ := capValue_attained recip_pos recip_antitone n
  have hs : mass x n ≤ 1 := by
    rcases n with _ | n
    · simp [mass]
    · exact hc n
  rw [← he]
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (le_topF hx hs)
  have h₂ : cum x j = mass x (j + 1) := rfl
  have h₃ := hc j
  rw [h₂] at h₃
  rw [capReward, h₂, max_eq_left (by linarith), recip]
  ring

/-- Lists starting at the second rank have value at most `D`. -/
theorem second_bound {n : ℕ} {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∑ j ∈ range n, x (j + 1) * (1 / ((j:ℝ) + 2) * max (1 - mass x (j + 2)) 0) ≤ secondConst := by
  have h := score_le_back recip_pos recip_antitone n 1 1 (fun j => x (j + 1)) fun j => hx _
  rw [max_eq_left zero_le_one, one_pow, one_mul] at h
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hx _)).trans (h.trans (second_le n))
  have h₁ : mass x (j + 2) = cum (fun i => x (i + 1)) j + x 0 := sum_range_succ' _ _
  have h₂ : recip (1 + j) = 1 / ((j:ℝ) + 2) := by unfold recip; congr 1; push_cast; ring
  change _ ≤ recip (1 + j) * max (1 - cum (fun i => x (i + 1)) j) 0
  rw [h₂]
  exact mul_le_mul_of_nonneg_left (max_le_max (by linarith [hx 0]) le_rfl) (by positivity)

/-- A good list starting at the second rank. -/
theorem second_list (n : ℕ) : ∃ y : ℕ → ℝ, (∀ j, 0 ≤ y j) ∧ (∀ j, mass y (j + 1) ≤ 1) ∧
    ∑ j ∈ range n, y j * (1 / ((j:ℝ) + 2) * (1 - mass y (j + 1))) = back recip n 1 := by
  obtain ⟨y, hy, hc, _, he⟩ := back_attained recip_pos recip_antitone n 1 1 zero_le_one
  refine ⟨y, hy, hc, ?_⟩
  rw [one_pow, one_mul] at he
  rw [← he]
  refine sum_congr rfl fun j _ => ?_
  have h₂ : recip (1 + j) = 1 / ((j:ℝ) + 2) := by unfold recip; congr 1; push_cast; ring
  rw [h₂]; rfl

/-- **The formula for `F`** when only the first two steps are used. -/
theorem topF_formula {z : ℝ} (h₀ : 2 / 13 ≤ z) (h₁ : z ≤ 1 / 3) :
    topF z = (2 - 5 * z + 4 * z ^ 2) / 7 := by
  refine le_antisymm (topF_le fun n x hx hs => ?_) ?_
  · -- three ranks bound every list
    have key : ∀ n, topGain z (n + 2) x ≤ x 0 * (1 - x 0 - z) + x 1 * ((1 - x 0 - x 1) / 2 - z) +
        (mass x (n + 2) - x 0 - x 1) * ((1 - x 0 - x 1) / 3 - z) -
          (mass x (n + 2) - x 0 - x 1) ^ 2 / 6 ∨ 1 < mass x (n + 2) := by
      intro n
      induction n with
      | zero =>
        left
        simp only [topGain, mass, sum_range_succ, sum_range_zero]
        refine le_of_eq ?_
        push_cast; ring
      | succ n ih =>
        have e : mass x (n + 1 + 2) = mass x (n + 2) + x (n + 2) := sum_range_succ _ _
        by_cases h1 : 1 < mass x (n + 1 + 2)
        · exact Or.inr h1
        left
        have h1 := not_lt.mp h1
        have ih := ih.resolve_right (not_lt.mpr (by linarith [hx (n + 2)]))
        have e' : topGain z (n + 1 + 2) x = topGain z (n + 2) x +
            x (n + 2) * ((1 - mass x (n + 1 + 2)) / ((n + 2 : ℕ) + 1) - z) := sum_range_succ _ _
        have h₂ : (1 - mass x (n + 1 + 2)) / (((n + 2 : ℕ):ℝ) + 1) ≤ (1 - mass x (n + 1 + 2)) / 3 := by
          refine div_le_div_of_nonneg_left (by linarith) (by norm_num) ?_
          push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        have h₃ := mul_le_mul_of_nonneg_left h₂ (hx (n + 2))
        rw [e']
        rw [e] at h₃ ⊢
        generalize mass x (n + 2) = M at *
        have h₄ := sq_nonneg (x (n + 2))
        refine (add_le_add ih (by linarith : x (n + 2) * ((1 - (M + x (n + 2))) / (((n + 2 : ℕ):ℝ) + 1) - z) ≤
          x (n + 2) * ((1 - (M + x (n + 2))) / 3) - x (n + 2) * z)).trans ?_
        linarith
    -- reduce to at least two ranks
    have main : ∀ x : ℕ → ℝ, (∀ j, 0 ≤ x j) → ∀ w : ℝ, 0 ≤ w →
        x 0 * (1 - x 0 - z) + x 1 * ((1 - x 0 - x 1) / 2 - z) + w * ((1 - x 0 - x 1) / 3 - z) - w ^ 2 / 6 ≤
          (2 - 5 * z + 4 * z ^ 2) / 7 := by
      intro x _ w hw
      set a := x 0 - (3 - 2 * z) / 7 with ha
      set b := x 1 - (2 - 6 * z) / 7 with hb
      have ha' : x 0 = a + (3 - 2 * z) / 7 := by rw [ha]; ring
      have hb' : x 1 = b + (2 - 6 * z) / 7 := by rw [hb]; ring
      rw [ha', hb']
      have h₂ : 0 ≤ (w + (a + b)) ^ 2 / 6 := by positivity
      have h₃ : 0 ≤ 5 * a ^ 2 / 6 + a * b / 6 + b ^ 2 / 3 := by
        linarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
      have h₄ : 0 ≤ w * (13 * z - 2) := mul_nonneg hw (by linarith)
      linarith
    rcases n with _ | _ | n
    · have := main (fun _ => 0) (fun _ => le_rfl) 0 le_rfl
      simpa [topGain] using this
    · have := main (fun j => if j = 0 then x 0 else 0) (fun j => by
        split_ifs; exacts [hx 0, le_rfl]) 0 le_rfl
      refine le_trans (le_of_eq ?_) this
      simp [topGain, mass]
    · have h₂ := (key n).resolve_right (not_lt.mpr hs)
      refine h₂.trans (main x hx _ ?_)
      have e : mass x (n + 2) = (∑ i ∈ range n, x (i + 1 + 1)) + x 1 + x 0 := by
        unfold mass
        rw [sum_range_succ', sum_range_succ']
      rw [e]
      have : 0 ≤ ∑ i ∈ range n, x (i + 1 + 1) := sum_nonneg fun i _ => hx _
      linarith
  · let x : ℕ → ℝ := fun j => if j = 0 then (3 - 2 * z) / 7 else if j = 1 then (2 - 6 * z) / 7 else 0
    have hx : ∀ j, 0 ≤ x j := fun j => by
      simp only [x]; split_ifs
      · linarith
      · linarith
      · exact le_rfl
    have hs : mass x 2 ≤ 1 := by
      simp only [mass, sum_range_succ, sum_range_zero, x]
      norm_num
      linarith
    refine le_trans (le_of_eq ?_) (le_topF hx hs)
    simp only [topGain, mass, sum_range_succ, sum_range_zero, x]
    norm_num
    ring

end Voting

#print axioms Voting.topF_formula
