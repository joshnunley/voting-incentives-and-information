import FullPortfolio

/-! # Values of lists with general rewards

The value of a list program whose reward may depend on the rank in any nonincreasing way.
Joining the steps between two multiples of `1/r` shows that `r` steps lose at most `1/r`. -/

noncomputable section
namespace Voting

/-- The best value of the list objective on `m` positions. -/
def listValue (φ : ℕ → ℝ → ℝ) (m : ℕ) : ℝ :=
  sSup {F | ∃ x : ℕ → ℝ, (∀ j, 0 ≤ x j) ∧ score φ m x = F}

/-- A nonnegative reward that decreases with the rank and with the weight already placed, with
slope at most one, and that vanishes from `M` onward. -/
structure Reward (φ : ℕ → ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : ∀ j X, 0 ≤ φ j X
  rank : ∀ j X, φ (j + 1) X ≤ φ j X
  anti : ∀ j, Antitone (φ j)
  lip : ∀ j X Y, X ≤ Y → φ j X ≤ φ j Y + (Y - X)
  zero : ∀ j X, M ≤ X → φ j X = 0

namespace Reward
variable {φ : ℕ → ℝ → ℝ} {M : ℝ} (h : Reward φ M)
include h

theorem rank_le {i j : ℕ} (hij : i ≤ j) (X : ℝ) : φ j X ≤ φ i X := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (h.rank j X).trans ih

theorem shift {c : ℝ} : Reward (fun j X => φ (j + 1) (c + X)) (M - c) where
  nonneg _ _ := h.nonneg _ _
  rank _ _ := h.rank _ _
  anti _ _ _ hXY := h.anti _ (by linarith)
  lip j X Y hXY := by have := h.lip (j + 1) (c + X) (c + Y) (by linarith); linarith
  zero j X hX := h.zero _ _ (by linarith)

theorem skip : Reward (fun j X => φ (j + 1) X) M where
  nonneg _ _ := h.nonneg _ _
  rank _ _ := h.rank _ _
  anti _ := h.anti _
  lip _ := h.lip _
  zero _ := h.zero _

theorem le_cap (hM : M ≤ 1) (j : ℕ) (X : ℝ) : φ j X ≤ capReward (fun _ => 1) 1 j X := by
  unfold capReward
  rw [one_mul]
  rcases le_or_gt 1 X with hX | hX
  · rw [h.zero j X (hM.trans hX)]; exact le_max_right _ _
  · refine le_trans ?_ (le_max_left _ _)
    have := h.lip j X 1 hX.le
    rw [h.zero j 1 hM] at this
    linarith

theorem score_le (hM : M ≤ 1) (m : ℕ) {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) : score φ m x ≤ 1 / 2 := by
  have h₁ := capValue_bound (g := fun _ => (1:ℝ)) (fun _ => one_pos) (fun _ _ _ => le_rfl) m
    zero_le_one x hx
  rw [capValue_one, one_pow, one_mul] at h₁
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h.le_cap hM j _) (hx j)).trans (h₁.trans ?_)
  rw [div_le_div_iff₀ (by positivity) two_pos]
  linarith

theorem bdd (hM : M ≤ 1) (m : ℕ) :
    BddAbove {F | ∃ x : ℕ → ℝ, (∀ j, 0 ≤ x j) ∧ score φ m x = F} := by
  refine ⟨1 / 2, ?_⟩
  rintro F ⟨x, hx, rfl⟩
  exact h.score_le hM m hx

theorem le_value (hM : M ≤ 1) (m : ℕ) : ListBound φ m (listValue φ m) := fun x hx =>
  le_csSup (h.bdd hM m) ⟨x, hx, rfl⟩

omit h in
theorem value_le {m : ℕ} {F : ℝ} (hF : ListBound φ m F) : listValue φ m ≤ F := by
  refine csSup_le ⟨_, fun _ => 0, fun _ => le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hF x hx

theorem value_nonneg (hM : M ≤ 1) (m : ℕ) : 0 ≤ listValue φ m := by
  have := h.le_value hM m (fun _ => 0) fun _ => le_rfl
  simpa [score] using this

theorem value_le_half (hM : M ≤ 1) (m : ℕ) : listValue φ m ≤ 1 / 2 :=
  value_le fun _ hx => h.score_le hM m hx

theorem value_mono (hM : M ≤ 1) {r m : ℕ} (hr : r ≤ m) : listValue φ r ≤ listValue φ m := by
  refine value_le fun x hx => le_trans ?_ (h.le_value hM m x hx)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
    fun j _ _ => mul_nonneg (hx j) (h.nonneg _ _)

/-- A first step followed by the best list from the next rank. -/
theorem step_value (hM : M ≤ 1) {c : ℝ} (hc : 0 ≤ c) (q : ℕ) :
    c * φ 0 c + listValue (fun j X => φ (j + 1) (c + X)) q ≤ listValue φ (q + 1) := by
  rw [← le_sub_iff_add_le']
  refine value_le fun x hx => ?_
  rw [le_sub_iff_add_le']
  let y : ℕ → ℝ := fun j => if j = 0 then c else x (j - 1)
  have hy : ∀ j, 0 ≤ y j := fun j => by simp only [y]; split_ifs; exacts [hc, hx _]
  refine le_trans (le_of_eq ?_) (h.le_value hM (q + 1) y hy)
  unfold score
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [cum_shift]
    simp [y]
  · simp [y, cum_zero]

omit h in
theorem step_value' (hM : M ≤ 1) (q : ℕ) : ∀ {φ : ℕ → ℝ → ℝ}, Reward φ M → ∀ {δ : ℝ}, 0 ≤ δ →
    0 ≤ M → M ≤ q * δ → ∀ (m : ℕ) (x : ℕ → ℝ), (∀ j, 0 ≤ x j) →
      score φ m x ≤ listValue φ q + δ * M := by
  induction q generalizing M with
  | zero =>
    intro φ h δ _ h₀ hq m x hx
    have hM0 : M = 0 := le_antisymm (by simpa using hq) h₀
    have : score φ m x = 0 := Finset.sum_eq_zero fun j _ => by
      rw [h.zero j _ (hM0 ▸ cum_nonneg hx j), mul_zero]
    rw [this, hM0, mul_zero, add_zero]
    exact h.value_nonneg hM 0
  | succ q ih =>
    intro φ h δ hδ h₀ hq m x hx
    push_cast at hq
    have hv := h.value_nonneg hM (q + 1)
    rcases le_or_gt M (x 0) with hx0 | hx0
    · have : score φ m x = 0 := Finset.sum_eq_zero fun j _ => by
        rw [h.zero j _ (hx0.trans ((cum_zero x).symm.le.trans (cum_mono hx (Nat.zero_le j)))),
          mul_zero]
      rw [this]
      exact add_nonneg hv (mul_nonneg hδ h₀)
    set c := min (x 0 + δ) M with hc
    have hc₀ : 0 ≤ c := le_min (add_nonneg (hx 0) hδ) h₀
    have hcM : c ≤ M := min_le_right _ _
    have hcx : ∀ j, c - cum x j ≤ δ := fun j => by
      have h₁ := (cum_zero x).symm.le.trans (cum_mono hx (Nat.zero_le j))
      have h₂ : c ≤ x 0 + δ := min_le_left _ _
      linarith
    have hMc : M - c ≤ q * δ := by
      rcases min_cases (x 0 + δ) M with ⟨h₁, _⟩ | ⟨h₁, _⟩
      · rw [hc, h₁]; linarith [hx 0]
      · rw [hc, h₁, sub_self]; positivity
    -- the steps that end below `c`
    have hlow : ∀ J : ℕ, (∀ j < J, cum x j ≤ c) →
        ∑ j ∈ Finset.range J, x j * φ j (cum x j) ≤
          (∑ j ∈ Finset.range J, x j) * (φ 0 c + δ) := by
      intro J hJ
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hx j)
      have h₁ := h.rank_le (Nat.zero_le j) (cum x j)
      have h₂ := h.lip 0 _ _ (hJ j (Finset.mem_range.mp hj))
      linarith [hcx j]
    have hrest := (h.shift (c := c)).value_nonneg (by linarith) q
    have hstep := h.step_value hM hc₀ q
    have hφ₀ := h.nonneg 0 c
    by_cases hall : ∀ j < m, cum x j ≤ c
    · have h₁ : ∑ j ∈ Finset.range m, x j ≤ c := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simpa using hc₀
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          exact hall k (Nat.lt_succ_self k)
      have h₂ := mul_le_mul_of_nonneg_right h₁ (add_nonneg hφ₀ hδ)
      have h₃ := mul_le_mul_of_nonneg_left hcM hδ
      have h₄ := hlow m hall
      unfold score
      linarith
    push Not at hall
    classical
    set J := Nat.find hall with hJ
    obtain ⟨hJm, hJc⟩ := Nat.find_spec hall
    rw [← hJ] at hJm hJc
    have hJl : ∀ j < J, cum x j ≤ c := fun j hj => by
      by_contra hcon
      exact Nat.find_min hall hj ⟨hj.trans hJm, not_le.mp hcon⟩
    have hJ₁ : 1 ≤ J := by
      rcases Nat.eq_zero_or_pos J with h0 | h0
      · rw [h0, cum_zero] at hJc
        exact absurd hJc (not_lt.mpr (le_min (by linarith) hx0.le))
      · exact h0
    obtain ⟨t, ht⟩ : ∃ t, m = J + (t + 1) := ⟨m - J - 1, by omega⟩
    set X := ∑ j ∈ Finset.range J, x j with hX
    have hXc : X ≤ c := by
      obtain ⟨k, hk⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
      have := hJl k (by omega)
      rwa [cum, ← hk] at this
    have hXJ : cum x J = X + x J := Finset.sum_range_succ _ _
    let z : ℕ → ℝ := fun i => if i = 0 then cum x J - c else x (J + i)
    have hz : ∀ i, 0 ≤ z i := fun i => by
      simp only [z]; split_ifs; exacts [by linarith, hx _]
    have hzc : ∀ i, c + cum z i = cum x (J + i) := by
      intro i
      induction i with
      | zero => simp [cum_zero, z]
      | succ i ihi =>
        rw [cum_succ, ← add_assoc, ihi, ← add_assoc, cum_succ]
        simp [z, add_assoc]
    have hi := ih (by linarith) h.shift hδ (by linarith) hMc (t + 1) z hz
    have hsplit : score φ m x = ∑ j ∈ Finset.range J, x j * φ j (cum x j) +
        (∑ i ∈ Finset.range t, x (J + (i + 1)) * φ (J + (i + 1)) (cum x (J + (i + 1))) +
          x J * φ J (cum x J)) := by
      rw [score, ht, Finset.sum_range_add, Finset.sum_range_succ']
      simp
    have hz' : score (fun j X => φ (j + 1) (c + X)) (t + 1) z =
        ∑ i ∈ Finset.range t, x (J + (i + 1)) * φ (i + 1 + 1) (cum x (J + (i + 1))) +
          (cum x J - c) * φ 1 (cum x J) := by
      rw [score, Finset.sum_range_succ']
      simp only [hzc]
      simp [z]
    have h₁ : ∑ i ∈ Finset.range t, x (J + (i + 1)) * φ (J + (i + 1)) (cum x (J + (i + 1))) ≤
        ∑ i ∈ Finset.range t, x (J + (i + 1)) * φ (i + 1 + 1) (cum x (J + (i + 1))) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.rank_le (by omega) _) (hx _)
    have h₂ : (cum x J - c) * φ J (cum x J) ≤ (cum x J - c) * φ 1 (cum x J) :=
      mul_le_mul_of_nonneg_left (h.rank_le hJ₁ _) (by linarith)
    have h₃ : (c - X) * φ J (cum x J) ≤ (c - X) * φ 0 c :=
      mul_le_mul_of_nonneg_left ((h.rank_le (Nat.zero_le J) _).trans (h.anti 0 hJc.le))
        (by linarith)
    have h₄ := hlow J hJl
    have h₅ := mul_le_mul_of_nonneg_right hXc hδ
    rw [hz'] at hi
    rw [hsplit]
    have h₆ : x J = (cum x J - c) + (c - X) := by linarith
    have h₇ : x J * φ J (cum x J) = (cum x J - c) * φ J (cum x J) + (c - X) * φ J (cum x J) := by
      rw [← add_mul, ← h₆]
    rw [← hX] at h₄
    linarith

/-- **Few steps suffice.** On `r` positions the value falls by at most `1/r`. -/
theorem truncate (hM : M ≤ 1) {r : ℕ} (hr : 0 < r) (m : ℕ) :
    listValue φ m ≤ listValue φ r + 1 / r := by
  have h' : Reward φ 1 := { h with zero := fun j X hX => h.zero j X (hM.trans hX) }
  refine value_le fun x hx => ?_
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have := step_value' le_rfl r h' (δ := 1 / r) (by positivity) zero_le_one
    (by rw [mul_one_div_cancel hr'.ne']) m x hx
  simpa using this

end Reward

end Voting
