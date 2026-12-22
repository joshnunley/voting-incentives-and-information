import ShortTwo

/-! # Upper bounds from rank scores that stop at position `t` -/

noncomputable section
open scoped ENNReal
namespace Voting
variable {m : ℕ}

/-- Scores that vanish on the unseen positions give a short rule. -/
theorem scoreRule_short {w : Fin m → ℝ} {t : ℕ} (hw : ∀ j : Fin m, t ≤ j → w j = 0) (b : ℝ) :
    Short t (scoreRule w b) := by
  intro n P Q hPQ
  have key : ∀ i x, w (P i x) = w (Q i x) := by
    intro i x
    by_cases h : (P i x : ℕ) < t
    · rw [hPQ i x h]
    · have h₁ : ¬ (Q i x : ℕ) < t := by
        intro hlt
        have h₂ := hPQ i ((P i).symm (Q i x)) (by rwa [Equiv.apply_symm_apply])
        rw [Equiv.apply_symm_apply] at h₂
        have h₃ := (Q i).injective h₂
        rw [Equiv.symm_apply_eq] at h₃
        exact h (h₃ ▸ hlt)
      rw [hw _ (not_lt.mp h), hw _ (not_lt.mp h₁)]
  funext x
  simp only [scoreRule, key]

/-- **A test ballot by ballot.** Scores `w` and a uniform lottery of weight `m` guarantee a share
of the welfare `z` of any name, if on each ballot the total utility and the scores pay for a
linear function of the value of that name. -/
theorem score_meets (hm : 0 < m) {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) {D : Domain m} {θ : ℝ}
    (hθ : 0 < θ) (hone : ∀ p u, u ∈ D → Consistent p u → ∀ x, u x ≤ 1)
    (h : ∀ z, 0 < z → z ≤ 1 → ∃ A C : ℝ, θ * z ≤ A * z + C ∧ ∀ p u, u ∈ D → Consistent p u →
      ∀ x, A * u x + C ≤ ∑ y, u y + w (p x) * z) :
    Meets (scoreRule w m) D ((m + ∑ j, w j) / θ) := by
  intro n hn P u hadm x
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hM : 0 < m + ∑ j, w j := by
    have : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
    linarith
  have hW : ∀ y, 0 ≤ welfare u y := welfare_nonneg hadm
  set z := welfare u x with hz
  have h₁ : ∑ y, welfare u y + (∑ i, w (P i x)) / n * z ≤
      (m + ∑ j, w j) * expected (scoreRule w m n P) u := by
    have h₂ : (m + ∑ j, w j) * expected (scoreRule w m n P) u =
        ∑ y, (welfare u y + (∑ i, w (P i y)) / n * welfare u y) := by
      unfold expected
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [scoreRule, hn.ne', if_false]
      field_simp
    rw [h₂, Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    exact Finset.single_le_sum (f := fun y => (∑ i, w (P i y)) / n * welfare u y)
      (fun y _ => mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => hw _) hnr.le) (hW y))
      (Finset.mem_univ x)
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
  refine le_trans ?_ h₁
  rcases (hW x).eq_or_lt with h₀ | hzpos
  · rw [hz, ← h₀, zero_mul, mul_zero, add_zero]
    exact Finset.sum_nonneg fun y _ => hW y
  have hz₁ : z ≤ 1 := by
    rw [hz, welfare, div_le_one hnr]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => hone _ _ (hadm i).1 (hadm i).2 x).trans ?_
    simp
  obtain ⟨A, C, hAC, hb⟩ := h z hzpos hz₁
  have h₂ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb _ _ (hadm i).1 (hadm i).2 x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm] at h₂
  have h₃ : ∑ i, u i x = n * z := by rw [hz, welfare]; field_simp
  have h₄ : ∑ y, ∑ i, u i y = n * ∑ y, welfare u y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by unfold welfare; field_simp
  rw [h₃, h₄] at h₂
  refine le_of_mul_le_mul_left ?_ hnr
  calc (n:ℝ) * (z * θ) ≤ n * (A * z + C) := by rw [mul_comm z]; gcongr
    _ = A * (n * z) + n * C := by ring
    _ ≤ _ := h₂
    _ = _ := by field_simp

/-- A square loses at most the difference of cubes. -/
theorem squares_le {θ : ℝ} (hθ : 0 ≤ θ) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1), (max 0 (θ - j)) ^ 2 + (max 0 (θ - t)) ^ 3 / 3 ≤
      θ ^ 2 + θ ^ 3 / 3 := by
  induction t with
  | zero => simp [max_eq_right hθ]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have : (max 0 (θ - (t + 1 : ℕ))) ^ 2 + (max 0 (θ - (t + 1 : ℕ))) ^ 3 / 3 ≤
        (max 0 (θ - t)) ^ 3 / 3 := by
      push_cast
      rcases le_total (θ - (t + 1)) 0 with h | h
      · rw [max_eq_left h]
        have := pow_nonneg (le_max_left 0 (θ - t)) 3
        linarith
      · rw [max_eq_right h, max_eq_right (by linarith)]
        nlinarith [mul_nonneg h h]
    linarith

/-- The quadratic scores through position `t`. -/
def quadScore (m t : ℕ) (θ : ℝ) (j : Fin m) : ℝ := if (j:ℕ) < t then (max 0 (θ - j)) ^ 2 / 4 else 0

theorem quadScore_nonneg (t : ℕ) (θ : ℝ) (j : Fin m) : 0 ≤ quadScore m t θ j := by
  unfold quadScore; split_ifs <;> positivity

theorem quadScore_antitone (t : ℕ) (θ : ℝ) : Antitone (quadScore m t θ) := by
  intro i j hij
  have h : (i:ℕ) ≤ j := hij
  have h' : ((i:ℕ):ℝ) ≤ (j:ℕ) := by exact_mod_cast h
  unfold quadScore
  split_ifs with h₁ h₂ h₂
  · gcongr
  · omega
  · positivity
  · exact le_rfl

theorem quadScore_sum {t : ℕ} (ht : t ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ j, quadScore m t θ j ≤ θ ^ 2 / 4 + θ ^ 3 / 12 := by
  unfold quadScore
  rw [Fin.sum_univ_eq_sum_range fun j => if j < t then (max 0 (θ - j)) ^ 2 / 4 else 0,
    ← Finset.sum_filter, ← Finset.sum_div]
  have h₁ : (Finset.range m).filter (fun j => j < t) = Finset.range t := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h₁]
  have h₂ := squares_le hθ t
  rw [Finset.sum_range_succ] at h₂
  have h₃ : 0 ≤ (max 0 (θ - t)) ^ 2 := sq_nonneg _
  have h₄ : 0 ≤ (max 0 (θ - t)) ^ 3 / 3 := div_nonneg (pow_nonneg (le_max_left _ _) 3) (by norm_num)
  linarith

theorem unitRange_total {p : Ballot m} {u : Util m} (hu : u ∈ unitRange m) (hc : Consistent p u)
    (x : Fin m) : 1 + (p x : ℕ) * u x ≤ ∑ y, u y := by
  have : NeZero m := ⟨by have := x.pos; omega⟩
  have h₁ := ((powNorm ∞ m).domain_ranked true).total p u ((powNorm_top_domain hc.1).mpr hu) hc x
  rw [powNorm_prefix ∞ (Nat.succ_pos _) (p x).isLt] at h₁
  simp only [powExp, ENNReal.toReal_top, inv_zero, Real.rpow_zero, Nat.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, add_sub_cancel_right] at h₁
  exact h₁

/-- **Upper bound for unit range.** One rule for every ballot length. -/
theorem range_upper (hm : 0 < m) {t : ℕ} (ht : t ≤ m) {θ : ℝ} (hθ : 0 < θ) (hθt : θ ≤ t + 1)
    {D : Domain m} (hD : D ⊆ unitRange m) :
    ∃ f : Rule m, f.Valid ∧ ScoreRule f ∧ Short t f ∧
      Meets f D (m / θ + θ ^ 2 / 12 + θ / 4) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hw := quadScore_nonneg (m := m) t θ
  have hM : 0 < m + ∑ j, quadScore m t θ j := by
    have : 0 ≤ ∑ j, quadScore m t θ j := Finset.sum_nonneg fun j _ => hw j
    linarith
  have hs : ScoreRule (scoreRule (quadScore m t θ) m) :=
    ⟨_, _, hw, quadScore_antitone t θ, hmr.le, hM, rfl⟩
  refine ⟨_, hs.valid, hs, scoreRule_short (fun j hj => if_neg (not_lt.mpr hj)) _, ?_⟩
  have h₁ : Meets (scoreRule (quadScore m t θ) m) D ((m + ∑ j, quadScore m t θ j) / θ) := by
    refine score_meets hm hw hθ (fun p u hu _ x => (hD hu).1 x) fun z hz hz₁ =>
      ⟨θ - 1 / z, 1, le_of_eq (by field_simp; ring), fun p u hu hc x => ?_⟩
    have h₂ := unitRange_total (hD hu) hc x
    have hv := hc.1 x
    have hv₁ := (hD hu).1 x
    refine le_trans ?_ (add_le_add_left h₂ _)
    have h₃ : 1 ≤ 1 / z := (one_le_div hz).mpr hz₁
    unfold quadScore
    split_ifs with hj
    · rcases le_total (θ - (p x : ℕ)) 0 with h | h
      · rw [max_eq_left h]
        nlinarith
      · rw [max_eq_right h]
        set y := θ - (p x : ℕ) with hy
        have h₄ : y ≤ 1 / z + y ^ 2 / 4 * z := by
          have : 1 / z + y ^ 2 / 4 * z - y = (y * z / 2 - 1) ^ 2 / z := by field_simp; ring
          have h₅ : 0 ≤ (y * z / 2 - 1) ^ 2 / z := by positivity
          linarith
        have h₅ : y * u x ≤ u x * (1 / z) + y ^ 2 / 4 * z := by
          have h₆ : 0 ≤ y ^ 2 / 4 * z := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h₄ hv, mul_le_mul_of_nonneg_right hv₁ h₆]
        have h₇ : (θ - 1 / z) * u x = y * u x + (p x : ℕ) * u x - u x * (1 / z) := by rw [hy]; ring
        linarith
    · have h₄ : (t:ℝ) ≤ (p x : ℕ) := by exact_mod_cast not_lt.mp hj
      nlinarith
  intro n hn P u hu x
  refine (h₁ n hn P u hu x).trans (mul_le_mul_of_nonneg_right ?_
    (expected_nonneg hu (hs.valid n P).1))
  rw [div_le_iff₀ hθ]
  have := quadScore_sum ht hθ.le
  have e : (m / θ + θ ^ 2 / 12 + θ / 4) * θ = m + (θ ^ 2 / 4 + θ ^ 3 / 12) := by field_simp; ring
  rw [e]
  linarith

end Voting

#print axioms Voting.range_upper
