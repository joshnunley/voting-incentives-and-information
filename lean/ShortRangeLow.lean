import ShortRange

/-! # The finite lower bound for unit range with short ballots

The tests at positions `1` through `t` are combined with weights that cancel the share of the main
names. -/

noncomputable section
namespace Voting
variable {m : ℕ}

theorem sum_linear (c : ℝ) (k : ℕ) :
    ∑ r ∈ Finset.Ico 1 (k + 1), (c - r) / 2 = k * c / 2 - k * (k + 1) / 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    push_cast; ring

theorem sum_square (c : ℝ) (k : ℕ) :
    ∑ r ∈ Finset.Ico 1 (k + 1), (c ^ 2 - (r:ℝ) ^ 2) / 4 =
      k * c ^ 2 / 4 - k * (k + 1) * (2 * k + 1) / 24 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    push_cast; ring

/-- The scores on positions `1` through `t - 1` are the scores of the auxiliary names. -/
theorem range_scores {s : Fin m → ℝ} (hs : Lottery s) {t : ℕ} (ht : t < m) :
    ∑ r ∈ Finset.Ico 1 t, (if h : r < m then s ⟨r, h⟩ else 0) +
      ∑ x with rangeKind m t x = 2, s x ≤ 1 := by
  classical
  have h₁ : ∑ r ∈ Finset.Ico 1 t, (if h : r < m then s ⟨r, h⟩ else 0) =
      ∑ x with rangeKind m t x = 1, s x := by
    symm
    refine Finset.sum_bij (fun x _ => (x:ℕ)) (fun x hx => ?_) (fun x _ y _ h => Fin.ext h)
      (fun r hr => ?_) fun x _ => ?_
    · have h₂ := (Finset.mem_filter.mp hx).2
      unfold rangeKind at h₂
      split_ifs at h₂ with h₃ h₄
      · exact absurd h₂ (by decide)
      · exact Finset.mem_Ico.mpr h₄
      · exact absurd h₂ (by decide)
    · have h₂ := Finset.mem_Ico.mp hr
      exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (if_neg (by simp only; omega)).trans (if_pos h₂)⟩, rfl⟩
    · rw [dif_pos x.isLt]
  rw [h₁, ← hs.2, ← Finset.sum_union]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hs.1 x
  · refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have h₂ := (Finset.mem_filter.mp hx).2
    rw [(Finset.mem_filter.mp hx').2] at h₂
    exact absurd h₂ (by decide)

/-- The weights `(t + 1 - r) / 2` on the seen positions and `ω` on the unseen one cancel `B`. -/
theorem range_weights {m k A B d S θ M : ℝ} (hk : 1 ≤ k) (hAr : 1 ≤ A) (h6 : θ ^ 3 ≤ 6 * m)
    (hθ : θ = k + 1 + 1) (hMdef : M = m - (k + 1)) (hmt : 0 < M) (hσ : S + B ≤ 1)
    (hd : 0 ≤ d) (h₃ : k * θ / 2 - k * (k + 1) / 4 ≤ d * (S + k * (θ / M) +
      B * (k * θ ^ 2 / 4 - k * (k + 1) * (2 * k + 1) / 24) / M))
    (h₂ : A ≤ d * (1 / M + A / M + (1 + B * A) * (k + 1 + A) / M)) :
    (m + θ ^ 3 / 12) / (θ + A) - θ / 2 - 1 ≤
      d * (1 + ((k + 1) * θ) / M + (3 / (k + 1) + 1 / A)) := by
  have hk₀ : 0 < k := by linarith
  have hA₀ : 0 < A := by linarith
  have hθ₀ : 0 < θ := by linarith
  set Q := k * θ ^ 2 / 4 - k * (k + 1) * (2 * k + 1) / 24 with hQ
  have hQM : Q ≤ M := by
    have : Q = θ ^ 3 / 6 - θ ^ 2 / 8 - 13 * θ / 24 + 1 / 4 := by rw [hQ, hθ]; ring
    rw [this]
    have h₃ : M = m - θ + 1 := by rw [hMdef, hθ]; ring
    rw [h₃]
    nlinarith [sq_nonneg (θ - 2)]
  set ω := (M - Q) / (k + 1 + A) with hω
  have hω₀ : 0 ≤ ω := div_nonneg (by linarith) (by positivity)
  have hωe : ω * (k + 1 + A) = M - Q := by rw [hω]; field_simp
  have h₄ := mul_le_mul_of_nonneg_left h₂ (div_nonneg hω₀ (by positivity : (0:ℝ) ≤ A))
  have h₅ : ω / A * A = ω := by field_simp
  rw [h₅] at h₄
  have h₆ : k * θ / 2 - k * (k + 1) / 4 + ω ≤
      d * (1 + ((k + 1) * θ) / M + (3 / (k + 1) + 1 / A)) := by
    refine (add_le_add h₃ h₄).trans ?_
    rw [mul_left_comm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hd
    have h₇ : ω * (2 + 1 / A + (k + 1) / A) / M ≤ 3 / (k + 1) + 1 / A := by
      have h₈ : ω ≤ M / (k + 1 + A) := by
        rw [hω]
        have : 0 ≤ Q := by
          have : Q = k * (4 * θ ^ 2 + 5 * θ - 3) / 24 := by rw [hQ, hθ]; ring
          rw [this]
          have : 0 ≤ 4 * θ ^ 2 + 5 * θ - 3 := by nlinarith
          positivity
        gcongr
        linarith
      calc ω * (2 + 1 / A + (k + 1) / A) / M ≤ M / (k + 1 + A) * (2 + 1 / A + (k + 1) / A) / M := by
            gcongr
        _ = (2 + 1 / A) / (k + 1 + A) + (k + 1) / (k + 1 + A) * (1 / A) := by field_simp
        _ ≤ 3 / (k + 1) + 1 * (1 / A) := by
            have h₉ : 1 / (A:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hAr
            have h₁₀ : ((k:ℝ) + 1) / (k + 1 + A) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            gcongr
            · linarith
            · linarith
        _ = _ := by ring
    have h₈ : ω / A * (1 / M + A / M + (1 + B * A) * (k + 1 + A) / M) =
        ω * (2 + 1 / A + (k + 1) / A) / M + B * (M - Q) / M := by
      rw [← hωe]; field_simp; ring
    have h₉ : B * Q / M + B * (M - Q) / M = B := by field_simp; ring
    have h₁₀ : k * (θ / M) ≤ (k + 1) * θ / M := by
      rw [mul_div_assoc]
      have : 0 ≤ θ / M := by positivity
      nlinarith
    rw [h₈]
    linarith
  refine le_trans ?_ h₆
  have h₇ : (M - Q) / (θ + A) ≤ ω := by
    rw [hω]
    have : 0 ≤ M - Q := by linarith
    gcongr
    linarith
  refine le_trans ?_ (add_le_add le_rfl h₇)
  have h₈ : (m + θ ^ 3 / 12) / (θ + A) = (M - Q) / (θ + A) + (m + θ ^ 3 / 12 - (M - Q)) / (θ + A) := by
    rw [← add_div]; congr 1; ring
  rw [h₈]
  have h₉ : (m + θ ^ 3 / 12 - (M - Q)) / (θ + A) ≤ θ ^ 2 / 4 + θ / 4 + 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have e₁ : Q = θ ^ 3 / 6 - θ ^ 2 / 8 - 13 * θ / 24 + 1 / 4 := by rw [hQ, hθ]; ring
    have e₂ : M = m - θ + 1 := by rw [hMdef, hθ]; ring
    rw [e₁, e₂]
    have h₁₀ : 0 ≤ (θ ^ 2 / 4 + θ / 4 + 1 / 2) * A := by positivity
    nlinarith
  have h₁₀ : k * θ / 2 - k * (k + 1) / 4 = θ ^ 2 / 4 - θ / 4 - 1 / 2 := by rw [hθ]; ring
  rw [h₁₀]
  linarith

/-- **Finite lower bound for unit range.** -/
theorem range_lower {f : Rule m} (hf : f.Valid) {D₀ D : Domain m} (h : Truthful f D₀)
    (hD₀ : Rich D₀) (hD : Renamable D) (hbin : binary m ⊆ D) {t A : ℕ} (hshort : Short t f)
    (ht : 2 ≤ t) (h2 : 2 * t < m) (h6 : ((t:ℝ) + 1) ^ 3 ≤ 6 * m) (hA : 1 ≤ A) {d : ℝ} (hd : 0 ≤ d)
    (hM : Meets f D d) :
    (m + ((t:ℝ) + 1) ^ 3 / 12) / (t + 1 + A) - (t + 1) / 2 - 1 ≤
      d * (1 + (t * (t + 1)) / (m - t) + (3 / t + 1 / A)) := by
  classical
  have hAr : (1:ℝ) ≤ A := by exact_mod_cast hA
  have htr : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hmt : (0:ℝ) < m - t := by
    have : (t:ℝ) < m := by exact_mod_cast (by omega : t < m)
    linarith
  have hKp : 0 < Fintype.card (Keep (rangeKind m t)) := Fintype.card_pos
  have hfac : 0 < t.factorial := Nat.factorial_pos t
  obtain ⟨s, hs, hst, hfair⟩ := exists_fair
    (n := A * t.factorial * Fintype.card (Keep (rangeKind m t))) hf h hD₀ hD hshort
    (by omega) hM (by positivity)
  set M := (m:ℝ) - t with hMdef
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ x with rangeKind m t x = 2, s x := ⟨_, rfl⟩
  let σ : ℕ → ℝ := fun r => if h : r < m then s ⟨r, h⟩ else 0
  have hσ : ∑ r ∈ Finset.Ico 1 t, σ r + B ≤ 1 := hB ▸ range_scores hs (by omega)
  -- seen positions
  have h₁ : ∀ r ∈ Finset.Ico 1 t, ((t:ℝ) + 1 - r) / 2 ≤
      d * (σ r + (t + 1) / M + B * ((((t:ℝ) + 1) ^ 2 - (r:ℝ) ^ 2) / 4) / M) := by
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Ico.mp hr
    have hdvd : t + 1 - r ∣ t.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨L, hL⟩ := hdvd
    have hLp : 0 < L := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hL; omega
    have h₂ := range_test (L := A * L) (N := t + 1 - r) (q := 2) (r := r) ht h2 (by
        have : (t + 1 - r) * (A * L) = A * t.factorial := by rw [hL]; ring
        rw [this]; exact hfair) hs hst hd hD hbin (by omega) (by positivity) two_pos (by omega)
      hr₁ hr₂.le hB
    have h₃ : ((t + 1 - r : ℕ) : ℝ) = t + 1 - r := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h₃] at h₂
    push_cast at h₂
    refine h₂.trans (le_of_eq ?_)
    have h₄ : σ r = s ⟨r, by omega⟩ := dif_pos (by omega)
    rw [h₄, ← hMdef]
    field_simp
    ring
  -- the unseen position
  have h₂ : (A:ℝ) ≤ d * (1 / M + A / M + (1 + B * A) * (t + A) / M) := by
    have h₂ := range_test (L := t.factorial) (N := A) (q := 1) (r := t) ht h2 hfair hs hst hd hD
      hbin (by omega) hfac one_pos hA (by omega) le_rfl hB
    rw [Nat.cast_one, div_one, ← hMdef] at h₂
    refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hd)
    have := unseen_le hs (by omega : t < m) hst
    rw [← hMdef] at this
    gcongr
  -- the weights
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  push_cast at h₁ h₂ h6 htr hMdef ⊢
  set θ := (k:ℝ) + 1 + 1 with hθ
  have h₃ := Finset.sum_le_sum h₁
  rw [sum_linear, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.sum_div,
    ← Finset.mul_sum, sum_square] at h₃
  exact range_weights hk hAr h6 hθ hMdef hmt hσ hd h₃ h₂

end Voting

#print axioms Voting.range_lower
