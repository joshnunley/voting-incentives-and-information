import TableWelfare

/-! # The finite lower bound for rules that see only the two tables -/

noncomputable section
namespace Voting

theorem share_bound {m Q h K F d qa Φ ρ T V : ℝ} (hm : 0 < m) (hQ : 0 < Q) (hh : 0 < h)
    (hK : 0 < K) (hF : 0 < F) (hd : 0 < d)
    (H : m * (Q * h * (K * F)) ≤ d * (m * (qa * (Q * h * (K * F)) +
      Φ * ((Q * (ρ * h) + (T - Q)) * K)) + 4 * V * (K * F))) :
    1 / d ≤ qa + 4 * V / (m * Q * h) + Φ * (ρ - 1 / h + T / (Q * h)) / F := by
  have hX : 0 < m * (Q * h * (K * F)) := by positivity
  refine le_of_mul_le_mul_left ?_ hX
  have h₁ : m * (Q * h * (K * F)) * (1 / d) = m * (Q * h * (K * F)) / d := by ring
  rw [h₁, div_le_iff₀ hd]
  refine H.trans (le_of_eq ?_)
  field_simp
  ring

section
variable {r : ℕ} {k ρ : Fin r → ℕ} {V F K : ℕ} [NeZero K] [NeZero F] (e : Member k ≃ Fin K)

/-- One lottery serves all experiments, so every active name needs its own share. -/
theorem shares {f : Rule (F + K)} (hf : f.Valid) (ht : TableRule f)
    {D : Fin r → Domain (F + K)} {d h : Fin r → ℝ} (hd : ∀ j, 0 < d j) (hh : ∀ j, 0 < h j)
    (hM : ∀ j, Meets f (D j) (d j)) (hD : ∀ j, Flat (D j) (ρ j + 1) (h j))
    (hD' : ∀ j, Flat (D j) 1 1) (hρ : Function.Injective ρ) (hρ₁ : ∀ j, 1 ≤ ρ j)
    (hF : ∀ j, ρ j < F) (hk : ∀ j, 0 < k j) (hV : ∀ j, quota k j ≤ V) (a₀ : Member k) :
    ∃ q : Fin (F + K) → ℝ, Lottery q ∧ ∀ a : Member k,
      1 / d a.1 ≤ q (nameEquiv e (.inl a)) + 4 * V / ((F + K : ℕ) * quota k a.1 * h a.1) +
        (∑ z : Fin F, q (nameEquiv e (.inr z))) *
          (ρ a.1 - 1 / h a.1 + Fintype.card (Pattern k V) / (quota k a.1 * h a.1)) / F := by
  classical
  set n := Fintype.card (Base k V K F) * (F + K) + 2 * V * (K * F) * 2 * (F + K) with hn
  have hm : 0 < F + K := NeZero.pos _
  have hKp : 0 < K := NeZero.pos K
  have hFp : 0 < F := NeZero.pos F
  have hC : 0 < Fintype.card (Choice k) :=
    Fintype.card_pos_iff.mpr ⟨fun j => ⟨0, hk j⟩⟩
  have hbase : 0 < Fintype.card (Base k V K F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    positivity
  have hnp : 0 < n := by positivity
  let E : ∀ a : Member k, Corrected (F + K) (differSet V K F a) (padding V K F a) ≃ Fin n :=
    fun a => Fintype.equivFinOfCardEq (card_experiment hk hV a)
  let Q : ∀ a : Member k, Profile n (F + K) := fun a => experiment e hρ hF a ∘ (E a).symm
  have hsame : ∀ a, f n (Q a) = f n (Q a₀) := fun a => ht n _ _ (by
    obtain ⟨h₁, h₂⟩ := experiment_tables (V := V) e hρ hF hk hV a a₀
    exact ⟨(positions_comp _ _).trans (h₁.trans (positions_comp _ _).symm),
      (totals_comp _ _).trans (h₂.trans (totals_comp _ _).symm)⟩)
  refine ⟨f n (Q a₀), hf n _, fun a => ?_⟩
  set q := f n (Q a₀) with hq
  obtain ⟨hq₀, hq₁⟩ : Lottery q := hf n _
  have hquota : 0 < quota k a.1 := by
    have := quota_mul hk a.1
    exact Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at this; omega
  have h₁ := family_meets (hM a.1) hnp (E a) (experiment e hρ hF a) (utilities e hρ hF h a)
    (fun v => ⟨utilities_mem e hρ hF h (hD a.1) (hD' a.1) v,
      utilities_consistent e hρ hF h (fun j => (hh j).le) a v⟩) (nameEquiv e (.inl a))
  have h₂ : f n (experiment e hρ hF a ∘ (E a).symm) = q := hsame a
  rw [h₂] at h₁
  simp only [utilities_sum e hρ hF h hk hV] at h₁
  rw [base_self e hρ hF h hV hρ₁] at h₁
  have h₃ : ∑ x, q x * ((F + K : ℕ) * baseWelfare (V := V) e hρ hF h a x + 4 * V * (K * F)) =
      (F + K : ℕ) * ∑ x, q x * baseWelfare (V := V) e hρ hF h a x + 4 * V * (K * F) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hq₁, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  have h₄ : ∑ x, q x * baseWelfare (V := V) e hρ hF h a x ≤
      q (nameEquiv e (.inl a)) * (quota k a.1 * h a.1 * (K * F)) +
        (∑ z : Fin F, q (nameEquiv e (.inr z))) *
          ((quota k a.1 * (ρ a.1 * h a.1) + (Fintype.card (Pattern k V) - quota k a.1)) * K) := by
    rw [← Equiv.sum_comp (nameEquiv (F := F) e), Fintype.sum_sum_type, Finset.sum_mul]
    refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (base_filler e hρ hF h (fun j => (hh j).le) hV a z) (hq₀ _))
    rw [Finset.sum_eq_single a, base_self e hρ hF h hV hρ₁]
    · intro c _ hc
      rw [base_other e hρ hF h hρ₁ hc, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [h₃] at h₁
  refine share_bound (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hquota) (hh a.1)
    (Nat.cast_pos.mpr hKp) (Nat.cast_pos.mpr hFp) (hd a.1) ?_
  refine le_trans ?_ (h₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)) _) (hd a.1).le))
  have : (0:ℝ) ≤ 4 * V * (K * F) := by positivity
  linarith

end

/-- **Finite lower bound for two tables.** Groups of `k j` names at distinct positions `ρ j`,
with flat prefixes of height `h j`, force `∑ k j / d j` to stay near one as long as their total
cost fits into the remaining candidates. -/
theorem table_lower {m r : ℕ} {k ρ : Fin r → ℕ} {f : Rule m} (hf : f.Valid) (ht : TableRule f)
    {D : Fin r → Domain m} {d h : Fin r → ℝ} (hd : ∀ j, 0 < d j) (hh : ∀ j, 0 < h j)
    (hM : ∀ j, Meets f (D j) (d j)) (hD : ∀ j, Flat (D j) (ρ j + 1) (h j))
    (hD' : ∀ j, Flat (D j) 1 1) (hρ : Function.Injective ρ) (hρ₁ : ∀ j, 1 ≤ ρ j)
    (hk : ∀ j, 0 < k j) (hF : ∀ j, ρ j + ∑ i, k i < m) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : ∀ j, 1 ≤ β * k j)
    (hX : ∑ j, (k j * (ρ j - 1 / h j) + (1 + β) * k j ^ 2 / h j) ≤ m - ∑ i, (k i : ℝ)) :
    ∑ j, k j / d j ≤ 1 + 4 * β / m * ∑ j, (k j:ℝ) ^ 2 / h j := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  let j₀ : Fin r := ⟨0, hr⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, k i := ⟨_, rfl⟩
  obtain ⟨F, rfl⟩ : ∃ F, m = F + K := ⟨m - K, by have := hF j₀; omega⟩
  have hKp : 0 < K := by
    rw [hK]; exact (hk j₀).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
  have hF' : ∀ j, ρ j < F := fun j => by have := hF j; omega
  have hFp : 0 < F := by have := hF' j₀; omega
  have : NeZero K := ⟨hKp.ne'⟩
  have : NeZero F := ⟨hFp.ne'⟩
  have hcard : Fintype.card (Member k) = K := by
    rw [hK, Fintype.card_sigma]; simp
  let e : Member k ≃ Fin K := Fintype.equivFinOfCardEq hcard
  set N := Fintype.card (Choice k) with hN
  have hNp : 0 < N := Fintype.card_pos_iff.mpr ⟨fun j => ⟨0, hk j⟩⟩
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hNp
  have hq : ∀ j, (quota k j : ℝ) = N / k j := fun j => by
    rw [eq_div_iff (Nat.cast_pos.mpr (hk j)).ne', ← Nat.cast_mul, quota_mul hk]
  let V := ⌊β * N⌋₊
  have hV : ∀ j, quota k j ≤ V := fun j => Nat.le_floor (by
    rw [hq, div_le_iff₀ (Nat.cast_pos.mpr (hk j))]
    nlinarith [hβ j])
  have hVβ : (V:ℝ) ≤ β * N := Nat.floor_le (by positivity)
  obtain ⟨q, ⟨hq₀, hq₁⟩, hs⟩ := shares (V := V) e hf ht hd hh hM hD hD' hρ hρ₁ hF' hk hV
    ⟨j₀, ⟨0, hk j₀⟩⟩
  set Φ := ∑ z : Fin F, q (nameEquiv e (.inr z)) with hΦ
  have hΦ₀ : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => hq₀ _
  have hsum : ∑ a : Member k, q (nameEquiv e (.inl a)) = 1 - Φ := by
    rw [← hq₁, ← Equiv.sum_comp (nameEquiv (F := F) e), Fintype.sum_sum_type, hΦ]; ring
  have hT : (Fintype.card (Pattern k V) : ℝ) ≤ (1 + β) * N := by
    rw [Fintype.card_sum, Fintype.card_fin]; push_cast; linarith
  have hm : (0:ℝ) < (F + K : ℕ) := Nat.cast_pos.mpr (by omega)
  have hFr : (0:ℝ) < F := Nat.cast_pos.mpr hFp
  have key : ∀ a : Member k, 1 / d a.1 ≤ q (nameEquiv e (.inl a)) +
      4 * β / (F + K : ℕ) * (k a.1 / h a.1) +
        Φ / F * (ρ a.1 - 1 / h a.1 + (1 + β) * k a.1 / h a.1) := by
    intro a
    have hka : (0:ℝ) < k a.1 := Nat.cast_pos.mpr (hk a.1)
    have hha := hh a.1
    refine (hs a).trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · rw [hq]
      have : 4 * (V:ℝ) / ((F + K : ℕ) * (N / k a.1) * h a.1) =
          4 * (V / N) / (F + K : ℕ) * (k a.1 / h a.1) := by field_simp
      rw [this]
      have : (V:ℝ) / N ≤ β := (div_le_iff₀ hNr).mpr hVβ
      gcongr
    · rw [hq, mul_div_right_comm]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
      have : (Fintype.card (Pattern k V) : ℝ) / (N / k a.1 * h a.1) =
          (Fintype.card (Pattern k V) / N) * k a.1 / h a.1 := by field_simp
      rw [this]
      have : (Fintype.card (Pattern k V) : ℝ) / N ≤ 1 + β := (div_le_iff₀ hNr).mpr hT
      gcongr
  have h₁ := Finset.sum_le_sum fun (a : Member k) (_ : a ∈ Finset.univ) => key a
  simp only [Finset.sum_add_distrib, hsum] at h₁
  have hj : ∀ G : Fin r → ℝ, ∑ a : Member k, G a.1 = ∑ j, k j * G j := fun G => by
    rw [Fintype.sum_sigma]; simp
  rw [hj fun j => 1 / d j, hj fun j => 4 * β / (F + K : ℕ) * (k j / h j),
    hj fun j => Φ / F * (ρ j - 1 / h j + (1 + β) * k j / h j)] at h₁
  have h₂ : ∑ j, (k j : ℝ) * (Φ / F * (ρ j - 1 / h j + (1 + β) * k j / h j)) ≤ Φ := by
    have : ∑ j, (k j : ℝ) * (Φ / F * (ρ j - 1 / h j + (1 + β) * k j / h j)) =
        Φ / F * ∑ j, (k j * (ρ j - 1 / h j) + (1 + β) * k j ^ 2 / h j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    have hX' : ∑ j, (k j * (ρ j - 1 / h j) + (1 + β) * k j ^ 2 / h j) ≤ (F:ℝ) := by
      refine hX.trans (le_of_eq ?_)
      rw [hK]; push_cast; ring
    calc _ ≤ Φ / F * F := mul_le_mul_of_nonneg_left hX' (by positivity)
      _ = Φ := by field_simp
  have h₃ : ∑ j, (k j : ℝ) * (4 * β / (F + K : ℕ) * (k j / h j)) =
      4 * β / (F + K : ℕ) * ∑ j, (k j:ℝ) ^ 2 / h j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h₄ : ∑ j, (k j : ℝ) * (1 / d j) = ∑ j, k j / d j :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [h₃, h₄] at h₁
  linarith

end Voting

#print axioms Voting.table_lower
