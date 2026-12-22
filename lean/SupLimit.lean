import Mathlib

/-! # Limits of sums of maxima, and of infima over a parameter -/

noncomputable section
open Filter Topology
namespace Voting

/-- If the terms of different families rarely compete, the sum of the maxima has the same limit
as the sum of all terms. -/
theorem sum_iSup_tendsto {L : Type*} [Fintype L] [Nonempty L] {p : ℕ → L → ℕ → ℝ} {J : ℕ → ℕ}
    {S : L → ℝ} (h₀ : ∀ᶠ m in atTop, ∀ l, ∀ j ∈ Finset.Icc 1 (J m), 0 ≤ p m l j)
    (hS : ∀ l, Tendsto (fun m => ∑ j ∈ Finset.Icc 1 (J m), p m l j) atTop (𝓝 (S l)))
    (hmin : ∀ l l', l ≠ l' →
      Tendsto (fun m => ∑ j ∈ Finset.Icc 1 (J m), min (p m l j) (p m l' j)) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ j ∈ Finset.Icc 1 (J m), ⨆ l, p m l j) atTop (𝓝 (∑ l, S l)) := by
  classical
  have hup : Tendsto (fun m => ∑ l, ∑ j ∈ Finset.Icc 1 (J m), p m l j) atTop (𝓝 (∑ l, S l)) :=
    tendsto_finsetSum _ fun l _ => hS l
  have hcross : Tendsto (fun m => ∑ l, ∑ l', if l ≠ l' then
      ∑ j ∈ Finset.Icc 1 (J m), min (p m l j) (p m l' j) else 0) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun m => ∑ l, ∑ l', if l ≠ l' then
        ∑ j ∈ Finset.Icc 1 (J m), min (p m l j) (p m l' j) else 0) atTop
          (𝓝 (∑ _l : L, ∑ _l' : L, (0:ℝ))) := by
      refine tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun l' _ => ?_
      by_cases h : l ≠ l'
      · simpa only [if_pos h] using hmin l l' h
      · simp only [if_neg h]; exact tendsto_const_nhds
    simpa using h₁
  have hlow := hup.sub hcross
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [h₀] with m hm
    have e : ∑ l, ∑ l', (if l ≠ l' then ∑ j ∈ Finset.Icc 1 (J m), min (p m l j) (p m l' j) else 0) =
        ∑ j ∈ Finset.Icc 1 (J m), ∑ l, ∑ l', if l ≠ l' then min (p m l j) (p m l' j) else 0 := by
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l' _ => ?_
      split_ifs <;> simp
    rw [e, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨l₀, hl₀⟩ := Finite.exists_max fun l => p m l j
    have h₁ : p m l₀ j ≤ ⨆ l, p m l j := le_ciSup (f := fun l => p m l j) (Set.finite_range _).bddAbove l₀
    have hnn : ∀ l l', 0 ≤ if l ≠ l' then min (p m l j) (p m l' j) else 0 := fun l l' => by
      split_ifs
      · exact le_min (hm l j hj) (hm l' j hj)
      · exact le_rfl
    have h₂ : ∑ l, p m l j ≤ p m l₀ j + ∑ l, if l ≠ l₀ then min (p m l j) (p m l₀ j) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
      refine add_le_add le_rfl ?_
      have he : ∑ l, (if l ≠ l₀ then min (p m l j) (p m l₀ j) else 0) =
          ∑ l ∈ Finset.univ.erase l₀, if l ≠ l₀ then min (p m l j) (p m l₀ j) else 0 :=
        (Finset.sum_erase _ (by simp)).symm
      rw [he]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [if_pos (Finset.ne_of_mem_erase hl), min_eq_left (hl₀ l)]
    have h₃ : ∑ l, (if l ≠ l₀ then min (p m l j) (p m l₀ j) else 0) ≤
        ∑ l, ∑ l', if l ≠ l' then min (p m l j) (p m l' j) else 0 :=
      Finset.sum_le_sum fun l _ => Finset.single_le_sum (f := fun l' =>
        if l ≠ l' then min (p m l j) (p m l' j) else 0) (fun l' _ => hnn l l') (Finset.mem_univ l₀)
    linarith
  · filter_upwards [h₀] with m hm
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj => ciSup_le fun l => ?_
    exact Finset.single_le_sum (f := fun l => p m l j) (fun l _ => hm l j hj) (Finset.mem_univ l)

/-- Pointwise limits of nonincreasing functions control the least value of `B + S B`. -/
theorem inf_lower {S : ℕ → ℝ → ℝ} {S₀ : ℝ → ℝ} {Λ : ℝ}
    (hanti : ∀ᶠ m in atTop, ∀ B B', 0 < B → B ≤ B' → S m B' ≤ S m B)
    (hnn : ∀ᶠ m in atTop, ∀ B, 0 < B → 0 ≤ S m B)
    (hlim : ∀ B, 0 < B → Tendsto (fun m => S m B) atTop (𝓝 (S₀ B)))
    (hΛ : ∀ B, 0 < B → Λ ≤ B + S₀ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ B, 0 < B → Λ - ε ≤ B + S m B := by
  obtain ⟨N, hN⟩ := exists_nat_ge (Λ / (ε / 2))
  have hgrid : ∀ᶠ m in atTop, ∀ i ∈ Finset.range (N + 1),
      S₀ ((i + 1 : ℕ) * (ε / 2)) - ε / 2 < S m ((i + 1 : ℕ) * (ε / 2)) := by
    rw [eventually_all_finset]
    exact fun i _ => (hlim _ (by positivity)).eventually_const_lt (by linarith)
  filter_upwards [hanti, hnn, hgrid] with m h₁ h₂ h₃ B hB
  by_cases hbig : Λ ≤ B
  · have := h₂ B hB; linarith
  push Not at hbig
  set i := ⌊B / (ε / 2)⌋₊ with hi
  have hi₁ : (i:ℝ) * (ε / 2) ≤ B := by
    rw [← le_div_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
  have hi₂ : B < ((i + 1 : ℕ) : ℝ) * (ε / 2) := by
    rw [← div_lt_iff₀ (by positivity)]; push_cast; exact Nat.lt_floor_add_one _
  have hiN : i ∈ Finset.range (N + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have : (i:ℝ) ≤ N := by
      refine le_trans ?_ hN
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact_mod_cast this
  have h₄ := h₃ i hiN
  have h₅ := h₁ B _ hB hi₂.le
  have h₆ := hΛ (((i + 1 : ℕ) : ℝ) * (ε / 2)) (by positivity)
  push_cast at h₄ h₅ h₆
  linarith

end Voting
