import TableLower
import PriceSmall

/-! # The asymptotic lower bound for two tables -/

noncomputable section
open Filter Topology
namespace Voting

/-- Rounding the chosen groups down, dropping rank one and dropping small groups. -/
theorem rounding_loss {k t u x : ℝ} {κ : ℕ} (hk : 0 ≤ k) (ht : 0 ≤ t) (htu : t ≤ u) (hκ : 1 ≤ κ)
    (p : Prop) [Decidable p] (h : p → t * k ≤ x) :
    t * k ≤ (if ¬ p ∧ κ ≤ ⌊k⌋₊ then t * (⌊k⌋₊ : ℝ) else 0) + (if p then x else 0) + u * κ := by
  have hu := ht.trans htu
  have h₁ := Nat.lt_floor_add_one k
  have hκr : (1:ℝ) ≤ κ := by exact_mod_cast hκ
  by_cases hp : p
  · simp only [hp, not_true_eq_false, false_and, if_false, if_true]
    have := h hp
    have : 0 ≤ u * κ := by positivity
    linarith
  · simp only [hp, not_false_eq_true, true_and, if_false]
    split_ifs with h₂
    · nlinarith
    · have h₃ : (⌊k⌋₊ : ℝ) + 1 ≤ κ := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp h₂)
      have : t * k ≤ u * κ := mul_le_mul htu (by linarith) hk hu
      linarith

section
variable {L : Type*} {m : ℕ} {a : L → ℕ → ℝ} {t : L → ℝ}

/-- Costs of the rounded groups on the retained ranks. -/
theorem rounded_budget (hs : Scales a) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hm₁ : 4 / δ ^ 2 ≤ √m) {σ : ℕ → L} {k : ℕ → ℝ} {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (Nat.sqrt m)) (hk : ∀ j ∈ Finset.Icc 1 (Nat.sqrt m), 0 ≤ k j)
    (hcost : ∑ j ∈ Finset.Icc 1 (Nat.sqrt m), groupCost a (σ j) j (k j) ≤ (1 - δ) * m) :
    ∑ j ∈ R, groupCost a (σ j) j (⌊k j⌋₊ : ℝ) ≤ (1 - δ) * m ∧
      ∑ j ∈ R, a (σ j) j * (⌊k j⌋₊ : ℝ) ^ 2 ≤ (1 - δ) * m ∧
        ∑ j ∈ R, (⌊k j⌋₊ : ℝ) ≤ δ * m / 2 := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hI : ∀ j ∈ R, 1 ≤ j := fun j hj => (Finset.mem_Icc.mp (hR hj)).1
  have h₁ : ∀ j ∈ R, groupCost a (σ j) j (⌊k j⌋₊ : ℝ) ≤ groupCost a (σ j) j (k j) := by
    intro j hj
    have h₂ := Nat.floor_le (hk j (hR hj))
    have := hs.pos (σ j) (hI j hj)
    have := hs.extra_nonneg (σ j) (hI j hj)
    unfold groupCost
    gcongr
  have h₂ : ∑ j ∈ R, groupCost a (σ j) j (⌊k j⌋₊ : ℝ) ≤ (1 - δ) * m := by
    refine (Finset.sum_le_sum h₁).trans (le_trans ?_ hcost)
    exact Finset.sum_le_sum_of_subset_of_nonneg hR fun j hj _ =>
      groupCost_nonneg hs _ (Finset.mem_Icc.mp hj).1 (hk j hj)
  have h₃ : ∑ j ∈ R, a (σ j) j * (⌊k j⌋₊ : ℝ) ^ 2 ≤ (1 - δ) * m := by
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) h₂
    have := hs.extra_nonneg (σ j) (hI j hj)
    have : 0 ≤ (j - a (σ j) j) * (⌊k j⌋₊ : ℝ) := by positivity
    unfold groupCost
    linarith
  refine ⟨h₂, h₃, ?_⟩
  have hsqrt : √(m:ℝ) ≤ δ ^ 2 * m / 4 := by
    have h₁ : √(m:ℝ) * √m = m := Real.mul_self_sqrt hmr.le
    rw [div_le_iff₀ (by positivity)] at hm₁
    nlinarith [Real.sqrt_nonneg (m:ℝ)]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (∑ j ∈ R, (⌊k j⌋₊ : ℝ)) ^ 2 ≤ R.card * ∑ j ∈ R, (⌊k j⌋₊ : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ Nat.sqrt m * ∑ j ∈ R, a (σ j) j * (⌊k j⌋₊ : ℝ) ^ 2 := by
        have h₁ : R.card ≤ Nat.sqrt m := (Finset.card_le_card hR).trans (by simp)
        refine mul_le_mul (by exact_mod_cast h₁) (Finset.sum_le_sum fun j hj => ?_)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
        have := hs.one_le (σ j) (hI j hj)
        nlinarith [sq_nonneg ((⌊k j⌋₊ : ℝ))]
    _ ≤ √m * m := by
        refine mul_le_mul Real.nat_sqrt_le_real_sqrt (h₃.trans (by nlinarith)) ?_
          (Real.sqrt_nonneg _)
        exact Finset.sum_nonneg fun j hj => mul_nonneg (hs.pos (σ j) (hI j hj)).le (sq_nonneg _)
    _ ≤ δ ^ 2 * m / 4 * m := by gcongr
    _ = _ := by ring

/-- Integer groups that spend almost the whole budget and collect almost the whole price. -/
theorem table_groups (h : Attained m a t) (hs : Scales a) (ht : ∀ l, 0 < t l) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 4) {κ : ℕ} (hκ₁ : 1 ≤ κ) (hm : 2 ≤ m) (hm₁ : 4 / δ ^ 2 ≤ √m)
    (hm₂ : 96 / Real.log m ≤ δ / 2) (hm₃ : 4 * κ / √(Real.log m) ≤ δ / 2) :
    ∃ (R : Finset ℕ) (σ : ℕ → L) (q : ℕ → ℕ),
      (∀ j ∈ R, 2 ≤ j ∧ j ≤ Nat.sqrt m ∧ κ ≤ q j) ∧
      frontier m a t * (1 - 4 * δ) ≤ ∑ j ∈ R, t (σ j) * (q j : ℝ) ∧
      ∑ j ∈ R, groupCost a (σ j) j (q j) ≤ (1 - δ) * m ∧
      ∑ j ∈ R, a (σ j) j * (q j : ℝ) ^ 2 ≤ (1 - δ) * m ∧ ∑ j ∈ R, (q j : ℝ) ≤ δ * m / 2 := by
  classical
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  set T := frontier m a t with hT
  set J := Nat.sqrt m with hJ
  have hJ₁ : 1 ≤ J := Nat.sqrt_pos.mpr (by omega)
  have hJm : (J:ℝ) ≤ √m := Real.nat_sqrt_le_real_sqrt
  -- the largest target
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, ∀ l, t l ≤ t l₀ := by
    obtain ⟨l₀, hl⟩ := h 1 one_pos 1 le_rfl
    refine ⟨l₀, fun l => ?_⟩
    have h₂ := hl l
    have h₃ : ∀ l, price m a t 1 l 1 = m / 4 * t l ^ 2 := fun l => by
      unfold price rest₀
      rw [hs.one, Nat.cast_one, sub_self, mul_zero, zero_div, sub_zero, max_eq_right (ht l).le]
      ring
    rw [h₃, h₃] at h₂
    exact le_of_sq_le_sq (le_of_mul_le_mul_left h₂ (by positivity)) (ht l₀).le
  set u := t l₀ with hu'
  have hu : 0 < u := ht l₀
  obtain ⟨hT₀, hu₂, hu₁⟩ := target_le h hs hm l₀ (ht l₀)
  rw [← hT, ← hu'] at hu₂ hu₁
  obtain ⟨B, σ, k, hB, hB₁, hB₂, hk, hcost, hval⟩ := select h hs (by omega : 0 < m) hJ₁
    (T := T) (u := u) (y := (1 - δ) * m) (η := δ * T) hu (fun l => ⟨(ht l).le, hl₀ l⟩) rfl
    (fun B hB => h.frontier_le hs hB) (by nlinarith) (by nlinarith) (by positivity)
  have hy : (1 - δ) * m / m = 1 - δ := by field_simp
  rw [hy] at hB₂ hval
  have hB₃ : B * (1 - δ) ≤ T := le_frontier hB₂
  have hB₄ : T / 4 ≤ B := by nlinarith
  have hmu : m * u ^ 2 / B ≤ 64 * T / Real.log m := by
    rw [div_le_iff₀ hB]
    refine hu₂.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hlog.le
    nlinarith
  -- the retained ranks
  let R := (Finset.Icc 1 J).filter fun j => ¬ j = 1 ∧ κ ≤ ⌊k j⌋₊
  have hR : ∀ j ∈ R, 2 ≤ j ∧ j ≤ J ∧ κ ≤ ⌊k j⌋₊ := fun j hj => by
    obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_filter.mp hj
    have := Finset.mem_Icc.mp h₁
    exact ⟨by omega, this.2, h₃⟩
  have hsub : R ⊆ Finset.Icc 1 J := Finset.filter_subset _ _
  have hkept : T * (1 - 4 * δ) ≤ ∑ j ∈ R, t (σ j) * (⌊k j⌋₊ : ℝ) := by
    have h₁ : ∑ j ∈ Finset.Icc 1 J, t (σ j) * k j ≤
        ∑ j ∈ Finset.Icc 1 J, ((if ¬ j = 1 ∧ κ ≤ ⌊k j⌋₊ then t (σ j) * (⌊k j⌋₊ : ℝ) else 0) +
          (if j = 1 then m * u ^ 2 / (2 * B) else 0) + u * κ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      refine rounding_loss (hk j hj).1 (ht _).le (hl₀ _) hκ₁ (j = 1) fun _ => ?_
      calc t (σ j) * k j ≤ u * (m * u / (2 * B)) :=
            mul_le_mul (hl₀ _) (hk j hj).2 (hk j hj).1 hu.le
        _ = _ := by ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq',
      if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hJ₁⟩), Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul] at h₁
    have h₂ : (J:ℝ) * (u * κ) ≤ T * (δ / 2) := by
      calc (J:ℝ) * (u * κ) ≤ √m * (u * κ) := by gcongr
        _ = (√m * u) * κ := by ring
        _ ≤ 4 * T / √(Real.log m) * κ := by gcongr
        _ = T * (4 * κ / √(Real.log m)) := by ring
        _ ≤ _ := by gcongr
    have h₃ : m * u ^ 2 / (2 * B) ≤ 32 * T / Real.log m := by
      have : m * u ^ 2 / (2 * B) = m * u ^ 2 / B / 2 := by field_simp
      rw [this]
      calc _ ≤ 64 * T / Real.log m / 2 := by gcongr
        _ = _ := by ring
    have h₄ : 96 * T / Real.log m ≤ T * (δ / 2) := by
      calc 96 * T / Real.log m = T * (96 / Real.log m) := by ring
        _ ≤ _ := by gcongr
    have h₅ : B * (1 - (1 - δ)) ≤ 2 * δ * T := by
      have h₆ : B * (3 / 4) ≤ T := le_trans (by nlinarith) hB₃
      have h₇ : B ≤ 2 * T := by linarith
      nlinarith
    have h₆ : 64 * T / Real.log m + 32 * T / Real.log m = 96 * T / Real.log m := by ring
    change _ ≤ ∑ j ∈ R, _ + _ + _ at h₁
    linarith
  exact ⟨R, σ, fun j => ⌊k j⌋₊, hR, hkept, rounded_budget hs hm hδ hδ' hm₁ hsub
    (fun j hj => (hk j hj).1) hcost⟩

end

/-- The finite estimate behind the lower bound, with explicit requirements on `m`. -/
theorem table_frontier_finite {L : Type*} {m : ℕ} {a : L → ℕ → ℝ} {t : L → ℝ} {D : L → Domain m}
    (h : Attained m a t) (hs : Scales a) (hflat : ∀ l j, 1 ≤ j → j < m → Flat (D l) j (1 / a l j))
    (ht : ∀ l, 0 < t l) {f : Rule m} (hf : f.Valid) (htab : TableRule f) {c : ℝ} (hc : 0 < c)
    (hM : ∀ l, Meets f (D l) (c / t l)) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {κ : ℕ}
    (hκ : 2 / δ ≤ κ) (hm : 2 ≤ m) (hm₁ : 4 / δ ^ 2 ≤ √m) (hm₂ : 96 / Real.log m ≤ δ / 2)
    (hm₃ : 4 * κ / √(Real.log m) ≤ δ / 2) (hT₀ : 0 ≤ frontier m a t) :
    (1 - 6 * δ) * frontier m a t ≤ c := by
  classical
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hκ₀ : (0:ℝ) < κ := (by positivity : 0 < 2 / δ).trans_le hκ
  have hκ₁ : 1 ≤ κ := Nat.cast_pos.mp hκ₀
  have hJm : (Nat.sqrt m : ℝ) ≤ √m := Real.nat_sqrt_le_real_sqrt
  obtain ⟨R, σ, k, hR, hkept, hcost, hsq, hK⟩ := table_groups h hs ht hδ hδ' hκ₁ hm hm₁ hm₂ hm₃
  set T := frontier m a t with hT
  set J := Nat.sqrt m with hJ
  have hsqrt : √(m:ℝ) ≤ δ ^ 2 * m / 4 := by
    have h₁ : √(m:ℝ) * √m = m := Real.mul_self_sqrt hmr.le
    rw [div_le_iff₀ (by positivity)] at hm₁
    nlinarith [Real.sqrt_nonneg (m:ℝ)]
  have hsmall : √(m:ℝ) ≤ m / 8 := hsqrt.trans (by
    have : δ ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith)
  -- apply the finite bound
  let e : Fin R.card ≃ R := R.equivFin.symm
  have hsum : ∀ G : ℕ → ℝ, ∑ i, G (e i) = ∑ j ∈ R, G j := fun G =>
    (Equiv.sum_comp e fun j : R => G j).trans (Finset.sum_coe_sort R G)
  have he := fun i => hR (e i) (e i).2
  have hKn : ((∑ i, k (e i) : ℕ) : ℝ) ≤ δ * m / 2 := by
    rw [Nat.cast_sum]; exact (hsum fun j => (k j : ℝ)).trans_le hK
  have hβ : (1 / (κ:ℝ)) ≤ δ / 2 := by
    rw [div_le_iff₀ hκ₀]
    rw [div_le_iff₀ hδ] at hκ
    linarith
  have hβ₀ : 0 ≤ 1 / (κ:ℝ) := by positivity
  have key := table_lower (k := fun i => k (e i)) (ρ := fun i => (e i : ℕ) - 1) hf htab
    (D := fun i => D (σ (e i))) (d := fun i => c / t (σ (e i)))
    (h := fun i => 1 / a (σ (e i)) (e i)) (fun i => div_pos hc (ht _))
    (fun i => one_div_pos.mpr (hs.pos _ (by have := he i; omega))) (fun i => hM _)
    (fun i => by
      have h₁ := he i
      have h₂ : (J:ℝ) < m := by linarith
      have h₃ : J < m := by exact_mod_cast h₂
      rw [Nat.sub_add_cancel (by omega)]
      exact hflat _ _ (by omega) (by omega))
    (fun i => by
      have := hflat (σ (e i)) 1 le_rfl (by omega)
      rwa [hs.one, div_one] at this)
    (fun i j hij => by
      have h₁ := he i
      have h₂ := he j
      have : (e i : ℕ) = e j := by simp only at hij; omega
      exact e.injective (Subtype.ext this))
    (fun i => by have := he i; omega)
    (fun i => by have := he i; omega)
    (fun i => by
      have h₁ := he i
      have h₂ : ((e i : ℕ) : ℝ) ≤ √m := le_trans (by exact_mod_cast h₁.2.1) hJm
      have h₃ : (((e i : ℕ) + ∑ i, k (e i) : ℕ) : ℝ) < m := by
        rw [Nat.cast_add]
        have : δ * m / 2 ≤ m / 8 := by nlinarith
        linarith
      have h₄ := Nat.cast_lt.mp h₃
      omega)
    (β := 1 / κ) hβ₀
    (fun i => by
      have : (κ:ℝ) ≤ k (e i) := by exact_mod_cast (he i).2.2
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hκ₀]
      simpa using this)
    (by
      have h₁ : ∀ i, (k (e i) : ℝ) * ((((e i : ℕ) - 1 : ℕ) : ℝ) - 1 / (1 / a (σ (e i)) (e i))) +
          (1 + 1 / (κ:ℝ)) * (k (e i) : ℝ) ^ 2 / (1 / a (σ (e i)) (e i)) ≤
          (1 + 1 / (κ:ℝ)) * groupCost a (σ (e i)) (e i) (k (e i) : ℝ) := by
        intro i
        have h₂ := he i
        have h₃ := hs.extra_nonneg (σ (e i)) (by omega : 1 ≤ (e i : ℕ))
        rw [Nat.cast_sub (by omega), one_div_one_div, div_div_eq_mul_div, div_one, Nat.cast_one]
        unfold groupCost
        have h₄ : (0:ℝ) ≤ k (e i) := Nat.cast_nonneg _
        have h₅ : 0 ≤ (1 / (κ:ℝ)) * (((e i : ℕ) - a (σ (e i)) (e i)) * (k (e i) : ℝ)) := by
          positivity
        nlinarith
      refine (Finset.sum_le_sum fun i _ => h₁ i).trans ?_
      rw [← Finset.mul_sum, hsum fun j => groupCost a (σ j) j (k j : ℝ)]
      rw [Nat.cast_sum] at hKn
      have h₂ := hcost
      have h₃ : (1 + 1 / (κ:ℝ)) * ∑ j ∈ R, groupCost a (σ j) j (k j : ℝ) ≤
          (1 + δ / 2) * ((1 - δ) * m) := by
        refine mul_le_mul (by linarith) h₂ ?_ (by positivity)
        exact Finset.sum_nonneg fun j hj => groupCost_nonneg hs _
          (by have := hR j hj; omega) (Nat.cast_nonneg _)
      nlinarith)
  have h₁ : ∑ i, (k (e i) : ℝ) / (c / t (σ (e i))) = (∑ j ∈ R, t (σ j) * (k j : ℝ)) / c := by
    rw [hsum fun j => (k j : ℝ) / (c / t (σ j)), Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [div_div_eq_mul_div, mul_comm]
  have h₂ : ∑ i, (k (e i) : ℝ) ^ 2 / (1 / a (σ (e i)) (e i)) ≤ (m:ℝ) := by
    rw [hsum fun j => (k j : ℝ) ^ 2 / (1 / a (σ j) j)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hsq.trans (by nlinarith))
    rw [div_div_eq_mul_div, div_one, mul_comm]
  rw [h₁] at key
  have h₃ : 1 + 4 * (1 / (κ:ℝ)) / m * ∑ i, (k (e i) : ℝ) ^ 2 / (1 / a (σ (e i)) (e i)) ≤
      1 + 2 * δ := by
    have : 4 * (1 / (κ:ℝ)) / m * ∑ i, (k (e i) : ℝ) ^ 2 / (1 / a (σ (e i)) (e i)) ≤
        4 * (δ / 2) / m * m := by
      have : 0 ≤ ∑ i, (k (e i) : ℝ) ^ 2 / (1 / a (σ (e i)) (e i)) := Finset.sum_nonneg fun i _ =>
        div_nonneg (sq_nonneg _)
          (one_div_nonneg.mpr (hs.pos _ (by have := he i; omega)).le)
      gcongr
    have h₄ : 4 * (δ / 2) / m * m = 2 * δ := by field_simp; ring
    linarith
  have h₄ := key.trans h₃
  rw [div_le_iff₀ hc] at h₄
  have h₅ : T * (1 - 4 * δ) ≤ (1 + 2 * δ) * c := hkept.trans h₄
  have h₆ : (1 + 2 * δ) * ((1 - 6 * δ) * T) ≤ (1 + 2 * δ) * c := by
    refine le_trans ?_ h₅
    nlinarith [mul_nonneg (mul_pos hδ hδ).le hT₀]
  exact le_of_mul_le_mul_left h₆ (by linarith)

/-- **Lower bound for two tables.** The least total price bounds the cost of every rule that sees
only the position matrix and the head-to-head totals, uniformly in the domains and targets. -/
theorem table_frontier {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (L : Type) (a : L → ℕ → ℝ)
    (t : L → ℝ) (D : L → Domain m), Attained m a t → Scales a →
    (∀ l j, 1 ≤ j → j < m → Flat (D l) j (1 / a l j)) → (∀ l, 0 < t l) →
    ∀ f : Rule m, f.Valid → TableRule f → ∀ c, 0 < c → (∀ l, Meets f (D l) (c / t l)) →
      (1 - ε) * frontier m a t ≤ c := by
  set δ := min (ε / 6) (1 / 4) with hδ
  have hδ₀ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨κ, hκ⟩ := exists_nat_ge (2 / δ)
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun m : ℕ => 96 / Real.log m) atTop (𝓝 0) := hlog.const_div_atTop _
  have h₃ : Tendsto (fun m : ℕ => 4 * κ / √(Real.log m)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hlog).const_div_atTop _
  filter_upwards [eventually_ge_atTop 2, hsq.eventually_ge_atTop (4 / δ ^ 2),
    h₂.eventually_le_const (by positivity : 0 < δ / 2),
    h₃.eventually_le_const (by positivity : 0 < δ / 2)] with m hm h₁ h₂ h₃
  intro L a t D h hs hflat ht f hf htab c hc hM
  have hT : 0 ≤ frontier m a t := Real.iInf_nonneg fun B => (le_of_lt B.2).trans (h.total_ge hs B.2)
  have key := table_frontier_finite h hs hflat ht hf htab hc hM hδ₀ (min_le_right _ _) hκ hm
    h₁ h₂ h₃ hT
  have : 6 * δ ≤ ε := by have := min_le_left (ε / 6) (1 / 4); linarith
  nlinarith

end Voting

#print axioms Voting.table_frontier
