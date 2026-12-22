import ShortScore

/-! # Lower bounds for unit range with short ballots -/

noncomputable section
namespace Voting
variable {m : ℕ}

theorem prefixUtil_apply (p : Ballot m) (l : ℕ) (h : ℝ) (x : Fin m) :
    prefixUtil p l h x = if (p x : ℕ) < l then h else 0 := rfl

theorem prefixUtil_sum (p : Ballot m) {l : ℕ} (hl : l ≤ m) (h : ℝ) :
    ∑ x, prefixUtil p l h x = l * h := by
  simp only [prefixUtil_apply]
  rw [Equiv.sum_comp p fun j : Fin m => if (j:ℕ) < l then h else 0, ← Finset.sum_filter,
    Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hl, nsmul_eq_mul]

/-- A set of names that leaves out one name of the prefix. -/
theorem prefixUtil_sum_le (p : Ballot m) {l : ℕ} (hl : l ≤ m) {h : ℝ} (hh : 0 ≤ h)
    (c : Fin m → Prop) [DecidablePred c] : ∑ x with c x, prefixUtil p l h x ≤ l * h := by
  rw [← prefixUtil_sum p hl h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
    (prefixUtil_consistent p l hh).1 x

theorem prefixUtil_sum_skip (p : Ballot m) {l : ℕ} (hl : l + 1 ≤ m) {h : ℝ} (hh : 0 ≤ h)
    (c : Fin m → Prop) [DecidablePred c] {a : Fin m} (ha : ¬ c a) (hal : (p a : ℕ) < l + 1) :
    ∑ x with c x, prefixUtil p (l + 1) h x ≤ l * h := by
  classical
  have h₁ := prefixUtil_sum p hl h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), prefixUtil_apply p _ _ a, if_pos hal] at h₁
  have h₂ : ∑ x with c x, prefixUtil p (l + 1) h x ≤
      ∑ x ∈ Finset.univ.erase a, prefixUtil p (l + 1) h x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ =>
      (prefixUtil_consistent p _ hh).1 x
    refine Finset.mem_erase.mpr ⟨fun e => ha (e ▸ (Finset.mem_filter.mp hx).2), Finset.mem_univ x⟩
  push_cast at h₁
  linarith

/-- **Common lower bound.** Every short strategyproof rule has distortion at least `m / (t + 1)`. -/
theorem short_common {f : Rule m} (hf : f.Valid) {D₀ D : Domain m} (h : Truthful f D₀)
    (hD₀ : Rich D₀) (hD : Renamable D) (hDr : Rich D) {t : ℕ} (hshort : Short t f)
    (ht : t + 1 < m) {d : ℝ} (hd : 0 ≤ d) (hM : Meets f D d) : (m:ℝ) / (t + 1) ≤ d := by
  classical
  have hm : 0 < m := by omega
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hm₁ : (0:ℝ) < m - 1 := by
    have : (1:ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    linarith
  obtain ⟨c, hc, hflat⟩ := hDr (t + 1) (by omega) ht
  let a : Fin m := ⟨t, by omega⟩
  let κ : Fin m → Bool := fun x => decide (x = a)
  obtain ⟨s, hs, hst, hfair⟩ := exists_fair (n := m * 1 * Fintype.card (Keep κ)) hf h hD₀ hD hshort
    ht hM (by have : 0 < Fintype.card (Keep κ) := Fintype.card_pos; positivity)
  let p : Fin m → Ballot m := fun i => if (i:ℕ) < t then Equiv.swap a i else 1
  have hpa : ∀ i, ((p i a : Fin m) : ℕ) = min (i:ℕ) t := by
    intro i
    simp only [p]
    split_ifs with h
    · rw [Equiv.swap_apply_left, min_eq_left h.le]
    · simp only [Equiv.Perm.coe_one, id, a]; omega
  have hsa : ∑ i, s (p i a) = 1 := by
    rw [← hs.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (i:ℕ) < t
    · exact congrArg s (Fin.ext (by rw [hpa, min_eq_left hi.le]))
    · rw [hst i (not_lt.mp hi)]
      exact congrArg s (Fin.ext (by rw [hpa, min_eq_right (not_lt.mp hi)]))
  have hua : ∑ i, prefixUtil (p i) (t + 1) c a = m * c := by
    have : ∀ i, prefixUtil (p i) (t + 1) c a = c := fun i => by
      rw [prefixUtil_apply, if_pos (by rw [hpa]; omega)]
    simp [this]
  have htest := hfair.test hs.1 hd hD hm one_pos (a := a) (κ := κ) (fun x hx => by
      simpa [κ] using hx) p (fun i => prefixUtil (p i) (t + 1) c)
    (fun i => ⟨prefixUtil_mem ht.le hflat _, prefixUtil_consistent _ _ hc.le⟩)
    (fun b => if b then m * c else m * (t * c) / (m - 1)) (by
      intro x
      rw [Finset.sum_comm]
      by_cases hx : x = a
      · subst hx
        have h₁ : (Finset.univ.filter fun y => κ y = κ a) = {a} := by ext y; simp [κ]
        rw [h₁]
        simp only [Finset.sum_singleton, Finset.card_singleton, hua, κ, decide_true, if_true]
        simp
      · have h₁ : (Finset.univ.filter fun y => κ y = κ x) = Finset.univ.erase a := by
          ext y; simp [κ, hx]
        have h₂ : ((Finset.univ.erase a).card : ℝ) = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega), Nat.cast_one]
        have h₃ : κ x = false := by simp [κ, hx]
        rw [h₁, h₂, h₃]
        simp only [Bool.false_eq_true, if_false]
        rw [mul_div_cancel₀ _ hm₁.ne']
        refine (Finset.sum_le_card_nsmul _ _ (t * c) fun i _ => ?_).trans (by simp)
        have h₄ := prefixUtil_sum_skip (p i) (l := t) ht.le hc.le (fun y => y ≠ a) (a := a)
          (by simp) (by rw [hpa]; omega)
        rwa [Finset.filter_ne'] at h₄)
  have h₁ : ∑ x, (∑ i, s (p i x)) * (if κ x then m * c else m * (t * c) / (m - 1)) =
      m * c * (t + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hsa]
    have h₂ : ∀ x ∈ Finset.univ.erase a, (∑ i, s (p i x)) *
        (if κ x then m * c else m * (t * c) / (m - 1)) =
          (∑ i, s (p i x)) * (m * (t * c) / (m - 1)) := fun x hx => by
      have : κ x = false := by simp [κ, Finset.ne_of_mem_erase hx]
      rw [this]; simp
    have h₃ : ∑ x ∈ Finset.univ.erase a, ∑ i, s (p i x) = m - 1 := by
      have h₄ : ∑ x, ∑ i, s (p i x) = m := by
        rw [Finset.sum_comm]
        have : ∀ i, ∑ x, s (p i x) = 1 := fun i => (Equiv.sum_comp (p i) s).trans hs.2
        simp [this]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hsa] at h₄
      linarith
    rw [Finset.sum_congr rfl h₂, ← Finset.sum_mul, h₃, mul_div_cancel₀ _ hm₁.ne']
    simp only [κ, decide_true, if_true]
    ring
  rw [h₁, hua] at htest
  rw [div_le_iff₀ (by positivity)]
  have hmc : 0 < m * c := by positivity
  refine le_of_mul_le_mul_left ?_ hmc
  calc m * c * m = m * (m * c) := by ring
    _ ≤ _ := htest
    _ = _ := by ring

/-- Kinds for unit range: the tested name `t`, auxiliary names `1` through `t - 1`, main names. -/
def rangeKind (m t : ℕ) (x : Fin m) : Fin 3 :=
  if (x:ℕ) = t then 0 else if 1 ≤ (x:ℕ) ∧ (x:ℕ) < t then 1 else 2

theorem card_between (m l t : ℕ) :
    (Finset.univ.filter fun x : Fin m => l ≤ (x:ℕ) ∧ (x:ℕ) < t).card ≤ t - l := by
  rw [← Nat.card_Ico]
  exact Finset.card_le_card_of_injOn (fun x => (x:ℕ)) (fun x hx => by simpa using hx)
    fun x _ y _ hxy => Fin.ext hxy

theorem reflect_val [NeZero m] {c : ℕ} (hc : c < m) (x : Fin m) :
    (Equiv.subLeft (⟨c, hc⟩ : Fin m) x : ℕ) = if (x:ℕ) ≤ c then c - x else m + c - x := by
  have hx := x.isLt
  rw [Equiv.subLeft_apply, Fin.sub_def]
  simp only
  split_ifs with h
  · have : m - (x:ℕ) + c = (c - x) + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- **Tests for unit range.** A share `q / N` of the voters approve names through position `r`,
where the tested name stands. The others approve one main name. -/
theorem range_test {s : Fin m → ℝ} {D : Domain m} {d : ℝ} {t L N q r : ℕ} (ht : 2 ≤ t)
    (h2 : 2 * t < m) (h : Fair s (N * L * Fintype.card (Keep (rangeKind m t))) D d)
    (hs : Lottery s) (hst : ∀ j : Fin m, t ≤ j → s j = s ⟨t, by omega⟩) (hd : 0 ≤ d)
    (hD : Renamable D) (hbin : binary m ⊆ D) (hN : 0 < N) (hL : 0 < L) (hq : 0 < q) (hqN : q ≤ N)
    (hr : 1 ≤ r) (hrt : r ≤ t) {B : ℝ} (hB : B = ∑ x with rangeKind m t x = 2, s x) :
    (N:ℝ) / q ≤ d * (s ⟨r, by omega⟩ + N / q / (m - t) +
      (1 + B * (N / q)) * (r + N / q) / (m - t)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hM : (0:ℝ) < m - t := by
    have : (t:ℝ) < m := by exact_mod_cast (by omega : t < m)
    linarith
  let a : Fin m := ⟨t, by omega⟩
  have ha : ∀ x, rangeKind m t x = 0 ↔ x = a := by
    intro x
    unfold rangeKind
    split_ifs with h₁ h₂
    · simp [a, Fin.ext_iff, h₁]
    · simp [a, Fin.ext_iff, h₁]
    · simp [a, Fin.ext_iff, h₁]
  have hflat : ∀ l, 1 ≤ l → l < m → Flat D l 1 := by
    intro l h₁ h₂ S hS
    refine hbin ⟨fun x => ?_, ?_, ?_⟩
    · by_cases h : x ∈ S <;> simp [h]
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨x, by simp [hx]⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
        by_contra hcon
        have : S = Finset.univ := by ext x; simpa using not_exists_not.mp hcon x
        rw [this, Finset.card_univ, Fintype.card_fin] at hS
        omega
      exact ⟨x, by simp [hx]⟩
  let p₁ : Ballot m := Equiv.subLeft (⟨t + r, by omega⟩ : Fin m)
  have hp₁ : ∀ x, (p₁ x : ℕ) = if (x:ℕ) ≤ t + r then t + r - x else m + (t + r) - x :=
    fun x => reflect_val _ x
  have hp₁a : p₁ a = ⟨r, by omega⟩ := Fin.ext (by
    rw [hp₁]; simp only [a]; rw [if_pos (by omega)]; omega)
  have h₁ := h.two hs hd hD hN hL hqN ha (p₁ := p₁) (p₂ := 1)
    (u₁ := prefixUtil p₁ (r + 1) 1) (u₂ := prefixUtil 1 1 1)
    ⟨prefixUtil_mem (by omega) (hflat _ (by omega) (by omega)) _, prefixUtil_consistent _ _ zero_le_one⟩
    ⟨prefixUtil_mem (by omega) (hflat _ (by omega) (by omega)) _, prefixUtil_consistent _ _ zero_le_one⟩
    (M := m - t) (W := 1) (f₁ := 0) (f₂ := 0) (e₁ := r) (e₂ := 1) (B := B) hM one_pos
    (by
      have h₂ := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        fun x : Fin m => rangeKind m t x = 2
      rw [Finset.card_univ, Fintype.card_fin] at h₂
      have h₃ : (Finset.univ.filter fun x : Fin m => ¬ rangeKind m t x = 2).card ≤ t := by
        refine le_trans (Finset.card_le_card fun x hx => ?_) (card_between m 1 (t + 1))
        have h₄ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold rangeKind at h₄
        split_ifs at h₄ with h₅ h₆
        · omega
        · omega
        · exact absurd rfl h₄
      have h₄ : (m:ℝ) ≤ (Finset.univ.filter fun x : Fin m => rangeKind m t x = 2).card + t := by
        exact_mod_cast (by omega : m ≤ (Finset.univ.filter fun x : Fin m => rangeKind m t x = 2).card + t)
      linarith)
    (by
      have : 0 < (Finset.univ.filter fun x : Fin m => rangeKind m t x = 1).card :=
        Finset.card_pos.mpr ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (if_neg (by simp only; omega)).trans (if_pos ⟨le_rfl, by simp only; omega⟩)⟩⟩
      exact_mod_cast this)
    (le_of_eq (Finset.sum_eq_zero fun x hx => by
      have h₂ := (Finset.mem_filter.mp hx).2
      unfold rangeKind at h₂
      split_ifs at h₂ with h₃ h₄
      · exact absurd h₂ (by decide)
      · rw [prefixUtil_apply]
        refine if_neg ?_
        rw [hp₁, if_pos (by omega)]
        omega
      · exact absurd h₂ (by decide)))
    (le_of_eq (Finset.sum_eq_zero fun x hx => by
      have h₂ := (Finset.mem_filter.mp hx).2
      unfold rangeKind at h₂
      split_ifs at h₂ with h₃ h₄
      · exact absurd h₂ (by decide)
      · rw [prefixUtil_apply]
        exact if_neg (by simp only [Equiv.Perm.coe_one, id]; omega)
      · exact absurd h₂ (by decide)))
    ((prefixUtil_sum_skip p₁ (by omega) zero_le_one _ (a := a) (by rw [(ha a).mpr rfl]; decide)
      (by rw [hp₁a]; simp)).trans (by simp))
    ((prefixUtil_sum_le 1 (by omega) zero_le_one _).trans (by simp))
    (by rw [hB]; exact le_rfl) rfl rfl
  have hu₁ : prefixUtil p₁ (r + 1) 1 a = 1 := by
    rw [prefixUtil_apply, hp₁a, if_pos (Nat.lt_succ_self r)]
  have hu₂ : prefixUtil (1 : Ballot m) 1 1 a = 0 := by
    rw [prefixUtil_apply]
    exact if_neg (by simp only [Equiv.Perm.coe_one, id, a]; omega)
  rw [hu₁, hu₂, hp₁a] at h₁
  have hlow : s ((1 : Ballot m) a) ≤ 1 / (m - t) := unseen_le hs (by omega) hst
  have hB₀ : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun x _ => hs.1 x
  set α := (q:ℝ) / N with hα
  have hα₀ : 0 < α := by positivity
  have hα₁ : α ≤ 1 := by rw [hα, div_le_one hNr]; exact_mod_cast hqN
  have hβ : (N:ℝ) / q = 1 / α := by rw [hα]; field_simp
  rw [hβ]
  have hrr : (0:ℝ) ≤ r := Nat.cast_nonneg r
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < α ^ 2)
  calc α ^ 2 * (1 / α) = α * 1 + (1 - α) * 0 := by field_simp; ring
    _ ≤ _ := h₁
    _ ≤ d * ((α * s ⟨r, by omega⟩ + 1 / (m - t)) * α + (α + B) * ((α * r + 1) / (m - t))) := by
      refine mul_le_mul_of_nonneg_left ?_ hd
      have h₂ : (1 - α) * s ((1 : Ballot m) a) ≤ 1 / (m - t) :=
        (mul_le_of_le_one_left (hs.1 _) (by linarith)).trans hlow
      have h₃ : (1 - α) * B ≤ B := mul_le_of_le_one_left hB₀ (by linarith)
      have h₄ : α * r + (1 - α) * 1 ≤ α * r + 1 := by linarith
      have h₅ : (α * 0 + (1 - α) * 0) / 1 = 0 := by simp
      rw [h₅, mul_one, mul_zero, add_zero, add_zero]
      gcongr
    _ = _ := by field_simp

end Voting

#print axioms Voting.short_common
#print axioms Voting.range_test
