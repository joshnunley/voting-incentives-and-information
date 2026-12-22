import TableBound

/-! # Welfare in the experiments, and the finite lower bound for two tables -/

noncomputable section
namespace Voting

/-- A guarantee applied to an electorate indexed by any finite type. -/
theorem family_meets {m : ℕ} {f : Rule m} {D : Domain m} {d : ℝ} (h : Meets f D d)
    {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n) (e : I ≃ Fin n) (P : I → Ballot m)
    (u : I → Util m) (hu : ∀ i, u i ∈ D ∧ Consistent (P i) (u i)) (a : Fin m) :
    ∑ i, u i a ≤ d * ∑ x, f n (P ∘ e.symm) x * ∑ i, u i x := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ := h n hn (P ∘ e.symm) (u ∘ e.symm) (fun i => hu (e.symm i)) a
  have hw : ∀ x, welfare (u ∘ e.symm) x = (∑ i, u i x) / n := fun x =>
    congrArg (· / (n:ℝ)) (Equiv.sum_comp e.symm fun i => u i x)
  simp only [expected, hw, ← mul_div_assoc] at h₁
  rw [← Finset.sum_div, ← mul_div_assoc] at h₁
  exact (div_le_div_iff_of_pos_right hn').mp h₁

theorem prefixUtil_ind {m : ℕ} (p : Ballot m) (a : Fin m) (hm : 0 < m) :
    prefixUtil p 1 1 a = ((ind (p a) ⟨0, hm⟩ : ℕ) : ℝ) := by
  unfold prefixUtil ind
  by_cases h : (p a : ℕ) = 0
  · rw [if_pos (by omega), if_pos (Fin.ext h)]; simp
  · rw [if_neg (by omega), if_neg (fun h' => h (congrArg Fin.val h'))]; simp

section
variable {M : Type*} [Fintype M] {K F : ℕ} [NeZero K] [NeZero F] (e : M ≃ Fin K) (ρ : M → ℕ)

theorem ind_nonneg {α : Type*} [DecidableEq α] (x y : α) : 0 ≤ ind x y := Nat.zero_le _

/-- How often a filler lands among the first `l` positions, over its own cycle. -/
theorem free_prefix {sh : M → Prop} [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) (z : Fin F)
    {l : ℕ} (hl : l ≤ F + K) :
    ∑ u : Fin F, (if ((free e ρ h s (z + u) : Fin (F + K)) : ℕ) < l then 1 else 0) +
      ∑ c, (if (slot e ρ h s c : ℕ) < l then 1 else 0) = l := by
  have key : ∀ x : Fin (F + K), (if (x:ℕ) < l then 1 else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (F + K) => (p:ℕ) < l), ind x p := fun x => by
    simp [ind, Finset.sum_ite_eq]
  simp only [key]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := M)), ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun p _ => free_count e ρ h s z p, Finset.sum_const, smul_eq_mul, mul_one,
    Fin.card_filter_val_lt, min_eq_right hl]

end

section
variable {r : ℕ} {k ρ : Fin r → ℕ} {V F K : ℕ} [NeZero K] [NeZero F] (e : Member k ≃ Fin K)
  (hρ : Function.Injective ρ) (hF : ∀ j, ρ j < F) (h : Fin r → ℝ)

open Classical in
/-- Utilities in the experiment for `a`: the ballots that show `a` alone give height `h` to
every name through `a`, and every other ballot gives one to its favorite. -/
def utilities (a : Member k) :
    Corrected (F + K) (differSet V K F a) (padding V K F a) → Util (F + K)
  | .inl v => if alone k V a v.1.1 then
      prefixUtil (expBallots e hρ hF a v.1) (ρ a.1 + 1) (h a.1)
      else prefixUtil (expBallots e hρ hF a v.1) 1 1
  | .inr w => prefixUtil (experiment e hρ hF a (.inr w)) 1 1

omit [NeZero F] in
theorem utilities_consistent (hh : ∀ j, 0 ≤ h j) (a : Member k)
    (v : Corrected (F + K) (differSet V K F a) (padding V K F a)) :
    Consistent (experiment e hρ hF a v) (utilities e hρ hF h a v) := by
  rcases v with v | w
  · simp only [utilities]
    split_ifs
    · exact prefixUtil_consistent _ _ (hh _)
    · exact prefixUtil_consistent _ _ zero_le_one
  · exact prefixUtil_consistent _ _ zero_le_one

omit [NeZero F] in
theorem utilities_mem {D : Domain (F + K)} {a : Member k} (hD : Flat D (ρ a.1 + 1) (h a.1))
    (hD' : Flat D 1 1) (v : Corrected (F + K) (differSet V K F a) (padding V K F a)) :
    utilities e hρ hF h a v ∈ D := by
  have h₁ := hF a.1
  have h₂ := NeZero.pos K
  rcases v with v | w
  · simp only [utilities]
    split_ifs
    · exact prefixUtil_mem (by omega) hD _
    · exact prefixUtil_mem (by omega) hD' _
  · exact prefixUtil_mem (by omega) hD' _

omit [NeZero F] in
/-- Every added orbit gives each candidate utility one. -/
theorem correction_welfare (a : Member k) (x : Fin (F + K))
    (z : (differSet V K F a ⊕ Fin (padding V K F a)) × Bool) :
    ∑ i, prefixUtil (experiment e hρ hF a (.inr (z, i))) 1 1 x = 1 := by
  have hm : 0 < F + K := NeZero.pos _
  simp only [prefixUtil_ind _ _ hm]
  rw [← Nat.cast_sum]
  have : ∑ i, ind (experiment e hρ hF a (.inr (z, i)) x) ⟨0, hm⟩ = 1 := by
    rcases z with ⟨s | w, _ | _⟩
    · exact reversed_position _ _ _
    · exact shifted_position _ _ _
    · exact reversed_position _ _ _
    · exact shifted_position _ _ _
  rw [this, Nat.cast_one]

/-- Base utility of a candidate, before the cyclic correction. -/
def baseWelfare (a : Member k) (x : Fin (F + K)) : ℝ :=
  ∑ v : Base k V K F, utilities e hρ hF h a (.inl (v, 0)) x

omit [NeZero F] in
theorem utilities_sum (hk : ∀ j, 0 < k j) (hV : ∀ j, quota k j ≤ V) (a : Member k)
    (x : Fin (F + K)) : ∑ v, utilities (V := V) e hρ hF h a v x =
      (F + K : ℕ) * baseWelfare (V := V) e hρ hF h a x + 4 * V * (K * F) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type, baseWelfare, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : ∀ i, utilities (V := V) e hρ hF h a (.inl (v, i)) x =
        utilities e hρ hF h a (.inl (v, 0)) x := fun _ => rfl
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [Fintype.sum_prod_type]
    have : ∀ z, ∑ i, utilities (V := V) e hρ hF h a (.inr (z, i)) x = 1 :=
      correction_welfare e hρ hF a x
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
    rw [padded hk hV]
    push_cast
    ring

theorem slot_shown {M : Type*} {K F : ℕ} [NeZero K] (e : M ≃ Fin K) (ρ : M → ℕ) {sh : M → Prop}
    [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) {c : M} (hc : sh c) :
    (slot e ρ h s c : ℕ) = ρ c := if_pos hc

theorem slot_hidden {M : Type*} {K F : ℕ} [NeZero K] (e : M ≃ Fin K) (ρ : M → ℕ) {sh : M → Prop}
    [DecidablePred sh] (h : Fits F ρ sh) (s : Fin K) {c : M} (hc : ¬ sh c) :
    F ≤ (slot e ρ h s c : ℕ) := by
  exact (Nat.le_add_right _ _).trans (if_neg hc : (slot e ρ h s c : ℕ) = F + (e c + s : Fin K)).ge

omit [NeZero K] [NeZero F] in
/-- A two-valued function on patterns. -/
theorem sum_alone (hV : ∀ j, quota k j ≤ V) (a : Member k) [DecidablePred (alone k V a)] (x y : ℝ) :
    ∑ t : Pattern k V, (if alone k V a t then x else y) =
      quota k a.1 * x + (Fintype.card (Pattern k V) - quota k a.1) * y := by
  have h₁ := count_alone hV a
  rw [count_eq] at h₁
  have h₂ : (Finset.univ.filter fun t => ¬ alone k V a t).card + quota k a.1 =
      Fintype.card (Pattern k V) := by
    rw [← h₁, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have h₃ : ((Finset.univ.filter fun t => ¬ alone k V a t).card : ℝ) =
      Fintype.card (Pattern k V) - quota k a.1 := by
    rw [← h₂]; push_cast; ring
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, h₁, h₃]

omit [NeZero F] in
open Classical in
theorem base_value (a : Member k) (t : Pattern k V) (s : Fin K) (u : Fin F) (x : Fin (F + K)) :
    utilities e hρ hF h a (.inl ((t, s, u), 0)) x = if alone k V a t then
      (if (design e (fun c => ρ c.1) (fits_exp hρ hF a t) s u x : ℕ) < ρ a.1 + 1 then h a.1 else 0)
      else if (design e (fun c => ρ c.1) (fits_exp hρ hF a t) s u x : ℕ) < 1 then 1 else 0 := by
  by_cases ht : alone k V a t
  · simp only [utilities, ht, if_true]; rfl
  · simp only [utilities, ht, if_false]; rfl

omit [NeZero F] in
/-- The candidate of the experiment gets its height on the ballots that show it alone. -/
theorem base_self (hV : ∀ j, quota k j ≤ V) (hρ₁ : ∀ j, 1 ≤ ρ j) (a : Member k) :
    baseWelfare (V := V) e hρ hF h a (nameEquiv e (.inl a)) = quota k a.1 * h a.1 * (K * F) := by
  classical
  have key : ∀ t s u, utilities (V := V) e hρ hF h a (.inl ((t, s, u), 0)) (nameEquiv e (.inl a)) =
      if alone k V a t then h a.1 else 0 := by
    intro t s u
    have h₁ := hρ₁ a.1
    have h₂ := hF a.1
    rw [base_value, design_name]
    simp only [arrange]
    by_cases ht : alone k V a t
    · have hs : expShow k V a t a := by
        rcases t with t | v
        · exact absurd ht id
        · exact ⟨rfl, ht⟩
      rw [if_pos ht, if_pos ht]
      exact if_pos (lt_of_eq_of_lt (slot_shown e _ _ s hs) (Nat.lt_succ_self _))
    · rw [if_neg ht, if_neg ht]
      refine if_neg (not_lt.mpr ?_)
      by_cases hs : expShow k V a t a
      · exact h₁.trans (slot_shown e (fun c : Member k => ρ c.1) _ s hs).ge
      · exact (h₁.trans h₂.le).trans (slot_hidden e _ _ s hs)
  have h₃ : ∀ t : Pattern k V, ∑ _s : Fin K, ∑ _u : Fin F, (if alone k V a t then h a.1 else 0) =
      (K * F) * if alone k V a t then h a.1 else 0 := fun t => by
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]
  simp only [baseWelfare, Fintype.sum_prod_type, key, h₃]
  rw [← Finset.mul_sum, sum_alone hV]
  ring

omit [NeZero F] in
/-- Other active names get nothing before the correction. -/
theorem base_other (hρ₁ : ∀ j, 1 ≤ ρ j) {a c : Member k} (hc : c ≠ a) :
    baseWelfare (V := V) e hρ hF h a (nameEquiv e (.inl c)) = 0 := by
  classical
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨t, s, u⟩ := v
  rw [base_value, design_name]
  have h₁ := hρ₁ c.1
  have h₂ := hF c.1
  have h₃ := hF a.1
  simp only [arrange]
  by_cases ht : alone k V a t
  · have hs : ¬ expShow k V a t c := by
      rcases t with t | v
      · exact absurd ht id
      · exact fun h => hc h.1
    rw [if_pos ht]
    exact if_neg (not_lt.mpr (h₃.trans_le (slot_hidden e _ _ s hs)))
  · rw [if_neg ht]
    refine if_neg (not_lt.mpr ?_)
    by_cases hs : expShow k V a t c
    · exact h₁.trans (slot_shown e (fun c : Member k => ρ c.1) _ s hs).ge
    · exact (h₁.trans h₂.le).trans (slot_hidden e _ _ s hs)

/-- A filler shares the high slots with all other fillers. -/
theorem base_filler (hh : ∀ j, 0 ≤ h j) (hV : ∀ j, quota k j ≤ V) (a : Member k) (z : Fin F) :
    baseWelfare (V := V) e hρ hF h a (nameEquiv e (.inr z)) ≤
      (quota k a.1 * (ρ a.1 * h a.1) + (Fintype.card (Pattern k V) - quota k a.1)) * K := by
  classical
  have hm : 0 < K := NeZero.pos K
  have h₃ := hF a.1
  have key : ∀ t s, ∑ u, utilities (V := V) e hρ hF h a (.inl ((t, s, u), 0))
      (nameEquiv e (.inr z)) ≤ if alone k V a t then ρ a.1 * h a.1 else 1 := by
    intro t s
    simp only [base_value, design_name, arrange]
    have hp := fun l (hl : l ≤ F + K) =>
      free_prefix e (fun c => ρ c.1) (fits_exp (V := V) hρ hF a t) s z hl
    by_cases ht : alone k V a t
    · simp only [ht, if_true]
      have h₁ := hp (ρ a.1 + 1) (by omega)
      have h₂ : 1 ≤ ∑ c, (if (slot e (fun c : Member k => ρ c.1) (fits_exp (V := V) hρ hF a t) s c : ℕ)
          < ρ a.1 + 1 then 1 else 0) := by
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
        have hs : expShow k V a t a := by
          rcases t with t | v
          · exact absurd ht id
          · exact ⟨rfl, ht⟩
        rw [slot_shown e _ _ s hs, if_pos (Nat.lt_succ_self _)]
      have h₄ : ∑ u : Fin F, (if ((free e (fun c : Member k => ρ c.1) (fits_exp (V := V) hρ hF a t) s (z + u) :
          Fin (F + K)) : ℕ) < ρ a.1 + 1 then 1 else 0) ≤ ρ a.1 := by omega
      calc _ = ((∑ u : Fin F, (if ((free e (fun c : Member k => ρ c.1) (fits_exp (V := V) hρ hF a t) s (z + u) :
          Fin (F + K)) : ℕ) < ρ a.1 + 1 then 1 else 0) : ℕ) : ℝ) * h a.1 := by
            rw [Nat.cast_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₄) (hh _)
    · simp only [ht, if_false]
      have h₁ := hp 1 (by omega)
      have h₄ : ∑ u : Fin F, (if ((free e (fun c : Member k => ρ c.1) (fits_exp (V := V) hρ hF a t) s (z + u) :
          Fin (F + K)) : ℕ) < 1 then 1 else 0) ≤ 1 := by omega
      calc _ = ((∑ u : Fin F, (if ((free e (fun c : Member k => ρ c.1) (fits_exp (V := V) hρ hF a t) s (z + u) :
          Fin (F + K)) : ℕ) < 1 then 1 else 0) : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
        _ ≤ _ := by exact_mod_cast h₄
  rw [baseWelfare]
  simp only [Fintype.sum_prod_type]
  calc _ ≤ ∑ t : Pattern k V, ∑ _s : Fin K, (if alone k V a t then ρ a.1 * h a.1 else 1) :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ => key t s
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, sum_alone hV]
        ring

end
end Voting
