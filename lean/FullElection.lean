import FullModel

/-! # Elections described by keys

The hard profiles are described on convenient types of voters and candidates. Each
voter lists the candidates in increasing order of an injective numerical key. These
lemmas turn such a description into an ordinary profile. -/

noncomputable section
namespace Voting
variable {m : ℕ}

/-- The ballot that lists candidates in increasing order of the key. -/
def byKey (κ : Fin m → ℕ) (hκ : Function.Injective κ) : Ballot m :=
  Equiv.ofBijective (fun a => ⟨(Finset.univ.filter fun b => κ b < κ a).card, by
      refine (Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨a, Finset.mem_univ a, ?_⟩)).trans_eq
        (Finset.card_fin m)
      exact lt_irrefl _⟩) (by
    refine Function.Injective.bijective_of_finite fun a b h => hκ ?_
    have h' : (Finset.univ.filter fun c => κ c < κ a).card =
        (Finset.univ.filter fun c => κ c < κ b).card := congrArg Fin.val h
    rcases lt_trichotomy (κ a) (κ b) with hl | he | hl
    · refine absurd h' (Finset.card_lt_card ?_).ne
      refine ⟨fun c hc => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega
      · have := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hl⟩)
        simp at this
    · exact he
    · refine absurd h' (Finset.card_lt_card ?_).ne'
      refine ⟨fun c hc => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega
      · have := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hl⟩)
        simp at this)

theorem byKey_le {κ : Fin m → ℕ} (hκ : Function.Injective κ) {a b : Fin m}
    (h : byKey κ hκ a ≤ byKey κ hκ b) : κ a ≤ κ b := by
  by_contra hn
  have hl : κ b < κ a := not_le.mp hn
  have h' : (Finset.univ.filter fun c => κ c < κ a).card ≤
      (Finset.univ.filter fun c => κ c < κ b).card := h
  refine absurd h' (not_le.mpr (Finset.card_lt_card ⟨fun c hc => ?_, fun hs => ?_⟩))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega
  · have := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hl⟩)
    simp at this

/-- **Transfer.** An election given by keys on a finite type of voters and a type of
`m` candidates is a profile. Every lottery on the profile is a lottery on the
candidate type with the same welfare comparisons. -/
theorem profile_of_keys {I A : Type*} [Fintype I] [Nonempty I] [Fintype A] (e : A ≃ Fin m)
    (κ : I → A → ℕ) (hκ : ∀ i, Function.Injective (κ i)) :
    ∃ (n : ℕ) (_ : 0 < n) (P : Profile n m), n = Fintype.card I ∧
      ∀ (D : Domain m) (u : I → A → ℝ), (∀ i, (fun x => u i (e.symm x)) ∈ D) →
        (∀ i a, 0 ≤ u i a) → (∀ i a b, κ i a ≤ κ i b → u i b ≤ u i a) →
        ∃ w : Fin n → Util m, Admissible D P w ∧
          ∀ a, welfare w (e a) = (∑ i, u i a) / Fintype.card I := by
  classical
  let s := Fintype.equivFin I
  refine ⟨Fintype.card I, Fintype.card_pos,
    fun i => byKey (κ (s.symm i) ∘ e.symm) ((hκ _).comp e.symm.injective), rfl, ?_⟩
  intro D u hD h₀ hm
  refine ⟨fun i x => u (s.symm i) (e.symm x), fun i => ⟨hD _, fun a => h₀ _ _, fun a b h =>
    hm _ _ _ (byKey_le _ h)⟩, fun a => ?_⟩
  simp only [welfare, Equiv.symm_apply_apply]
  rw [Equiv.sum_comp s.symm (fun i => u i a)]

/-- Weighted comparisons. If every candidate collects at most `B` over all weighted
comparisons, no lottery can earn more than `B` in the weighted sum. -/
theorem weighted_le {A T : Type*} [Fintype A] [Fintype T] {q : A → ℝ} (hq : ∀ a, 0 ≤ q a)
    (hs : ∑ a, q a = 1) (ω : T → ℝ) (W : T → A → ℝ) {B : ℝ}
    (h : ∀ a, ∑ t, ω t * W t a ≤ B) : ∑ t, ω t * ∑ a, q a * W t a ≤ B := by
  calc ∑ t, ω t * ∑ a, q a * W t a = ∑ a, q a * ∑ t, ω t * W t a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ∑ a, q a * B := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hq a)
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]

/-- Some weighted comparison is at least as costly as the average. -/
theorem exists_comparison {A T : Type*} [Fintype A] [Fintype T] {q : A → ℝ}
    (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a = 1) {ω : T → ℝ} (hω : ∀ t, 0 ≤ ω t)
    {W : T → A → ℝ} (hW : ∀ t a, 0 ≤ W t a) {r : T → ℝ} {B S : ℝ} (hS : 0 < S) (hB : 0 < B)
    (h : ∀ a, ∑ t, ω t * W t a ≤ B) (hr : ∑ t, ω t * r t = S) (hr₀ : ∀ t, 0 ≤ r t) :
    ∃ t, 0 < ω t ∧ 0 < r t ∧ S / B * ∑ a, q a * W t a ≤ r t := by
  by_contra hn
  push Not at hn
  have h₁ : ∀ t, ω t * r t ≤ S / B * (ω t * ∑ a, q a * W t a) ∨ ω t * r t = 0 := by
    intro t
    rcases (hω t).eq_or_lt with h0 | hp
    · right; rw [← h0, zero_mul]
    rcases (hr₀ t).eq_or_lt with h0 | hp'
    · right; rw [← h0, mul_zero]
    left
    have := mul_le_mul_of_nonneg_left (hn t hp hp').le hp.le
    linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t, 0 < ω t * r t := by
    by_contra hc
    push Not at hc
    have : ∑ t, ω t * r t ≤ 0 := Finset.sum_nonpos fun t _ => hc t
    linarith
  have hp : 0 < ω t₀ := (hω t₀).lt_of_ne fun h => by rw [← h, zero_mul] at ht₀; exact lt_irrefl _ ht₀
  have hp' : 0 < r t₀ := (hr₀ t₀).lt_of_ne fun h => by rw [← h, mul_zero] at ht₀; exact lt_irrefl _ ht₀
  -- restrict the weights to comparisons with positive reward
  have hlt : ∑ t, ω t * r t < ∑ t, S / B * (if ω t * r t = 0 then 0 else ω t * ∑ a, q a * W t a) := by
    refine Finset.sum_lt_sum (fun t _ => ?_) ⟨t₀, Finset.mem_univ _, ?_⟩
    · split
      · rename_i h; rw [h, mul_zero]
      · rename_i h; exact (h₁ t).resolve_right h
    · rw [if_neg ht₀.ne']
      have := mul_lt_mul_of_pos_left (hn t₀ hp hp') hp
      linarith
  have hle : ∑ t, S / B * (if ω t * r t = 0 then 0 else ω t * ∑ a, q a * W t a) ≤ S := by
    calc _ ≤ ∑ t, S / B * (ω t * ∑ a, q a * W t a) := by
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (div_pos hS hB).le
          split
          · exact mul_nonneg (hω t) (Finset.sum_nonneg fun a _ => mul_nonneg (hq a) (hW t a))
          · exact le_rfl
      _ = S / B * ∑ t, ω t * ∑ a, q a * W t a := by rw [Finset.mul_sum]
      _ ≤ S / B * B := mul_le_mul_of_nonneg_left (weighted_le hq hs ω W h) (div_pos hS hB).le
      _ = S := div_mul_cancel₀ _ hB.ne'
  linarith

end Voting
