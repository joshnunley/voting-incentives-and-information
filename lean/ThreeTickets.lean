import ThreeEight
import ThreeCheck
import ThreeRanks
import SPCredit

/-! # Equally likely tickets under strategyproofness, and the strict separation -/

noncomputable section
open scoped ENNReal
namespace Voting
namespace Triple
open Three.LP
variable {n : ℕ} {r : ℝ}

theorem Achieves.relabeled (hn : 0 < n) (h : Achieves n r) : Three.Bellman.Relabeled n r := by
  obtain ⟨T, ho, _⟩ := h.orbit hn
  exact ⟨Unit, inferInstance, inferInstance, _, ho⟩

/-! ### Eight voters -/

/-- The clipped adjustments, shifted by five, in units of `1 / 38`. -/
def clipped : List ℕ := [0, 0, 1, 3, 5, 7, 9, 10, 10]

set_option maxRecDepth 100000 in
theorem clipped_checks : lists 8 clipped 8 38 5 = true ∧
    rows 8 clipped (8 * (38 - 8)) (3 * 8) (3 * 8) (3 * 8 * (24 + 2 * 5)) (6 * 8 * 5) = true := by
  decide +kernel

theorem clipped_feasible : Feasible 8 ((8 : ℕ) / (38 : ℕ) : ℝ)
    (fun j => ((entry clipped j : ℝ) - (5 : ℕ)) / (38 : ℕ)) ((24 : ℕ) / (38 : ℕ)) :=
  feasible_of_checks (by norm_num) (by norm_num) clipped_checks.1 clipped_checks.2

/-- The clipped rule draws from thirty-eight equal tickets. -/
theorem clipped_tickets (P : Profile 8 3) (x : Fin 3) :
    programRule 8 ((8 : ℕ) / (38 : ℕ) : ℝ) (fun j => ((entry clipped j : ℝ) - (5 : ℕ)) / (38 : ℕ))
      P x * 38 = (first P x + ∑ y ∈ Finset.univ.erase x, entry clipped (totals P x y) : ℕ) := by
  have hc : (Finset.univ.erase x).card = 2 := by simp
  unfold programRule
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, hc]
  push_cast
  ring

/-- With equality on the second displayed profile the ticket count is a multiple of 38. -/
theorem tickets_divide {L : ℕ} {g : Profile 8 3 → Fin 3 → ℝ} (hg : ∀ P, Lottery (g P))
    (ho : OrdinalSP g) (hr : Secures g (12 / 19)) (ht : Ticketed L g) : 38 ∣ L := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := averaged_spec (by norm_num) hg ho hr
  obtain ⟨T, ⟨o⟩, _, hT⟩ := exists_orbit (by norm_num) h₁ h₂ h₃ h₄
  have e : 4 + 0 + 1 + 0 + 0 + 3 = 8 := rfl
  set P := made 4 0 1 0 0 3 e with hP
  obtain ⟨f₀, f₁, f₂, s₀, s₁, s₂⟩ := made_counts e
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := made_both e
  rw [← hP] at f₀ f₁ f₂ s₀ s₁ s₂ b₁ b₂ b₃ b₄ b₅ b₆
  -- the average is tight on this profile
  have hav : Three.average (fun _ : Unit => T) = T := by
    funext t c f; exact Three.mean_const _
  have hsym := o.symmetric
  rw [hav] at hsym
  have heq := hsym.equal
  have t₀ := hT P 0 1 2 ne01 ne02 ne12
  have t₁ := hT P 1 0 2 ne01.symm ne12 ne02
  have t₂ := hT P 2 0 1 ne02.symm ne12.symm ne01
  rw [f₀, b₃, b₅] at t₀
  rw [f₁, b₁, b₆] at t₁
  rw [f₂, b₂, b₄] at t₂
  norm_num at t₀ t₁ t₂
  rw [t₀, t₁, t₂] at heq
  have htight : testValue (averaged g P) P 0 = 12 / 19 * ((first P 0 : ℝ) + second P 0) := by
    unfold testValue
    rw [Fin.sum_univ_three, f₀, f₁, f₂, s₀]
    push_cast
    linarith
  -- so every relabeling is tight, in particular the original
  have hc := card_perms_pos 3 8
  have hall : renamed g (1, 1) P = g P := by
    funext y; unfold renamed relabel; rfl
  have hone : testValue (g P) P 0 = 12 / 19 * ((first P 0 : ℝ) + second P 0) := by
    rw [averaged_test, div_eq_iff hc.ne'] at htight
    have hsum : ∑ s, (testValue (renamed g s P) P 0 -
        12 / 19 * ((first P 0 : ℝ) + second P 0)) = 0 := by
      rw [Finset.sum_sub_distrib, htight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sub_nonneg.mpr
      (renamed_test (by norm_num) hg hr s P 0)).mp hsum (1, 1) (Finset.mem_univ _)
    rw [hall] at this
    linarith
  obtain ⟨i, hi⟩ := ht P 0
  obtain ⟨j, hj⟩ := ht P 1
  obtain ⟨k, hk⟩ := ht P 2
  have hs := (hg P).2
  unfold testValue at hone
  rw [Fin.sum_univ_three] at hone hs
  rw [f₀, f₁, f₂, s₀] at hone
  push_cast at hone
  have e₁ : (i + j + k : ℝ) = L := by rw [← hi, ← hj, ← hk, ← add_mul, ← add_mul, hs, one_mul]
  have e₂ : (19 * (5 * i + j + 3 * k) : ℝ) = 60 * L := by
    rw [← hi, ← hj, ← hk]
    linear_combination (19 * (L:ℝ)) * hone
  exact Three.Eight.truthful_denominator (i := i) (j := j) (k := k) (by exact_mod_cast e₁)
    (by exact_mod_cast e₂)

/-- **Corollary 18, strategyproofness.** With eight voters the optimum `12 / 19` is attainable
with `L` equally likely tickets exactly when `38` divides `L`. -/
theorem tickets_truthful {L : ℕ} : (∃ g : Profile 8 3 → Fin 3 → ℝ, (∀ P, Lottery (g P)) ∧
      OrdinalSP g ∧ Secures g (12 / 19) ∧ Ticketed L g) ↔ 38 ∣ L := by
  constructor
  · rintro ⟨g, hg, ho, hr, ht⟩
    exact tickets_divide hg ho hr ht
  · rintro ⟨k, rfl⟩
    have h := clipped_feasible
    have e : ((24 : ℕ) / (38 : ℕ) : ℝ) = 12 / 19 := by norm_num
    refine ⟨_, programRule_lottery (by norm_num) h, programRule_ordinal h,
      e ▸ programRule_secures (by norm_num) h, fun P x =>
        ⟨(first P x + ∑ y ∈ Finset.univ.erase x, entry clipped (totals P x y)) * k, ?_⟩⟩
    have h₁ := clipped_tickets P x
    rw [Nat.cast_mul 38 k, ← mul_assoc, show ((38 : ℕ) : ℝ) = 38 by norm_num] at *
    rw [h₁, ← Nat.cast_mul]

/-! ### All electorates -/

theorem Meets.secures {f : Rule 3} {c : ℝ} (hc : 0 < c) (h : Meets f (unitRange 3) c)
    (hn : 0 < n) : Secures (f n) (1 / c) := by
  intro P u hu a
  have := h n hn P u hu a
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hc]
  linarith

/-- Strategyproofness for unit-range utilities is ordinal strategyproofness. -/
theorem Truthful.ordinal_range {f : Rule 3} (hf : f.Valid) (h : Truthful f (unitRange 3)) (n : ℕ) :
    OrdinalSP (f n) :=
  h.ordinal hf (fun l hl hlm => ⟨1, one_pos, by
    intro S hS
    refine ⟨fun a => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨a, by simp [ha]⟩
    · obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
        by_contra hcon
        have : S = Finset.univ := by ext a; simpa using not_exists_not.mp hcon a
        rw [this, Finset.card_univ, Fintype.card_fin] at hS
        omega
      exact ⟨a, by simp [ha]⟩⟩) n

theorem achieves_of_meets {f : Rule 3} (hf : f.Valid) (ht : Truthful f (unitRange 3)) {c : ℝ}
    (hc : 0 < c) (h : Meets f (unitRange 3) c) (hn : 0 < n) : Achieves n (1 / c) :=
  ⟨f n, hf n, Truthful.ordinal_range hf ht n, Meets.secures hc h hn⟩

/-- The five profiles bound every strategyproof rule. -/
theorem truthful_gap : ENNReal.ofReal (278820650505 / 176097230086) ≤
    optimalIn (fun f : Rule 3 => Truthful f (unitRange 3)) (unitRange 3) := by
  refine le_iInf₂ fun f hf => le_distortion hf.1 fun c hc h => ?_
  have h₁ := (achieves_of_meets hf.1 hf.2 hc h (n := 1536) (by norm_num)).relabeled (by norm_num)
  have h₂ := (Three.Bellman.profile_bounds.2 _ h₁).1
  rw [div_le_div_iff₀ hc (by norm_num)] at h₂
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- **Theorem 17, the separation.** With three candidates the loss from strategyproofness is
strictly larger than the loss from any of the three information models. -/
theorem separation : optimal (unitRange 3) < ENNReal.ofReal (19 / 12) ∧ ENNReal.ofReal (19 / 12) <
    optimalIn (fun f : Rule 3 => Truthful f (unitRange 3)) (unitRange 3) := by
  constructor
  · rw [three_all.2.2]
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · refine lt_of_lt_of_le ?_ truthful_gap
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Triple
end Voting

#print axioms Voting.Triple.tickets_truthful
#print axioms Voting.Triple.separation
