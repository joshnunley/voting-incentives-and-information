import SPCredit

/-! # Rules that see only the first names on each ballot

A rule is short of length `t` when it ignores the order of the ballots after position `t`. When
at least two names are left out, a symmetrical strategyproof rule of this kind is a fixed list of
rank scores that is constant on the unseen positions. -/

noncomputable section
namespace Voting
variable {m n : ℕ}

/-- The second profile has the same first `t` names on every ballot, in the same order. -/
def SameTop (t : ℕ) (P Q : Profile n m) : Prop := ∀ i x, (P i x : ℕ) < t → Q i x = P i x

/-- The rule sees only the first `t` names on each ballot, in order. -/
def Short (t : ℕ) (f : Rule m) : Prop := ∀ n (P Q : Profile n m), SameTop t P Q → f n P = f n Q

theorem symmetrize_short {t : ℕ} {f : Rule m} (h : Short t f) : Short t (symmetrize f) := by
  intro n P Q hPQ
  funext x
  unfold symmetrize
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h n (relabel s.1 P ∘ s.2) (relabel s.1 Q ∘ s.2) fun i x hx => hPQ (s.2 i) (s.1.symm x) hx]

/-- Rules that see a longer part of the ballots include the ones that see a shorter part. -/
theorem Short.mono {t t' : ℕ} {f : Rule m} (h : Short t f) (ht : t ≤ t') : Short t' f :=
  fun n P Q hPQ => h n P Q fun i x hx => hPQ i x (hx.trans_le ht)

/-- The number of names above a name is its position. -/
theorem sum_totals (P : Profile n m) (x : Fin m) :
    ∑ y ∈ Finset.univ.erase x, totals P y x = ∑ i, (P i x : ℕ) := by
  classical
  unfold totals
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_erase _ (by simp), ← Finset.card_filter]
  have : (Finset.univ.filter fun y => P i y < P i x) =
      (Finset.univ.filter fun j : Fin m => (j:ℕ) < P i x).map (P i).symm.toEmbedding := by
    ext y
    simp [Finset.mem_map_equiv]
  rw [this, Finset.card_map, Fin.card_filter_val_lt, min_eq_right (P i x).isLt.le]

theorem totals_le (P : Profile n m) (y x : Fin m) : totals P y x ≤ n := by
  unfold totals
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => by split_ifs <;> simp).trans ?_
  simp

/-- **Short strategyproof rules are rank scores.** -/
theorem short_scores {g : Profile n m → Fin m → ℝ} (h : OrdinalSP g) (hs : Symmetrical g)
    (hq : ∀ P, Lottery (g P)) (hn : 0 < n) {t : ℕ} (ht : t + 1 < m)
    (hshort : ∀ P Q, SameTop t P Q → g P = g Q) :
    ∃ s : Fin m → ℝ, Lottery s ∧ (∀ j : Fin m, t ≤ j → s j = s ⟨t, by omega⟩) ∧
      ∀ P x, g P x = (∑ i, s (P i x)) / n := by
  classical
  obtain ⟨A, G, c, hf⟩ := formula h hs
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let a : Fin m := ⟨t, by omega⟩
  let b : Fin m := ⟨t + 1, ht⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this
  set E := A (t + 1) - A t with hE
  -- costs of totals are linear
  have hG : ∀ T, T ≤ n → G T = G 0 - T * E := by
    intro T hT
    let Q : ℕ → Profile n m := fun T i => if (i:ℕ) < T then Equiv.swap a b else 1
    have hsame : g (Q T) = g (Q 0) := by
      refine (hshort _ _ fun i x hx => ?_).symm
      simp only [Q, Nat.not_lt_zero, if_false, Equiv.Perm.coe_one, id] at hx ⊢
      split_ifs
      · exact Equiv.swap_apply_of_ne_of_ne (fun h => by simp [h, a] at hx)
          (fun h => by simp [h, b] at hx)
      · rfl
    have h₁ : ∀ T ≤ n, ∑ i, A (Q T i a) = n * A t + T * E := by
      intro T hT
      have : ∀ i : Fin n, A (Q T i a) = A t + if (i:ℕ) < T then E else 0 := by
        intro i
        simp only [Q]
        split_ifs
        · rw [Equiv.swap_apply_left, hE]; simp only [b]; ring
        · simp [a]
      simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hT,
        nsmul_eq_mul]
    have h₂ : ∀ T ≤ n, totals (Q T) b a = T := by
      intro T hT
      have : ∀ i : Fin n, (if Q T i b < Q T i a then 1 else 0) = if (i:ℕ) < T then 1 else 0 := by
        intro i
        simp only [Q]
        split_ifs with h₁ h₂ h₂
        · rfl
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.lt_def] at h₂
          simp [a, b] at h₂
        · rw [Fin.lt_def] at h₂
          simp [a, b] at h₂
        · rfl
      unfold totals
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.card_filter, Fin.card_filter_val_lt,
        min_eq_right hT]
    have h₃ : ∀ T, ∀ y ∈ (Finset.univ.erase a).erase b, totals (Q T) y a = totals (Q 0) y a := by
      intro T y hy
      have hyb := Finset.ne_of_mem_erase hy
      have hya := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Q, Nat.not_lt_zero, if_false]
      split_ifs with h₁ h₂ h₃ h₄ <;> try rfl
      all_goals
        simp only [Equiv.swap_apply_of_ne_of_ne hya hyb, Equiv.swap_apply_left, Fin.lt_def, a, b,
          Equiv.Perm.coe_one, id] at *
        have h₅ : (y:ℕ) ≠ t := fun h => hya (Fin.ext h)
        omega
    have h₄ := congrFun hsame a
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    rw [hf, hf, h₁ T hT, h₁ 0 (Nat.zero_le _), ← Finset.add_sum_erase _ _ hb,
      ← Finset.add_sum_erase _ (fun y => G (totals (Q 0) y a)) hb, h₂ T hT, h₂ 0 (Nat.zero_le _),
      Finset.sum_congr rfl fun y hy => congrArg G (h₃ T y hy)] at h₄
    push_cast at h₄
    linarith
  -- the probability is a sum over ballots
  have hform : ∀ P x, g P x = (c x - (m - 1) * G 0) - ∑ i, (A (P i x) - E * (P i x : ℕ)) := by
    intro P x
    have h₁ : ∑ y ∈ Finset.univ.erase x, G (totals P y x) =
        (m - 1) * G 0 - (∑ i, ((P i x : ℕ) : ℝ)) * E := by
      rw [Finset.sum_congr rfl fun y _ => hG _ (totals_le P y x), Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Nat.cast_sum, sum_totals, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sum]
    rw [hf, h₁, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  set C : Fin m → ℝ := fun x => c x - (m - 1) * G 0 with hC
  have hconst : ∀ x y, C x = C y := by
    intro x y
    have h₁ := hs.neutral (Equiv.swap x y) (fun _ => 1) x
    rw [Equiv.swap_apply_left, hform, hform] at h₁
    have h₂ : ∀ i : Fin n, (relabel (Equiv.swap x y) (fun _ => (1 : Ballot m)) i y) = x :=
      fun i => by simp [relabel]
    simp only [h₂] at h₁
    simp only [hC]
    simp only [Equiv.Perm.coe_one, id] at h₁
    linarith
  have hs₀ : ∀ x, g (fun _ => 1) x = C x - n * (A x - E * (x:ℕ)) := by
    intro x
    rw [hform]
    simp only [Equiv.Perm.coe_one, id, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rfl
  have key : ∀ P x, g P x = (∑ i, g (fun _ => 1) (P i x)) / n := by
    intro P x
    rw [hform, eq_div_iff hnr.ne']
    have h₁ : ∀ i, g (fun _ => 1) (P i x) = C x - n * (A (P i x) - E * (P i x : ℕ)) :=
      fun i => by rw [hs₀, hconst _ x]
    simp only [h₁]
    rw [Finset.sum_sub_distrib (s := Finset.univ) (f := fun _ => C x), ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (C x - _) * _ = _
    ring
  refine ⟨g fun _ => 1, hq _, fun j hj => ?_, key⟩
  have h₁ := hshort (fun _ => 1) (fun _ => Equiv.swap a j) fun i x hx => by
    simp only [Equiv.Perm.coe_one, id] at hx ⊢
    exact Equiv.swap_apply_of_ne_of_ne (fun h => by simp [h, a] at hx) (fun h => by
      rw [h] at hx; omega)
  have h₂ := key (fun _ => Equiv.swap a j) a
  rw [← h₁] at h₂
  simp only [Equiv.swap_apply_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h₂
  rw [mul_div_cancel_left₀ _ hnr.ne'] at h₂
  exact h₂.symm

end Voting

#print axioms Voting.short_scores
