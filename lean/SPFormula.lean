import SPTables

/-! # The formula for symmetrical strategyproof rules -/

noncomputable section
namespace Voting
variable {m n : ℕ} {g : Profile n m → Fin m → ℝ}

/-- The loss splits into a part for the position and a part for the number. -/
theorem exists_split (h : OrdinalSP g) (hs : Symmetrical g) : ∃ α β : ℕ → ℝ,
    ∀ (P : Profile n m) (i : Fin n) (x y : Fin m), (P i y : ℕ) = P i x + 1 →
      loss g P i x y = α (P i x) + β (agree P i x y) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_loss h hs
  refine ⟨fun k => δ k 0, fun t => δ 0 t - δ 0 0, fun P i x y hP => ?_⟩
  rw [hδ P i x y hP]
  have hk : (P i x : ℕ) + 1 < m := by have := (P i y).isLt; omega
  have hn : agree P i x y + 1 ≤ n := by
    have : (Finset.univ.filter fun j => j ≠ i ∧ P j x < P j y) ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ i, by simp⟩
    have := Finset.card_lt_card this
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  generalize agree P i x y = t at hn
  induction t with
  | zero => ring
  | succ t ih =>
    have := loss_mixed δ hδ hk (by omega : 0 + 1 < m) (by omega : t + 2 ≤ n)
    have := ih (by omega)
    linarith

/-- Raising a name past its upper neighbor. -/
theorem pass_pass (P : Profile n m) (i : Fin n) (x y : Fin m) : pass (pass P i y x) i x y = P := by
  funext j
  by_cases hj : j = i
  · subst hj
    ext z
    rw [pass_self, pass_self, Equiv.swap_comm y x, Equiv.swap_apply_self]
  · rw [pass_of_ne _ hj, pass_of_ne _ hj]

theorem totals_pass_other (P : Profile n m) (i : Fin n) {x y z : Fin m}
    (hxy : (P i x : ℕ) = P i y + 1) (hz : z ≠ x) (hz' : z ≠ y) :
    totals (pass P i y x) z x = totals P z x := by
  unfold totals
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [pass_self, pass_self, Equiv.swap_apply_of_ne_of_ne hz' hz, Equiv.swap_apply_right]
    have h₁ : (P j z : ℕ) ≠ P j y := fun h => hz' ((P j).injective (Fin.ext h))
    have : (P j z < P j y) ↔ (P j z < P j x) := by rw [Fin.lt_def, Fin.lt_def]; omega
    simp only [this]
  · rw [pass_of_ne _ hj]

theorem totals_pass_self (P : Profile n m) (i : Fin n) {x y : Fin m}
    (hxy : (P i x : ℕ) = P i y + 1) :
    totals P y x = totals (pass P i y x) y x + 1 ∧
      totals (pass P i y x) y x + agree (pass P i y x) i x y + 1 = n := by
  classical
  have hne : x ≠ y := fun h => by subst h; omega
  have h₁ : ∀ Q : Profile n m, totals Q y x = (if Q i y < Q i x then 1 else 0) +
      (Finset.univ.filter fun j => j ≠ i ∧ Q j y < Q j x).card := by
    intro Q
    rw [totals, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.card_filter]
    congr 2
    ext j
    simp
  have hP : P i y < P i x := by rw [Fin.lt_def]; omega
  have hQ : ¬ pass P i y x i y < pass P i y x i x := by
    rw [pass_self, pass_self, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact not_lt.mpr hP.le
  have h₂ : (Finset.univ.filter fun j => j ≠ i ∧ pass P i y x j y < pass P i y x j x) =
      Finset.univ.filter fun j => j ≠ i ∧ P j y < P j x := by
    refine Finset.filter_congr fun j _ => and_congr_right fun hj => ?_
    rw [pass_of_ne _ hj]
  rw [h₁ P, h₁ (pass P i y x), if_pos hP, if_neg hQ, h₂]
  refine ⟨by ring, ?_⟩
  have h₃ : agree (pass P i y x) i x y =
      (Finset.univ.filter fun j => j ≠ i ∧ ¬ P j y < P j x).card := by
    unfold agree
    congr 1
    refine Finset.filter_congr fun j _ => and_congr_right fun hj => ?_
    rw [pass_of_ne _ hj]
    constructor
    · exact fun h => not_lt.mpr h.le
    · exact fun h => lt_of_le_of_ne (not_lt.mp h) fun h => hne ((P j).injective h)
  rw [h₃, ← Finset.filter_filter, ← Finset.filter_filter, zero_add,
    Finset.card_filter_add_card_filter_not, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have := i.isLt
  omega

/-- **Barberà's representation, in the form used here.** The probability of a name under a
symmetrical strategyproof rule is a constant minus a sum of costs of its positions minus a
sum of costs of its head-to-head totals. -/
theorem formula (h : OrdinalSP g) (hs : Symmetrical g) : ∃ (A G : ℕ → ℝ) (c : Fin m → ℝ),
    ∀ (P : Profile n m) (x : Fin m), g P x =
      c x - ∑ i, A (P i x) - ∑ y ∈ Finset.univ.erase x, G (totals P y x) := by
  classical
  obtain ⟨α, β, hαβ⟩ := exists_split h hs
  let A : ℕ → ℝ := fun k => ∑ l ∈ Finset.range k, α l
  let G : ℕ → ℝ := fun s => ∑ u ∈ Finset.range s, β (n - 1 - u)
  let top : Fin m → Profile n m := fun x _ => Equiv.swap x ⟨0, x.pos⟩
  refine ⟨A, G, fun x => g (top x) x, fun P x => ?_⟩
  have key : ∀ (N : ℕ) (P : Profile n m), ∑ i, (P i x : ℕ) = N →
      g P x + ∑ i, A (P i x) + ∑ y ∈ Finset.univ.erase x, G (totals P y x) = g (top x) x := by
    intro N
    induction N with
    | zero =>
      intro P hP
      have h₀ : ∀ i, (P i x : ℕ) = 0 := fun i =>
        Finset.sum_eq_zero_iff.mp hP i (Finset.mem_univ i)
      have h₁ : ∀ i, A (P i x) = 0 := fun i => by simp [A, h₀]
      have h₂ : ∀ y, totals P y x = 0 := fun y =>
        Finset.sum_eq_zero fun i _ => if_neg (by rw [Fin.lt_def, h₀]; omega)
      have h₃ : g P x = g (top x) x := h.local P (top x) fun i => by
        ext z
        rw [mem_above, mem_above, Fin.lt_def, Fin.lt_def, h₀]
        simp [top]
      simp only [h₁, h₂, Finset.sum_const_zero, h₃, add_zero]
      simp [G]
    | succ N ih =>
      intro P hP
      obtain ⟨i, hi⟩ : ∃ i, 0 < (P i x : ℕ) := by
        by_contra hcon
        have : ∑ i, (P i x : ℕ) = 0 := Finset.sum_eq_zero fun i _ => by
          by_contra hne; exact hcon ⟨i, Nat.pos_of_ne_zero hne⟩
        omega
      let y : Fin m := (P i).symm ⟨P i x - 1, by have := (P i x).isLt; omega⟩
      have hy : (P i x : ℕ) = P i y + 1 := by simp only [y, Equiv.apply_symm_apply]; omega
      have hxy : x ≠ y := fun h => by rw [← h] at hy; omega
      set Q := pass P i y x with hQ
      have hQx : Q i x = P i y := by rw [hQ, pass_self, Equiv.swap_apply_right]
      have hQy : Q i y = P i x := by rw [hQ, pass_self, Equiv.swap_apply_left]
      have hQj : ∀ j, j ≠ i → Q j = P j := fun j hj => pass_of_ne P hj _ _
      have h₁ := hαβ Q i x y (by rw [hQx, hQy, hy])
      rw [loss, hQ, pass_pass, ← hQ, hQx] at h₁
      obtain ⟨h₂, h₃⟩ := totals_pass_self P i hy
      rw [← hQ] at h₂ h₃
      have h₄ : ∑ j, (Q j x : ℕ) = N := by
        have e : ∑ j ∈ Finset.univ.erase i, (Q j x : ℕ) = ∑ j ∈ Finset.univ.erase i, (P j x : ℕ) :=
          Finset.sum_congr rfl fun j hj => by rw [hQj j (Finset.ne_of_mem_erase hj)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hP ⊢
        rw [hQx, e]
        omega
      have h₅ : ∑ j, A (P j x) = ∑ j, A (Q j x) + α (P i y) := by
        have e : ∑ j ∈ Finset.univ.erase i, A (Q j x) = ∑ j ∈ Finset.univ.erase i, A (P j x) :=
          Finset.sum_congr rfl fun j hj => by rw [hQj j (Finset.ne_of_mem_erase hj)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun j => A (Q j x)) (Finset.mem_univ i), hQx, e]
        have : A (P i x) = A (P i y) + α (P i y) := by
          simp only [A]; rw [hy, Finset.sum_range_succ]
        rw [this]; ring
      have hmem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
      have h₆ : ∑ z ∈ Finset.univ.erase x, G (totals P z x) =
          ∑ z ∈ Finset.univ.erase x, G (totals Q z x) + β (agree Q i x y) := by
        have e : ∑ z ∈ (Finset.univ.erase x).erase y, G (totals Q z x) =
            ∑ z ∈ (Finset.univ.erase x).erase y, G (totals P z x) :=
          Finset.sum_congr rfl fun z hz => by
            have h₁ := Finset.mem_erase.mp hz
            rw [hQ, totals_pass_other P i hy (Finset.ne_of_mem_erase h₁.2) h₁.1]
        rw [← Finset.add_sum_erase _ _ hmem,
          ← Finset.add_sum_erase _ (fun z => G (totals Q z x)) hmem, e]
        have : G (totals P y x) = G (totals Q y x) + β (agree Q i x y) := by
          simp only [G]
          rw [h₂, Finset.sum_range_succ]
          congr 2
          omega
        rw [this]; ring
      have := ih Q h₄
      rw [h₅, h₆]
      linarith
  have := key _ P rfl
  linarith

/-- A symmetrical strategyproof rule sees only the two tables. -/
theorem sameTables_eq (h : OrdinalSP g) (hs : Symmetrical g) {P Q : Profile n m}
    (hPQ : SameTables P Q) : g P = g Q := by
  classical
  obtain ⟨A, G, c, hf⟩ := formula h hs
  funext x
  have key : ∀ R : Profile n m, ∑ i, A (R i x) = ∑ j : Fin m, A j * (positions R x j : ℝ) := by
    intro R
    simp only [positions, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [hf, hf, key, key, hPQ.1, hPQ.2]

end Voting
