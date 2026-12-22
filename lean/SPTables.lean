import SPLoss

/-! # Strategyproof rules see only the two tables

After averaging over names and voters, the probability of a name is a constant minus a sum over
its positions minus a sum over its head-to-head totals. -/

noncomputable section
namespace Voting
variable {m n : ℕ} {g : Profile n m → Fin m → ℝ}

theorem exists_ballot {x y u v : Fin m} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ p : Ballot m, p x = u ∧ p y = v := by
  refine ⟨(Equiv.swap x u).trans (Equiv.swap (Equiv.swap x u y) v), ?_, by simp⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_left]
  refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) huv
  have : Equiv.swap x u x = Equiv.swap x u y := by rw [Equiv.swap_apply_left]; exact h
  exact hxy ((Equiv.swap x u).injective this)

/-- The loss as a function of the position and the number of agreeing ballots. -/
theorem exists_loss (h : OrdinalSP g) (hs : Symmetrical g) : ∃ δ : ℕ → ℕ → ℝ,
    ∀ (P : Profile n m) (i : Fin n) (x y : Fin m), (P i y : ℕ) = P i x + 1 →
      loss g P i x y = δ (P i x) (agree P i x y) := by
  classical
  let S : ℕ → ℕ → (Profile n m × Fin n × Fin m × Fin m) → Prop := fun k t s =>
    (s.1 s.2.1 s.2.2.2 : ℕ) = s.1 s.2.1 s.2.2.1 + 1 ∧ (s.1 s.2.1 s.2.2.1 : ℕ) = k ∧
      agree s.1 s.2.1 s.2.2.1 s.2.2.2 = t
  refine ⟨fun k t => if hk : ∃ s, S k t s then
    loss g hk.choose.1 hk.choose.2.1 hk.choose.2.2.1 hk.choose.2.2.2 else 0, ?_⟩
  intro P i x y hP
  have hk : ∃ s, S (P i x) (agree P i x y) s := ⟨(P, i, x, y), hP, rfl, rfl⟩
  simp only [hk, dif_pos]
  obtain ⟨h₁, h₂, h₃⟩ := hk.choose_spec
  exact loss_well_defined h hs P _ i _ hP h₁ h₂.symm h₃.symm

/-- Two passes on different ballots commute, so position and number act separately. -/
theorem loss_mixed (δ : ℕ → ℕ → ℝ)
    (hδ : ∀ (P : Profile n m) (i : Fin n) (x y : Fin m), (P i y : ℕ) = P i x + 1 →
      loss g P i x y = δ (P i x) (agree P i x y)) {k k' t : ℕ} (hk : k + 1 < m) (hk' : k' + 1 < m)
    (ht : t + 2 ≤ n) : δ k (t + 1) - δ k t = δ k' (t + 1) - δ k' t := by
  classical
  let x : Fin m := ⟨0, by omega⟩
  let y : Fin m := ⟨1, by omega⟩
  have hxy : x ≠ y := fun h => absurd (congrArg Fin.val h) (by simp [x, y])
  obtain ⟨p, hp₁, hp₂⟩ := exists_ballot (u := ⟨k, by omega⟩) (v := ⟨k + 1, hk⟩) hxy
    (fun h => absurd (congrArg Fin.val h) (by simp))
  obtain ⟨p', hp₁', hp₂'⟩ := exists_ballot (u := ⟨k', by omega⟩) (v := ⟨k' + 1, hk'⟩) hxy
    (fun h => absurd (congrArg Fin.val h) (by simp))
  let i : Fin n := ⟨0, by omega⟩
  let i' : Fin n := ⟨1, by omega⟩
  have hii : i' ≠ i := fun h => absurd (congrArg Fin.val h) (by simp [i, i'])
  -- ballots `2, …, t+1` rank `x` first and the later ones rank `y` first
  let P : Profile n m := fun j => if j = i then p else if j = i' then p' else
    if (j:ℕ) < t + 2 then 1 else Equiv.swap x y
  have hPi : P i = p := by simp [P]
  have hPi' : P i' = p' := by simp [P, hii]
  have hord : ∀ j, j ≠ i → j ≠ i' → (P j x < P j y ↔ (j:ℕ) < t + 2) := by
    intro j h₁ h₂
    simp only [P, h₁, h₂, if_false]
    split_ifs with h₃
    · simp [h₃, x, y, Fin.lt_def]
    · simp [h₃, x, y, Fin.lt_def]
  have hcount : (Finset.univ.filter fun j : Fin n => 2 ≤ (j:ℕ) ∧ (j:ℕ) < t + 2).card = t := by
    have : (Finset.univ.filter fun j : Fin n => 2 ≤ (j:ℕ) ∧ (j:ℕ) < t + 2).map Fin.valEmbedding =
        Finset.Ico 2 (t + 2) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hj; exact ⟨⟨j, by omega⟩, hj, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]
    omega
  have hval : ∀ j : Fin n, (j ≠ i ∧ j ≠ i') ↔ 2 ≤ (j:ℕ) := by
    intro j
    simp only [i, i', ne_eq, Fin.ext_iff]
    omega
  -- how many ballots agree, with and without the other special ballot
  have hagree : ∀ (Q : Profile n m) (a b : Fin n), (a = i ∧ b = i' ∨ a = i' ∧ b = i) →
      (∀ j, j ≠ i → j ≠ i' → Q j = P j) →
      agree Q a x y = t + if Q b x < Q b y then 1 else 0 := by
    intro Q a b hab hQ
    have hset : (Finset.univ.filter fun j => j ≠ a ∧ Q j x < Q j y) =
        (Finset.univ.filter fun j : Fin n => 2 ≤ (j:ℕ) ∧ (j:ℕ) < t + 2) ∪
          (Finset.univ.filter fun j => j = b ∧ Q b x < Q b y) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h₁ : j ≠ i ∧ j ≠ i'
      · have h₂ := (hval j).mp h₁
        have h₃ : j ≠ a := by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [h₁.1, h₁.2]
        have h₄ : j ≠ b := by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [h₁.2, h₁.1]
        rw [hQ j h₁.1 h₁.2, hord j h₁.1 h₁.2]
        simp [h₂, h₃, h₄]
      · have h₂ : ¬ 2 ≤ (j:ℕ) := fun h => h₁ ((hval j).mpr h)
        have h₃ : j = a ∨ j = b := by
          rw [not_and_or, not_not, not_not] at h₁
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h₁
          · exact h₁.symm
        have hne : a ≠ b := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hii.symm
          · exact hii
        rcases h₃ with rfl | rfl
        · simp [h₂, hne]
        · simp [h₂, hne.symm]
    have hdis : Disjoint (Finset.univ.filter fun j : Fin n => 2 ≤ (j:ℕ) ∧ (j:ℕ) < t + 2)
        (Finset.univ.filter fun j => j = b ∧ Q b x < Q b y) := by
      rw [Finset.disjoint_filter]
      rintro j _ ⟨h₁, _⟩ ⟨rfl, _⟩
      have := (hval j).mpr h₁
      rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact this.2 rfl
      · exact this.1 rfl
    rw [agree, hset, Finset.card_union_of_disjoint hdis, hcount]
    congr 1
    by_cases hb : Q b x < Q b y
    · simp [hb, Finset.filter_eq']
    · simp [hb]
  have hpxy : (p y : ℕ) = p x + 1 := by rw [hp₁, hp₂]
  have hpxy' : (p' y : ℕ) = p' x + 1 := by rw [hp₁', hp₂']
  have hcomm : pass (pass P i x y) i' x y = pass (pass P i' x y) i x y := by
    unfold pass
    rw [Function.update_of_ne hii, Function.update_of_ne hii.symm, Function.update_comm hii.symm]
  have e₁ := hδ P i x y (by rw [hPi]; exact hpxy)
  have e₂ := hδ (pass P i x y) i' x y (by rw [pass_of_ne P hii, hPi']; exact hpxy')
  have e₃ := hδ P i' x y (by rw [hPi']; exact hpxy')
  have e₄ := hδ (pass P i' x y) i x y (by rw [pass_of_ne P hii.symm, hPi]; exact hpxy)
  have hlt : P i x < P i y := by rw [hPi, Fin.lt_def]; omega
  have hlt' : P i' x < P i' y := by rw [hPi', Fin.lt_def]; omega
  have hflip : ∀ a, P a x < P a y → ¬ pass P a x y a x < pass P a x y a y := by
    intro a ha
    rw [pass_self, pass_self, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact not_lt.mpr ha.le
  rw [hagree P i i' (Or.inl ⟨rfl, rfl⟩) (fun _ _ _ => rfl), if_pos hlt', hPi, hp₁] at e₁
  rw [hagree P i' i (Or.inr ⟨rfl, rfl⟩) (fun _ _ _ => rfl), if_pos hlt, hPi', hp₁'] at e₃
  rw [hagree _ i' i (Or.inr ⟨rfl, rfl⟩) (fun j hj _ => pass_of_ne P hj x y),
    if_neg (hflip i hlt), pass_of_ne P hii, hPi', hp₁'] at e₂
  rw [hagree _ i i' (Or.inl ⟨rfl, rfl⟩) (fun j _ hj => pass_of_ne P hj x y),
    if_neg (hflip i' hlt'), pass_of_ne P hii.symm, hPi, hp₁] at e₄
  unfold loss at e₁ e₂ e₃ e₄
  rw [hcomm] at e₂
  simp only [add_zero] at e₁ e₂ e₃ e₄
  linarith

end Voting
