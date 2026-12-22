import SPLocal
import FullElection

/-! # The gain from passing a neighbor

For an anonymous neutral strategyproof rule the gain from passing a neighbor is a function of
the position and of the number of other ballots with the same order of the two names. That
function is a sum of a function of the position and a function of the number. -/

noncomputable section
namespace Voting
variable {m n : ℕ} {g : Profile n m → Fin m → ℝ}

theorem byKey_lt {κ : Fin m → ℕ} (hκ : Function.Injective κ) {a b : Fin m} :
    byKey κ hκ a < byKey κ hκ b ↔ κ a < κ b := by
  constructor
  · intro h
    refine lt_of_le_of_ne (byKey_le hκ h.le) fun hab => ?_
    rw [hκ hab] at h
    exact lt_irrefl _ h
  · intro h
    by_contra hn
    exact absurd (byKey_le hκ (not_lt.mp hn)) (not_le.mpr h)

/-- Send `y` to the end if it is below `x`, and to the top if it is above `x`. -/
theorem exists_extreme (q : Ballot m) {x y : Fin m} (hxy : x ≠ y) : ∃ r : Ballot m,
    above r x = above q x ∧ (q x < q y → ∀ z, z ∈ above r y ↔ z ≠ y) ∧
      (¬ q x < q y → above r y = ∅) := by
  by_cases h : q x < q y
  · let κ : Fin m → ℕ := fun a => if a = y then m else q a
    have hκ : Function.Injective κ := by
      intro a b hab
      simp only [κ] at hab
      have h₁ := (q a).isLt
      have h₂ := (q b).isLt
      split_ifs at hab with ha hb hb
      · exact ha.trans hb.symm
      · omega
      · omega
      · exact q.injective (Fin.ext hab)
    refine ⟨byKey κ hκ, ?_, fun _ z => ?_, fun h' => absurd h h'⟩
    · ext z
      rw [mem_above, mem_above, byKey_lt, Fin.lt_def]
      simp only [κ, hxy, if_false]
      by_cases hz : z = y
      · subst hz
        have h₁ := (q x).isLt
        have h₂ : (q x:ℕ) < q z := h
        simp only [if_true]
        omega
      · simp [hz]
    · rw [mem_above, byKey_lt]
      simp only [κ, if_true]
      by_cases hz : z = y
      · subst hz; simp
      · have := (q z).isLt
        simp only [hz, if_false, ne_eq, not_false_eq_true, iff_true]
        exact this
  · let κ : Fin m → ℕ := fun a => if a = y then 0 else q a + 1
    have hκ : Function.Injective κ := by
      intro a b hab
      simp only [κ] at hab
      split_ifs at hab with ha hb hb
      · exact ha.trans hb.symm
      · exact q.injective (Fin.ext (by omega))
    refine ⟨byKey κ hκ, ?_, fun h' => absurd h' h, fun _ => ?_⟩
    · ext z
      rw [mem_above, mem_above, byKey_lt, Fin.lt_def]
      simp only [κ, hxy, if_false]
      by_cases hz : z = y
      · subst hz
        have h₁ : (q z : ℕ) ≠ q x := fun h => hxy (q.injective (Fin.ext h)).symm
        have : ¬ (q x:ℕ) < q z := h
        simp only [if_true]
        omega
      · simp [hz]
    · ext z
      rw [mem_above, byKey_lt]
      simp [κ]

/-- Only the order of the two names matters on the other ballots. -/
theorem OrdinalSP.loss_bits (h : OrdinalSP g) (P Q : Profile n m) (i : Fin n) {x y : Fin m}
    (hP : (P i y : ℕ) = P i x + 1) (hQ : (Q i y : ℕ) = Q i x + 1)
    (hi : above (P i) x = above (Q i) x) (hb : ∀ j, j ≠ i → (P j x < P j y ↔ Q j x < Q j y)) :
    loss g P i x y = loss g Q i x y := by
  classical
  have hxy : x ≠ y := fun h => by subst h; omega
  choose r hr₁ hr₂ hr₃ using fun q : Ballot m => exists_extreme q hxy
  have h₁ : ∀ P : Profile n m, (P i y : ℕ) = P i x + 1 →
      loss g P i x y = loss g (fun j => if j = i then P i else r (P j)) i x y := by
    intro P hP
    refine h.loss_left P _ i hP (by simpa using hP) fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hr₁]
  rw [h₁ P hP, h₁ Q hQ]
  refine h.loss_right _ _ i (by simpa using hP) (by simpa using hQ) (by simpa using hi) fun j hj => ?_
  simp only [hj, if_false]
  by_cases hbit : P j x < P j y
  · ext z; rw [hr₂ _ hbit, hr₂ _ ((hb j hj).mp hbit)]
  · rw [hr₃ _ hbit, hr₃ _ (fun h' => hbit ((hb j hj).mpr h'))]

/-- Rename the candidates. -/
def relabel (σ : Equiv.Perm (Fin m)) (P : Profile n m) : Profile n m := fun i => σ.symm.trans (P i)

/-- The rule treats voters alike and names alike. -/
structure Symmetrical (g : Profile n m → Fin m → ℝ) : Prop where
  anonymous : ∀ (π : Equiv.Perm (Fin n)) P, g (P ∘ π) = g P
  neutral : ∀ (σ : Equiv.Perm (Fin m)) P x, g (relabel σ P) (σ x) = g P x

/-- Other ballots that rank `x` above `y`. -/
def agree (P : Profile n m) (i : Fin n) (x y : Fin m) : ℕ :=
  (Finset.univ.filter fun j => j ≠ i ∧ P j x < P j y).card

theorem Symmetrical.loss_relabel (h : Symmetrical g) (σ : Equiv.Perm (Fin m)) (P : Profile n m)
    (i : Fin n) (x y : Fin m) : loss g (relabel σ P) i (σ x) (σ y) = loss g P i x y := by
  classical
  unfold loss
  have : pass (relabel σ P) i (σ x) (σ y) = relabel σ (pass P i x y) := by
    funext j
    by_cases hj : j = i
    · subst hj
      ext z
      rw [pass_self]
      simp only [relabel, Equiv.trans_apply, pass_self]
      obtain ⟨w, rfl⟩ := σ.surjective z
      rw [σ.injective.swap_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · simp only [relabel, pass_of_ne _ hj]
  rw [this, h.neutral, h.neutral]

theorem Symmetrical.loss_comp (h : Symmetrical g) (π : Equiv.Perm (Fin n)) (P : Profile n m)
    (i : Fin n) (x y : Fin m) : loss g (P ∘ π) i x y = loss g P (π i) x y := by
  classical
  unfold loss
  have : pass (P ∘ π) i x y = pass P (π i) x y ∘ π := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [pass]
    · have h' : π j ≠ π i := fun h => hj (π.injective h)
      rw [pass_of_ne _ hj, Function.comp_apply, Function.comp_apply, pass_of_ne _ h']
  rw [this, h.anonymous, h.anonymous]

/-- Two electorates with equally many ballots of each kind differ by a renaming of voters. -/
theorem exists_matching {n : ℕ} (i i' : Fin n) (p q : Fin n → Prop) [DecidablePred p]
    [DecidablePred q] (h : (Finset.univ.filter fun j => j ≠ i ∧ p j).card =
      (Finset.univ.filter fun j => j ≠ i' ∧ q j).card) :
    ∃ π : Equiv.Perm (Fin n), π i' = i ∧ ∀ j, j ≠ i' → (p (π j) ↔ q j) := by
  classical
  let col : (r : Fin n → Prop) → [DecidablePred r] → Fin n → Fin n → Fin 3 :=
    fun r _ i j => if j = i then 2 else if r j then 1 else 0
  have h₁ : ∀ (r : Fin n → Prop) [DecidablePred r] (i : Fin n),
      (Finset.univ.filter fun j => col r i j = 2).card = 1 := by
    intro r _ i
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [col, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    split_ifs with h₁ h₂ <;> simp [h₁]
  have h₂ : ∀ (r : Fin n → Prop) [DecidablePred r] (i : Fin n),
      (Finset.univ.filter fun j => col r i j = 1) = Finset.univ.filter fun j => j ≠ i ∧ r j := by
    intro r _ i
    ext j
    simp only [col, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h₁ h₂ <;> simp [*]
  have h₃ : ∀ (r : Fin n → Prop) [DecidablePred r] (i : Fin n),
      (Finset.univ.filter fun j => col r i j = 0).card +
        (Finset.univ.filter fun j => col r i j = 1).card +
        (Finset.univ.filter fun j => col r i j = 2).card = n := by
    intro r _ i
    have := Finset.card_eq_sum_card_fiberwise (f := col r i) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hfib : ∀ c, Fintype.card {j // col q i' j = c} = Fintype.card {j // col p i j = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have a₁ := h₁ p i
    have a₂ := h₁ q i'
    have a₃ := h₃ p i
    have a₄ := h₃ q i'
    have a₅ : (Finset.univ.filter fun j => col p i j = 1).card =
        (Finset.univ.filter fun j => col q i' j = 1).card := by rw [h₂, h₂, h]
    fin_cases c
    · change (Finset.univ.filter fun j => col q i' j = 0).card =
        (Finset.univ.filter fun j => col p i j = 0).card
      omega
    · exact a₅.symm
    · exact a₂.trans a₁.symm
  let π : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hfib c)
  have hπ : ∀ j, col p i (π j) = col q i' j := fun j => Equiv.ofFiberEquiv_map _ j
  have hi : π i' = i := by
    have := hπ i'
    simp only [col, if_true] at this
    by_contra hne
    rw [if_neg hne] at this
    split_ifs at this <;> exact absurd this (by decide)
  refine ⟨π, hi, fun j hj => ?_⟩
  have := hπ j
  have hne : π j ≠ i := fun h => hj (π.injective (h.trans hi.symm))
  simp only [col, hj, hne, if_false] at this
  by_cases hp : p (π j) <;> by_cases hq : q j <;> simp_all

/-- The loss is a function of the position and of the number of agreeing ballots. -/
theorem loss_well_defined (h : OrdinalSP g) (hs : Symmetrical g) (P Q : Profile n m) (i i' : Fin n)
    {x y x' y' : Fin m} (hP : (P i y : ℕ) = P i x + 1) (hQ : (Q i' y' : ℕ) = Q i' x' + 1)
    (hk : (P i x : ℕ) = Q i' x') (ht : agree P i x y = agree Q i' x' y') :
    loss g P i x y = loss g Q i' x' y' := by
  classical
  let σ : Equiv.Perm (Fin m) := (P i).trans (Q i').symm
  have hx : σ x = x' := by
    change (Q i').symm (P i x) = x'
    rw [Equiv.symm_apply_eq]; exact Fin.ext hk
  have hy : σ y = y' := by
    change (Q i').symm (P i y) = y'
    rw [Equiv.symm_apply_eq]; exact Fin.ext (by omega)
  set P' := relabel σ P with hP'
  have hbit : ∀ j a b, (P' j (σ a) < P' j (σ b)) = (P j a < P j b) := fun j a b => by
    simp [hP', relabel]
  have hPi : P' i = Q i' := by
    ext z; simp [hP', relabel, σ]
  obtain ⟨π, hπ, hmatch⟩ := exists_matching i i' (fun j => P' j x' < P' j y')
    (fun j => Q j x' < Q j y') (by
      rw [← hx, ← hy]
      simp only [hbit]
      rw [hx, hy]
      exact ht)
  rw [← hs.loss_relabel σ P i x y, hx, hy, ← hP', ← hπ, ← hs.loss_comp π P' i' x' y']
  have hPi' : (P' ∘ π) i' = Q i' := by rw [Function.comp_apply, hπ, hPi]
  exact h.loss_bits _ _ i' (by rw [hPi']; exact hQ) hQ (by rw [hPi']) fun j hj => hmatch j hj

end Voting
