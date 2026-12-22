import ThreeOrbit

/-! # Proposition 19: the exact finite program for strategyproof rules with three candidates -/

noncomputable section
namespace Voting
namespace Triple
open Three.LP
variable {n : ℕ} {r α : ℝ} {g : ℕ → ℝ} {g' : Profile n 3 → Fin 3 → ℝ}

/-- The rule with coefficient `α` and pairwise adjustment `g`. -/
def programRule (n : ℕ) (α : ℝ) (g : ℕ → ℝ) (P : Profile n 3) (x : Fin 3) : ℝ :=
  (1 - α) / 3 + α * first P x / n + ∑ y ∈ Finset.univ.erase x, g (totals P x y)

theorem programRule_eq (P : Profile n 3) {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : programRule n α g P x = q n α g (first P x) (both P y x) (both P z x) := by
  have : Finset.univ.erase x = {y, z} := by
    revert x y z; decide +kernel
  unfold programRule q
  rw [this, Finset.sum_pair hyz, totals_both P hxy hxz hyz, totals_both P hxz hxy hyz.symm]
  ring

theorem feasible_mono (p : Feasible n α g r) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) : g j ≤ g k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => linarith [ih (by omega), p.lower k (by omega)]

theorem feasible_climb (p : Feasible n α g r) {j : ℕ} (hj : j ≤ n) :
    g 0 ≤ α * j / n + g j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ := p.top_step (j := j) (by omega)
    have h₂ : α * (j + 1 : ℕ) / n = α * j / n + α / n := by push_cast; ring
    rw [h₂]; linarith [ih (by omega)]

theorem six_counts (P : Profile n 3) {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    both P x y + both P x z + both P y x + both P y z + both P z x + both P z y = n := by
  have h₁ := first_total P hxy hxz hyz
  rw [first_both P hxy hxz hyz, first_both P hxy.symm hyz hxz, first_both P hxz.symm hyz.symm hxy]
    at h₁
  omega

theorem programRule_lottery (hn : 0 < n) (p : Feasible n α g r) (P : Profile n 3) :
    Lottery (programRule n α g P) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨y, z, hxy, hxz, hyz⟩ : ∃ y z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      revert x; decide
    rw [programRule_eq P hxy hxz hyz]
    have hs := six_counts P hxy hxz hyz
    have hf := first_both P hxy hxz hyz
    set t := first P x
    have h₁ : g 0 ≤ α * t / n + g (t + both P z x) :=
      (feasible_climb p (by omega : t ≤ n)).trans (by linarith [feasible_mono p (Nat.le_add_right t (both P z x)) (by omega)])
    have h₂ : g 0 ≤ g (t + both P y x) := feasible_mono p (Nat.zero_le _) (by omega)
    have h₃ := p.odd 0 n (by omega)
    have h₄ := p.bottom
    unfold q
    linarith
  · rw [Fin.sum_univ_three, programRule_eq P h01 h02 h12, programRule_eq P h01.symm h12 h02,
      programRule_eq P h02.symm h12.symm h01, first_both P h01 h02 h12,
      first_both P h01.symm h12 h02, first_both P h02.symm h12.symm h01]
    exact p.mass hn (six_counts P h01 h02 h12)

theorem programRule_secures (hn : 0 < n) (p : Feasible n α g r) : Secures (programRule n α g) r := by
  refine (secures_iff hn fun P => programRule_lottery hn p P).mpr fun P x => ?_
  obtain ⟨y, z, hxy, hxz, hyz, hu⟩ : ∃ y z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (Finset.univ : Finset (Fin 3)) = {x, y, z} := by
    revert x; decide
  have h := p.compare _ _ _ _ _ _ (six_counts P hxy hxz hyz)
  rw [hu, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, programRule_eq P hxy hxz hyz,
    programRule_eq P hxy.symm hyz hxz, programRule_eq P hxz.symm hyz.symm hxy,
    second_both P hxy hxz hyz, first_both P hxy hxz hyz, first_both P hxy.symm hyz hxz,
    first_both P hxz.symm hyz.symm hxy]
  unfold Three.LP.welfare at h
  push_cast at h ⊢
  linarith

/-- Other voters who rank `x` first, and others who rank `x` above `y`. -/
theorem update_first (P : Profile n 3) (i : Fin n) (p : Ballot 3) (x : Fin 3) :
    first (Function.update P i p) x + (if P i x = 0 then 1 else 0) =
      first P x + if p x = 0 then 1 else 0 :=
  sum_update P i p fun p => if p x = 0 then 1 else 0

theorem update_totals (P : Profile n 3) (i : Fin n) (p : Ballot 3) (x y : Fin 3) :
    totals (Function.update P i p) x y + (if P i x < P i y then 1 else 0) =
      totals P x y + if p x < p y then 1 else 0 :=
  sum_update P i p fun p => if p x < p y then 1 else 0

theorem totals_le (P : Profile n 3) (x y : Fin 3) : totals P x y ≤ n := by
  unfold totals
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  split_ifs <;> simp

/-- Raising one name on one ballot never lowers its probability. -/
theorem programRule_raise (p : Feasible n α g r) (P : Profile n 3) (i : Fin n)
    (b : Ballot 3) {x : Fin 3} (hx : P i x = 0 ∨ b x = 2) :
    programRule n α g (Function.update P i b) x ≤ programRule n α g P x := by
  have hn : 0 < n := i.pos
  obtain ⟨y, z, hxy, hxz, hyz⟩ : ∃ y z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    clear hx; revert x; decide
  have he : Finset.univ.erase x = {y, z} := by
    clear hx; revert x y z; decide +kernel
  unfold programRule
  rw [he, Finset.sum_pair hyz, Finset.sum_pair hyz]
  have h₁ := update_first P i b x
  have h₂ := update_totals P i b x y
  have h₃ := update_totals P i b x z
  have b₁ := totals_le P x y
  have b₂ := totals_le P x z
  -- how one ballot treats `x`
  have hc : ∀ q : Ballot 3, (q x = 0 ∧ q x < q y ∧ q x < q z) ∨ (q x = 1 ∧ q x < q y ∧ ¬ q x < q z) ∨
      (q x = 1 ∧ ¬ q x < q y ∧ q x < q z) ∨ (q x = 2 ∧ ¬ q x < q y ∧ ¬ q x < q z) := by
    clear * - hxy hxz hyz; revert x y z; decide +kernel
  -- one step in a pairwise total, with or without a first place
  have s₁ : ∀ {j k : ℕ}, k = j + 1 → k ≤ n → g j ≤ g k ∧ g j ≤ α / n + g k := fun hk hkn => by
    subst hk; exact ⟨by linarith [p.lower _ hkn], by linarith [p.top_step hkn]⟩
  have s₂ : ∀ {j k : ℕ}, k = j + 1 → α * (k : ℝ) / n = α * j / n + α / n := fun hk => by
    subst hk; push_cast; ring
  have ne₀₁ : (1 : Fin 3) ≠ 0 := by decide
  have ne₀₂ : (2 : Fin 3) ≠ 0 := by decide
  rcases hc (P i) with ⟨a₀, a₁, a₂⟩ | ⟨a₀, a₁, a₂⟩ | ⟨a₀, a₁, a₂⟩ | ⟨a₀, a₁, a₂⟩ <;>
  rcases hc b with ⟨c₀, c₁, c₂⟩ | ⟨c₀, c₁, c₂⟩ | ⟨c₀, c₁, c₂⟩ | ⟨c₀, c₁, c₂⟩ <;>
  · first
      | exact absurd hx (by rw [a₀, c₀]; decide)
      | (simp only [a₁, a₂, c₁, c₂, if_true, if_false] at h₂ h₃
         rw [a₀, c₀] at h₁
         simp only [if_true, ne₀₁, ne₀₂, if_false] at h₁
         have e₁ := h₁
         have e₂ := h₂
         have e₃ := h₃
         generalize first (Function.update P i b) x = t' at *
         generalize totals (Function.update P i b) x y = j' at *
         generalize totals P x z = k at *
         generalize totals (Function.update P i b) x z = k' at *
         generalize totals P x y = j at *
         generalize first P x = t at *
         have ht : t = t' ∨ t = t' + 1 := by omega
         have hj : j = j' ∨ j = j' + 1 := by omega
         have hk : k = k' ∨ k = k' + 1 := by omega
         rcases ht with ht | ht <;> rcases hj with hj | hj <;> rcases hk with hk | hk <;>
           first
             | omega
             | (try have w₁ := s₂ ht
                try have w₂ := s₁ hj b₁
                try have w₃ := s₁ hk b₂
                try subst ht
                try subst hj
                try subst hk
                first | exact le_rfl | (try obtain ⟨_, _⟩ := w₂
                                        try obtain ⟨_, _⟩ := w₃
                                        linarith)))

theorem programRule_ordinal (p : Feasible n α g r) : OrdinalSP (programRule n α g) := by
  intro P i b l
  have hn : 0 < n := i.pos
  have hq := programRule_lottery hn p
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  rcases (by omega : l = 1 ∨ l = 2 ∨ 3 ≤ l) with rfl | rfl | hl₃
  · have : (Finset.univ.filter fun y => (P i y : ℕ) < 1) = {(P i).symm 0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Equiv.eq_symm_apply, Fin.ext_iff, Fin.val_zero]
      omega
    rw [this, Finset.sum_singleton, Finset.sum_singleton]
    exact programRule_raise p P i b (Or.inl (Equiv.apply_symm_apply _ _))
  · have : (Finset.univ.filter fun y => (P i y : ℕ) < 2) = Finset.univ.erase ((P i).symm 2) := by
      ext y
      have := (P i y).isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Equiv.eq_symm_apply, Fin.ext_iff, Fin.val_two]
      omega
    rw [this]
    have h₂ := Finset.add_sum_erase _ (programRule n α g P) (Finset.mem_univ ((P i).symm 2))
    have h₃ := Finset.add_sum_erase _ (programRule n α g (Function.update P i b))
      (Finset.mem_univ ((P i).symm 2))
    rw [(hq _).2] at h₂ h₃
    -- read the change backwards
    have h₄ := programRule_raise p (Function.update P i b) i (P i) (x := (P i).symm 2)
      (Or.inr (Equiv.apply_symm_apply _ _))
    rw [Function.update_idem, Function.update_eq_self] at h₄
    linarith
  · have : (Finset.univ.filter fun y => (P i y : ℕ) < l) = Finset.univ := by
      ext y
      have := (P i y).isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [this, (hq _).2, (hq _).2]

/-- A strategyproof rule for exactly `n` voters that always secures the fraction `r`. -/
def Achieves (n : ℕ) (r : ℝ) : Prop :=
  ∃ g : Profile n 3 → Fin 3 → ℝ, (∀ P, Lottery (g P)) ∧ OrdinalSP g ∧ Secures g r

/-- One of the three tests, before the target is subtracted. -/
def testValue (q : Fin 3 → ℝ) (P : Profile n 3) (x : Fin 3) : ℝ :=
  ∑ y, q y * first P y + q x * second P x

/-- The lottery after renaming candidates and voters, read in the original names. -/
def renamed (g : Profile n 3 → Fin 3 → ℝ) (s : Equiv.Perm (Fin 3) × Equiv.Perm (Fin n))
    (P : Profile n 3) (y : Fin 3) : ℝ := g (relabel s.1 P ∘ s.2) (s.1 y)

theorem renamed_test (hn : 0 < n) (hg : ∀ P, Lottery (g' P)) (hr : Secures g' r)
    (s : Equiv.Perm (Fin 3) × Equiv.Perm (Fin n)) (P : Profile n 3) (x : Fin 3) :
    r * ((first P x : ℝ) + second P x) ≤ testValue (renamed g' s P) P x := by
  obtain ⟨σ, π⟩ := s
  have hpos : ∀ y j, positions (relabel σ P ∘ π) (σ y) j = positions P y j := fun y j => by
    unfold positions
    rw [← Equiv.sum_comp π fun i => if P i y = j then 1 else 0]
    simp [relabel]
  have h₂ := (secures_iff hn hg).mp hr (relabel σ P ∘ π) (σ x)
  rw [← Equiv.sum_comp σ] at h₂
  simp only [first, second, hpos] at h₂
  exact h₂

/-- The rule for all sizes that agrees with `g` for `n` voters. -/
def extend (g : Profile n 3 → Fin 3 → ℝ) : Rule 3 :=
  Function.update (fun _ _ => Pi.single 0 1) n g

theorem extend_self (g : Profile n 3 → Fin 3 → ℝ) : extend g n = g := Function.update_self _ _ _

theorem extend_valid (hg : ∀ P, Lottery (g' P)) : (extend g').Valid := by
  intro k P
  by_cases hk : k = n
  · subst hk; rw [extend_self]; exact hg P
  · have : extend g' k = fun _ => Pi.single 0 1 := Function.update_of_ne hk _ _
    rw [this]
    refine ⟨fun a => ?_, by simp⟩
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]

/-- The averaged rule for `n` voters. -/
def averaged (g : Profile n 3 → Fin 3 → ℝ) : Profile n 3 → Fin 3 → ℝ := symmetrize (extend g) n

theorem averaged_test (g : Profile n 3 → Fin 3 → ℝ) (P : Profile n 3) (x : Fin 3) :
    testValue (averaged g P) P x = (∑ s, testValue (renamed g s P) P x) /
      Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin n)) := by
  have havg : ∀ x : Fin 3, ∀ w : ℝ, averaged g P x * w = (∑ s, renamed g s P x * w) /
      Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin n)) := by
    intro x w
    unfold averaged symmetrize renamed
    rw [← Finset.sum_mul, extend_self]
    exact div_mul_eq_mul_div _ _ _
  unfold testValue
  simp only [havg]
  rw [← Finset.sum_div, ← add_div, Finset.sum_add_distrib, Finset.sum_comm]

/-- Averaging over names and voters keeps every property. -/
theorem averaged_spec (hn : 0 < n) (hg : ∀ P, Lottery (g' P)) (ho : OrdinalSP g')
    (hr : Secures g' r) : (∀ P, Lottery (averaged g' P)) ∧ OrdinalSP (averaged g') ∧
      Symmetrical (averaged g') ∧ Secures (averaged g') r := by
  have hv := symmetrize_valid (extend_valid hg) n
  refine ⟨hv, symmetrize_ordinal (by rwa [extend_self]), symmetrize_symmetrical _ n,
    (secures_iff hn hv).mpr fun P x => ?_⟩
  have hc := card_perms_pos 3 n
  change _ ≤ testValue (averaged g' P) P x
  rw [averaged_test, le_div_iff₀ hc]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => renamed_test hn hg hr s P x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₂
  linarith

theorem Achieves.orbit (hn : 0 < n) (h : Achieves n r) :
    ∃ T : Three.Table, Nonempty (Three.Orbit n r fun _ : Unit => T) ∧
      ∀ j, j < n → T j (n - j) 0 ≤ T (j + 1) (n - (j + 1)) 0 := by
  obtain ⟨g, hg, ho, hr⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := averaged_spec hn hg ho hr
  obtain ⟨T, o, hu, _⟩ := exists_orbit hn h₁ h₂ h₃ h₄
  exact ⟨T, o, hu⟩

/-- **Proposition 19.** For `n` voters and three candidates under unit range, some strategyproof
rule secures the fraction `r` exactly when the finite linear program is feasible at `r`. -/
theorem finite_program (hn : 0 < n) :
    Achieves n r ↔ ∃ (α : ℝ) (g : ℕ → ℝ), Feasible n α g r := by
  constructor
  · intro h
    obtain ⟨T, ⟨o⟩, hu⟩ := h.orbit hn
    exact ⟨_, _, ofOrbit o hn fun _ => hu⟩
  · rintro ⟨α, g, p⟩
    exact ⟨programRule n α g, programRule_lottery hn p, programRule_ordinal p,
      programRule_secures hn p⟩

end Triple
end Voting

#print axioms Voting.Triple.finite_program
