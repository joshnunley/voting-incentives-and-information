import ScoreRule

/-! # Strategyproof rules respond locally

The probability of a name depends on each ballot only through the set of names above it. The
gain from passing a neighbor depends on other ballots only through their order of the two. -/

noncomputable section
namespace Voting
variable {m n : ℕ}

/-- Ordinal strategyproofness for a fixed electorate size: a misreport never raises the
probability of a prefix of the true ranking. -/
def OrdinalSP (g : Profile n m → Fin m → ℝ) : Prop :=
  ∀ (P : Profile n m) (i : Fin n) (p : Ballot m) (l : ℕ),
    ∑ x with (P i x : ℕ) < l, g (Function.update P i p) x ≤ ∑ x with (P i x : ℕ) < l, g P x

/-- The names above `x` on a ballot. -/
def above (p : Ballot m) (x : Fin m) : Finset (Fin m) := Finset.univ.filter fun y => p y < p x

theorem mem_above {p : Ballot m} {x y : Fin m} : y ∈ above p x ↔ p y < p x := by simp [above]

variable {g : Profile n m → Fin m → ℝ}

/-- Prefix sums over a set that is a prefix on both ballots do not change. -/
theorem OrdinalSP.prefix_eq (h : OrdinalSP g) (P : Profile n m) (i : Fin n) (p : Ballot m)
    {S : Finset (Fin m)} {l l' : ℕ} (hS : ∀ x, x ∈ S ↔ (P i x : ℕ) < l)
    (hS' : ∀ x, x ∈ S ↔ (p x : ℕ) < l') :
    ∑ x ∈ S, g (Function.update P i p) x = ∑ x ∈ S, g P x := by
  have h₁ := h P i p l
  have h₂ := h (Function.update P i p) i (P i) l'
  rw [Function.update_idem, Function.update_eq_self] at h₂
  simp only [Function.update_self] at h₂
  have e₁ : S = Finset.univ.filter fun x => (P i x : ℕ) < l := by ext x; simp [hS]
  have e₂ : S = Finset.univ.filter fun x => (p x : ℕ) < l' := by ext x; simp [hS']
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  exact le_antisymm h₁ h₂

theorem OrdinalSP.local_one (h : OrdinalSP g) (P : Profile n m) (i : Fin n) (p : Ballot m)
    {x : Fin m} (hx : above (P i) x = above p x) : g (Function.update P i p) x = g P x := by
  classical
  have hm : ∀ q : Ballot m, ∀ y, y ∈ insert x (above q x) ↔ (q y : ℕ) < q x + 1 := by
    intro q y
    rw [Finset.mem_insert, mem_above, Fin.lt_def]
    constructor
    · rintro (rfl | h) <;> omega
    · intro h
      by_cases hy : y = x
      · exact Or.inl hy
      · have : (q y : ℕ) ≠ q x := fun h => hy (q.injective (Fin.ext h))
        omega
  have h₁ := h.prefix_eq P i p (S := above (P i) x) (fun y => by rw [mem_above, Fin.lt_def])
    (l' := p x) (fun y => by rw [hx, mem_above, Fin.lt_def])
  have h₂ := h.prefix_eq P i p (S := insert x (above (P i) x)) (hm _)
    (l' := p x + 1) (fun y => by rw [hx]; exact hm p y)
  have hn : x ∉ above (P i) x := by simp [mem_above]
  rw [Finset.sum_insert hn, Finset.sum_insert hn] at h₂
  linarith

/-- The probability of `x` depends only on the sets above `x`. -/
theorem OrdinalSP.local (h : OrdinalSP g) {x : Fin m} (P Q : Profile n m)
    (hx : ∀ i, above (P i) x = above (Q i) x) : g P x = g Q x := by
  classical
  have key : ∀ s : Finset (Fin n), g (fun i => if i ∈ s then Q i else P i) x = g P x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [← ih]
      have : (fun j => if j ∈ insert i s then Q j else P j) =
          Function.update (fun j => if j ∈ s then Q j else P j) i (Q i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj]; simp [Finset.mem_insert, hj]
      rw [this]
      exact h.local_one _ i (Q i) (by simp only [hi, if_false]; exact hx i)
  simpa using (key Finset.univ).symm

/-- Exchange two neighbors on one ballot. -/
def pass (P : Profile n m) (i : Fin n) (x y : Fin m) : Profile n m :=
  Function.update P i ((Equiv.swap x y).trans (P i))

/-- What `x` loses when its lower neighbor `y` passes it on ballot `i`. -/
def loss (g : Profile n m → Fin m → ℝ) (P : Profile n m) (i : Fin n) (x y : Fin m) : ℝ :=
  g P x - g (pass P i x y) x

theorem pass_of_ne (P : Profile n m) {i j : Fin n} (hj : j ≠ i) (x y : Fin m) :
    pass P i x y j = P j := Function.update_of_ne hj _ _

theorem pass_self (P : Profile n m) (i : Fin n) (x y z : Fin m) :
    pass P i x y i z = P i (Equiv.swap x y z) := by
  simp [pass, Function.update_self]

/-- What one name loses the other gains. -/
theorem OrdinalSP.loss_eq (h : OrdinalSP g) (P : Profile n m) (i : Fin n) {x y : Fin m}
    (hxy : (P i y : ℕ) = P i x + 1) : loss g P i x y = g (pass P i x y) y - g P y := by
  classical
  have hne : x ≠ y := fun h => by subst h; omega
  have hm : ∀ z, z ∈ insert x (insert y (above (P i) x)) ↔ (P i z : ℕ) < P i x + 2 := by
    intro z
    rw [Finset.mem_insert, Finset.mem_insert, mem_above, Fin.lt_def]
    constructor
    · rintro (rfl | rfl | h) <;> omega
    · intro h
      by_cases hy : z = x
      · exact Or.inl hy
      · by_cases hy' : z = y
        · exact Or.inr (Or.inl hy')
        · have h₁ : (P i z : ℕ) ≠ P i x := fun h => hy ((P i).injective (Fin.ext h))
          have h₂ : (P i z : ℕ) ≠ P i y := fun h => hy' ((P i).injective (Fin.ext h))
          omega
  have hsw : ∀ z, z ≠ x → z ≠ y → Equiv.swap x y z = z := fun z h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have h₁ := h.prefix_eq P i ((Equiv.swap x y).trans (P i)) (S := above (P i) x)
    (fun z => by rw [mem_above, Fin.lt_def]) (l' := P i x) (fun z => by
      rw [mem_above, Fin.lt_def, Equiv.trans_apply]
      by_cases hz : z = x
      · subst hz; rw [Equiv.swap_apply_left]; omega
      · by_cases hz' : z = y
        · subst hz'; rw [Equiv.swap_apply_right]; omega
        · rw [hsw z hz hz'])
  have h₂ := h.prefix_eq P i ((Equiv.swap x y).trans (P i))
    (S := insert x (insert y (above (P i) x))) hm (l' := P i x + 2) (fun z => by
      rw [hm, Equiv.trans_apply]
      by_cases hz : z = x
      · subst hz; rw [Equiv.swap_apply_left]; omega
      · by_cases hz' : z = y
        · subst hz'; rw [Equiv.swap_apply_right]; omega
        · rw [hsw z hz hz'])
  have hy : y ∉ above (P i) x := by rw [mem_above, Fin.lt_def]; omega
  have hx : x ∉ insert y (above (P i) x) := by
    rw [Finset.mem_insert, mem_above]; simp [hne]
  rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hy, Finset.sum_insert hy,
    h₁] at h₂
  change g (pass P i x y) x + (g (pass P i x y) y + _) = _ at h₂
  unfold loss
  linarith

/-- The set above the upper neighbor after the pass. -/
theorem above_pass_left (P : Profile n m) (i : Fin n) {x y : Fin m}
    (hxy : (P i y : ℕ) = P i x + 1) : above (pass P i x y i) x = insert y (above (P i) x) := by
  ext z
  rw [mem_above, Finset.mem_insert, mem_above, pass_self, pass_self, Equiv.swap_apply_left,
    Fin.lt_def, Fin.lt_def]
  by_cases hz : z = x
  · subst hz; rw [Equiv.swap_apply_left]
    have : z ≠ y := fun h => by subst h; omega
    simp [this]
  · by_cases hz' : z = y
    · subst hz'; rw [Equiv.swap_apply_right]; simp; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hz hz']
      have h₁ : (P i z : ℕ) ≠ P i x := fun h => hz ((P i).injective (Fin.ext h))
      simp only [hz', false_or]
      omega

theorem above_pass_right (P : Profile n m) (i : Fin n) {x y : Fin m}
    (hxy : (P i y : ℕ) = P i x + 1) : above (pass P i x y i) y = above (P i) x := by
  ext z
  rw [mem_above, mem_above, pass_self, pass_self, Equiv.swap_apply_right, Fin.lt_def, Fin.lt_def]
  by_cases hz : z = x
  · subst hz; rw [Equiv.swap_apply_left]; omega
  · by_cases hz' : z = y
    · subst hz'; rw [Equiv.swap_apply_right]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hz hz']

/-- The set above the lower neighbor before the pass. -/
theorem above_next (P : Profile n m) (i : Fin n) {x y : Fin m}
    (hxy : (P i y : ℕ) = P i x + 1) : above (P i) y = insert x (above (P i) x) := by
  ext z
  rw [mem_above, Finset.mem_insert, mem_above, Fin.lt_def, Fin.lt_def]
  by_cases hz : z = x
  · subst hz; simp; omega
  · have h₁ : (P i z : ℕ) ≠ P i x := fun h => hz ((P i).injective (Fin.ext h))
    simp only [hz, false_or]
    omega

/-- The loss sees another ballot only through the names above the first neighbor. -/
theorem OrdinalSP.loss_left (h : OrdinalSP g) (P Q : Profile n m) (i : Fin n) {x y : Fin m}
    (hP : (P i y : ℕ) = P i x + 1) (hQ : (Q i y : ℕ) = Q i x + 1)
    (hx : ∀ j, above (P j) x = above (Q j) x) : loss g P i x y = loss g Q i x y := by
  unfold loss
  rw [h.local P Q hx, h.local (pass P i x y) (pass Q i x y) fun j => ?_]
  by_cases hj : j = i
  · subst hj; rw [above_pass_left P j hP, above_pass_left Q j hQ, hx]
  · rw [pass_of_ne P hj, pass_of_ne Q hj, hx]

theorem OrdinalSP.loss_right (h : OrdinalSP g) (P Q : Profile n m) (i : Fin n) {x y : Fin m}
    (hP : (P i y : ℕ) = P i x + 1) (hQ : (Q i y : ℕ) = Q i x + 1)
    (hi : above (P i) x = above (Q i) x) (hy : ∀ j, j ≠ i → above (P j) y = above (Q j) y) :
    loss g P i x y = loss g Q i x y := by
  rw [h.loss_eq P i hP, h.loss_eq Q i hQ]
  rw [h.local (x := y) P Q fun j => ?_, h.local (x := y) (pass P i x y) (pass Q i x y) fun j => ?_]
  · by_cases hj : j = i
    · subst hj; rw [above_pass_right P j hP, above_pass_right Q j hQ, hi]
    · rw [pass_of_ne P hj, pass_of_ne Q hj, hy j hj]
  · by_cases hj : j = i
    · subst hj; rw [above_next P j hP, above_next Q j hQ, hi]
    · exact hy j hj

end Voting
