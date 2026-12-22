import ThreeCounts
import GridLP

/-! # Three candidates: a strategyproof rule for a fixed electorate passes the finite tests -/

noncomputable section
namespace Voting
namespace Triple
variable {n : ℕ} {g : Profile n 3 → Fin 3 → ℝ} {r : ℝ}

/-- The rule for `n` voters always obtains the fraction `r` of the best welfare. -/
def Secures (g : Profile n 3 → Fin 3 → ℝ) (r : ℝ) : Prop :=
  ∀ P u, Admissible (unitRange 3) P u → ∀ a, r * welfare u a ≤ expected (g P) u

theorem secures_iff (hn : 0 < n) (hg : ∀ P, Lottery (g P)) : Secures g r ↔ ∀ P a,
    r * ((first P a : ℝ) + second P a) ≤ ∑ x, g P x * first P x + g P a * second P a := by
  rcases le_or_gt r 0 with hr | hr
  · refine iff_of_true (fun P u hu a => ?_) fun P a => ?_
    · exact (mul_nonpos_of_nonpos_of_nonneg hr (welfare_nonneg hu a)).trans
        (expected_nonneg hu (hg P).1)
    · refine (mul_nonpos_of_nonpos_of_nonneg hr (by positivity)).trans ?_
      have := (hg P).1
      exact add_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (this x) (Nat.cast_nonneg _))
        (mul_nonneg (this a) (Nat.cast_nonneg _))
  · refine forall_congr' fun P => ?_
    have h := tests_iff hn P (hg P) (c := 1 / r) (by positivity)
    have e : ∀ v w : ℝ, v ≤ 1 / r * w ↔ r * v ≤ w := fun v w => by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
    simp only [e] at h
    exact h

/-- The favorite cannot gain from a changed report. -/
theorem favorite_le (h : OrdinalSP g) (P : Profile n 3) (i : Fin n) (p : Ballot 3) {x : Fin 3}
    (hx : P i x = 0) : g (Function.update P i p) x ≤ g P x := by
  have h₁ := h P i p 1
  have : (Finset.univ.filter fun y => (P i y : ℕ) < 1) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hy
      exact (P i).injective (by rw [hx]; exact Fin.ext (by simpa using hy))
    · rintro rfl; rw [hx]; decide
  rwa [this, Finset.sum_singleton, Finset.sum_singleton] at h₁

/-- The last name cannot lose from a changed report. -/
theorem last_le (h : OrdinalSP g) (hg : ∀ P, Lottery (g P)) (P : Profile n 3) (i : Fin n)
    (p : Ballot 3) {x : Fin 3} (hx : P i x = 2) : g P x ≤ g (Function.update P i p) x := by
  have h₁ := h P i p 2
  have : (Finset.univ.filter fun y => (P i y : ℕ) < 2) = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    have hy := (P i y).isLt
    constructor
    · rintro h rfl; rw [hx] at h; exact absurd h (by decide)
    · intro hne
      have : P i y ≠ 2 := fun e => hne ((P i).injective (e.trans hx.symm))
      have : (P i y : ℕ) ≠ 2 := fun e => this (Fin.ext e)
      omega
  rw [this] at h₁
  have h₂ := Finset.add_sum_erase _ (g P) (Finset.mem_univ x)
  have h₃ := Finset.add_sum_erase _ (g (Function.update P i p)) (Finset.mem_univ x)
  rw [(hg _).2] at h₂ h₃
  linarith

theorem exists_ballot {P : Profile n 3} {y x : Fin 3} (h : 0 < both P y x) :
    ∃ i, P i y = 0 ∧ P i x = 1 := by
  by_contra hcon
  push Not at hcon
  have : both P y x = 0 := Finset.sum_eq_zero fun i _ => if_neg fun h => hcon i h.1 h.2
  omega

/-- The third name on a ballot. -/
theorem third (p : Ballot 3) (x y z : Fin 3) (_ : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₀ : p x = 0) (h₁ : p y = 1) : p z = 2 := by
  have h₂ : p z ≠ 0 := fun h => hxz (p.injective (h₀.trans h.symm))
  have h₃ : p z ≠ 1 := fun h => hyz (p.injective (h₁.trans h.symm))
  omega

/-- **A strategyproof rule gives one table that passes every test** after averaging over names
and voters. Entries are scaled by nineteen, as in the earlier files. -/
theorem exists_orbit (hn : 0 < n) (hg : ∀ P, Lottery (g P)) (h : OrdinalSP g)
    (hs : Symmetrical g) (hr : Secures g r) :
    ∃ T : Three.Table, Nonempty (Three.Orbit n r fun _ : Unit => T) ∧
      (∀ j, j < n → T j (n - j) 0 ≤ T (j + 1) (n - (j + 1)) 0) ∧
      ∀ (P : Profile n 3) (x y z : Fin 3), x ≠ y → x ≠ z → y ≠ z →
        T (first P x) (both P y x) (both P z x) = 19 * g P x := by
  obtain ⟨F, hF⟩ := exists_table h hs
  have ht := (secures_iff hn hg).mp hr
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  -- the three probabilities on a profile with given counts
  have hval : ∀ {a b c d f k : ℕ} (e : a + b + c + d + f + k = n),
      g (made a b c d f k e) 0 = F (a + b) c f ∧ g (made a b c d f k e) 1 = F (c + d) a k ∧
        g (made a b c d f k e) 2 = F (f + k) b d := by
    intro a b c d f k e
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := made_both e
    refine ⟨?_, ?_, ?_⟩
    · rw [hF _ 0 1 2 h01 h02 h12, first_both _ h01 h02 h12, h₁, h₂, h₃, h₅]
    · rw [hF _ 1 0 2 h01.symm h12 h02, first_both _ h01.symm h12 h02, h₁, h₃, h₄, h₆]
    · rw [hF _ 2 0 1 h02.symm h12.symm h01, first_both _ h02.symm h12.symm h01, h₂, h₄, h₅, h₆]
  have hupper : ∀ j, j < n → F j (n - j) 0 ≤ F (j + 1) (n - (j + 1)) 0 := by
    intro j hj
    have e : (j + 1) + 0 + (n - (j + 1)) + 0 + 0 + 0 = n := by omega
    set P := made (j + 1) 0 (n - (j + 1)) 0 0 0 e with hP
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := made_both e
    rw [← hP] at h₁ h₂ h₃ h₄ h₅ h₆
    obtain ⟨i, hi₀, hi₁⟩ := exists_ballot (P := P) (y := 0) (x := 1) (by omega)
    have hi₂ := third (P i) 0 1 2 h01 h02 h12 hi₀ hi₁
    have h₇ := favorite_le h P i (Equiv.swap 0 1) hi₀
    have hv := (hval e).1
    rw [← hP] at hv
    have u₁ := both_update P i (Equiv.swap 0 1) 0 1
    have u₂ := both_update P i (Equiv.swap 0 1) 0 2
    have u₃ := both_update P i (Equiv.swap 0 1) 1 0
    have u₅ := both_update P i (Equiv.swap 0 1) 2 0
    rw [hi₀, hi₁, if_pos (by decide), if_neg (by decide)] at u₁
    rw [hi₀, hi₂, if_neg (by decide), if_neg (by decide)] at u₂
    rw [hi₀, hi₁, if_neg (by decide), if_pos (by decide)] at u₃
    rw [hi₀, hi₂, if_neg (by decide), if_neg (by decide)] at u₅
    rw [hF _ 0 1 2 h01 h02 h12, first_both _ h01 h02 h12, hv,
      show both (Function.update P i (Equiv.swap 0 1)) 0 1 +
        both (Function.update P i (Equiv.swap 0 1)) 0 2 = j by omega,
      show both (Function.update P i (Equiv.swap 0 1)) 1 0 = n - j by omega,
      show both (Function.update P i (Equiv.swap 0 1)) 2 0 = 0 by omega] at h₇
    simpa using h₇
  have hraise : ∀ j, j < n → F 0 0 j ≤ F 0 0 (j + 1) := by
    intro j hj
    have e : 0 + 0 + 0 + (n - (j + 1)) + j + 1 = n := by omega
    set P := made 0 0 0 (n - (j + 1)) j 1 e with hP
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := made_both e
    rw [← hP] at h₁ h₂ h₃ h₄ h₅ h₆
    obtain ⟨i, hi₂, hi₁⟩ := exists_ballot (P := P) (y := 2) (x := 1) (by omega)
    have hi₀ := third (P i) 2 1 0 h12.symm h02.symm h01.symm hi₂ hi₁
    have h₇ := last_le h hg P i (finRotate 3) hi₀
    have hv := (hval e).1
    rw [← hP] at hv
    have u₁ := both_update P i (finRotate 3) 0 1
    have u₂ := both_update P i (finRotate 3) 0 2
    have u₃ := both_update P i (finRotate 3) 1 0
    have u₅ := both_update P i (finRotate 3) 2 0
    rw [hi₀, hi₁, if_neg (by decide), if_neg (by decide)] at u₁
    rw [hi₀, hi₂, if_neg (by decide), if_neg (by decide)] at u₂
    rw [hi₀, hi₁, if_neg (by decide), if_neg (by decide)] at u₃
    rw [hi₀, hi₂, if_neg (by decide), if_pos (by decide)] at u₅
    rw [hF (Function.update P i _) 0 1 2 h01 h02 h12, first_both _ h01 h02 h12, hv,
      show both (Function.update P i (finRotate 3)) 0 1 +
        both (Function.update P i (finRotate 3)) 0 2 = 0 by omega,
      show both (Function.update P i (finRotate 3)) 1 0 = 0 by omega,
      show both (Function.update P i (finRotate 3)) 2 0 = j + 1 by omega] at h₇
    simpa using h₇
  refine ⟨fun t c f => 19 * F t c f, ⟨⟨fun a b c d f k e => ⟨1, 1, fun _ => ?_, fun _ => ?_⟩,
    fun t c f htcf => ⟨1, fun _ => ?_⟩, fun _ => ?_, fun _ => ?_, fun _ j k hjk hk => ?_⟩⟩,
    fun j hj => mul_le_mul_of_nonneg_left (hupper j hj) (by norm_num),
    fun P x y z hxy hxz hyz => by rw [hF P x y z hxy hxz hyz]⟩
  · obtain ⟨v₀, v₁, v₂⟩ := hval e
    have := (hg (made a b c d f k e)).2
    rw [Fin.sum_univ_three, v₀, v₁, v₂] at this
    linarith
  · obtain ⟨v₀, v₁, v₂⟩ := hval e
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := made_both e
    have := ht (made a b c d f k e) 0
    rw [Fin.sum_univ_three, v₀, v₁, v₂, first_both _ h01 h02 h12, first_both _ h01.symm h12 h02,
      first_both _ h02.symm h12.symm h01, second_both _ h01 h02 h12, h₁, h₂, h₃, h₄, h₅, h₆] at this
    push_cast at this ⊢
    linarith
  · have e : t + 0 + c + (n - (t + c + f)) + f + 0 = n := by omega
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := made_both e
    have e₁ := hF (made _ _ _ _ _ _ e) 0 1 2 h01 h02 h12
    rw [hF (made _ _ _ _ _ _ e) 0 2 1 h02 h01 h12.symm, first_both _ h01 h02 h12, h₁, h₂, h₃, h₅,
      add_zero] at e₁
    rw [e₁]
  · have e : 0 + 0 + 0 + n + 0 + 0 = n := by omega
    have := (hg (made _ _ _ _ _ _ e)).1 0
    rw [(hval e).1] at this
    linarith [this]
  · have : ∀ j, j ≤ n → F 0 n 0 ≤ F j (n - j) 0 := by
      intro j
      induction j with
      | zero => intro _; exact le_rfl
      | succ j ih => intro hj; exact (ih (by omega)).trans (hupper j (by omega))
    have := this n le_rfl
    rw [Nat.sub_self] at this
    linarith
  · have : F 0 0 j ≤ F 0 0 k := by
      induction k, hjk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hjk ih => exact (ih (by omega)).trans (hraise k (by omega))
    linarith

end Triple
end Voting

#print axioms Voting.Triple.exists_orbit
