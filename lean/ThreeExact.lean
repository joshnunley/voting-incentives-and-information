import ThreeTickets

/-! # The exact strategyproof value for three candidates, given the guide certificate

`Tests P` and `Subdivision P` are the polynomial and box inequalities of the earlier files. Given
them, the value over actual rules and all electorates is `19 / (12 - e / 6)`. -/

noncomputable section
open scoped ENNReal
namespace Voting
namespace Triple
open Three.LP
variable {n : ℕ}

/-- Coefficients that pass every comparison test with a nonnegative bonus are feasible. -/
theorem feasible_of_contest (hn : 0 < n) {U r : ℝ} {G : ℝ → ℝ} (hU : 0 ≤ U)
    (p : Three.Contest n U r G) :
    Feasible n (U / 19) (fun j => G (8 * j / n - 4) / 19) r := by
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hgrid : ∀ j : ℕ, j ≤ n → Three.Grid n (8 * (j:ℝ) / n - 4) := by
    intro j hj
    refine ⟨⟨j, by ring⟩, ⟨n - j, ?_⟩⟩
    rw [Nat.cast_sub hj]
    field_simp; ring
  have hmono : ∀ j, j < n → G (8 * (j:ℝ) / n - 4) ≤ G (8 * ((j + 1 : ℕ) : ℝ) / n - 4) := by
    intro j hj
    refine p.mono _ _ (hgrid j hj.le) (hgrid _ hj) ?_
    have : 8 * (j:ℝ) / n ≤ 8 * ((j + 1 : ℕ) : ℝ) / n := by
      refine div_le_div_of_nonneg_right ?_ hnr.le
      push_cast; linarith
    linarith
  have e₄ : (8 * (n:ℝ) / n - 4) = 4 := by field_simp; norm_num
  refine ⟨fun j k hjk => ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun a b c d f k hs => ?_⟩
  · have : (8 * (k:ℝ) / n - 4) = -(8 * (j:ℝ) / n - 4) := by
      have : (j:ℝ) + k = n := by exact_mod_cast hjk
      field_simp; linarith
    rw [this, p.odd]; ring
  · rw [e₄]
    linarith [p.aggregate.1]
  · rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr (hmono j hj)) (by norm_num)
  · rw [← sub_div]
    have := sub_nonneg.mpr (hmono j hj)
    positivity
  · have hs' : (a:ℝ) + b + c + d + f + k = n := by exact_mod_cast hs
    have ht : ∀ j : ℕ, Three.Ticks n (8 * (j:ℝ) / n) := fun j => ⟨j, by ring⟩
    have h := p.welfare _ _ _ _ _ _ (ht a) (ht b) (ht c) (ht d) (ht f) (ht k) (by
      rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← mul_add, ← mul_add, ← mul_add,
        ← mul_add, ← mul_add, hs', mul_div_cancel_right₀ _ hnr.ne'])
    unfold Three.slack Three.score at h
    unfold Three.LP.welfare q
    have m₁ : ∀ i j l : ℕ, (8 * ((i + j + l : ℕ) : ℝ) / n - 4) =
        8 * (i:ℝ) / n + 8 * (j:ℝ) / n + 8 * (l:ℝ) / n - 4 := fun i j l => by push_cast; ring
    have n₁ : 8 * ((c + d + k : ℕ) : ℝ) / n - 4 =
        -(8 * (a:ℝ) / n + 8 * (b:ℝ) / n + 8 * (f:ℝ) / n - 4) := by
      rw [← hs'] at hnr ⊢; push_cast; field_simp; ring
    have n₂ : 8 * ((f + k + d : ℕ) : ℝ) / n - 4 =
        -(8 * (a:ℝ) / n + 8 * (b:ℝ) / n + 8 * (c:ℝ) / n - 4) := by
      rw [← hs'] at hnr ⊢; push_cast; field_simp; ring
    have n₃ : 8 * ((f + k + b : ℕ) : ℝ) / n - 4 =
        -(8 * (a:ℝ) / n + 8 * (c:ℝ) / n + 8 * (d:ℝ) / n - 4) := by
      rw [← hs'] at hnr ⊢; push_cast; field_simp; ring
    have n₄ : 8 * ((c + d + a : ℕ) : ℝ) / n - 4 =
        8 * (a:ℝ) / n + 8 * (c:ℝ) / n + 8 * (d:ℝ) / n - 4 := by push_cast; ring
    dsimp only at h ⊢
    rw [n₁, n₂, n₃, n₄, m₁ a b f, m₁ a b c]
    generalize G (8 * (a:ℝ) / n + 8 * (b:ℝ) / n + 8 * (f:ℝ) / n - 4) = g₁ at h ⊢
    generalize G (8 * (a:ℝ) / n + 8 * (b:ℝ) / n + 8 * (c:ℝ) / n - 4) = g₂ at h ⊢
    generalize G (8 * (a:ℝ) / n + 8 * (c:ℝ) / n + 8 * (d:ℝ) / n - 4) = g₃ at h ⊢
    generalize G (-(8 * (a:ℝ) / n + 8 * (b:ℝ) / n + 8 * (f:ℝ) / n - 4)) = g₄ at h ⊢
    generalize G (-(8 * (a:ℝ) / n + 8 * (b:ℝ) / n + 8 * (c:ℝ) / n - 4)) = g₅ at h ⊢
    generalize G (-(8 * (a:ℝ) / n + 8 * (c:ℝ) / n + 8 * (d:ℝ) / n - 4)) = g₆ at h ⊢
    have h' := mul_nonneg h (show (0:ℝ) ≤ n / (19 * 8) by positivity)
    refine h'.trans (le_of_eq ?_)
    push_cast
    field_simp

/-- A fraction secured for every electorate size is secured by one truthful rule. -/
theorem meets_of_achieves {r : ℝ} (hr : 0 < r) (h : ∀ n, 0 < n → Achieves n r) :
    ∃ f : Rule 3, f.Valid ∧ Truthful f (unitRange 3) ∧ Meets f (unitRange 3) (1 / r) := by
  classical
  let f : Rule 3 := fun n => if hn : 0 < n then (h n hn).choose else fun _ => Pi.single 0 1
  have hf : ∀ n (hn : 0 < n), f n = (h n hn).choose := fun n hn => dif_pos hn
  have hf₀ : f 0 = fun _ => Pi.single 0 1 := dif_neg (lt_irrefl 0)
  have hv : f.Valid := by
    intro n P
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hf₀]
      refine ⟨fun a => ?_, by simp⟩
      by_cases ha : a = 0
      · subst ha; simp
      · simp [ha]
    · rw [hf n hn]; exact (h n hn).choose_spec.1 P
  refine ⟨f, hv, ?_, ?_⟩
  · intro n P i p u hu hc
    have hn : 0 < n := i.pos
    have ho : OrdinalSP (f n) := by rw [hf n hn]; exact (h n hn).choose_spec.2.1
    obtain ⟨hy₀, hy₁, hm⟩ := middle hu hc
    set y := u ((P i).symm 1)
    -- the utility is a mixture of the two prefixes
    have hu' : ∀ x, u x = (1 - y) * (if (P i x : ℕ) < 1 then 1 else 0) +
        y * (if (P i x : ℕ) < 2 then 1 else 0) := by
      intro x
      rw [hm x]
      generalize P i x = j
      fin_cases j <;> simp
    have e : ∀ q : Fin 3 → ℝ, ∑ x, q x * u x =
        (1 - y) * ∑ x with (P i x : ℕ) < 1, q x + y * ∑ x with (P i x : ℕ) < 2, q x := by
      intro q
      rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hu' x]
      split_ifs <;> ring
    rw [e, e]
    exact add_le_add (mul_le_mul_of_nonneg_left (ho P i p 1) (sub_nonneg.mpr hy₁))
      (mul_le_mul_of_nonneg_left (ho P i p 2) hy₀)
  · intro n hn P u hu a
    have := (h n hn).choose_spec.2.2 P u hu a
    rw [← hf n hn] at this
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hr]
    linarith

/-- **Theorem 17, the strategyproof value.** Given the guide certificate, the value is the
constant of the appendix, for actual rules and all electorates. -/
theorem truthful_value {P : ℝ → ℝ} (p : Three.Bellman.Tests P) (g : Three.Bellman.Subdivision P) :
    ∃ e, Three.Bellman.Zero e ∧ (∀ d, Three.Bellman.Zero d → d = e) ∧
      (1.5833366626955 < 19 / (12 - e / 6) ∧ 19 / (12 - e / 6) < 1.5833366627000) ∧
      optimalIn (fun f : Rule 3 => Truthful f (unitRange 3)) (unitRange 3) =
        ENNReal.ofReal (19 / (12 - e / 6)) := by
  obtain ⟨e, he, hu, hb, hR, _, hc, hall, _⟩ := Three.Bellman.paper p g
  have ho := (Three.Bellman.distortion_inverse he.1)
  have hd : 1 / Three.opt e = Three.Bellman.distortion e := by rw [one_div]; exact ho.2
  refine ⟨e, he, hu, hb, le_antisymm ?_ ?_⟩
  · obtain ⟨f, hv, ht, hm⟩ := meets_of_achieves ho.1 fun n hn =>
      (finite_program hn).mpr ⟨_, _, feasible_of_contest hn hR.bonus (hc n)⟩
    rw [hd] at hm
    refine (iInf₂_le f ⟨hv, ht⟩).trans ((distortion_le_iff hv ?_).mpr hm)
    exact lt_trans (by norm_num) hb.1
  · refine le_iInf₂ fun f hf => le_distortion hf.1 fun c hc h => ?_
    have h₁ := hall (1 / c) fun n hn => (achieves_of_meets hf.1 hf.2 hc h hn).relabeled hn
    change Three.Bellman.distortion e ≤ c
    rw [← hd]
    rw [div_le_iff₀ hc] at h₁
    rw [div_le_iff₀ ho.1]
    linarith

end Triple
end Voting

#print axioms Voting.Triple.truthful_value
