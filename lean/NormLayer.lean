import SymNorm

/-! # A norm is at most the layered sum of its prefixes

A consistent utility vector is a sum of prefix indicators, one for each drop in utility. The
triangle inequality compares its norm with the total utility and the utility of the favorite. -/

noncomputable section
namespace Voting
namespace SymNorm
variable {m : ℕ} (N : SymNorm m)

/-- The norm of a prefix is at most proportional to its length. -/
theorem ratio_step {j : ℕ} (hj : j + 1 ≤ m) :
    j * N.prefixNorm (j + 1) ≤ (j + 1) * N.prefixNorm j := by
  classical
  set S := Finset.univ.filter fun i : Fin m => (i:ℕ) < j + 1 with hS
  have hc : S.card = j + 1 := by rw [hS, Fin.card_filter_val_lt, min_eq_right hj]
  have key : ∀ T : Finset (Fin m), N.N (∑ i ∈ T, ones (S.erase i)) ≤ ∑ i ∈ T, N.N (ones (S.erase i)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [N.zero]
    | insert i T hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (N.add_le _ _).trans (add_le_add le_rfl ih)
  have h₁ : ∑ i ∈ S, ones (S.erase i) = (j : ℝ) • ones S := by
    ext a
    simp only [Finset.sum_apply, ones, Finset.mem_erase, Pi.smul_apply, smul_eq_mul]
    by_cases ha : a ∈ S
    · simp only [ha, and_true, if_true, mul_one]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : S.filter (fun i => a ≠ i) = S.erase a := by
        ext i; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]
      rw [this, Finset.card_erase_of_mem ha, hc, Nat.add_sub_cancel]
    · simp [ha]
  have h₂ := key S
  rw [h₁, N.smul, abs_of_nonneg (Nat.cast_nonneg j), N.norm_ones, hc] at h₂
  refine h₂.trans (le_of_eq ?_)
  have h₃ : ∀ i ∈ S, N.N (ones (S.erase i)) = N.prefixNorm j := fun i hi => by
    rw [N.norm_ones, Finset.card_erase_of_mem hi, hc, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl h₃, Finset.sum_const, hc, nsmul_eq_mul]
  push_cast; ring

theorem ratio_antitone {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m) :
    N.prefixNorm j / j ≤ N.prefixNorm i / i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    refine le_trans ?_ (ih (by omega))
    have h₁ : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    rw [div_le_div_iff₀ (by positivity) h₁]
    have := N.ratio_step hj
    push_cast
    linarith

/-- The affine bound through the prefix of length `K`. -/
theorem prefix_affine [NeZero m] {K j : ℕ} (hK : 1 ≤ K) (hj : 1 ≤ j) (hjm : j ≤ m) :
    N.prefixNorm j ≤ N.prefixNorm K + N.prefixNorm K / K * j := by
  have hp := N.prefixNorm_pos hK
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  rcases le_total j K with h | h
  · have := (scales fun _ : Unit => N).mono' () hj h
    have h₂ : 0 ≤ N.prefixNorm K / K * j := by positivity
    linarith
  · have := N.ratio_antitone hK h hjm
    rw [div_le_iff₀ hj'] at this
    linarith

/-- Utility read along the ballot, zero beyond the last rank. -/
def ladder (p : Ballot m) (u : Util m) (j : ℕ) : ℝ := if h : j < m then u (p.symm ⟨j, h⟩) else 0

theorem ladder_apply (p : Ballot m) (u : Util m) (a : Fin m) : ladder p u (p a) = u a := by
  simp [ladder]

theorem ladder_antitone {p : Ballot m} {u : Util m} (hu : Consistent p u) (j : ℕ) :
    ladder p u (j + 1) ≤ ladder p u j := by
  unfold ladder
  split_ifs with h₁ h₂ h₂
  · exact hu.2 _ _ (by simp)
  · omega
  · exact hu.1 _
  · exact le_rfl

/-- **Layers.** The norm is at most the sum of the drops times the prefix norms. -/
theorem le_layers {p : Ballot m} {u : Util m} (hu : Consistent p u) :
    N.N u ≤ ∑ j ∈ Finset.range m,
      (ladder p u j - ladder p u (j + 1)) * N.prefixNorm (j + 1) := by
  classical
  let S : ℕ → Finset (Fin m) := fun j => Finset.univ.filter fun a => (p a : ℕ) < j + 1
  have hc : ∀ j < m, (S j).card = j + 1 := fun j hj => by
    have : S j = (Finset.univ.filter fun i : Fin m => (i:ℕ) < j + 1).map p.symm.toEmbedding := by
      ext a; simp [S, Finset.mem_map_equiv]
    rw [this, Finset.card_map, Fin.card_filter_val_lt, min_eq_right hj]
  have key : ∀ t : ℕ, N.N (∑ j ∈ Finset.range t, (ladder p u j - ladder p u (j + 1)) • ones (S j)) ≤
      ∑ j ∈ Finset.range t, (ladder p u j - ladder p u (j + 1)) * N.N (ones (S j)) := by
    intro t
    induction t with
    | zero => simp [N.zero]
    | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine (N.add_le _ _).trans (add_le_add ih (le_of_eq ?_))
      rw [N.smul, abs_of_nonneg (sub_nonneg.mpr (ladder_antitone hu t))]
  have h₁ : u = ∑ j ∈ Finset.range m, (ladder p u j - ladder p u (j + 1)) • ones (S j) := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ones, S, Finset.mem_filter,
      Finset.mem_univ, true_and, mul_ite, mul_one, mul_zero]
    have h₂ : ∀ t, (p a : ℕ) ≤ t → ∑ j ∈ Finset.range t,
        (if (p a : ℕ) < j + 1 then ladder p u j - ladder p u (j + 1) else 0) =
          ladder p u (p a) - ladder p u t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        rw [sub_self]
        exact Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.mp hj; omega)
      | succ t ht ih => rw [Finset.sum_range_succ, ih, if_pos (by omega)]; ring
    rw [h₂ m (p a).isLt.le, ladder_apply]
    simp [ladder]
  calc N.N u = N.N (∑ j ∈ Finset.range m, (ladder p u j - ladder p u (j + 1)) • ones (S j)) :=
        congrArg N.N h₁
    _ ≤ _ := key m
    _ = _ := Finset.sum_congr rfl fun j hj => by
        rw [N.norm_ones, hc j (Finset.mem_range.mp hj)]

theorem sum_ladder (p : Ballot m) (u : Util m) : ∑ j ∈ Finset.range m, ladder p u j = ∑ a, u a := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => ladder p u j) m,
    ← Equiv.sum_comp p (fun j : Fin m => ladder p u j)]
  exact Finset.sum_congr rfl fun a _ => ladder_apply p u a

theorem sum_drops (v : ℕ → ℝ) (t : ℕ) : ∑ j ∈ Finset.range t, (v j - v (j + 1)) * ((j:ℝ) + 1) =
    ∑ j ∈ Finset.range t, v j - t * v t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring

/-- **The baseline.** The norm is at most the ratio at `K` times the total utility with `K` extra
copies of the favorite. -/
theorem baseline [NeZero m] {K : ℕ} (hK : 1 ≤ K) {p : Ballot m} {u : Util m}
    (hu : Consistent p u) :
    N.N u ≤ N.prefixNorm K / K * (K * u (p.symm 0) + ∑ a, u a) := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h₁ : ∑ j ∈ Finset.range m, (ladder p u j - ladder p u (j + 1)) * N.prefixNorm (j + 1) ≤
      ∑ j ∈ Finset.range m, ((ladder p u j - ladder p u (j + 1)) * N.prefixNorm K +
        N.prefixNorm K / K * ((ladder p u j - ladder p u (j + 1)) * ((j:ℝ) + 1))) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have h₂ := N.prefix_affine hK (Nat.succ_pos j) (Finset.mem_range.mp hj)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (ladder_antitone hu j))
    push_cast at h₃
    refine h₃.trans (le_of_eq (by ring))
  refine (N.le_layers hu).trans (h₁.trans (le_of_eq ?_))
  have h₀ : ladder p u 0 = u (p.symm 0) := by
    simp only [ladder, NeZero.pos m, dif_pos]; rfl
  have hm : ladder p u m = 0 := by simp [ladder]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub', ← Finset.mul_sum,
    sum_drops, sum_ladder, h₀, hm]
  field_simp
  ring

end SymNorm
end Voting
