import ThreeProgram

/-! # Replicating an electorate -/

noncomputable section
namespace Voting
namespace Triple
open Three.LP
variable {n : ℕ} {r α : ℝ} {g : ℕ → ℝ}

/-- Coefficients for `k n` voters restrict to coefficients for `n` voters. -/
theorem feasible_restrict {k : ℕ} (hk : 0 < k) (hn : 0 < n) (p : Feasible (k * n) α g r) :
    Feasible n α (fun j => g (k * j)) r := by
  have hkr : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hle : ∀ j, j < n → k * (j + 1) ≤ k * n := fun j hj => Nat.mul_le_mul_left k hj
  refine ⟨fun i j h => p.odd _ _ (by rw [← mul_add, h]), p.bottom,
    fun j hj => sub_nonneg.mpr (feasible_mono p (Nat.mul_le_mul_left k (by omega)) (hle j hj)),
    fun j hj => ?_, fun a b c d f e hs => ?_⟩
  · -- sum `k` steps of the larger grid
    have key : ∀ i, i ≤ k → g (k * j) ≤ α * i / (k * n : ℕ) + g (k * j + i) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h₀ : k * (j + 1) = k * j + k := by ring
        have h₁ := p.top_step (j := k * j + i) (by have := hle j hj; omega)
        have h₂ : α * (i + 1 : ℕ) / (k * n : ℕ) = α * i / (k * n : ℕ) + α / (k * n : ℕ) := by
          push_cast; ring
        rw [h₂]
        have h₃ := ih (by omega)
        rw [← add_assoc]; linarith
    have h := key k le_rfl
    rw [show k * j + k = k * (j + 1) by ring] at h
    have e : α * k / (k * n : ℕ) = α / n := by push_cast; field_simp
    rw [e] at h
    have h' := mul_le_mul_of_nonneg_left h hnr.le
    rw [mul_add, mul_div_cancel₀ _ hnr.ne'] at h'
    linarith
  · have h := p.compare (k * a) (k * b) (k * c) (k * d) (k * f) (k * e) (by rw [← hs]; ring)
    unfold Three.LP.welfare q at h ⊢
    simp only [← mul_add] at h ⊢
    have e₁ : ∀ t : ℕ, α * ((k * t : ℕ) : ℝ) / ((k * n : ℕ) : ℝ) = α * t / n := fun t => by
      push_cast; field_simp
    simp only [e₁] at h
    simp only [Nat.cast_mul k] at h
    refine nonneg_of_mul_nonneg_right (a := (k:ℝ)) ?_ hkr
    refine h.trans (le_of_eq ?_)
    ring

/-- **Replication.** Whatever is secured for `k n` voters is secured for `n` voters. -/
theorem achieves_replicate {k : ℕ} (hk : 0 < k) (hn : 0 < n) (h : Achieves (k * n) r) :
    Achieves n r := by
  obtain ⟨α, g, p⟩ := (finite_program (Nat.mul_pos hk hn)).mp h
  exact (finite_program hn).mpr ⟨_, _, feasible_restrict hk hn p⟩

end Triple
end Voting

#print axioms Voting.Triple.achieves_replicate
