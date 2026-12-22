import Mathlib

/-! # Finite minimax for convex tests on a simplex -/

noncomputable section
namespace Voting

/-- If every weighted average of finitely many convex tests can be met at some
point of the simplex, one point meets all the tests. -/
theorem minimax_simplex {C T : Type*} [Fintype C] [Nonempty C] [Fintype T] [Nonempty T]
    (G : T → (C → ℝ) → ℝ) (hconv : ∀ t, ConvexOn ℝ (stdSimplex ℝ C) (G t))
    (hcont : ∀ t, Continuous (G t)) (B : ℝ)
    (h : ∀ q ∈ stdSimplex ℝ T, ∃ x ∈ stdSimplex ℝ C, ∑ t, q t * G t x ≤ B) :
    ∃ x ∈ stdSimplex ℝ C, ∀ t, G t x ≤ B := by
  classical
  have ne₁ : (stdSimplex ℝ C).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary C)⟩
  have ne₂ : (stdSimplex ℝ T).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary T)⟩
  obtain ⟨a, ha, b, hb, hs⟩ := Sion.exists_isSaddlePointOn (X := stdSimplex ℝ C)
    (Y := stdSimplex ℝ T) (f := fun x q => ∑ t, q t * G t x) ne₁ (convex_stdSimplex ℝ C)
    (isCompact_stdSimplex ℝ C)
    (fun q _ => (continuous_finsetSum _ fun t _ =>
      continuous_const.mul (hcont t)).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun q hq => by
      refine ConvexOn.quasiconvexOn ⟨convex_stdSimplex ℝ C, ?_⟩
      intro x hx y hy r s hr hs hrs
      have := Finset.sum_le_sum (s := Finset.univ) fun t _ =>
        mul_le_mul_of_nonneg_left ((hconv t).2 hx hy hr hs hrs) (hq.1 t)
      refine this.trans (le_of_eq ?_)
      simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun t _ => by ring)
    (convex_stdSimplex ℝ T) ne₂ (isCompact_stdSimplex ℝ T)
    (fun x _ => (continuous_finsetSum _ fun t _ =>
      (continuous_apply t).mul continuous_const).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ => by
      refine ConcaveOn.quasiconcaveOn ⟨convex_stdSimplex ℝ T, ?_⟩
      intro p _ q _ r s _ _ _
      refine le_of_eq ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun t _ => by ring)
  refine ⟨a, ha, fun t => ?_⟩
  obtain ⟨x, hx, hB⟩ := h b hb
  have := (hs x hx (Pi.single t 1) (single_mem_stdSimplex ℝ t)).trans hB
  simpa [Pi.single_apply] using this

theorem posPart_convex {a b s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    max (s * a + t * b) 0 ≤ s * max a 0 + t * max b 0 :=
  max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht))
    (add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg ht (le_max_right _ _)))

/-- **One-ballot bounds give one measure.** `A i a` is the set of candidates
weakly above `a` on ballot `i`, and `k i l a` bounds the utility at stake. If the
weighted shortfall on each ballot is at most `V i` when the measure copies the
weights, some measure of mass `L` keeps every total shortfall below
`(∑ V i) / L`. This is the minimax step of Lemma 4. -/
theorem response {I C Λ : Type*} [Fintype I] [Fintype C] [Nonempty C] [Fintype Λ] [Nonempty Λ]
    (A : I → C → Finset C) (k : I → Λ → C → ℝ) (hk : ∀ i l a, 0 ≤ k i l a) (d : Λ → ℝ)
    {L : ℝ} (hL : 0 < L) (V : I → ℝ)
    (h : ∀ q : C → Λ → ℝ, (∀ a l, 0 ≤ q a l) → ∑ a, ∑ l, q a l = L → ∀ i,
      ∑ a, ∑ l, q a l * (k i l a * max (d l - ∑ b ∈ A i a, ∑ l', q b l') 0) ≤ V i) :
    ∃ y : C → ℝ, (∀ a, 0 ≤ y a) ∧ ∑ a, y a = L ∧
      ∀ a l, ∑ i, k i l a * max (d l - ∑ b ∈ A i a, y b) 0 ≤ (∑ i, V i) / L := by
  classical
  let G : C × Λ → (C → ℝ) → ℝ := fun t x =>
    ∑ i, k i t.2 t.1 * max (d t.2 - ∑ b ∈ A i t.1, L * x b) 0
  obtain ⟨x, hx, hB⟩ := minimax_simplex G (fun t => ⟨convex_stdSimplex ℝ C, by
      intro x _ y _ r s hr hs hrs
      simp only [G, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have he : d t.2 - ∑ b ∈ A i t.1, L * (r • x + s • y) b =
          r * (d t.2 - ∑ b ∈ A i t.1, L * x b) + s * (d t.2 - ∑ b ∈ A i t.1, L * y b) := by
        have h₁ : ∑ b ∈ A i t.1, L * (r • x + s • y) b =
            r * ∑ b ∈ A i t.1, L * x b + s * ∑ b ∈ A i t.1, L * y b := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ => by simp; ring
        rw [h₁]
        linear_combination (-(d t.2)) * hrs
      rw [he]
      refine (mul_le_mul_of_nonneg_left (posPart_convex hr hs) (hk i t.2 t.1)).trans
        (le_of_eq (by ring))⟩)
    (fun t => by
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      refine Continuous.max (continuous_const.sub ?_) continuous_const
      exact continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_apply b))
    ((∑ i, V i) / L) (by
      intro q hq
      let y : C → ℝ := fun a => ∑ l, q (a, l)
      have hy : ∑ a, y a = 1 := by rw [← hq.2, Fintype.sum_prod_type]
      refine ⟨y, ⟨fun a => Finset.sum_nonneg fun l _ => hq.1 _, hy⟩, ?_⟩
      have h' := fun i => h (fun a l => L * q (a, l)) (fun a l => mul_nonneg hL.le (hq.1 _)) (by
        simp only [← Finset.mul_sum]
        change L * ∑ a, y a = L
        rw [hy, mul_one]) i
      rw [le_div_iff₀ hL]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => h' i)
      rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [G, y, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
  refine ⟨fun a => L * x a, fun a => mul_nonneg hL.le (hx.1 a), ?_, fun a l => hB (a, l)⟩
  rw [← Finset.mul_sum, hx.2, mul_one]

end Voting
#print axioms Voting.minimax_simplex
#print axioms Voting.response
