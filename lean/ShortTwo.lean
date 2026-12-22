import ShortTest
import TableBound

/-! # Tests with two types of ballots and three kinds of names

One name is tested. The other names are auxiliary or main names. A share `α` of the voters cast
the first type of ballot and the others cast the second type. -/

noncomputable section
namespace Voting
variable {m : ℕ}

theorem sum_three {κ : Fin m → Fin 3} {a : Fin m} (ha : ∀ x, κ x = 0 ↔ x = a) (F : Fin m → ℝ)
    (w : Fin 3 → ℝ) : ∑ x, F x * w (κ x) =
      F a * w 0 + (∑ x with κ x = 1, F x) * w 1 + (∑ x with κ x = 2, F x) * w 2 := by
  classical
  have h₁ : ∀ k, ∑ x with κ x = k, F x * w (κ x) = (∑ x with κ x = k, F x) * w k := fun k => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [← Finset.sum_fiberwise Finset.univ κ, Fin.sum_univ_three, h₁, h₁, h₁]
  have : (Finset.univ.filter fun x => κ x = 0) = {a} := by ext x; simp [ha]
  rw [this, Finset.sum_singleton]

theorem sum_types {N q : ℕ} (hq : q ≤ N) (x y : ℝ) :
    ∑ i : Fin N, (if (i:ℕ) < q then x else y) = q * x + (N - q) * y := by
  have h₁ : ((Finset.univ.filter fun i : Fin N => ¬ (i:ℕ) < q).card : ℝ) = N - q := by
    have h₂ := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i : Fin N => (i:ℕ) < q
    rw [Fin.card_filter_val_lt, min_eq_right hq, Finset.card_univ, Fintype.card_fin] at h₂
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast h₂
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, h₁,
    Fin.card_filter_val_lt, min_eq_right hq]

theorem sum_filter_le {s : Fin m → ℝ} (hs : Lottery s) (p : Ballot m) (c : Fin m → Prop)
    [DecidablePred c] : ∑ x with c x, s (p x) ≤ 1 := by
  rw [← hs.2, ← Equiv.sum_comp p s]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hs.1 _

/-- **The two-type test.** The tested name is worth `v₁` and `v₂` on the two types. Auxiliary
names are worth at most `f₁` and `f₂` in total, main names at most `e₁` and `e₂`. On the second
type the main names collect at most `B` of the scores. -/
theorem Fair.two {κ : Fin m → Fin 3} {s : Fin m → ℝ} {D : Domain m} {d : ℝ} {L N q : ℕ}
    (h : Fair s (N * L * Fintype.card (Keep κ)) D d) (hs : Lottery s) (hd : 0 ≤ d)
    (hD : Renamable D) (hN : 0 < N) (hL : 0 < L) (hq : q ≤ N) {a : Fin m}
    (ha : ∀ x, κ x = 0 ↔ x = a) {p₁ p₂ : Ballot m} {u₁ u₂ : Util m}
    (hu₁ : u₁ ∈ D ∧ Consistent p₁ u₁) (hu₂ : u₂ ∈ D ∧ Consistent p₂ u₂)
    {M W f₁ f₂ e₁ e₂ B : ℝ} (hM : 0 < M) (hW : 0 < W)
    (hcM : M ≤ (Finset.univ.filter fun x => κ x = 2).card)
    (hcW : W ≤ (Finset.univ.filter fun x => κ x = 1).card)
    (hf₁ : ∑ x with κ x = 1, u₁ x ≤ f₁) (hf₂ : ∑ x with κ x = 1, u₂ x ≤ f₂)
    (he₁ : ∑ x with κ x = 2, u₁ x ≤ e₁) (he₂ : ∑ x with κ x = 2, u₂ x ≤ e₂)
    (hB : ∑ x with κ x = 2, s (p₂ x) ≤ B) {α z : ℝ} (hα : α = q / N)
    (hz : z = α * u₁ a + (1 - α) * u₂ a) :
    z ≤ d * ((α * s (p₁ a) + (1 - α) * s (p₂ a)) * z + (α * f₁ + (1 - α) * f₂) / W +
      (α + (1 - α) * B) * ((α * e₁ + (1 - α) * e₂) / M)) := by
  classical
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hqN : (q:ℝ) ≤ N := by exact_mod_cast hq
  have hα₀ : 0 ≤ α := by rw [hα]; positivity
  have hα₁ : 0 ≤ 1 - α := by rw [hα, sub_nonneg, div_le_one hNr]; exact hqN
  have hqα : (q:ℝ) = N * α := by rw [hα]; field_simp
  have key : ∀ (F : Ballot m → Util m → ℝ), ∑ i : Fin N, F (if (i:ℕ) < q then p₁ else p₂)
      (if (i:ℕ) < q then u₁ else u₂) = N * (α * F p₁ u₁ + (1 - α) * F p₂ u₂) := by
    intro F
    have : ∀ i : Fin N, F (if (i:ℕ) < q then p₁ else p₂) (if (i:ℕ) < q then u₁ else u₂) =
        if (i:ℕ) < q then F p₁ u₁ else F p₂ u₂ := fun i => by split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun i _ => this i, sum_types hq, hqα]
    ring
  have hf₁' : 0 ≤ f₁ := (Finset.sum_nonneg fun x _ => hu₁.2.1 x).trans hf₁
  have hf₂' : 0 ≤ f₂ := (Finset.sum_nonneg fun x _ => hu₂.2.1 x).trans hf₂
  have he₁' : 0 ≤ e₁ := (Finset.sum_nonneg fun x _ => hu₁.2.1 x).trans he₁
  have he₂' : 0 ≤ e₂ := (Finset.sum_nonneg fun x _ => hu₂.2.1 x).trans he₂
  set f := α * f₁ + (1 - α) * f₂ with hf
  set e := α * e₁ + (1 - α) * e₂ with he
  have hf₀ : 0 ≤ f := by positivity
  have he₀ : 0 ≤ e := by positivity
  let w : Fin 3 → ℝ := ![N * z, N * f / W, N * e / M]
  have h₁ := h.test hs.1 hd hD hN hL (a := a) (fun x hx => (ha x).mp (hx.trans ((ha a).mpr rfl)))
    (fun i => if (i:ℕ) < q then p₁ else p₂) (fun i => if (i:ℕ) < q then u₁ else u₂)
    (fun i => by split_ifs; exacts [hu₁, hu₂]) w (by
      have hthree : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      intro x
      have hc : ∀ k, ∑ y with κ y = k, ∑ i : Fin N, (if (i:ℕ) < q then u₁ else u₂) y =
          N * (α * ∑ y with κ y = k, u₁ y + (1 - α) * ∑ y with κ y = k, u₂ y) := fun k => by
        rw [Finset.sum_comm]
        exact key fun _ u => ∑ y with κ y = k, u y
      rw [hc]
      rcases hthree (κ x) with hx | hx | hx <;> rw [hx]
      · have : (Finset.univ.filter fun x => κ x = 0) = {a} := by ext x; simp [ha]
        rw [this, Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton, ← hz]
        simp [w]
      · refine le_trans (b := N * f) (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hf₁ hα₀) (mul_le_mul_of_nonneg_left hf₂ hα₁)) hNr.le) ?_
        change _ ≤ _ * (N * f / W)
        rw [mul_div_assoc', le_div_iff₀ hW, mul_comm]
        gcongr
      · refine le_trans (b := N * e) (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left he₁ hα₀) (mul_le_mul_of_nonneg_left he₂ hα₁)) hNr.le) ?_
        change _ ≤ _ * (N * e / M)
        rw [mul_div_assoc', le_div_iff₀ hM, mul_comm]
        gcongr)
  rw [sum_three ha, key fun _ u => u a, key fun p _ => s (p a), ← hz, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ.filter fun x => κ x = 2), key fun p _ => ∑ y with κ y = 1, s (p y),
    key fun p _ => ∑ y with κ y = 2, s (p y)] at h₁
  have h₂ : α * ∑ y with κ y = 1, s (p₁ y) + (1 - α) * ∑ y with κ y = 1, s (p₂ y) ≤ 1 := by
    have h₃ := mul_le_mul_of_nonneg_left (sum_filter_le hs p₁ fun y => κ y = 1) hα₀
    have h₄ := mul_le_mul_of_nonneg_left (sum_filter_le hs p₂ fun y => κ y = 1) hα₁
    linarith
  have h₃ : α * ∑ y with κ y = 2, s (p₁ y) + (1 - α) * ∑ y with κ y = 2, s (p₂ y) ≤
      α + (1 - α) * B := by
    have h₃ := mul_le_mul_of_nonneg_left (sum_filter_le hs p₁ fun y => κ y = 2) hα₀
    have h₄ := mul_le_mul_of_nonneg_left hB hα₁
    linarith
  have hNN : 0 < (N:ℝ) * N := by positivity
  refine le_of_mul_le_mul_left ?_ hNN
  calc (N:ℝ) * N * z = N * (N * z) := by ring
    _ ≤ _ := h₁
    _ ≤ d * (N * (α * s (p₁ a) + (1 - α) * s (p₂ a)) * (N * z) + N * 1 * (N * f / W) +
        N * (α + (1 - α) * B) * (N * e / M)) := by
          change d * (_ * (N * z) + _ * (N * f / W) + _ * (N * e / M)) ≤ _
          gcongr
    _ = _ := by ring

end Voting
