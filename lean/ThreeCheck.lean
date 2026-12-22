import ThreeProgram

/-! # A checker for the finite program in natural numbers

The coefficients are `α = A / D`, `r = R / D` and `g j = (S j - M) / D`. -/

namespace Voting
namespace Triple

/-- `f` holds for every number up to `n`. -/
def upto (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) && upto f n

theorem upto_sound {f : ℕ → Bool} {n k : ℕ} (h : upto f n = true) (hk : k ≤ n) : f k = true := by
  induction n with
  | zero => rwa [Nat.le_zero.mp hk]
  | succ n ih =>
    rw [upto, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n k with h₁ | h₁
    · rw [show k = n + 1 by omega]; exact h.1
    · exact ih h.2 h₁

/-- An entry of the table. -/
def entry (S : List ℕ) (j : ℕ) : ℕ := S.getD j 0

/-- The comparison with `A` on one profile, with `E = n (D - A)`, `K = 3 A`, `N = 3 n`,
`X = 3 n (R + 2 M)` and `Y = 6 n M`. -/
def row (S : List ℕ) (E K N X Y a b c d f k : ℕ) : Bool :=
  Nat.ble (X * (a + b + c + f) + Y * (c + d + f + k))
    ((E + K * (a + b) + N * (entry S (a + b + f) + entry S (a + b + c))) * (a + b + c + f) +
      (E + K * (c + d) + N * (entry S (c + d + k) + entry S (c + d + a))) * (c + d) +
      (E + K * (f + k) + N * (entry S (f + k + d) + entry S (f + k + b))) * (f + k))

def rows (n : ℕ) (S : List ℕ) (E K N X Y : ℕ) : Bool :=
  upto (fun a => upto (fun b => upto (fun c => upto (fun d => upto (fun f =>
    row S E K N X Y a b c d f (n - a - b - c - d - f)) (n - a - b - c - d)) (n - a - b - c))
    (n - a - b)) (n - a)) n

def lists (n : ℕ) (S : List ℕ) (A D M : ℕ) : Bool :=
  upto (fun j => Nat.beq (entry S j + entry S (n - j)) (2 * M) &&
    Nat.ble (entry S j) (entry S (j + 1)) || Nat.beq j n && Nat.beq (entry S n + entry S 0) (2 * M)) n &&
  Nat.ble A D && Nat.ble (6 * entry S n + A) (D + 6 * M)

noncomputable section
open Three.LP

theorem feasible_of_checks {n A D M R : ℕ} {S : List ℕ} (hn : 0 < n) (hD : 0 < D)
    (h₁ : lists n S A D M = true)
    (h₂ : rows n S (n * (D - A)) (3 * A) (3 * n) (3 * n * (R + 2 * M)) (6 * n * M) = true) :
    Feasible n (A / D : ℝ) (fun j => ((entry S j : ℝ) - M) / D) (R / D) := by
  have hDr : (0:ℝ) < D := Nat.cast_pos.mpr hD
  simp only [lists, Bool.and_eq_true] at h₁
  obtain ⟨⟨h₁, hA⟩, hb⟩ := h₁
  have hA' : A ≤ D := Nat.le_of_ble_eq_true hA
  have hb' : 6 * entry S n + A ≤ D + 6 * M := Nat.le_of_ble_eq_true hb
  have ho : ∀ j, j ≤ n → entry S j + entry S (n - j) = 2 * M := by
    intro j hj
    have := upto_sound h₁ hj
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with h | h
    · exact Nat.eq_of_beq_eq_true h.1
    · have e : j = n := Nat.eq_of_beq_eq_true h.1
      subst e
      rw [Nat.sub_self]
      exact Nat.eq_of_beq_eq_true h.2
  have hm : ∀ j, j < n → entry S j ≤ entry S (j + 1) := by
    intro j hj
    have := upto_sound h₁ hj.le
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with h | h
    · exact Nat.le_of_ble_eq_true h.2
    · have e : j = n := Nat.eq_of_beq_eq_true h.1
      omega
  have hlow : ∀ j, j < n → (0:ℝ) ≤ ((entry S (j + 1) : ℝ) - M) / D - ((entry S j : ℝ) - M) / D := by
    intro j hj
    have : (entry S j : ℝ) ≤ entry S (j + 1) := by exact_mod_cast hm j hj
    rw [← sub_div]
    exact div_nonneg (by linarith) hDr.le
  refine ⟨fun j k hjk => ?_, ?_, hlow, fun j hj => ?_, fun a b c d f k hs => ?_⟩
  · have := ho j (by omega)
    rw [show n - j = k by omega] at this
    have : (entry S j : ℝ) + entry S k = 2 * M := by exact_mod_cast this
    rw [← add_div, show ((entry S j : ℝ) - M + (entry S k - M)) = 0 by linarith, zero_div]
  · have : 6 * (entry S n : ℝ) + A ≤ D + 6 * M := by exact_mod_cast hb'
    have e : (1:ℝ) - A / D - 6 * (((entry S n : ℝ) - M) / D) =
        (D + 6 * M - (6 * entry S n + A)) / D := by
      field_simp; ring
    rw [e]
    exact div_nonneg (by linarith) hDr.le
  · have := hlow j hj
    positivity
  · have ha := upto_sound h₂ (k := a) (by omega)
    have hb := upto_sound ha (k := b) (by omega)
    have hc := upto_sound hb (k := c) (by omega)
    have hd := upto_sound hc (k := d) (by omega)
    have hf := upto_sound hd (k := f) (by omega)
    rw [show n - a - b - c - d - f = k by omega] at hf
    have h := Nat.le_of_ble_eq_true hf
    have h' : ((3 * n * (R + 2 * M) * (a + b + c + f) + 6 * n * M * (c + d + f + k) : ℕ) : ℝ) ≤ _ :=
      Nat.cast_le.mpr h
    have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
    push_cast [Nat.cast_sub hA'] at h'
    unfold Three.LP.welfare q
    have goal : (0:ℝ) ≤ (((n * (D - A) + 3 * A * (a + b) + 3 * n * (entry S (a + b + f) +
        entry S (a + b + c))) * (a + b + c + f) + (n * (D - A) + 3 * A * (c + d) + 3 * n *
        (entry S (c + d + k) + entry S (c + d + a))) * (c + d) + (n * (D - A) + 3 * A * (f + k) +
        3 * n * (entry S (f + k + d) + entry S (f + k + b))) * (f + k)) -
        (3 * n * (R + 2 * M) * (a + b + c + f) + 6 * n * M * (c + d + f + k))) / (3 * n * D) :=
      div_nonneg (by linarith) (by positivity)
    refine goal.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring

end

end Triple
end Voting

#print axioms Voting.Triple.feasible_of_checks
