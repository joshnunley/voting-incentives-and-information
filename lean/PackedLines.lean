import Mathlib

/-! # Comparing a table with lines, many entries at a time

A table of `321` numbers is stored in one natural number with `40` bits for each entry. One
subtraction then compares all entries with a line. -/

namespace Voting.Packed

/-- The base of the packing. -/
abbrev base : ℕ := 2 ^ 40

/-- Entry `a` of a table. -/
def ent (P a : ℕ) : ℕ := P / base ^ a % base

/-- The number with given entries. -/
def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack f n + f n * base ^ n

theorem pack_add (f g : ℕ → ℕ) (n : ℕ) : pack (fun a => f a + g a) n = pack f n + pack g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih]; ring

theorem pack_mul (c : ℕ) (f : ℕ → ℕ) (n : ℕ) : pack (fun a => c * f a) n = c * pack f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih]; ring

theorem pack_lt {f : ℕ → ℕ} (n : ℕ) (h : ∀ a < n, f a < base) : pack f n < base ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h₁ := ih fun a ha => h a (by omega)
    have h₂ : f n + 1 ≤ base := h n (by omega)
    calc pack f n + f n * base ^ n < base ^ n + f n * base ^ n := by omega
      _ = (f n + 1) * base ^ n := by ring
      _ ≤ base * base ^ n := Nat.mul_le_mul_right _ h₂
      _ = base ^ (n + 1) := by ring

theorem ent_pack {f : ℕ → ℕ} (n : ℕ) (h : ∀ a < n, f a < base) {a : ℕ} (ha : a < n) :
    ent (pack f n) a = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hB : 0 < base := by positivity
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h₁ | rfl
    · rw [← ih (fun a ha => h a (by omega)) h₁]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h₁
      unfold ent
      simp only [pack]
      have e : f (a + d + 1) * base ^ (a + d + 1) = (f (a + d + 1) * base ^ d * base) * base ^ a := by
        ring
      rw [e, Nat.add_mul_div_right _ _ (pow_pos hB a), Nat.add_mul_mod_self_right]
    · unfold ent
      simp only [pack]
      rw [Nat.add_mul_div_right _ _ (pow_pos hB a),
        Nat.div_eq_of_lt (pack_lt a fun i hi => h i (by omega)), zero_add,
        Nat.mod_eq_of_lt (h a (by omega))]

theorem pack_ent (P n : ℕ) (h : P < base ^ n) : pack (ent P) n = P := by
  have key : ∀ n, pack (ent P) n = P % base ^ n := by
    intro n
    induction n with
    | zero => simp [pack, Nat.mod_one]
    | succ n ih => rw [pack, ih, ent, pow_succ, Nat.mod_mul]; ring
  rw [key, Nat.mod_eq_of_lt h]

theorem ent_lt (P a : ℕ) : ent P a < base := Nat.mod_lt _ (by positivity)

/-- The packed constants for `n` entries. -/
def ones (n : ℕ) : ℕ := pack (fun _ => 1) n
def index (n : ℕ) : ℕ := pack (fun a => a) n

/-- If the high bit of every entry is clear, the entries are below `2 ^ 39`. -/
theorem ent_high {D n : ℕ} (h : D &&& (2 ^ 39 * ones n) = 0) {a : ℕ} (ha : a < n) :
    ent D a < 2 ^ 39 := by
  have h₁ : ent (2 ^ 39 * ones n) a = 2 ^ 39 := by
    rw [ones, ← pack_mul, ent_pack n (fun _ _ => by norm_num) ha, mul_one]
  have h₂ : (2 ^ 39 * ones n).testBit (40 * a + 39) = true := by
    have : (ent (2 ^ 39 * ones n) a).testBit 39 = true := by rw [h₁]; decide
    rw [ent, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow] at this
    simpa [add_comm] using this
  have h₃ : D.testBit (40 * a + 39) = false := by
    have : (D &&& (2 ^ 39 * ones n)).testBit (40 * a + 39) = false := by rw [h, Nat.zero_testBit]
    rwa [Nat.testBit_and, h₂, Bool.and_true] at this
  have h₄ : (ent D a).testBit 39 = false := by
    rw [ent, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow, add_comm 39, h₃]; simp
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rcases hi.eq_or_lt with rfl | hi
  · exact h₄
  · exact Nat.testBit_lt_two_pow ((ent_lt D a).trans_le (Nat.pow_le_pow_right two_pos hi))

/-- Test that every entry of `P` is at least `c - s a`. The last three arguments are the packed
constants. -/
def below (P s c O A G : ℕ) : Bool :=
  Nat.ble (c * O) (P + s * A) && Nat.beq ((P + s * A - c * O) &&& G) 0

theorem below_sound {n P s c : ℕ} (hn : n ≤ 1024) (hP : P < base ^ n)
    (hP' : ∀ a < n, ent P a < 2 ^ 38) (hs : s < 2 ^ 28) (hc : c < 2 ^ 39)
    (h : below P s c (ones n) (index n) (2 ^ 39 * ones n) = true) :
    ∀ a < n, c ≤ ent P a + s * a := by
  intro a ha
  rw [below, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨h₁, h₂⟩ := h
  set D := P + s * index n - c * ones n with hD
  have hx : ∀ a < n, ent P a + s * a < base := fun a ha => by
    have h₃ := hP' a ha
    have h₄ : s * a ≤ 2 ^ 28 * 1024 := Nat.mul_le_mul hs.le (by omega)
    norm_num at h₃ h₄ ⊢; omega
  have hX : P + s * index n = pack (fun a => ent P a + s * a) n := by
    rw [pack_add, pack_mul, pack_ent P n hP, index]
  have hXlt : P + s * index n < base ^ n := hX ▸ pack_lt n hx
  have hDlt : D < base ^ n := (Nat.sub_le _ _).trans_lt hXlt
  have hsum : pack (fun a => ent P a + s * a) n = pack (fun a => c + ent D a) n := by
    have e : pack (fun _ => c) n = c * ones n := by
      rw [ones, ← pack_mul]; simp only [mul_one]
    rw [← hX, pack_add, e, pack_ent D n hDlt, hD, Nat.add_sub_cancel' h₁]
  have hy : ∀ a < n, c + ent D a < base := fun a ha => by
    have := ent_high h₂ ha
    norm_num at this hc ⊢; omega
  have : ent (pack (fun a => ent P a + s * a) n) a = ent (pack (fun a => c + ent D a) n) a := by
    rw [hsum]
  rw [ent_pack n hx ha, ent_pack n hy ha] at this
  omega

end Voting.Packed
