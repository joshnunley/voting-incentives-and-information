import FullLottery
import FullGroups

/-! # Rank caps (Theorem 6)

Lemma 5 applied to an arbitrary list, then to the maximizing list of one domain. -/

noncomputable section
open scoped ENNReal
namespace Voting
variable {m : ℕ}

/-- The tail sums `D_i` of Lemma 5. -/
def tail {r : ℕ} (e x : Fin r → ℝ) (i : Fin r) : ℝ := ∑ j with i ≤ j, e j * x j

theorem tail_nonneg {r : ℕ} {e x : Fin r → ℝ} (he : ∀ j, 0 ≤ e j) (hx : ∀ j, 0 ≤ x j)
    (i : Fin r) : 0 ≤ tail e x i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (he j) (hx j)

/-- **Lemma 5 for any list.** The group sizes are chosen by rounding. -/
theorem groups_profile {r : ℕ} {D : Fin r → Domain m} {e d x : Fin r → ℝ} (he : ∀ j, 0 ≤ e j)
    (hd : ∀ j, 0 ≤ d j) (hx : ∀ j, 0 ≤ x j) (hD : ∀ j, Flat (D j) (j + 1) (e j))
    (hD' : ∀ j, ∀ k : ℕ, r ≤ k → k ≤ m → Flat (D j) k (1 / (k : ℝ))) {σ : ℝ} (hσ : 0 < σ)
    (hsize : σ ^ 2 * ∑ i, x i * tail e x i + σ * (∑ i, x i + ∑ i, tail e x i) + 2 * r ≤ m)
    (hS : 0 < ∑ j, d j * e j * x j) :
    ∃ (n : ℕ) (_ : 0 < n) (P : Profile n m), ∀ p : Fin m → ℝ, Lottery p →
      ∃ j, ∃ u : Fin n → Util m, Admissible (D j) P u ∧ ∃ a,
        σ * (∑ j, d j * e j * x j) * expected p u ≤ d j * welfare u a ∧ 0 < welfare u a := by
  have ht := tail_nonneg he hx
  let k : Fin r → ℕ := fun i => 1 + ⌈σ * tail e x i⌉₊
  have hk₁ : ∀ i, 1 + σ * tail e x i ≤ k i := fun i => by
    simp only [k, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (σ * tail e x i)]
  have hk₂ : ∀ i, (k i : ℝ) ≤ 2 + σ * tail e x i := fun i => by
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (mul_nonneg hσ.le (ht i))]
  have hQ : 0 ≤ ∑ i, x i * tail e x i := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (ht i)
  have hX : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  have hK : (∑ i, (k i : ℝ)) ≤ 2 * r + σ * ∑ i, tail e x i := by
    refine (Finset.sum_le_sum fun i _ => hk₂ i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [mul_comm]
  have h₀ : 0 ≤ σ ^ 2 * ∑ i, x i * tail e x i := mul_nonneg (sq_nonneg _) hQ
  have h₁ : 0 ≤ σ * ∑ i, x i := mul_nonneg hσ.le hX
  have hKm : ∑ i, k i ≤ m := by
    have : ((∑ i, k i : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hKm
  have hfR : (m : ℝ) = ∑ i, (k i : ℝ) + f := by rw [hf]; push_cast; ring
  refine candidate_groups (k := k) (f := f) hf.symm he hd hx hD (fun j => ?_) hσ hk₁ ?_ hS
  · have hkr : r ≤ ∑ i, k i := by
      calc r = ∑ _i : Fin r, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => by simp only [k]; omega
    have := hD' j (f + r) (by omega) (by omega)
    push_cast at this
    exact this
  · have h₂ : ∑ j, x j * ((k j : ℝ) - 1) ≤ ∑ i, x i + σ * ∑ i, x i * tail e x i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (hk₂ i) (hx i)
      linarith
    have h₃ := mul_le_mul_of_nonneg_left h₂ hσ.le
    have h₄ : (0:ℝ) ≤ r := Nat.cast_nonneg r
    linarith

/-- Sums of tails, read by columns. -/
theorem sum_tail {r : ℕ} (e x w : Fin r → ℝ) :
    ∑ i, w i * tail e x i = ∑ j, e j * x j * ∑ i with i ≤ j, w i := by
  unfold tail
  simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by split <;> ring

theorem sum_fin_le {r : ℕ} (x : ℕ → ℝ) (j : Fin r) :
    ∑ i : Fin r with i ≤ j, x i = cum x j := by
  rw [Finset.sum_filter, cum]
  have h : ∑ i : Fin r, (if i ≤ j then x i else 0) =
      ∑ i ∈ Finset.range r, if i ≤ (j : ℕ) then x i else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i ≤ (j : ℕ) then x i else 0) r]
    exact Finset.sum_congr rfl fun i _ => by simp only [Fin.le_def]
  rw [h, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  have := j.isLt
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- A lower bound on every guarantee from a bad profile. -/
theorem guarantee_of_profile {D : Domain m} {c₀ : ℝ}
    (h : ∃ (n : ℕ) (_ : 0 < n) (P : Profile n m), ∀ p : Fin m → ℝ, Lottery p →
      ∃ u : Fin n → Util m, Admissible D P u ∧ ∃ a,
        c₀ * expected p u ≤ welfare u a ∧ 0 < welfare u a) :
    ENNReal.ofReal c₀ ≤ optimal D := by
  refine le_optimal fun f hf c hc hm => ?_
  obtain ⟨n, hn, P, h⟩ := h
  obtain ⟨u, hu, a, h₁, h₂⟩ := h (f n P) (hf n P)
  have h₃ := hm n hn P u hu a
  have h₄ : 0 < expected (f n P) u := pos_of_mul_pos_right (h₂.trans_le h₃) hc.le
  exact le_of_mul_le_mul_right (h₁.trans h₃) h₄

section
variable {g : ℕ → ℝ} (hg : ∀ j, 0 < g j) (ha : Antitone g)
include hg ha

/-- Stationarity of the maximizing list under rescaling, equation (12). -/
theorem maximizer (r : ℕ) : ∃ x : ℕ → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ j, cum x j ≤ 1) ∧
    ∑ j ∈ Finset.range r, g j * x j = 2 * capValue g r ∧
    ∑ j ∈ Finset.range r, g j * x j * cum x j = capValue g r := by
  obtain ⟨x, hx, hc, _, he⟩ := capValue_attained hg ha r
  set A := ∑ j ∈ Finset.range r, g j * x j with hA
  set Q := ∑ j ∈ Finset.range r, g j * x j * cum x j with hQ
  set F := capValue g r
  have h₁ : A - Q = F := by
    rw [← he, hA, hQ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [capReward, max_eq_left (by linarith [hc j])]; ring
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hg j).le (hx j)) (cum_nonneg hx j)
  have h₂ : ∀ t : ℝ, 0 ≤ t → t * A - t ^ 2 * Q ≤ F := by
    intro t ht
    have h := capValue_bound hg ha r zero_le_one (fun j => t * x j) fun j => mul_nonneg ht (hx j)
    rw [one_pow, one_mul] at h
    refine le_trans ?_ h
    rw [hA, hQ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h₃ : cum (fun j => t * x j) j = t * cum x j := by simp only [cum, Finset.mul_sum]
    rw [capReward, h₃]
    have h₄ := mul_le_mul_of_nonneg_left (le_max_left (1 - t * cum x j) 0)
      (mul_nonneg (mul_nonneg ht (hx j)) (hg j).le)
    linarith
  have h₃ : A = 2 * Q := by
    rcases hQ0.eq_or_lt with h0 | hp
    · have hF : A = F := by linarith
      have := h₂ 2 two_pos.le
      have h5 := h₂ 0 le_rfl
      rw [← h0] at this h5 ⊢
      linarith
    · have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => mul_nonneg (hg j).le (hx j)
      have h := h₂ (A / (2 * Q)) (div_nonneg hA0 (by linarith))
      have h₄ : A / (2 * Q) * A - (A / (2 * Q)) ^ 2 * Q = A ^ 2 / (4 * Q) := by
        field_simp; ring
      rw [h₄, div_le_iff₀ (by linarith), ← h₁] at h
      have : (A - 2 * Q) ^ 2 ≤ 0 := by linarith
      have := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
      linarith
  exact ⟨x, hx, hc, by linarith, by linarith⟩

theorem capValue_ge (h₀ : 1 ≤ g 0) (r : ℕ) : 1 / 4 ≤ capValue g (r + 1) := by
  have h₁ := back_bounds hg ha r 1
  have h₂ : g 1 ≤ g 0 := ha (Nat.zero_le 1)
  have h₃ := hg 0
  simp only [capValue, back, zero_add]
  rw [div_le_div_iff₀ (by norm_num) (by linarith [h₁.2])]
  nlinarith only [h₁.1, h₀]

theorem capValue_le (h₁ : g 0 ≤ 1) (r : ℕ) : capValue g r ≤ 1 / 2 := by
  have := (back_bounds hg ha r 0).2
  unfold capValue; linarith

/-- Lower bound for one domain from the first `r` positions. -/
theorem caps_lower {D : Domain m} {r : ℕ} (hr : 0 < r) (hm : 0 < m) (h₁ : g 0 = 1)
    (hD : ∀ j < r, Flat D (j + 1) (g j))
    (hD' : ∀ k : ℕ, r ≤ k → k ≤ m → Flat D k (1 / (k : ℝ))) {S₀ : ℝ}
    (hS : ∀ x : ℕ → ℝ, (∀ j, 0 ≤ x j) → (∀ j, cum x j ≤ 1) →
      ∑ j ∈ Finset.range r, (j + 1) * (g j * x j) ≤ S₀) :
    ENNReal.ofReal (2 * √(m * capValue g r) - 2 * (1 + S₀) - 4 * r / √m) ≤ optimal D := by
  obtain ⟨x, hx, hc, hA, hQ⟩ := maximizer hg ha r
  set F := capValue g r with hF
  have hF₁ : 1 / 4 ≤ F := by
    obtain ⟨l, rfl⟩ : ∃ l, r = l + 1 := ⟨r - 1, by omega⟩
    exact capValue_ge hg ha h₁.ge l
  have hF₂ : F ≤ 1 / 2 := capValue_le hg ha h₁.le r
  have hFp : 0 < F := by linarith
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hsm : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hmR
  have hsF : 0 < √F := Real.sqrt_pos.mpr hFp
  set s := √(m:ℝ) / √F with hs
  have hsp : 0 < s := div_pos hsm hsF
  have hs2 : s ^ 2 * F = m := by
    rw [hs, div_pow, Real.sq_sqrt hmR.le, Real.sq_sqrt hFp.le, div_mul_cancel₀ _ hFp.ne']
  have hsF' : s * F = √(m * F) := by
    rw [hs, Real.sqrt_mul hmR.le, div_mul_eq_mul_div, div_eq_iff hsF.ne', mul_assoc,
      Real.mul_self_sqrt hFp.le]
  have hsge : √(m:ℝ) ≤ s := by
    rw [hs, le_div_iff₀ hsF]
    exact mul_le_of_le_one_right hsm.le (Real.sqrt_le_one.mpr (by linarith))
  have hS0 : 0 ≤ S₀ := le_trans (Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (mul_nonneg (hg j).le (hx j))) (hS x hx hc)
  set c := (1 + S₀ + 2 * r / s) / F with hcdef
  have hcF : c * F = 1 + S₀ + 2 * r / s := div_mul_cancel₀ _ hFp.ne'
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hc0 : 0 ≤ c := div_nonneg (by positivity) hFp.le
  have hfinal : 2 * √(m * F) - 2 * (1 + S₀) - 4 * r / √m ≤ (s - c) * (2 * F) := by
    have h₂ : 2 * r / s ≤ 2 * r / √m := div_le_div_of_nonneg_left (by positivity) hsm hsge
    have h₃ : 4 * (r:ℝ) / √m = 2 * (2 * r / √m) := by ring
    rw [← hsF', h₃]
    linarith
  rcases le_or_gt s c with hle | hlt
  · refine (ENNReal.ofReal_of_nonpos (hfinal.trans ?_)).trans_le bot_le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  refine (ENNReal.ofReal_le_ofReal hfinal).trans (guarantee_of_profile ?_)
  have hsum : ∀ F : ℕ → ℝ, ∑ j : Fin r, F j = ∑ j ∈ Finset.range r, F j := fun F =>
    Fin.sum_univ_eq_sum_range F r
  have hP : ∑ j : Fin r, (1:ℝ) * g j * x j = 2 * F := by
    rw [← hA, ← hsum fun j => g j * x j]; simp
  have hQ' : ∑ i : Fin r, x i * tail (fun j : Fin r => g j) (fun j => x j) i = F := by
    rw [sum_tail, ← hQ, ← hsum fun j => g j * x j * cum x j]
    exact Finset.sum_congr rfl fun j _ => by rw [sum_fin_le]
  have hT : ∑ i : Fin r, tail (fun j : Fin r => g j) (fun j => x j) i ≤ S₀ := by
    refine le_trans (le_of_eq ?_) (hS x hx hc)
    have := sum_tail (fun j : Fin r => g j) (fun j => x j) fun _ => 1
    simp only [one_mul] at this
    rw [this, ← hsum fun j => ((j:ℝ) + 1) * (g j * x j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := sum_fin_le (fun _ => (1:ℝ)) j
    rw [h]
    simp [cum]; ring
  have hX : ∑ i : Fin r, x i ≤ 1 := by
    obtain ⟨l, rfl⟩ : ∃ l, r = l + 1 := ⟨r - 1, by omega⟩
    rw [hsum]; exact hc l
  obtain ⟨n, hn, P, h⟩ := groups_profile (m := m) (D := fun _ : Fin r => D)
    (e := fun j => g j) (d := fun _ => 1) (x := fun j => x j) (fun j => (hg j).le)
    (fun _ => zero_le_one) (fun j => hx j) (fun j => hD j j.isLt) (fun _ => hD')
    (σ := s - c) (by linarith) (by
      rw [hQ']
      have h₂ : (s - c) * (∑ i : Fin r, x i +
          ∑ i : Fin r, tail (fun j : Fin r => g j) (fun j => x j) i) ≤ (s - c) * (1 + S₀) :=
        mul_le_mul_of_nonneg_left (add_le_add hX hT) (by linarith)
      have h₃ : s * (c * F) = s * (1 + S₀) + 2 * r := by
        rw [hcF]; field_simp
      have h₄ : c * (c * F) ≤ s * (c * F) :=
        mul_le_mul_of_nonneg_right hlt.le (mul_nonneg hc0 hFp.le)
      have h₅ : 0 ≤ c * (1 + S₀) := mul_nonneg hc0 (by linarith)
      have h₆ : (s - c) ^ 2 * F = m - 2 * (s * (c * F)) + c * (c * F) := by
        rw [← hs2]; ring
      linarith) (by rw [hP]; linarith)
  refine ⟨n, hn, P, fun p hp => ?_⟩
  obtain ⟨_, u, hu, a, h₂, h₃⟩ := h p hp
  rw [hP, one_mul] at h₂
  exact ⟨u, hu, a, h₂, h₃⟩

omit hg ha in
/-- Close constants give close square roots. -/
theorem sqrt_close {A B : ℝ} (hA : 1 / 4 ≤ A) (hB : 0 ≤ B) (r m : ℕ)
    (h : A - B ≤ 1 / (2 * (r + 1))) : 2 * √(m * A) - 2 * √m / (r + 1) ≤ 2 * √(m * B) := by
  have hsq : 1 / 2 ≤ √A := by
    rw [show (1/2:ℝ) = √(1/4) by rw [show (1/4:ℝ) = (1/2)^2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt hA
  have h₄ : √A - √B ≤ 1 / (r + 1) := by
    have h₅ : (√A - √B) * (√A + √B) = A - B := by
      have := Real.mul_self_sqrt hB
      have := Real.mul_self_sqrt (by linarith : 0 ≤ A)
      linarith
    by_contra hn
    push Not at hn
    have hp : (0:ℝ) < 1 / (r + 1) := by positivity
    have h₆ : 1 / (r + 1) * (1 / 2) < (√A - √B) * (√A + √B) :=
      mul_lt_mul hn (hsq.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (by norm_num)
        (hp.trans hn).le
    rw [h₅] at h₆
    have : (1:ℝ) / (2 * (r + 1)) = 1 / (r + 1) * (1 / 2) := by field_simp
    linarith
  rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_mul (Nat.cast_nonneg m)]
  have := mul_le_mul_of_nonneg_left h₄ (Real.sqrt_nonneg (m:ℝ))
  have h₆ : 2 * √(m:ℝ) / (r + 1) = 2 * (√m * (1 / (r + 1))) := by ring
  linarith

/-- Replacing `C_r` by `C_m` under the square root. -/
theorem sqrt_truncate (h₁ : ∀ j, g j ≤ 1) (h₀ : 1 ≤ g 0) {r m : ℕ} (hr : r ≤ m) (hm : 0 < m) :
    2 * √(m * capValue g m) - 2 * √m / (r + 1) ≤ 2 * √(m * capValue g r) := by
  have hC : 1 / 4 ≤ capValue g m := by
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    exact capValue_ge hg ha h₀ l
  exact sqrt_close hC (back_bounds hg ha r 0).1 r m (capValue_truncate hg ha h₁ hr).2

/-- **The upper bound of Theorem 6**, at every finite `m`. -/
theorem caps_upper [NeZero m] {D : Domain m} (h₀ : 1 ≤ g 0) (hcap : Capped D g)
    (hsum : ∀ u ∈ D, (∀ a, 0 ≤ u a) → 1 ≤ ∑ a, u a) :
    ∃ f : Rule m, f.Valid ∧ Meets f D (2 * √(m * capValue g m)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hC : 1 / 4 ≤ capValue g m := by
    obtain ⟨l, hl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [hl]; exact capValue_ge hg ha h₀ l
  have hmR : (0:ℝ) < (m:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨hL, hM⟩ := best_mass (F := capValue g m) (by linarith) hmR
  obtain ⟨f, hf, h⟩ := exists_rule (m := m) (L := Unit) (D := fun _ => D)
    (c := fun _ => 2 * √(m * capValue g m)) (by
      intro n hn P
      obtain ⟨μ, hμ, hs, h⟩ := sufficient (Λ := Unit) hn P (D := fun _ => D) (g := fun _ => g)
        (fun _ j => (hg j).le) (fun _ => hcap) (fun _ => 1) uniform_lottery hmR
        (fun _ u hu => uniform_welfare hn hu fun i => hsum _ (hu i).1 (hu i).2.1)
        (φ := capReward g 1) (fun _ _ _ => le_rfl) (F := capValue g m) (by linarith)
        (by simpa using capValue_bound hg ha m zero_le_one) hL
      rw [hM] at hs
      obtain ⟨hq, h₂⟩ := normalize (D := D) (P := P) hμ (by linarith) hs
      refine ⟨_, hq, fun _ u hu a => ?_⟩
      have := h₂ 1 one_pos u hu a (h () u hu a)
      have he : capValue g m / (m:ℝ)⁻¹ = m * capValue g m := by
        rw [div_inv_eq_mul, mul_comm]
      rw [div_one] at this
      simpa only [he] using this)
  exact ⟨f, hf, h ()⟩

omit hg in
/-- **Theorem 6 (rank caps).** Utilities are balanced, capped by `g` with
`1/j ≤ g_j ≤ 1` at rank `j`, and both kinds of flat prefixes are allowed. The implied
constant is `10` for every `m` and every list of caps. -/
theorem rank_caps [NeZero m] {D : Domain m} (hlow : ∀ j : ℕ, 1 / ((j:ℝ) + 1) ≤ g j)
    (h₁ : ∀ j, g j ≤ 1) (hcap : Capped D g) (hsum : ∀ u ∈ D, (∀ a, 0 ≤ u a) → 1 ≤ ∑ a, u a)
    (hD : ∀ j < m, Flat D (j + 1) (g j))
    (hD' : ∀ k : ℕ, 0 < k → k ≤ m → Flat D k (1 / (k : ℝ))) :
    ENNReal.ofReal (2 * √(m * capValue g m) - 10 * (m:ℝ) ^ (1 / 4 : ℝ)) ≤ optimal D ∧
      optimal D ≤ ENNReal.ofReal (2 * √(m * capValue g m)) := by
  have hg : ∀ j, 0 < g j := fun j => lt_of_lt_of_le (by positivity) (hlow j)
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₀ : g 0 = 1 := le_antisymm (h₁ 0) (by simpa using hlow 0)
  constructor
  · set q := (m:ℝ) ^ (1 / 4 : ℝ) with hq
    have hq1 : 1 ≤ q := Real.one_le_rpow hmR (by norm_num)
    have hq2 : q ^ 2 = √(m:ℝ) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
      norm_num
    have hr₁ : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le (by linarith)
    have hr₂ : q < ⌊q⌋₊ + 1 := Nat.lt_floor_add_one q
    have hrpos : 0 < ⌊q⌋₊ := Nat.floor_pos.mpr hq1
    have hsq : q ≤ √(m:ℝ) := by rw [← hq2]; nlinarith only [hq1]
    have hrm : ⌊q⌋₊ ≤ m := by
      have h₃ : √(m:ℝ) ≤ m := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hmR]⟩
      have : (⌊q⌋₊:ℝ) ≤ m := by linarith
      exact_mod_cast this
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (caps_lower hg ha hrpos hm h₀
      (fun j hj => hD j (by omega)) (fun k hk => hD' k (by omega)) (S₀ := ⌊q⌋₊) ?_)
    · have h₃ := sqrt_truncate hg ha h₁ h₀.ge hrm hm
      have hsm : 0 < √(m:ℝ) := by linarith
      have h₄ : 2 * √(m:ℝ) / (⌊q⌋₊ + 1) ≤ 2 * q := by
        rw [div_le_iff₀ (by positivity), ← hq2]
        nlinarith only [hr₂, hq1]
      have h₅ : 4 * (⌊q⌋₊:ℝ) / √m ≤ 4 := by
        rw [div_le_iff₀ hsm]; linarith
      linarith
    · intro x hx hc
      calc ∑ j ∈ Finset.range ⌊q⌋₊, ((j:ℝ) + 1) * (g j * x j)
          ≤ ∑ j ∈ Finset.range ⌊q⌋₊, (⌊q⌋₊ : ℝ) * x j := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul ?_ ?_ ?_ (Nat.cast_nonneg _)
            · exact_mod_cast Finset.mem_range.mp hj
            · exact mul_le_of_le_one_left (hx j) (h₁ j)
            · exact mul_nonneg (hg j).le (hx j)
        _ = ⌊q⌋₊ * cum x (⌊q⌋₊ - 1) := by
            rw [← Finset.mul_sum, cum, Nat.sub_add_cancel hrpos]
        _ ≤ ⌊q⌋₊ := mul_le_of_le_one_right (Nat.cast_nonneg _) (hc _)
  · obtain ⟨f, hf, h⟩ := caps_upper (m := m) hg ha h₀.ge hcap hsum
    refine optimal_le hf ?_ h
    have hC : 1 / 4 ≤ capValue g m := by
      obtain ⟨l, hl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      rw [hl]; exact capValue_ge hg ha h₀.ge l
    have : (0:ℝ) < m * capValue g m := mul_pos (by linarith) (by linarith)
    have := Real.sqrt_pos.mpr this
    linarith

end
end Voting
#print axioms Voting.maximizer
#print axioms Voting.rank_caps
