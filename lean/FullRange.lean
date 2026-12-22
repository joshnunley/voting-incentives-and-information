import FullCaps

/-! # Unit range and binary utilities (Proposition 8) -/

noncomputable section
open scoped ENNReal
namespace Voting
variable {m : ℕ}

/-- Position of rival `b` when the rivals are listed cyclically from `s`. -/
def off {K : ℕ} (s b : Fin K) : ℕ := (b - s : Fin K).val

theorem off_injective {K : ℕ} [NeZero K] (s : Fin K) : Function.Injective (off s) :=
  fun _ _ h => sub_left_injective (Fin.ext h)

section
variable {K N : ℕ}

/-- The voter `(s, z)` lists the nonrival `z`, the rivals cyclically from `s`, then the rest. -/
def rangeKey (i : Fin K × Fin N) : Fin K ⊕ Fin N → ℕ
  | .inl b => 1 + off i.1 b
  | .inr z => if z = i.2 then 0 else 1 + K + z

theorem rangeKey_injective [NeZero K] (i : Fin K × Fin N) : Function.Injective (rangeKey i) := by
  have ho : ∀ b, off i.1 b < K := fun b => (b - i.1).isLt
  rintro (a | y) (b | z) h
  · simp only [rangeKey] at h
    exact congrArg _ (off_injective i.1 (by omega))
  · simp only [rangeKey] at h
    have := ho a
    split_ifs at h <;> omega
  · simp only [rangeKey] at h
    have := ho b
    split_ifs at h <;> omega
  · simp only [rangeKey] at h
    split_ifs at h with h₁ h₂ h₂
    · rw [h₁, h₂]
    · omega
    · omega
    · exact congrArg _ (Fin.ext (by omega))

/-- Approval in the comparison for the rival `a`. -/
def rangeUtil (r : ℕ) (a : Fin K) (i : Fin K × Fin N) : Fin K ⊕ Fin N → ℝ
  | .inl b => if off i.1 b ≤ off i.1 a ∧ off i.1 a < r then 1 else 0
  | .inr z => if z = i.2 then 1 else 0

theorem rangeUtil_nonneg (r : ℕ) (a : Fin K) (i : Fin K × Fin N) (x) :
    0 ≤ rangeUtil r a i x := by
  rcases x with b | z <;> simp only [rangeUtil] <;> split_ifs <;> norm_num

theorem rangeUtil_binary (r : ℕ) (a : Fin K) (i : Fin K × Fin N) (x) :
    rangeUtil r a i x = 0 ∨ rangeUtil r a i x = 1 := by
  rcases x with b | z <;> simp only [rangeUtil] <;> split_ifs <;> simp

theorem rangeUtil_mono (r : ℕ) (a : Fin K) (i : Fin K × Fin N) (x y : Fin K ⊕ Fin N)
    (h : rangeKey i x ≤ rangeKey i y) : rangeUtil r a i y ≤ rangeUtil r a i x := by
  have ho : ∀ b, off i.1 b < K := fun b => (b - i.1).isLt
  rcases x with b | z <;> rcases y with c | w <;> simp only [rangeKey] at h <;>
    simp only [rangeUtil]
  · split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd ⟨by omega, h₁.2⟩ h₂
    · exact zero_le_one
    · exact le_rfl
  · have := ho b
    split_ifs at h ⊢ <;> first | omega | norm_num
  · have := ho c
    split_ifs at h ⊢ <;> first | omega | norm_num
  · split_ifs at h ⊢ <;> first | omega | norm_num

/-- As the starting point moves, the position of a fixed rival takes each value once. -/
theorem sum_off_start [NeZero K] (b : Fin K) (F : ℕ → ℝ) :
    ∑ s : Fin K, F (off s b) = ∑ j ∈ Finset.range K, F j := by
  rw [← Fin.sum_univ_eq_sum_range F K]
  exact Equiv.sum_comp (Equiv.subLeft b) fun j : Fin K => F j

theorem sum_off_rival [NeZero K] (s : Fin K) (F : ℕ → ℝ) :
    ∑ b : Fin K, F (off s b) = ∑ j ∈ Finset.range K, F j := by
  rw [← Fin.sum_univ_eq_sum_range F K]
  exact Equiv.sum_comp (Equiv.subRight s) fun j : Fin K => F j

theorem count_later {r K : ℕ} (hr : r ≤ K) (i : ℕ) :
    ∑ j ∈ Finset.range K, (if i ≤ j ∧ j < r then (1:ℝ) else 0) = ((r - i : ℕ) : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [show (Finset.range K).filter (fun j => i ≤ j ∧ j < r) = Finset.Ico i r by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, Nat.card_Ico]

theorem sum_later {r K : ℕ} (hr : r ≤ K) :
    ∑ i ∈ Finset.range K, ((r - i : ℕ) : ℝ) = r * (r + 1) / 2 := by
  have h₁ : ∑ i ∈ Finset.range K, ((r - i : ℕ) : ℝ) = ∑ i ∈ Finset.range r, ((r - i : ℕ) : ℝ) := by
    refine (Finset.sum_subset (Finset.range_mono hr) fun i _ hi => ?_).symm
    rw [Finset.mem_range] at hi
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
  rw [h₁]
  clear h₁ hr
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [ih]; push_cast; ring

end

/-- The hard profile for binary utilities, with `K` rivals and `N` other candidates. -/
theorem range_profile {K N r : ℕ} (hK : 0 < K) (hN : 2 ≤ N) (hr : 0 < r) (hrK : r ≤ K)
    (hm : K + N = m) {c₀ : ℝ} (h₁ : c₀ * K ≤ N * r) (h₂ : c₀ * (r + 1) ≤ 2 * K) :
    ∃ (n : ℕ) (_ : 0 < n) (P : Profile n m), ∀ p : Fin m → ℝ, Lottery p →
      ∃ u : Fin n → Util m, Admissible (binary m) P u ∧ ∃ a,
        c₀ * expected p u ≤ welfare u a ∧ 0 < welfare u a := by
  classical
  have : NeZero K := ⟨hK.ne'⟩
  have : NeZero N := ⟨by omega⟩
  have hKR : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrR : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hcard : Fintype.card (Fin K ⊕ Fin N) = m := by simp [hm]
  let E : (Fin K ⊕ Fin N) ≃ Fin m := Fintype.equivFinOfCardEq hcard
  obtain ⟨n, hn, P, hnN, hP⟩ := profile_of_keys (I := Fin K × Fin N) E rangeKey rangeKey_injective
  refine ⟨n, hn, P, fun p hp => ?_⟩
  let W : Fin K → Fin K ⊕ Fin N → ℝ := fun a x => ∑ i : Fin K × Fin N, rangeUtil r a i x
  have hWl : ∀ a b, W a (.inl b) =
      N * ∑ s : Fin K, if off s b ≤ off s a ∧ off s a < r then (1:ℝ) else 0 := by
    intro a b
    simp only [W, Fintype.sum_prod_type, rangeUtil, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      by_cases h : off s b ≤ off s a ∧ off s a < r <;> simp [h]
  have hWr : ∀ a z, W a (.inr z) = K := by
    intro a z
    simp [W, Fintype.sum_prod_type, rangeUtil]
  have hself : ∀ a, W a (.inl a) = N * r := by
    intro a
    rw [hWl]
    have := sum_off_start a fun j => if j < r then (1:ℝ) else 0
    simp only [le_refl, true_and]
    rw [this]
    have h := count_later hrK 0
    simp only [Nat.zero_le, true_and, Nat.sub_zero] at h
    rw [h]
  have hcoll : ∀ b, ∑ a, W a (.inl b) = N * (r * (r + 1) / 2) := by
    intro b
    simp only [hWl, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    have : ∀ s : Fin K, ∑ a : Fin K, (if off s b ≤ off s a ∧ off s a < r then (1:ℝ) else 0) =
        ((r - off s b : ℕ) : ℝ) := fun s => by
      rw [sum_off_rival s fun j => if off s b ≤ j ∧ j < r then (1:ℝ) else 0, count_later hrK]
    simp only [this]
    rw [sum_off_start b fun i => ((r - i : ℕ) : ℝ), sum_later hrK]
  set B : ℝ := max ((K:ℝ) * K) (N * (r * (r + 1) / 2)) with hB
  have hBp : 0 < B := lt_of_lt_of_le (mul_pos hKR hKR) (le_max_left _ _)
  have hq : ∑ x, p (E x) = 1 := by rw [Equiv.sum_comp E p]; exact hp.2
  obtain ⟨a, _, ha, hc⟩ := exists_comparison (q := fun x => p (E x)) (fun x => hp.1 _) hq
    (ω := fun _ : Fin K => 1) (fun _ => zero_le_one) (W := W)
    (fun a x => Finset.sum_nonneg fun i _ => rangeUtil_nonneg r a i x)
    (r := fun a => W a (.inl a)) (S := K * (N * r)) (by positivity) hBp (by
      rintro (b | z)
      · simp only [one_mul]; rw [hcoll]; exact le_max_right _ _
      · simp only [one_mul, hWr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        exact le_max_left _ _) (by simp [hself]) (fun a => by rw [hself]; positivity)
  obtain ⟨w, hw, hwel⟩ := hP (binary m) (rangeUtil r a) (by
      intro i
      refine ⟨fun x => ?_, ⟨E (.inr i.2), by simp [rangeUtil]⟩, ?_⟩
      · exact rangeUtil_binary r a i _
      · obtain ⟨z, hz⟩ : ∃ z : Fin N, z ≠ i.2 := by
          have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
          exact exists_ne _
        exact ⟨E (.inr z), by simp [rangeUtil, hz]⟩)
    (rangeUtil_nonneg r a) (rangeUtil_mono r a)
  have hcardI : (Fintype.card (Fin K × Fin N) : ℝ) = K * N := by simp
  refine ⟨w, hw, E (.inl a), ?_, ?_⟩
  · have hexp : expected p w = (∑ x, p (E x) * W a x) / (K * N) := by
      unfold expected
      rw [← Equiv.sum_comp E, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by rw [hwel, hcardI, mul_div_assoc]
    have hE : 0 ≤ ∑ x, p (E x) * W a x := Finset.sum_nonneg fun x _ =>
      mul_nonneg (hp.1 _) (Finset.sum_nonneg fun i _ => rangeUtil_nonneg r a i x)
    rw [hexp, hwel, hcardI, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (le_trans ?_ hc) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hE
    rw [le_div_iff₀ hBp, hB]
    rcases le_total 0 c₀ with h0 | h0
    · rw [mul_max_of_nonneg _ _ h0]
      refine max_le ?_ ?_
      · nlinarith only [h₁, hKR]
      · have := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hNR.le hrR.le)
        nlinarith only [this]
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 hBp.le).trans (by positivity)
  · rw [hwel]
    exact div_pos ha (by rw [hcardI]; positivity)

/-- **Proposition 8, lower bound**, for binary utilities. -/
theorem binary_lower (hm : 0 < m) :
    ENNReal.ofReal (√(2 * m) - 3 * (m:ℝ) ^ (1 / 4 : ℝ)) ≤ optimal (binary m) := by
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  set q := (m:ℝ) ^ (1 / 4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hmR (by norm_num)
  have hq4 : q ^ 4 = m := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hs : √(2 * m) = √2 * q ^ 2 := by
    rw [Real.sqrt_mul two_pos.le, ← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  set t := √(2:ℝ) with ht
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have ht0 : 0 < t := Real.sqrt_pos.mpr two_pos
  have ht1 : 1.4 < t := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht3 : t < 1.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [hs]
  rcases le_or_gt (t * q) 3 with hsmall | hlarge
  · refine (ENNReal.ofReal_of_nonpos ?_).trans_le bot_le
    nlinarith only [hsmall, hq1]
  have hq2 : 2.1 < q := by
    by_contra hn
    push Not at hn
    nlinarith only [hlarge, hn, ht3, hq1, ht0]
  set r := ⌊q⌋₊ with hr
  have hr₁ : (r:ℝ) ≤ q := Nat.floor_le (by linarith)
  have hr₂ : q < r + 1 := Nat.lt_floor_add_one q
  have hrpos : 0 < r := Nat.floor_pos.mpr hq1
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast hrpos
  -- number of rivals: `r √(m/2) = r t q² / 2`, rounded up
  set y : ℝ := r * (t * q ^ 2 / 2) with hy
  set K := ⌈y⌉₊ with hK
  have hy0 : 0 ≤ y := by positivity
  have hK₁ : y ≤ K := Nat.le_ceil y
  have hK₂ : (K:ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  have hyr : (r:ℝ) ≤ y := by
    have : 1 ≤ t * q ^ 2 / 2 := by nlinarith only [ht1, hq2]
    rw [hy]; exact le_mul_of_one_le_right (by linarith) this
  have hrK : r ≤ K := by
    have : (r:ℝ) ≤ K := hyr.trans hK₁
    exact_mod_cast this
  have hyb : y ≤ q ^ 3 * 0.71 := by
    have h₁ : y ≤ q * (t * q ^ 2 / 2) := mul_le_mul_of_nonneg_right hr₁ (by positivity)
    have h₂ : 0 < q ^ 3 := by positivity
    nlinarith only [h₁, h₂, ht3]
  have hKm : (K:ℝ) + 2 ≤ m := by
    rw [← hq4]
    have h₂ : 8 ≤ q ^ 3 := by
      calc (8:ℝ) = 2 ^ 3 := by norm_num
        _ ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    nlinarith only [hK₂, hyb, h₂, hq2]
  have hKm' : K + 2 ≤ m := by exact_mod_cast hKm
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le (show K ≤ m by omega)
  have hNR : (N:ℝ) = m - K := by rw [hN]; push_cast; ring
  refine guarantee_of_profile (range_profile (K := K) (N := N) (r := r) (by omega) (by omega)
    hrpos hrK hN.symm ?_ ?_)
  · -- first bound: c₀ K ≤ N r
    rw [hNR, ← hq4]
    have hc : 0 ≤ t * q ^ 2 - 3 * q := by nlinarith only [hlarge, hq1]
    have h₁ : (t * q ^ 2 - 3 * q) * K + r * K ≤ (t * q ^ 2 - 2 * q) * (y + 1) := by
      have h₂ : (t * q ^ 2 - 3 * q + r) * K ≤ (t * q ^ 2 - 2 * q) * K :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have h₃ : (t * q ^ 2 - 2 * q) * K ≤ (t * q ^ 2 - 2 * q) * (y + 1) :=
        mul_le_mul_of_nonneg_left hK₂.le (by linarith)
      linarith
    have h₂ : (t * q ^ 2 - 2 * q) * (y + 1) ≤ q ^ 4 * r := by
      have e₁ : t * q ^ 2 * y = q ^ 4 * r := by
        rw [hy]
        calc t * q ^ 2 * (r * (t * q ^ 2 / 2)) = t ^ 2 * (q ^ 4 * r) / 2 := by ring
          _ = q ^ 4 * r := by rw [ht2]; ring
      have e₂ : t * q ^ 2 ≤ 2 * q * y := by
        have : t * q ^ 2 / 2 ≤ y := le_mul_of_one_le_left (by positivity) hrR
        nlinarith only [this, hq1, hy0]
      nlinarith only [e₁, e₂, hq1]
    nlinarith only [h₁, h₂]
  · have e₁ : t * q ^ 2 * r = 2 * y := by rw [hy]; ring
    have e₂ : t * q ^ 2 ≤ 3 * q * (r + 1) := by
      have : q * q ≤ q * (r + 1) := mul_le_mul_of_nonneg_left hr₂.le (by linarith)
      nlinarith only [this, ht3, hq1]
    nlinarith only [e₁, e₂, hK₁]

theorem capped_one (D : Domain m) (h : ∀ u ∈ D, (∀ a, 0 ≤ u a) → u ∈ balanced m) :
    Capped D (fun _ => 1) := fun _ u hu hc a => (h u hu hc.1).1 a

/-- **Proposition 8.** For every domain that contains the binary utilities and whose
nonnegative members are balanced, the optimal distortion lies between
`√(2m) - 3 m^{1/4}` and `√(2m)`. -/
theorem unit_range_optimal [NeZero m] {D : Domain m} (hb : binary m ⊆ D)
    (h : ∀ u ∈ D, (∀ a, 0 ≤ u a) → u ∈ balanced m) :
    ENNReal.ofReal (√(2 * m) - 3 * (m:ℝ) ^ (1 / 4 : ℝ)) ≤ optimal D ∧
      optimal D ≤ ENNReal.ofReal √(2 * m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨(binary_lower hm).trans (optimal_mono hb), ?_⟩
  obtain ⟨f, hf, hM⟩ := caps_upper (m := m) (g := fun _ => 1) (fun _ => one_pos) antitone_const
    le_rfl (capped_one D h) fun u hu h₀ => (h u hu h₀).2
  have hv : 0 < 2 * √(m * capValue (fun _ => 1) m) := by
    rw [capValue_one]
    have : (0:ℝ) < m * (m / (2 * (m + 1))) := by positivity
    have := Real.sqrt_pos.mpr this
    linarith
  refine (optimal_le hf hv hM).trans (ENNReal.ofReal_le_ofReal ?_)
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (by rw [capValue_one]; positivity), capValue_one]
  have : (m:ℝ) / (2 * (m + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  nlinarith only [this, hmR]

end Voting
#print axioms Voting.unit_range_optimal
