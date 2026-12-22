import PriceSelect

/-! # Targets are small compared with the least total price -/

noncomputable section
namespace Voting

/-- The least total probability that pays for every target, with ranks paid through `√m`. -/
def frontier {L : Type*} (m : ℕ) (a : L → ℕ → ℝ) (t : L → ℝ) : ℝ :=
  ⨅ B : Set.Ioi (0:ℝ), totalPrice m (Nat.sqrt m) a t B

variable {L : Type*} {m : ℕ} {a : L → ℕ → ℝ} {t : L → ℝ}

theorem Attained.total_ge (h : Attained m a t) (hs : Scales a) {J : ℕ} {B : ℝ} (hB : 0 < B) :
    B ≤ totalPrice m J a t B := le_add_of_nonneg_right
  (Finset.sum_nonneg fun _ hj => h.top_nonneg hs hB (Finset.mem_Icc.mp hj).1)

theorem Attained.bddBelow (h : Attained m a t) (hs : Scales a) :
    BddBelow (Set.range fun B : Set.Ioi (0:ℝ) => totalPrice m (Nat.sqrt m) a t B) :=
  ⟨0, Set.forall_mem_range.mpr fun B => (le_of_lt B.2).trans (h.total_ge hs B.2)⟩

theorem Attained.frontier_le (h : Attained m a t) (hs : Scales a) {B : ℝ} (hB : 0 < B) :
    frontier m a t ≤ totalPrice m (Nat.sqrt m) a t B := ciInf_le (h.bddBelow hs) ⟨B, hB⟩

theorem le_frontier {x : ℝ} (h : ∀ B, 0 < B → x ≤ totalPrice m (Nat.sqrt m) a t B) :
    x ≤ frontier m a t := le_ciInf fun B => h B B.2

theorem frontier_near {x : ℝ} (h : frontier m a t < x) :
    ∃ B, 0 < B ∧ totalPrice m (Nat.sqrt m) a t B < x := by
  obtain ⟨B, hB⟩ := exists_lt_of_ciInf_lt h
  exact ⟨B, B.2, hB⟩

theorem log_le_harmonic_sqrt (m : ℕ) :
    Real.log m / 4 ≤ ∑ j ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt m)), (1:ℝ) / j := by
  set r := Nat.sqrt (Nat.sqrt m) with hr
  have h₁ : m < (Nat.sqrt m + 1) ^ 2 := by have := Nat.lt_succ_sqrt m; rw [sq]; exact this
  have h₂ : Nat.sqrt m < (r + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (Nat.sqrt m); rw [sq]; exact this
  have h₃ : m ≤ (r + 1) ^ 4 := by
    calc m ≤ (Nat.sqrt m + 1) ^ 2 := h₁.le
      _ ≤ ((r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h₂ 2
      _ = _ := by ring
  have h₄ : Real.log m ≤ 4 * Real.log (r + 1 : ℕ) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h]; simpa using Real.log_nonneg (by norm_num : (1:ℝ) ≤ ((r + 1 : ℕ) : ℝ))
    · have : (m:ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast h₃
      calc Real.log m ≤ Real.log (((r + 1 : ℕ) : ℝ) ^ 4) :=
            Real.log_le_log (Nat.cast_pos.mpr h) this
        _ = _ := by rw [Real.log_pow]; norm_num
  have h₅ := log_add_one_le_harmonic r
  have h₆ : ((harmonic r : ℚ) : ℝ) = ∑ j ∈ Finset.Icc 1 r, (1:ℝ) / j := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [one_div]
  rw [h₆] at h₅
  linarith

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have h₁ := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h₁
  linarith

/-- **Targets are small.** No total price is below a fixed multiple of `t √(m log m)`. -/
theorem target_small (h : Attained m a t) (hs : Scales a) (hm : 0 < m) (l : L) (ht : 0 < t l)
    {B : ℝ} (hB : 0 < B) :
    t l * √(m * Real.log m) / 4 ≤ totalPrice m (Nat.sqrt m) a t B := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hlog : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  set q := t l * √(m * Real.log m) with hq
  have hq₀ : 0 ≤ q := by positivity
  have hq₂ : q ^ 2 = t l ^ 2 * (m * Real.log m) := by
    rw [hq, mul_pow, Real.sq_sqrt (by positivity)]
  rcases le_total (q / 4) B with hle | hle
  · exact hle.trans (h.total_ge hs hB)
  set r := Nat.sqrt (Nat.sqrt m) with hr
  have hrJ : r ≤ Nat.sqrt m := Nat.sqrt_le_self _
  have hprice : ∀ j ∈ Finset.Icc 1 r, m * t l ^ 2 / (16 * B) * (1 / j) ≤ topPrice m a t B j := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hj₁
    have ha := hs.pos l hj₁
    have haj := hs.le_self l hj₁
    have hj₄ : (j:ℝ) ^ 2 ≤ √m := by
      have h₁ : j ^ 2 ≤ Nat.sqrt m := by rw [sq]; exact Nat.le_sqrt.mp hj₂
      calc (j:ℝ) ^ 2 ≤ Nat.sqrt m := by exact_mod_cast h₁
        _ ≤ _ := Real.nat_sqrt_le_real_sqrt
    have h₂ : B * j / m ≤ t l / 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h₃ : B ^ 2 ≤ q ^ 2 / 16 := by
        calc B ^ 2 ≤ (q / 4) ^ 2 := pow_le_pow_left₀ hB.le hle 2
          _ = _ := by ring
      calc (B * j / m) ^ 2 = B ^ 2 * j ^ 2 / m ^ 2 := by ring
        _ ≤ (t l ^ 2 * (m * (2 * √m)) / 16) * √m / m ^ 2 := by
          rw [hq₂] at h₃
          have := log_le_two_sqrt hmr
          gcongr
          exact h₃.trans (by gcongr)
        _ = t l ^ 2 / 8 * (√m * √m) / m := by field_simp; ring
        _ = t l ^ 2 / 8 := by rw [Real.mul_self_sqrt hmr.le]; field_simp
        _ ≤ (t l / 2) ^ 2 := by nlinarith [sq_nonneg (t l)]
    have h₃ : t l / 2 ≤ rest₀ m a t B l j := by
      refine le_trans ?_ (le_max_right _ _)
      have : B * (j - a l j) / m ≤ B * j / m := by gcongr; linarith
      linarith
    refine le_trans ?_ (h.le_top hB hj₁ l)
    unfold price
    calc m * t l ^ 2 / (16 * B) * (1 / j) = m / (4 * B * j) * (t l / 2) ^ 2 := by
          field_simp; ring
      _ ≤ _ := by gcongr
  have hsum : m * t l ^ 2 / (16 * B) * (Real.log m / 4) ≤
      ∑ j ∈ Finset.Icc 1 (Nat.sqrt m), topPrice m a t B j := by
    calc _ ≤ m * t l ^ 2 / (16 * B) * ∑ j ∈ Finset.Icc 1 r, (1:ℝ) / j := by
          gcongr; exact log_le_harmonic_sqrt m
      _ = ∑ j ∈ Finset.Icc 1 r, m * t l ^ 2 / (16 * B) * (1 / j) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 r, topPrice m a t B j := Finset.sum_le_sum hprice
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hrJ)
          fun j hj _ => h.top_nonneg hs hB (Finset.mem_Icc.mp hj).1
  have h₄ : m * t l ^ 2 / (16 * B) * (Real.log m / 4) = q ^ 2 / (64 * B) := by
    rw [hq₂]; field_simp; ring
  rw [h₄] at hsum
  have h₅ : q / 4 ≤ B + q ^ 2 / (64 * B) := by
    have : B + q ^ 2 / (64 * B) - q / 4 = (B - q / 8) ^ 2 / B := by field_simp; ring
    have := div_nonneg (sq_nonneg (B - q / 8)) hB.le
    linarith
  unfold totalPrice
  linarith

/-- The largest target, in terms of the least total price. -/
theorem target_le (h : Attained m a t) (hs : Scales a) (hm : 2 ≤ m) (l : L) (ht : 0 < t l) :
    0 < frontier m a t ∧ m * t l ^ 2 ≤ 16 * frontier m a t ^ 2 / Real.log m ∧
      √m * t l ≤ 4 * frontier m a t / √(Real.log m) := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have h₁ : t l * √(m * Real.log m) / 4 ≤ frontier m a t :=
    le_frontier fun B hB => target_small h hs (by omega) l ht hB
  have h₂ : 0 < t l * √(m * Real.log m) / 4 := by positivity
  have h₃ : √m * t l ≤ 4 * frontier m a t / √(Real.log m) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog)]
    rw [Real.sqrt_mul hmr.le] at h₁
    linarith
  refine ⟨h₂.trans_le h₁, ?_, h₃⟩
  have h₄ : (√m * t l) ^ 2 ≤ (4 * frontier m a t / √(Real.log m)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h₃ 2
  rw [mul_pow, Real.sq_sqrt hmr.le, div_pow, Real.sq_sqrt hlog.le] at h₄
  calc _ ≤ _ := h₄
    _ = _ := by ring

end Voting
