import ShortRoot
import ShortRangeLimit

/-! # Unit sum: the exact cost of short ballots, for all lengths at once -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

theorem sumTarget_low {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    m * √(Real.log m / (2 * m)) ≤ sumTarget m t := by
  have hl : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  rw [sumTarget_eq hm]
  have := sqrt_le_root (δ := 1 / ((t:ℝ) + 1)) (by positivity)
    (by positivity : 0 ≤ Real.log m / (2 * m))
  gcongr

/-- **Upper bound for unit sum, in terms of the formula.** -/
theorem sum_upper_target {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) (htm : t ≤ m) {e : ℝ} (he : 0 < e)
    (hl : 2 / e ≤ Real.log m) (hl' : 2 / e ^ 2 ≤ Real.log m) :
    ∃ f : Rule m, f.Valid ∧ ScoreRule f ∧ Short t f ∧
      Meets f (unitSum m) ((1 + 2 * e) * sumTarget m t) := by
  have : NeZero m := ⟨by omega⟩
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hL : 0 < Real.log m := (by positivity : 0 < 2 / e).trans_le hl
  set L := Real.log m with hLdef
  obtain ⟨r, hr⟩ : ∃ r, r = min t (Nat.sqrt m) := ⟨_, rfl⟩
  have hr₁ : 1 ≤ r := by rw [hr]; exact le_min ht (Nat.sqrt_pos.mpr (by omega))
  have hrt : r ≤ t := hr ▸ min_le_left _ _
  have hrs : (r:ℝ) ≤ √m := by
    have h₁ : (r:ℝ) ≤ Nat.sqrt m := by exact_mod_cast hr ▸ min_le_right _ _
    exact h₁.trans Real.nat_sqrt_le_real_sqrt
  have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hmr
  have hH : (0:ℝ) < (harmonic r : ℚ) := by exact_mod_cast harmonic_pos (by omega)
  have hH₁ : ((harmonic r : ℚ) : ℝ) ≤ (1 + e) * (L / 2) := by
    have h₁ : ((harmonic r : ℚ) : ℝ) ≤ 1 + Real.log r := harmonic_le_one_add_log r
    have h₂ : Real.log r ≤ Real.log √m := Real.log_le_log (Nat.cast_pos.mpr hr₁) hrs
    rw [Real.log_sqrt hmr.le] at h₂
    rw [div_le_iff₀ he] at hl
    linarith
  set δ := 1 / ((t:ℝ) + 1) with hδ
  have hδ₀ : 0 < δ := by positivity
  set h₀ := L / (2 * m) with hh₀
  have hh : 0 < h₀ := by positivity
  set y := rootOf (1 / ((r:ℝ) + 1)) ((harmonic r : ℚ) / m) with hy
  have hsq := root_sq (δ := 1 / ((r:ℝ) + 1)) (div_nonneg hH.le hmr.le)
  rw [← hy] at hsq
  have hy₀ : 0 < y := (by positivity : (0:ℝ) < 1 / (r + 1)).trans_le
    (root_ge (div_nonneg hH.le hmr.le))
  obtain ⟨f, hf, hsc, hsh, hM⟩ := sum_upper (by omega : 0 < m) hr₁ hrt htm hy₀ (by
    rw [hsq]; field_simp)
  refine ⟨f, hf, hsc, hsh, hM.mono hf ?_⟩
  -- the root for the shorter list of scores
  have h₁ : 1 / ((r:ℝ) + 1) ≤ δ + 1 / √m := by
    rcases min_choice t (Nat.sqrt m) with h | h
    · rw [hr, h, ← hδ]
      have : 0 < 1 / √(m:ℝ) := by positivity
      linarith
    · have h₂ : √(m:ℝ) ≤ r + 1 := by
        rw [hr, h, Real.sqrt_le_left (by positivity)]
        exact_mod_cast (Nat.lt_succ_sqrt' m).le
      have : 1 / ((r:ℝ) + 1) ≤ 1 / √m := one_div_le_one_div_of_le hs h₂
      linarith
  have h₂ : ((harmonic r : ℚ) : ℝ) / m ≤ (1 + e) * h₀ := by
    rw [div_le_iff₀ hmr, hh₀]
    refine hH₁.trans (le_of_eq ?_)
    field_simp
  have h₃ : y ≤ (1 + e) * rootOf δ h₀ + 1 / √m :=
    (root_mono (by positivity) h₁ h₂).trans ((root_shift (by positivity) (by positivity)).trans
      (add_le_add (root_scale_high hδ₀.le hh.le (by linarith)) le_rfl))
  have h₄ : 1 / √(m:ℝ) ≤ e * rootOf δ h₀ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_le_root hδ₀.le hh.le) he.le)
    have h₅ : √h₀ = √(L / 2) / √m := by
      rw [← Real.sqrt_div (by positivity), hh₀]; congr 1; field_simp
    rw [h₅, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have h₆ : 1 / e ≤ √(L / 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_le_iff₀ (by positivity)] at hl'
      rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
      linarith
    rw [div_le_iff₀ he] at h₆
    linarith
  rw [sumTarget_eq hm]
  calc m * y ≤ m * ((1 + e) * rootOf δ h₀ + e * rootOf δ h₀) := by gcongr; linarith
    _ = _ := by ring

/-- The size of the errors. Here `u` stands for `√(m / log m)` and `s` for `√m`. -/
theorem middle_errors {m s u η ρ R K k t W x₀ y : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hρ : 0 < ρ)
    (hK₁ : 8 ≤ K * (η ^ 2 * ρ)) (hK₂ : 4 * (1 / ρ + 1) ≤ K * η)
    (hK₃ : 8 * R ≤ K) (hK₄ : 64 ≤ K * η) (hK₅ : 128 ≤ K) (hsm : s ^ 2 = m) (hus : K * u ≤ s)
    (huK : K ≤ u) (hkK : k * K ≤ u) (hk₀ : 0 ≤ k) (h₁ : ρ * u ≤ t + 1) (h₂ : t + 1 ≤ R * u)
    (hW₁ : η * m / 8 ≤ W) (hW₂ : W ≤ η * m / 8 + 1) (hx₀ : 0 < x₀) (hxu : x₀ * u ≤ 1)
    (hyu : y * u ≤ 1 / ρ + 1) (hxlow : 1 / 4 ≤ x₀ * u * (1 / ρ + 1)) (hy₀ : 0 < y) :
    k + 1 ≤ t + 1 ∧ t + k + W + 2 ≤ m ∧ x₀ * k + 1 / m ≤ η ∧ 1 / m ≤ η * x₀ ∧
      m ≤ (1 + η) * (m - k - W - 1) ∧ m * y ≤ η * (m - t) ∧ m * k ≤ η * ((t + 1) * W) := by
  have hK₀ : 0 < K := by linarith
  have hu₀ : 0 < u := by linarith
  have hKs : K ≤ s := huK.trans (le_trans (by nlinarith) hus)
  have hs₀ : 0 < s := by linarith
  have hs₁ : 128 ≤ s := hK₅.trans hKs
  have hmr : 0 < m := by rw [← hsm]; positivity
  have hms : K * s ≤ m := by rw [← hsm, sq]; gcongr
  have hηs : 64 * s ≤ η * m := by
    calc 64 * s ≤ K * η * s := by gcongr
      _ = η * (K * s) := by ring
      _ ≤ _ := by gcongr
  have hsm' : s ≤ m := by nlinarith
  have hks : k ≤ s := by nlinarith
  have hP : 0 < 1 / ρ + 1 := by positivity
  have htm : t + 1 ≤ m / 8 := by
    have h₃ : R * u * 8 ≤ m := by
      calc R * u * 8 = 8 * R * u := by ring
        _ ≤ K * u := by gcongr
        _ ≤ s := hus
        _ ≤ m := hsm'
    linarith
  have hηm : 1 / m ≤ η / 2 := by
    rw [div_le_iff₀ hmr]; linarith
  have hηm' : η * m ≤ m / 2 := by nlinarith
  refine ⟨?_, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ h₁
    have h₄ : 8 ≤ K * ρ := by
      have h₃ : η ^ 2 ≤ 1 := by nlinarith
      calc (8:ℝ) ≤ K * (η ^ 2 * ρ) := hK₁
        _ ≤ K * (1 * ρ) := by gcongr
        _ = _ := by ring
    have h₅ : k * 8 ≤ ρ * u := by
      calc k * 8 ≤ k * (K * ρ) := by gcongr
        _ = ρ * (k * K) := by ring
        _ ≤ _ := by gcongr
    have h₆ : 1 * 8 ≤ ρ * u := by
      calc (1:ℝ) * 8 ≤ K * ρ := by linarith
        _ ≤ u * ρ := by gcongr
        _ = _ := by ring
    linarith
  · have h₃ : x₀ * k * K ≤ 1 := by
      calc x₀ * k * K = x₀ * (k * K) := by ring
        _ ≤ x₀ * u := by gcongr
        _ ≤ 1 := hxu
    have h₄ : x₀ * k ≤ η / 2 := by
      have h₅ : 0 ≤ x₀ * k := by positivity
      have h₆ : x₀ * k * 64 ≤ η := by
        calc x₀ * k * 64 ≤ x₀ * k * (K * η) := by gcongr
          _ = x₀ * k * K * η := by ring
          _ ≤ 1 * η := by gcongr
          _ = η := one_mul η
      linarith
    linarith
  · rw [div_le_iff₀ hmr]
    have h₃ : 1 ≤ η * x₀ * (K * u) := by
      calc (1:ℝ) = 4 * (1 / 4) := by norm_num
        _ ≤ 4 * (x₀ * u * (1 / ρ + 1)) := by gcongr
        _ = x₀ * u * (4 * (1 / ρ + 1)) := by ring
        _ ≤ x₀ * u * (K * η) := by gcongr
        _ = _ := by ring
    refine h₃.trans ?_
    have : K * u ≤ m := hus.trans hsm'
    gcongr
  · have h₃ : k + W + 1 ≤ η * m / 4 := by linarith
    have h₄ : (1 + η) * (m - η * m / 4) ≤ (1 + η) * (m - k - W - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine le_trans ?_ h₄
    nlinarith [mul_pos hη hmr]
  · have h₃ : y * K ≤ 1 / ρ + 1 := le_trans (by gcongr) hyu
    have h₄ : 4 * y ≤ η := by
      refine le_of_mul_le_mul_right (a := 1 / ρ + 1) ?_ hP
      calc 4 * y * (1 / ρ + 1) = y * (4 * (1 / ρ + 1)) := by ring
        _ ≤ y * (K * η) := by gcongr
        _ = η * (y * K) := by ring
        _ ≤ _ := by gcongr
    have h₅ : m * (4 * y) ≤ m * η := by gcongr
    have h₆ : η * (m / 2) ≤ η * (m - t) := by gcongr; linarith
    linarith
  · have hWp : 0 ≤ η * m / 8 := by positivity
    have hut : 0 < ρ * u := by positivity
    have htp : 0 ≤ t + 1 := by linarith
    have h₃ : k * 8 ≤ η ^ 2 * (ρ * u) := by
      calc k * 8 ≤ k * (K * (η ^ 2 * ρ)) := by gcongr
        _ = η ^ 2 * ρ * (k * K) := by ring
        _ ≤ η ^ 2 * ρ * u := by gcongr
        _ = _ := by ring
    calc m * k = m * (k * 8) / 8 := by ring
      _ ≤ m * (η ^ 2 * (ρ * u)) / 8 := by gcongr
      _ = η * ((ρ * u) * (η * m / 8)) := by ring
      _ ≤ _ := by gcongr

/-- The harmonic sum up to about `√m / log m` is close to half of `log m`. -/
theorem harmonic_middle {m k : ℕ} {s L η : ℝ} (hm : 0 < m) (hs : s = √(m:ℝ)) (hLe : L = Real.log m)
    (hL₀ : 2 ≤ L) (hk₁ : 1 ≤ k) (hks : (k:ℝ) ≤ s) (hkL : s / L < k + 1)
    (hlog : Real.log L ≤ η * (L / 2)) :
    ((harmonic k : ℚ) : ℝ) ≤ L ∧ (1 - η) * (L / 2) ≤ (harmonic k : ℚ) := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs₀ : 0 < s := hs ▸ Real.sqrt_pos.mpr hmr
  have hsl : Real.log s = L / 2 := by rw [hs, Real.log_sqrt hmr.le, hLe]
  constructor
  · have h₃ : ((harmonic k : ℚ) : ℝ) ≤ 1 + Real.log k := harmonic_le_one_add_log k
    have h₄ : Real.log k ≤ Real.log s := Real.log_le_log (Nat.cast_pos.mpr hk₁) hks
    linarith
  · have h₃ : Real.log ((k + 1 : ℕ) : ℝ) ≤ (harmonic k : ℚ) := log_add_one_le_harmonic k
    have h₄ : Real.log (s / L) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      push_cast; exact hkL.le
    rw [Real.log_div hs₀.ne' (by linarith)] at h₄
    linarith

/-- The root at the critical scale `1 / u`. -/
theorem root_middle {δ h u ρ : ℝ} (hδ₀ : 0 < δ) (hh₀ : 0 < h) (hu₀ : 0 < u)
    (hδu : δ * u ≤ 1 / ρ) (hhu : h * u ^ 2 ≤ 1) (hhu' : 1 / 4 ≤ h * u ^ 2) :
    0 < rootOf δ h - δ ∧ (rootOf δ h - δ) * rootOf δ h = h ∧ (rootOf δ h - δ) * u ≤ 1 ∧
      rootOf δ h * u ≤ 1 / ρ + 1 ∧ 1 / 4 ≤ (rootOf δ h - δ) * u * (1 / ρ + 1) := by
  have hsqh : √h * u ≤ 1 := by
    have h₃ : (√h * u) ^ 2 ≤ 1 ^ 2 := by rw [mul_pow, Real.sq_sqrt hh₀.le, one_pow]; exact hhu
    exact le_of_sq_le_sq h₃ zero_le_one
  obtain ⟨y, hy⟩ : ∃ y, y = rootOf δ h := ⟨_, rfl⟩
  have hroot : y ^ 2 = δ * y + h := by rw [hy]; exact root_sq hh₀.le
  have hyδ : δ ≤ y := by rw [hy]; exact root_ge hh₀.le
  have hyle : y ≤ δ + √h := by rw [hy]; exact root_le hδ₀.le hh₀.le
  rw [← hy]
  have hy₀ : 0 < y := by linarith
  have hxy : (y - δ) * y = h := by linarith
  have hx₀ : 0 < y - δ := by
    by_contra hcon
    nlinarith [not_lt.mp hcon]
  have hyu : y * u ≤ 1 / ρ + 1 := by
    calc y * u ≤ (δ + √h) * u := by gcongr
      _ = δ * u + √h * u := by ring
      _ ≤ _ := add_le_add hδu hsqh
  refine ⟨hx₀, hxy, ?_, hyu, ?_⟩
  · refine le_trans ?_ hsqh
    gcongr; linarith
  · calc 1 / 4 ≤ h * u ^ 2 := hhu'
      _ = (y - δ) * u * (y * u) := by rw [← hxy]; ring
      _ ≤ _ := by gcongr

/-- The scales `s = √m` and `u = √(m / L)`, and the number `k` of auxiliary names at the top. -/
theorem scale_middle {m : ℕ} {K L s u : ℝ} (hm : 0 < m) (hK₅ : 128 ≤ K) (hL : K ≤ √L)
    (hse : s = √(m:ℝ)) (hu' : u = √((m:ℝ) / L)) (hq : K ≤ s / L) :
    2 ≤ L ∧ s ^ 2 = m ∧ K * u ≤ s ∧ K ≤ u ∧ u ^ 2 * L = m ∧
      ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) * K ≤ u ∧ s / L < k + 1 ∧ (k:ℝ) ≤ s := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hK₀ : 0 < K := by linarith
  obtain ⟨b, hbe⟩ : ∃ b, b = √L := ⟨_, rfl⟩
  rw [← hbe] at hL
  have hb₀ : 0 < b := by linarith
  have hL₀ : 0 < L := Real.sqrt_pos.mp (hbe ▸ hb₀)
  have hbL : b ^ 2 = L := by rw [hbe]; exact Real.sq_sqrt hL₀.le
  have hs₀ : 0 < s := hse ▸ Real.sqrt_pos.mpr hmr
  have hsm : s ^ 2 = m := by rw [hse]; exact Real.sq_sqrt hmr.le
  have hu : u = s / b := by rw [hu', hse, hbe, Real.sqrt_div hmr.le]
  have hub : u * b = s := by rw [hu]; field_simp
  have hbig : K * b ≤ u := by
    rw [le_div_iff₀ hL₀, ← hbL] at hq
    rw [hu, le_div_iff₀ hb₀]; linarith
  have huK : K ≤ u := le_trans (by nlinarith) hbig
  have hu₀ : 0 < u := by linarith
  have hus : K * u ≤ s := by rw [← hub, mul_comm]; gcongr
  have hum : u ^ 2 * L = m := by rw [← hbL, ← hsm, ← hub]; ring
  refine ⟨by nlinarith, hsm, hus, huK, hum, ⌊s / L⌋₊, Nat.le_floor (by push_cast; linarith), ?_,
    Nat.lt_floor_add_one _, ?_⟩
  all_goals
    have hkle : (⌊s / L⌋₊ : ℝ) ≤ u / b := by
      have : u / b = s / L := by rw [hu, ← hbL]; field_simp
      rw [this]; exact Nat.floor_le (by positivity)
    have hk₀ : (0:ℝ) ≤ ⌊s / L⌋₊ := Nat.cast_nonneg _
    have hkK : (⌊s / L⌋₊ : ℝ) * K ≤ u := by
      rw [le_div_iff₀ hb₀] at hkle
      refine le_trans ?_ hkle
      gcongr
  · exact hkK
  · nlinarith

/-- The choices that make the finite lower bound sharp when `t + 1` is of order
`√(m / log m)`. -/
theorem middle_facts {m t : ℕ} {η ρ R K : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hρ : 0 < ρ)
    (hK₁ : 8 / (η ^ 2 * ρ) ≤ K) (hK₂ : 4 * (1 / ρ + 1) / η ≤ K)
    (hK₃ : 8 * R ≤ K) (hK₄ : 64 / η ≤ K) (hm : 2 ≤ m) (hL : K ≤ √(Real.log m))
    (hq : K ≤ √m / Real.log m) (hlog : Real.log (Real.log m) ≤ η * (Real.log m / 2))
    (h₁ : ρ * √(m / Real.log m) ≤ t + 1) (h₂ : t + 1 ≤ R * √(m / Real.log m)) :
    ∃ (k W : ℕ) (x₀ y : ℝ), 1 ≤ k ∧ k ≤ t ∧ 1 ≤ W ∧ t + k + W + 2 ≤ m ∧ 0 < x₀ ∧
      y = x₀ + 1 / (t + 1) ∧ m * (x₀ * y) = (harmonic k : ℚ) ∧ x₀ * k + 1 / (m:ℝ) ≤ η ∧
      1 / (m:ℝ) ≤ η * x₀ ∧ (m:ℝ) ≤ (1 + η) * (m - k - W - 1) ∧ m * y ≤ η * (m - t) ∧
      m * k ≤ η * ((t + 1) * W) ∧
      (1 - η) * rootOf (1 / (t + 1)) (Real.log m / (2 * m)) ≤ y := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hK₅ : 128 ≤ K := by
    refine le_trans ?_ hK₄
    rw [le_div_iff₀ hη]; linarith
  have hK₀ : 0 < K := by linarith
  obtain ⟨L, hLe⟩ : ∃ L, L = Real.log m := ⟨_, rfl⟩
  obtain ⟨s, hse⟩ : ∃ s, s = √(m:ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u, u = √((m:ℝ) / L) := ⟨_, rfl⟩
  rw [← hLe] at hL hq hlog h₁ h₂ ⊢
  rw [← hse] at hq
  rw [← hu'] at h₁ h₂
  obtain ⟨hL₂, hsm, hus, huK, hum, k, hk₁, hkK, hkL, hks⟩ :=
    scale_middle (by omega) hK₅ hL hse hu' hq
  have hL₀ : 0 < L := by linarith
  have hu₀ : 0 < u := by linarith
  -- the harmonic sum
  have hH : (0:ℝ) < (harmonic k : ℚ) := by exact_mod_cast harmonic_pos (by omega)
  obtain ⟨hH₁, hH₂⟩ := harmonic_middle (by omega) hse hLe hL₂ hk₁ hks hkL hlog
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / ((t:ℝ) + 1) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ := by rw [hδ]; positivity
  have hδu : δ * u ≤ 1 / ρ := by
    rw [hδ, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hρ]
    linarith
  obtain ⟨h, hh⟩ : ∃ h, h = ((harmonic k : ℚ) : ℝ) / m := ⟨_, rfl⟩
  have hh₀ : 0 < h := by rw [hh]; positivity
  have hhe : h * u ^ 2 = (harmonic k : ℚ) / L := by
    rw [hh, ← hum]; field_simp
  obtain ⟨hx₀, hxy, hxu, hyu, hxlow⟩ := root_middle hδ₀ hh₀ hu₀ hδu
    (by rw [hhe, div_le_one hL₀]; exact hH₁)
    (by rw [hhe, le_div_iff₀ hL₀]; nlinarith)
  obtain ⟨y, hy⟩ : ∃ y, y = rootOf δ h := ⟨_, rfl⟩
  rw [← hy] at hx₀ hxy hxu hyu hxlow
  have hy₀ : 0 < y := by linarith
  obtain ⟨x₀, hx⟩ : ∃ x₀, x₀ = y - δ := ⟨_, rfl⟩
  rw [← hx] at hx₀ hxy hxu hxlow
  rw [div_le_iff₀ (by positivity)] at hK₁
  rw [div_le_iff₀ hη] at hK₂ hK₄
  obtain ⟨W, hW⟩ : ∃ W, W = ⌈η * m / 8⌉₊ := ⟨_, rfl⟩
  have hW₁ : η * m / 8 ≤ W := hW ▸ Nat.le_ceil _
  have hW₂ : (W:ℝ) ≤ η * m / 8 + 1 := hW ▸ (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := middle_errors hη hη₁ hρ hK₁ hK₂ hK₃ hK₄ hK₅ hsm hus huK hkK
    (Nat.cast_nonneg k) h₁ h₂ hW₁ hW₂ hx₀ hxu hyu hxlow hy₀
  refine ⟨k, W, x₀, y, hk₁, by exact_mod_cast (by linarith : (k:ℝ) ≤ t), ?_, by exact_mod_cast g₂,
    hx₀, by rw [hx, hδ]; ring, by rw [hxy, hh]; field_simp, g₃, g₄, g₅, g₆, g₇, ?_⟩
  · have : (0:ℝ) < W := lt_of_lt_of_le (by positivity) hW₁
    exact_mod_cast this
  · have h₃ : (1 - η) * (L / (2 * m)) ≤ h := by
      rw [hh, le_div_iff₀ hmr]
      refine le_trans (le_of_eq ?_) hH₂
      field_simp
    rw [← hδ, hy]
    exact (root_scale_low hδ₀.le (by positivity) (by linarith) (by linarith)).trans
      (root_mono hδ₀.le le_rfl h₃)

end Voting

#print axioms Voting.sum_upper_target
#print axioms Voting.middle_facts
