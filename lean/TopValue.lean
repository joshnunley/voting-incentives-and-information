import TopConst
import TopNorm

/-! # The formula for one scenario when the top of the ballot is normalized -/

noncomputable section
open Finset Filter Topology
namespace Voting

/-- Rank caps `1 / min(j, K)`. -/
def topHigh (K j : ℕ) : ℝ := 1 / ((min j K : ℕ) : ℝ)

/-- Prefix norms `min(j, K)`. -/
def topLow (K j : ℕ) : ℝ := ((min j K : ℕ) : ℝ)

theorem top_params {K m : ℕ} (hK : 1 ≤ K) (hKm : K ≤ m) :
    highest {topNorm K m hK} = topHigh K ∧ largest {topNorm K m hK} = topLow K := by
  have h : ∀ j, (topNorm K m hK).prefixNorm j = ((min j K : ℕ) : ℝ) := by
    intro j
    rcases le_total j m with hj | hj
    · exact topNorm_prefix hK hj
    · rw [prefix_cap _ hj, topNorm_prefix hK le_rfl, min_eq_right hKm, min_eq_right (hKm.trans hj)]
  constructor
  · funext j
    rw [highest, Set.image_singleton, csSup_singleton, h]; rfl
  · funext j
    rw [largest, Set.image_singleton, csSup_singleton, h]; rfl

theorem top_caps {K m : ℕ} (hK : 1 ≤ K) (hKm : K ≤ m) :
    Caps m (fun _ : Unit => topHigh K) (fun _ => topLow K) fun _ => 1 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨h₁, h₂⟩ := top_params hK hKm
  have h := family_caps (𝒩 := fun _ : Unit => {topNorm K m hK}) (d := fun _ => 1)
    (fun _ => Set.singleton_nonempty _) (fun _ => one_pos) fun _ => le_rfl
  rwa [h₁, h₂] at h

section
variable {K m R : ℕ} (hK : 1 ≤ K) {x : ℕ → ℝ} (hx : OneList m R x) {t : ℝ} (ht : 0 ≤ t)
include hK hx ht

omit hK in
/-- A late step earns at most `1 / n`. -/
theorem late_step {n j : ℕ} (hn : 1 ≤ n) (hnK : n ≤ K) (hnj : n ≤ j) :
    x j * (topHigh K (j + 1) * max (1 - mass x (j + 1) - t * (j + 1) / √(m:ℝ)) 0) ≤ x j * (1 / n) := by
  refine mul_le_mul_of_nonneg_left ?_ (hx.nonneg j)
  have h₁ : topHigh K (j + 1) ≤ 1 / n := one_div_le_one_div_of_le (by exact_mod_cast hn)
    (by exact_mod_cast (le_min (by omega) hnK : n ≤ min (j + 1) K))
  have h₂ : max (1 - mass x (j + 1) - t * (j + 1) / √(m:ℝ)) 0 ≤ 1 := by
    refine max_le ?_ zero_le_one
    have := mass_nonneg hx.nonneg (j + 1)
    have : 0 ≤ t * (j + 1) / √(m:ℝ) := by positivity
    linarith
  exact (mul_le_mul h₁ h₂ (le_max_right _ _) (by positivity)).trans_eq (mul_one _)

omit hK in
/-- An early step earns at most its share at full caps. -/
theorem early_step {j : ℕ} (hj : j < m) (hjK : j < K) :
    x j * (topHigh K (j + 1) * max (1 - mass x (j + 1) - t * (j + 1) / √(m:ℝ)) 0) ≤
      x j * (1 / ((j:ℝ) + 1) * (1 - mass x (j + 1))) := by
  have h₁ : topHigh K (j + 1) = 1 / ((j:ℝ) + 1) := by
    rw [topHigh, min_eq_left (Nat.succ_le_of_lt hjK)]; push_cast; rfl
  rw [h₁]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)) (hx.nonneg j)
  · have : 0 ≤ t * (j + 1) / √(m:ℝ) := by positivity
    linarith
  · linarith [(mass_mono hx.nonneg (Nat.succ_le_of_lt hj)).trans hx.sum]

omit hK in
theorem late_sum {n : ℕ} (hn : 1 ≤ n) (hnK : n ≤ K) :
    ∑ j ∈ Ico n m, x j * (topHigh K (j + 1) * max (1 - mass x (j + 1) - t * (j + 1) / √(m:ℝ)) 0) ≤
      1 / n := by
  calc _ ≤ ∑ j ∈ Ico n m, x j * (1 / (n:ℝ)) := sum_le_sum fun j hj =>
        late_step hx ht hn hnK (mem_Ico.mp hj).1
    _ = (∑ j ∈ Ico n m, x j) * (1 / n) := (sum_mul _ _ _).symm
    _ ≤ 1 * (1 / n) := mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun j _ _ => hx.nonneg j).trans hx.sum)
        (by positivity)
    _ = _ := one_mul _

omit hK in
theorem gain_first {n : ℕ} (hn : 1 ≤ n) (hnK : n ≤ K) (hnm : n ≤ m) :
    oneGain m (topHigh K) 1 x t ≤ topGain 0 n x + 1 / n := by
  unfold oneGain
  rw [← sum_range_add_sum_Ico _ hnm]
  refine add_le_add (sum_le_sum fun j hj => ?_) (late_sum hx ht hn hnK)
  have hj := mem_range.mp hj
  refine (early_step hx ht (hj.trans_le hnm) (hj.trans_le hnK)).trans (le_of_eq ?_)
  ring

theorem gain_second (hKm : K ≤ m) : oneGain m (topHigh K) 1 x t ≤ x 0 + secondConst + 1 / K := by
  unfold oneGain
  rw [← sum_range_add_sum_Ico _ hKm]
  refine add_le_add ?_ (late_sum hx ht hK le_rfl)
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  rw [sum_range_succ', add_comm]
  have h₀ := mass_nonneg hx.nonneg (0 + 1)
  refine add_le_add ?_ (le_trans (sum_le_sum fun j hj => ?_) (second_bound (n := n) hx.nonneg))
  · refine (early_step hx ht (by omega) (by omega)).trans ?_
    have : x 0 * (1 / (((0:ℕ):ℝ) + 1) * (1 - mass x (0 + 1))) = x 0 * (1 - mass x (0 + 1)) := by
      rw [Nat.cast_zero, zero_add, div_one, one_mul]
    rw [this]
    exact mul_le_of_le_one_right (hx.nonneg 0) (by linarith)
  · have hj := mem_range.mp hj
    refine (early_step hx ht (by omega) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (hx.nonneg _))
    have e : 1 / (((j + 1 : ℕ):ℝ) + 1) = 1 / ((j:ℝ) + 2) := by push_cast; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

end

/-- **Upper estimate.** -/
theorem top_upper {K m R : ℕ} (hK : 1 ≤ K) (hKm : K ≤ m) (hm : 2 ≤ m) {t u u' η ρ : ℝ} (ht : 0 < t)
    (hu : 0 < u) (huu : u ≤ u') (hη : 0 < η) (hρ : 0 < ρ) (h₁ : topMax (u / ρ) + η ≤ u * t)
    (h₂ : u * K ≤ u' * ρ * √(m:ℝ)) (h₃ : 1 / (K:ℝ) ≤ η / 2)
    (h₄ : 1 / (u * (η / 2) * √(m:ℝ)) ≤ η / 2) :
    oneCost m R (topHigh K) (topLow K) 1 t ≤ t + u' := by
  have hc := top_caps hK hKm
  have hH : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  have hu' : 0 < u' := hu.trans_le huu
  have : Nonempty {x // OneList m R x} := ⟨⟨_, oneList_zero⟩⟩
  have hne : Nonempty (Set.Ico 1 m) := ⟨⟨1, le_rfl, by omega⟩⟩
  refine add_le_add le_rfl (ciSup_le fun x => ?_)
  obtain ⟨x, hx⟩ := x
  have hD := le_oneDen hc hm hx ht.le
  rw [div_le_iff₀ (ht.trans_le hD)]
  obtain ⟨s, hs⟩ := exists_eq_ciInf_of_finite (f := fun s : Set.Ico 1 m => onePay m (topLow K) x s t)
  have hs' : oneDen m (topLow K) x t = onePay m (topLow K) x s t := hs.symm
  rw [hs']
  obtain ⟨s, hs₁, hs₂⟩ := s
  simp only at hs hs' ⊢
  set n := min s K with hn
  have hn₁ : 1 ≤ n := le_min hs₁ hK
  have hnR : (0:ℝ) < n := by exact_mod_cast hn₁
  have hX : 0 ≤ mass x n := mass_nonneg hx.nonneg n
  have hpay : onePay m (topLow K) x s t = (t * s + √(m:ℝ) * mass x s) / n := rfl
  have hpay₀ : t ≤ onePay m (topLow K) x s t := le_onePay hc hx ht.le hs₁
  have hut : u * t ≤ u' * onePay m (topLow K) x s t := mul_le_mul huu hpay₀ ht.le hu'.le
  rcases le_or_gt (x 0) (η / 2) with h0 | h0
  · refine (gain_second hK hx ht.le hKm).trans (le_trans ?_ hut)
    linarith [second_le_max (u / ρ)]
  · have hns : (n:ℝ) ≤ s := by exact_mod_cast min_le_left _ _
    have hnK : (n:ℝ) ≤ K := by exact_mod_cast min_le_right _ _
    have hXs : mass x n ≤ mass x s := mass_mono hx.nonneg (min_le_left _ _)
    rcases le_or_gt (n:ℝ) (u * (η / 2) * √(m:ℝ)) with h5 | h5
    · refine (oneGain_le hc hx ht.le).trans ?_
      have h6 : x 0 ≤ mass x s := by
        have := mass_mono hx.nonneg hs₁
        simpa [mass] using this
      have h7 : 1 / u ≤ onePay m (topLow K) x s t := by
        rw [hpay, div_le_div_iff₀ hu hnR]
        have h8 := mul_le_mul_of_nonneg_left (h0.le.trans h6) hH.le
        have h9 : 0 ≤ t * s := by positivity
        have h10 := mul_le_mul_of_nonneg_right (by linarith : √(m:ℝ) * (η / 2) ≤
          t * s + √(m:ℝ) * mass x s) hu.le
        linarith
      calc (1:ℝ) = u * (1 / u) := (mul_one_div_cancel hu.ne').symm
        _ ≤ u' * onePay m (topLow K) x s t := mul_le_mul huu h7 (by positivity) hu'.le
    · have h6 : 1 / (n:ℝ) ≤ η / 2 :=
        (one_div_le_one_div_of_le (by positivity) h5.le).trans h₄
      refine (gain_first hx ht.le hn₁ (min_le_right _ _) ((min_le_left _ _).trans hs₂.le)).trans ?_
      have h7 := le_topF (z := u / ρ) hx.nonneg
        ((mass_mono hx.nonneg ((min_le_left s K).trans hs₂.le)).trans hx.sum)
      rw [topGain_split] at h7
      have h8 : topF (u / ρ) ≤ topMax (u / ρ) := le_max_right _ _
      have h9 : t + √(m:ℝ) * mass x n / K ≤ onePay m (topLow K) x s t := by
        rw [hpay, add_div]
        refine add_le_add ?_ ?_
        · rw [le_div_iff₀ hnR]; exact mul_le_mul_of_nonneg_left hns ht.le
        · exact div_le_div₀ (mul_nonneg hH.le (hX.trans hXs)) (mul_le_mul_of_nonneg_left hXs hH.le) hnR hnK
      have h10 : u / ρ * mass x n ≤ u' * (√(m:ℝ) * mass x n / K) := by
        have h11 : u / ρ ≤ u' * √(m:ℝ) / K := by
          rw [div_le_div_iff₀ hρ hKR]; linarith
        calc _ ≤ u' * √(m:ℝ) / K * mass x n := mul_le_mul_of_nonneg_right h11 hX
          _ = _ := by ring
      have h11 := mul_le_mul_of_nonneg_left h9 hu'.le
      have h12 := mul_le_mul_of_nonneg_right huu ht.le
      linarith

/-- The gain of a short list. -/
theorem short_gain {K m n : ℕ} (hnK : n ≤ K) (hnm : n ≤ m) {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (t : ℝ) : ∑ j ∈ range n, x j * (1 / ((j:ℝ) + 1) * (1 - mass x (j + 1))) - t / √(m:ℝ) * mass x n ≤
      oneGain m (topHigh K) 1 x t := by
  have h₁ : ∑ j ∈ range n, x j * (1 / ((j:ℝ) + 1) * (1 - mass x (j + 1))) - t / √(m:ℝ) * mass x n =
      ∑ j ∈ range n, x j * (1 / ((j:ℝ) + 1) * (1 - mass x (j + 1) - t * (j + 1) / √(m:ℝ))) := by
    unfold mass
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    field_simp
  rw [h₁]
  refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg (range_mono hnm)
    fun j _ _ => mul_nonneg (hx j) (mul_nonneg (by unfold topHigh; positivity) (le_max_right _ _)))
  have h₂ : topHigh K (j + 1) = 1 / ((j:ℝ) + 1) := by
    rw [topHigh, min_eq_left ((Nat.succ_le_of_lt (mem_range.mp hj)).trans hnK)]; push_cast; rfl
  rw [h₂]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (hx j)

/-- Cutting a list after `n` steps. -/
theorem cut_list {m R n : ℕ} (hnR : n ≤ R) {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (hs : mass x n ≤ 1) :
    OneList m R (fun j => if j < n then x j else 0) ∧
      ∀ s, mass (fun j => if j < n then x j else 0) s = mass x (min s n) := by
  have h₁ : ∀ s, mass (fun j => if j < n then x j else 0) s = mass x (min s n) := by
    intro s
    unfold mass
    rw [← sum_filter]
    congr 1
    ext j; simp only [mem_filter, mem_range]; omega
  refine ⟨⟨fun j => ?_, ?_, ?_⟩, h₁⟩
  · split_ifs; exacts [hx j, le_rfl]
  · rw [h₁]; exact (mass_mono hx (min_le_right _ _)).trans hs
  · refine (card_le_card (t := range n) fun j hj => ?_).trans (by rwa [card_range])
    rw [mem_filter] at hj
    by_contra hcon
    exact hj.2 (if_neg fun h => hcon (mem_range.mpr h))

/-- **Lower estimate.** -/
theorem top_lower {K m R q : ℕ} (hqR : q + 1 ≤ R) (hqK : q + 1 ≤ K) (hKm : K < m) {t ρ : ℝ} (ht : 0 < t)
    (ht₂ : t ≤ 2) (hρ : 0 < ρ) {u : ℝ} (hu : 0 ≤ u)
    (h : oneCost m R (topHigh K) (topLow K) 1 t ≤ t + u) :
    back recip q 1 - 2 / √(m:ℝ) ≤ u * t ∧
      topF (u / ρ) ≤ u * t + u * |√(m:ℝ) / K - 1 / ρ| + 2 / √(m:ℝ) + 1 / (q + 1) := by
  have hK : 1 ≤ K := by omega
  have hm : 2 ≤ m := by omega
  have hc := top_caps hK hKm.le
  have hH : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  have ht' : t / √(m:ℝ) ≤ 2 / √(m:ℝ) := div_le_div_of_nonneg_right ht₂ hH.le
  have ht₀ : 0 ≤ t / √(m:ℝ) := (div_pos ht hH).le
  have key : ∀ {x : ℕ → ℝ}, OneList m R x → ∀ {s : ℕ}, 1 ≤ s → s < m →
      oneGain m (topHigh K) 1 x t ≤ u * onePay m (topLow K) x s t := by
    intro x hx s hs hsm
    have h₁ := (le_oneCost hc hm ht hx).trans h
    have h₂ : oneGain m (topHigh K) 1 x t / oneDen m (topLow K) x t ≤ u := by linarith
    rw [div_le_iff₀ (ht.trans_le (le_oneDen hc hm hx ht.le))] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left (oneDen_le hc hs hsm) hu)
  constructor
  · obtain ⟨y, hy, hys, he⟩ := second_list q
    let x : ℕ → ℝ := fun j => if j = 0 then 0 else y (j - 1)
    have hx₀ : ∀ j, 0 ≤ x j := fun j => by simp only [x]; split_ifs; exacts [le_rfl, hy _]
    have hxs : ∀ j, mass x (j + 1) = mass y j := fun j => by
      unfold mass
      rw [sum_range_succ']
      simp [x]
    have hs₁ : mass x (q + 1) ≤ 1 := by
      rw [hxs]; exact (mass_mono hy (Nat.le_succ q)).trans (hys q)
    obtain ⟨hl, hlm⟩ := cut_list (m := m) hqR hx₀ hs₁
    have h₁ := key hl (s := 1) le_rfl (by omega)
    have h₂ : onePay m (topLow K) (fun j => if j < q + 1 then x j else 0) 1 t = t := by
      unfold onePay topLow
      rw [hlm, min_eq_left hK, min_eq_left (by omega : 1 ≤ q + 1)]
      simp [mass, x]
    rw [h₂] at h₁
    refine le_trans ?_ h₁
    refine le_trans ?_ (short_gain hqK (hqK.trans hKm.le) hl.nonneg t)
    rw [hlm, min_self]
    have h₃ : ∑ j ∈ range (q + 1), (if j < q + 1 then x j else 0) *
        (1 / ((j:ℝ) + 1) * (1 - mass (fun j => if j < q + 1 then x j else 0) (j + 1))) = back recip q 1 := by
      rw [← he, sum_range_succ']
      have e₀ : (if 0 < q + 1 then x 0 else 0) = 0 := by simp [x]
      rw [e₀, zero_mul, add_zero]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.mp hj
      rw [if_pos (by omega), hlm, min_eq_left (by omega), hxs]
      have : x (j + 1) = y j := by simp [x]
      rw [this]
      push_cast
      ring
    rw [h₃]
    have := mul_le_mul_of_nonneg_left hs₁ ht₀
    linarith
  · have hz : 0 ≤ u / ρ := div_nonneg hu hρ.le
    refine topF_le fun n₀ x hx hs => (topGain_tail hz hx hs q).trans (add_le_add ?_ le_rfl)
    set n := min n₀ q with hn
    have hnq : n ≤ q := min_le_right _ _
    have hs₁ : mass x n ≤ 1 := (mass_mono hx (min_le_left _ _)).trans hs
    have hX : 0 ≤ mass x n := mass_nonneg hx n
    obtain ⟨hl, hlm⟩ := cut_list (m := m) (R := R) (by omega : n ≤ R) hx hs₁
    have h₁ := key hl hK hKm
    have h₂ : onePay m (topLow K) (fun j => if j < n then x j else 0) K t = t + √(m:ℝ) / K * mass x n := by
      unfold onePay topLow
      rw [hlm, min_self, min_eq_right (by omega : n ≤ K)]
      field_simp
    rw [h₂] at h₁
    have h₃ := (short_gain (K := K) (by omega : n ≤ K) (by omega : n ≤ m) hl.nonneg t).trans h₁
    rw [hlm, min_self] at h₃
    have h₄ : ∑ j ∈ range n, (if j < n then x j else 0) *
        (1 / ((j:ℝ) + 1) * (1 - mass (fun j => if j < n then x j else 0) (j + 1))) = topGain 0 n x := by
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.mp hj
      rw [if_pos hj, hlm, min_eq_left (Nat.succ_le_of_lt hj)]
      ring
    rw [h₄] at h₃
    rw [topGain_split]
    have h₅ := mul_le_mul_of_nonneg_left hs₁ ht₀
    have h₆ : u * mass x n * (√(m:ℝ) / K - 1 / ρ) ≤ u * |√(m:ℝ) / K - 1 / ρ| := by
      have h₇ : u * mass x n ≤ u := mul_le_of_le_one_right hu hs₁
      calc _ ≤ u * mass x n * |√(m:ℝ) / K - 1 / ρ| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hu hX)
        _ ≤ _ := mul_le_mul_of_nonneg_right h₇ (abs_nonneg _)
    have h₇ : u / ρ * mass x n = u * mass x n * (1 / ρ) := by ring
    rw [h₇]
    linarith

end Voting
