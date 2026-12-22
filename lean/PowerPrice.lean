import PowerSums
import PriceSmall

/-! # Total prices of power norms -/

noncomputable section
open Filter Topology
namespace Voting

/-- A sum of a truncated square against a power. -/
def cutSum (β c b h : ℝ) (J : ℕ) : ℝ :=
  h ^ (β - 1) * ∑ j ∈ Finset.Icc 1 J, (j:ℝ) ^ (-β) * max 0 (c - b * j / h) ^ 2

/-- Limit of `cutSum` for `c` fixed and `h` growing. -/
def cutLimit (β c b : ℝ) : ℝ := b ^ 2 * (c / b) ^ (3 - β) * (2 / ((1 - β) * (2 - β) * (3 - β)))

theorem cutSum_expand {β c b h : ℝ} (hh : 0 < h) (hb : 0 < b) (hc : 0 < c) {J : ℕ}
    (hJ : ⌊c * h / b⌋₊ ≤ J) (hn : 0 < ⌊c * h / b⌋₊) :
    cutSum β c b h J =
      c ^ 2 * (((⌊c * h / b⌋₊ : ℕ) / h) ^ (1 - β) *
          (powerSum (1 - β - 1) ⌊c * h / b⌋₊ / (⌊c * h / b⌋₊ : ℝ) ^ (1 - β))) -
        2 * c * b * (((⌊c * h / b⌋₊ : ℕ) / h) ^ (2 - β) *
          (powerSum (2 - β - 1) ⌊c * h / b⌋₊ / (⌊c * h / b⌋₊ : ℝ) ^ (2 - β))) +
        b ^ 2 * (((⌊c * h / b⌋₊ : ℕ) / h) ^ (3 - β) *
          (powerSum (3 - β - 1) ⌊c * h / b⌋₊ / (⌊c * h / b⌋₊ : ℝ) ^ (3 - β))) := by
  set n := ⌊c * h / b⌋₊ with hndef
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ : ∑ j ∈ Finset.Icc 1 J, (j:ℝ) ^ (-β) * max 0 (c - b * j / h) ^ 2 =
      ∑ j ∈ Finset.Icc 1 n, (j:ℝ) ^ (-β) * (c - b * j / h) ^ 2 := by
    symm
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hJ)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : (j:ℝ) ≤ c * h / b := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hj).2
      rw [max_eq_right]
      rw [le_div_iff₀ hb] at hj'
      rw [sub_nonneg, div_le_iff₀ hh]
      linarith
    · intro j hj hj'
      have hj₁ : n < j := by
        simp only [Finset.mem_Icc] at hj hj'
        omega
      have hj₂ : c * h / b < j := (Nat.floor_lt (by positivity)).mp hj₁
      rw [max_eq_left]
      · ring
      · rw [div_lt_iff₀ hb] at hj₂
        rw [sub_nonpos, le_div_iff₀ hh]
        linarith
  have h₂ : ∀ j ∈ Finset.Icc 1 n, (j:ℝ) ^ (-β) * (c - b * j / h) ^ 2 =
      c ^ 2 * (j:ℝ) ^ (1 - β - 1) - 2 * c * (b / h) * (j:ℝ) ^ (2 - β - 1) +
        (b / h) ^ 2 * (j:ℝ) ^ (3 - β - 1) := by
    intro j hj
    have hj₀ : (0:ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    have e₁ : (j:ℝ) ^ (1 - β - 1) = (j:ℝ) ^ (-β) := by congr 1; ring
    have e₂ : (j:ℝ) ^ (2 - β - 1) = (j:ℝ) ^ (-β) * j := by
      rw [← Real.rpow_add_one hj₀.ne']; congr 1; ring
    have e₃ : (j:ℝ) ^ (3 - β - 1) = (j:ℝ) ^ (-β) * j ^ 2 := by
      rw [← Real.rpow_natCast (j:ℝ) 2, ← Real.rpow_add hj₀]; congr 1; push_cast; ring
    rw [e₁, e₂, e₃]
    ring
  have h₃ : ∀ p : ℝ, ((n:ℝ) / h) ^ p * (powerSum (p - 1) n / (n:ℝ) ^ p) =
      powerSum (p - 1) n / h ^ p := by
    intro p
    have : (n:ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hnr p).ne'
    rw [Real.div_rpow hnr.le hh.le]
    field_simp
  rw [h₃, h₃, h₃, cutSum, h₁, Finset.sum_congr rfl h₂, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  change h ^ (β - 1) * (c ^ 2 * powerSum _ n - 2 * c * (b / h) * powerSum _ n +
    (b / h) ^ 2 * powerSum _ n) = _
  have f₁ : h ^ (1 - β) = (h ^ (β - 1))⁻¹ := by rw [← Real.rpow_neg hh.le]; congr 1; ring
  have f₂ : h ^ (2 - β) = (h ^ (β - 1))⁻¹ * h := by
    rw [← f₁, ← Real.rpow_add_one hh.ne']; congr 1; ring
  have f₃ : h ^ (3 - β) = (h ^ (β - 1))⁻¹ * h ^ 2 := by
    rw [← f₁, ← Real.rpow_natCast h 2, ← Real.rpow_add hh]; congr 1; push_cast; ring
  have hp : h ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  rw [f₁, f₂, f₃]
  field_simp

theorem cutSum_tendsto {β : ℝ} (hβ : β < 1) {h c : ℕ → ℝ} {J : ℕ → ℕ} {c₀ b : ℝ}
    (hh : Tendsto h atTop atTop) (hc : Tendsto c atTop (𝓝 c₀)) (hc₀ : 0 < c₀) (hb : 0 < b)
    (hJ : Tendsto (fun m => (J m : ℝ) / h m) atTop atTop) :
    Tendsto (fun m => cutSum β (c m) b (h m) (J m)) atTop (𝓝 (cutLimit β c₀ b)) := by
  set x : ℕ → ℝ := fun m => c m * h m / b with hx
  have hxt : Tendsto x atTop atTop := (hc.pos_mul_atTop hc₀ hh).atTop_div_const hb
  set n : ℕ → ℕ := fun m => ⌊x m⌋₊ with hn
  have hnt : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp hxt
  have hr : Tendsto (fun m => (n m : ℝ) / h m) atTop (𝓝 (c₀ / b)) := by
    have h₁ : Tendsto (fun m => (n m : ℝ) / x m * (c m / b)) atTop (𝓝 (1 * (c₀ / b))) :=
      ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hxt).mul (hc.div_const b)
    rw [one_mul] at h₁
    refine h₁.congr' ?_
    filter_upwards [hh.eventually_gt_atTop 0, hc.eventually_const_lt hc₀] with m h₂ h₃
    simp only [hx]
    field_simp
  have hrpos : 0 < c₀ / b := div_pos hc₀ hb
  have hterm : ∀ p : ℝ, 0 < p → Tendsto (fun m => ((n m : ℝ) / h m) ^ p *
      (powerSum (p - 1) (n m) / (n m : ℝ) ^ p)) atTop (𝓝 ((c₀ / b) ^ p * (1 / p))) := fun p hp =>
    (hr.rpow_const (Or.inl hrpos.ne')).mul ((powerSum_tendsto hp).comp hnt)
  have hlim := (((hc.pow 2).mul (hterm (1 - β) (by linarith))).sub
    (((hc.const_mul 2).mul_const b).mul (hterm (2 - β) (by linarith)))).add
      ((tendsto_const_nhds (x := b ^ 2)).mul (hterm (3 - β) (by linarith)))
  have hval : c₀ ^ 2 * ((c₀ / b) ^ (1 - β) * (1 / (1 - β))) -
      2 * c₀ * b * ((c₀ / b) ^ (2 - β) * (1 / (2 - β))) +
        b ^ 2 * ((c₀ / b) ^ (3 - β) * (1 / (3 - β))) = cutLimit β c₀ b := by
    set r := c₀ / b with hrdef
    have e : c₀ = r * b := by rw [hrdef]; field_simp
    have e₂ : r ^ (2 - β) = r ^ (1 - β) * r := by
      rw [← Real.rpow_add_one hrpos.ne']; congr 1; ring
    have e₃ : r ^ (3 - β) = r ^ (1 - β) * r ^ 2 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hrpos]; congr 1; push_cast; ring
    have h₁ : 1 - β ≠ 0 := by linarith
    have h₂ : 2 - β ≠ 0 := by linarith
    have h₃ : 3 - β ≠ 0 := by linarith
    rw [cutLimit, ← hrdef, e₂, e₃, e]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hh.eventually_gt_atTop 0, hc.eventually_const_lt hc₀,
    hc.eventually_lt_const (by linarith : c₀ < 2 * c₀), hJ.eventually_ge_atTop (2 * c₀ / b),
    hnt.eventually_gt_atTop 0] with m h₁ h₂ h₃ h₄ h₅
  refine (cutSum_expand h₁ hb h₂ ?_ h₅).symm
  refine Nat.cast_le.mp (le_trans (Nat.floor_le (by positivity)) ?_ : ((n m : ℕ) : ℝ) ≤ J m)
  rw [div_le_div_iff₀ hb h₁] at h₄
  rw [div_le_iff₀ hb]
  nlinarith

/-- A power below one is at most a small multiple of its base plus a constant. -/
theorem rpow_le_small {β θ : ℝ} (hβ₀ : 0 ≤ β) (hβ : β < 1) (hθ : 0 < θ) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 0 < x → x ^ β ≤ θ * x + K := by
  refine ⟨(θ ^ (-1 / (1 - β))) ^ β, by positivity, fun x hx => ?_⟩
  rcases le_total (θ ^ (-1 / (1 - β))) x with h | h
  · have h₁ : x ^ (β - 1) ≤ θ := by
      have h₂ := Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith : β - 1 ≤ 0)
      rw [← Real.rpow_mul hθ.le] at h₂
      have : -1 / (1 - β) * (β - 1) = 1 := by
        have : 1 - β ≠ 0 := by linarith
        field_simp; ring
      rwa [this, Real.rpow_one] at h₂
    have h₂ : x ^ β = x ^ (β - 1) * x := by
      rw [← Real.rpow_add_one hx.ne']; congr 1; ring
    rw [h₂]
    have := mul_le_mul_of_nonneg_right h₁ hx.le
    have : 0 ≤ (θ ^ (-1 / (1 - β))) ^ β := by positivity
    linarith
  · have := Real.rpow_le_rpow hx.le h hβ₀
    have := mul_pos hθ hx
    linarith

end Voting
