import FullCaps
import FullIntegral

/-! # Unit sum (Proposition 8) -/

noncomputable section
open scoped ENNReal
open Filter Topology
namespace Voting
variable {m : ℕ}

theorem card_prefix (p : Ballot m) (a : Fin m) :
    (Finset.univ.filter fun b => p b ≤ p a).card = p a + 1 := by
  rw [← Fin.card_Iic (p a), ← Finset.card_map p.toEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
    Equiv.coe_toEmbedding]
  exact ⟨fun ⟨b, hb, h⟩ => h ▸ hb, fun h => ⟨p.symm x, by simpa using h, by simp⟩⟩

theorem prefix_mass {p : Ballot m} {u : Util m} (hu : Consistent p u) (a : Fin m) :
    ((p a : ℕ) + 1 : ℝ) * u a ≤ ∑ b, u b := by
  calc ((p a : ℕ) + 1 : ℝ) * u a = ∑ b with p b ≤ p a, u a := by
        rw [Finset.sum_const, card_prefix, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ b with p b ≤ p a, u b :=
        Finset.sum_le_sum fun b hb => hu.2 b a (Finset.mem_filter.mp hb).2
    _ ≤ ∑ b, u b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun b _ _ => hu.1 b

theorem unitSum_capped : Capped (unitSum m) recip := by
  intro p u hu hc a
  have h := prefix_mass hc a
  have hs : ∑ b, u b = 1 := hu
  rw [hs] at h
  rw [recip, le_div_iff₀ (by positivity)]
  linarith

theorem flat_sum (S : Finset (Fin m)) (h : ℝ) : ∑ a, (if a ∈ S then h else 0) = S.card * h := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 3
  ext; simp

theorem unitSum_flat {k : ℕ} (hk : 0 < k) : Flat (unitSum m) k (1 / (k:ℝ)) := by
  intro S hS
  have hkR : (k:ℝ) ≠ 0 := by positivity
  change ∑ a, _ = (1:ℝ)
  rw [flat_sum, hS]
  field_simp

/-- **Proposition 8.** For unit sum the optimal distortion is between `κ√m - 10` and `κ√m`. -/
theorem unit_sum_optimal [NeZero m] :
    ENNReal.ofReal (kappa * √m - 10) ≤ optimal (unitSum m) ∧
      optimal (unitSum m) ≤ ENNReal.ofReal (kappa * √m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr hmR
  constructor
  · set r := ⌊√(m:ℝ)⌋₊ with hr
    have hr₁ : (r:ℝ) ≤ √m := Nat.floor_le (by linarith)
    have hr₂ : √(m:ℝ) < r + 1 := Nat.lt_floor_add_one _
    have hrpos : 0 < r := Nat.floor_pos.mpr hs1
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (caps_lower (g := recip) recip_pos
      recip_antitone hrpos hm recip_zero (fun j _ => ?_) (fun k hk _ => unitSum_flat (by omega))
      (S₀ := 1) ?_)
    · have h₃ := sqrt_close expConst_bounds.1 (back_bounds recip_pos recip_antitone r 0).1 r m
        (capValue_recip r).2
      change _ ≤ 2 * √(m * capValue recip r) at h₃
      have h₄ : 2 * √(m:ℝ) / (r + 1) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h₅ : 4 * (r:ℝ) / √m ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      rw [kappa_mul _ (by linarith)]
      linarith
    · have := unitSum_flat (m := m) (Nat.succ_pos j)
      push_cast at this
      exact this
    · intro x _ hc
      have : ∀ j ∈ Finset.range r, ((j:ℝ) + 1) * (recip j * x j) = x j := by
        intro j _
        unfold recip
        field_simp
      rw [Finset.sum_congr rfl this]
      have := hc (r - 1)
      rwa [cum, Nat.sub_add_cancel hrpos] at this
  · obtain ⟨f, hf, h⟩ := caps_upper (m := m) recip_pos recip_antitone recip_zero.ge unitSum_capped
      fun u hu _ => le_of_eq (Eq.symm hu)
    have hC : 1 / 4 ≤ capValue recip m := by
      obtain ⟨l, hl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      rw [hl]; exact capValue_ge recip_pos recip_antitone recip_zero.ge l
    have hp : (0:ℝ) < m * capValue recip m := mul_pos (by linarith) (by linarith)
    refine (optimal_le hf (by have := Real.sqrt_pos.mpr hp; linarith) h).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [kappa_mul _ (by linarith)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) two_pos.le
    exact mul_le_mul_of_nonneg_left (capValue_recip m).1 (by linarith)

/-- Two-sided finite bounds give the leading constant. -/
theorem leading {F : ℕ → ℝ≥0∞} {c K : ℝ} (hc : 0 ≤ c)
    (h : ∀ m : ℕ, 0 < m → ENNReal.ofReal (c * √m - K * (m:ℝ) ^ (1 / 4 : ℝ)) ≤ F m ∧
      F m ≤ ENNReal.ofReal (c * √m)) :
    Tendsto (fun m => (F m).toReal / √m) atTop (𝓝 c) := by
  have h₀ : Tendsto (fun m : ℕ => c - K * ((m:ℝ) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 c) := by
    have h₁ : Tendsto (fun m : ℕ => ((m:ℝ) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using tendsto_const_nhds.sub (h₁.const_mul K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
    have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hmR
    have hq : 0 < (m:ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hmR _
    have hq2 : √(m:ℝ) = (m:ℝ) ^ (1 / 4 : ℝ) * (m:ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hmR, Real.sqrt_eq_rpow]; norm_num
    obtain ⟨h₁, h₂⟩ := h m hm
    have hfin : F m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂
    have h₃ := (ENNReal.ofReal_le_iff_le_toReal hfin).mp h₁
    rw [le_div_iff₀ hs]
    refine le_trans (le_of_eq ?_) h₃
    rw [sub_mul]
    congr 1
    rw [hq2]; field_simp
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
    have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hmR
    rw [div_le_iff₀ hs]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc hs.le) (h m hm).2

/-- **Theorem 1, first row, unit sum**: `optimal ~ κ √m`. -/
theorem unit_sum_leading :
    Tendsto (fun m => (optimal (unitSum m)).toReal / √m) atTop (𝓝 kappa) := by
  refine leading (K := 10) (by linarith [kappa_bounds.1]) fun m hm => ?_
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨h₁, h₂⟩ := unit_sum_optimal (m := m)
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) h₁, h₂⟩
  have : 1 ≤ (m:ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
  linarith

end Voting
#print axioms Voting.unit_sum_optimal
#print axioms Voting.unit_sum_leading
