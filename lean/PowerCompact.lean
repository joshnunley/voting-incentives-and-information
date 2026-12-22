import PowerValue
import AnyPower
import NormFrontier

/-! # One rule for all powers, and the price of a known power -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- **Finitely many domains suffice.** The guarantees are closed conditions on a compact set of
rules. -/
theorem compact_family {m : ℕ} {L : Type*} (D : L → Domain m) (c : L → ℝ)
    (h : ∀ s : Finset L, ∃ f : Rule m, f.Valid ∧ ∀ l ∈ s, Meets f (D l) (c l)) :
    ∃ f : Rule m, f.Valid ∧ ∀ l, Meets f (D l) (c l) := by
  have happ : ∀ n (P : Profile n m) a, Continuous fun f : Rule m => f n P a := fun n P a =>
    (continuous_apply a).comp ((continuous_apply P).comp (continuous_apply n))
  have hbox : IsCompact {f : Rule m | ∀ n P a, f n P a ∈ Set.Icc (0:ℝ) 1} := by
    have h₁ : IsCompact (Set.univ.pi fun n : ℕ => Set.univ.pi fun _ : Profile n m =>
        Set.univ.pi fun _ : Fin m => Set.Icc (0:ℝ) 1) :=
      isCompact_univ_pi fun n => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    convert h₁ using 1
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
  have hclosed : IsClosed {f : Rule m | f.Valid} := by
    have e : {f : Rule m | f.Valid} = ⋂ (n : ℕ) (P : Profile n m),
        ((⋂ a, {f : Rule m | 0 ≤ f n P a}) ∩ {f : Rule m | ∑ a, f n P a = 1}) := by
      ext f; simp [Rule.Valid, Lottery]
    rw [e]
    refine isClosed_iInter fun n => isClosed_iInter fun P => IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun a => isClosed_le continuous_const (happ n P a)
    · exact isClosed_eq (continuous_finsetSum _ fun a _ => happ n P a) continuous_const
  have hvalid : IsCompact {f : Rule m | f.Valid} := by
    refine hbox.of_isClosed_subset hclosed fun f hf n P a => ⟨(hf n P).1 a, ?_⟩
    rw [← (hf n P).2]
    exact Finset.single_le_sum (fun b _ => (hf n P).1 b) (Finset.mem_univ a)
  have hmeets : ∀ l, IsClosed {f : Rule m | Meets f (D l) (c l)} := by
    intro l
    have e : {f : Rule m | Meets f (D l) (c l)} = ⋂ (n : ℕ) (_ : 0 < n) (P : Profile n m)
        (u : Fin n → Util m) (_ : Admissible (D l) P u) (a : Fin m),
          {f : Rule m | welfare u a ≤ c l * expected (f n P) u} := by
      ext f; simp [Meets]
    rw [e]
    refine isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun P =>
      isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun a => ?_
    refine isClosed_le continuous_const (continuous_const.mul ?_)
    exact continuous_finsetSum _ fun b _ => (happ n P b).mul continuous_const
  obtain ⟨f, hf, hf'⟩ := hvalid.inter_iInter_nonempty (fun l => {f : Rule m | Meets f (D l) (c l)})
    hmeets fun s => by
      obtain ⟨f, hf, hfs⟩ := h s
      exact ⟨f, hf, Set.mem_iInter₂.mpr hfs⟩
  exact ⟨f, hf, fun l => Set.mem_iInter.mp hf' l⟩

/-! ### Power norms in the program -/

theorem longLen_le : ∀ᶠ m : ℕ in atTop, longLen m ≤ m := by
  filter_upwards [lower_numbers one_pos 0, eventually_ge_atTop 1] with m h hm
  have h₁ : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have := (h.2.2 _ h₁ (by linarith)).2.2
  norm_num at this
  have h₂ : (longLen m : ℝ) ≤ m := by linarith
  exact_mod_cast h₂

/-- `1/p` for a listed power. -/
def expo (p : Powers) : ℝ := powExp (p : ℝ≥0∞)

theorem expo_mem (p : Powers) : expo p ∈ Set.Icc (0:ℝ) 1 := powExp_bounds _

theorem power_ratio (p : Powers) {m K : ℕ} (hK : 1 ≤ K) (hKm : K ≤ m) :
    (powNorm p m).ratio K = powRatio (expo p) K := by
  rw [SymNorm.ratio, powNorm_prefix _ hK hKm, powRatio, expo]

theorem power_mix {Λ : Type} [Fintype Λ] [Nonempty Λ] (p : Λ → Powers) (d : Λ → ℝ) {m : ℕ}
    (hL : 1 ≤ longLen m) (hLm : longLen m ≤ m) :
    mixValue (fun l => (powNorm (p l) m).prefixNorm) d
      (fun l => (powNorm (p l) m).ratio (longLen m)) m =
      mixValue (powScale fun l => expo (p l)) d (powRatios (fun l => expo (p l)) m) m := by
  have e : (fun l => (powNorm (p l) m).ratio (longLen m)) = powRatios (fun l => expo (p l)) m := by
    funext l; exact power_ratio _ hL hLm
  rw [e]
  exact mixValue_congr fun l j hj => powNorm_prefix _ (by omega) (by omega)

/-- Theorem 20 for finite lists of powers. -/
theorem power_norm {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (_ : NeZero m) (Λ : Type)
    (_ : Fintype Λ) (_ : Nonempty Λ) (p : Λ → Powers) (z : Λ → Bool) (d : Λ → ℝ),
    (∀ l, 0 < d l) → (∀ l, d l ≤ 1) → (∃ l, d l = 1) →
    (∃ f : Rule m, f.Valid ∧ cost (fun l => (powNorm (p l) m).domain (z l)) d f ≤
      ENNReal.ofReal ((2 * √(mixValue (powScale fun l => expo (p l)) d
        (powRatios (fun l => expo (p l)) m) m) + ε) * √m)) ∧
    ∀ f : Rule m, f.Valid →
      ENNReal.ofReal ((2 * √(mixValue (powScale fun l => expo (p l)) d
        (powRatios (fun l => expo (p l)) m) m) - ε) * √m) ≤
          cost (fun l => (powNorm (p l) m).flatDomain) d f := by
  obtain ⟨δ, hδ, h⟩ := full_norm hε
  filter_upwards [h, powRatio_stable hδ, longLen_le, sqrt_large] with m hm hs hLm hw hz Λ _ _ p z d
    hd hd₁ hd₂
  have hS : shortLen m ≤ longLen m := by
    have h₁ := one_le_pow₀ (n := 3) hw.1
    have h₂ : (shortLen m : ℝ) ≤ longLen m := by
      refine (Nat.floor_le (by positivity)).trans (le_trans ?_ (Nat.le_ceil _))
      exact (div_le_self (by positivity) h₁).trans (le_mul_of_one_le_right (by positivity) h₁)
    exact_mod_cast h₂
  have := hm hz Λ inferInstance inferInstance (fun l => powNorm (p l) m) z d hd hd₁ hd₂ fun l => by
    rw [power_ratio _ hs.1 (hS.trans hLm), power_ratio _ hs.2.1 hLm]
    exact hs.2.2 _ (expo_mem _).2
  rwa [power_mix p d hs.2.1 hLm] at this

/-- The value of the program for one power. -/
def onePower (p : Powers) (m : ℕ) : ℝ := powValue (expo p) (powRatio (expo p) (longLen m)) m

/-- **The price of a known power**, with an error that is uniform over all powers. -/
theorem known_price {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (_ : NeZero m) (p : Powers)
    (b : Bool), ENNReal.ofReal ((2 * √(onePower p m) - ε) * √m) ≤ optimal ((powNorm p m).domain b) ∧
      optimal ((powNorm p m).domain b) ≤ ENNReal.ofReal ((2 * √(onePower p m) + ε) * √m) := by
  filter_upwards [power_norm hε, powRatio_stable one_pos] with m hm hs hz p b
  obtain ⟨⟨f, hf, h₁⟩, h₂⟩ := hm hz Unit inferInstance inferInstance (fun _ => p) (fun _ => b)
    (fun _ => 1) (fun _ => one_pos) (fun _ => le_rfl) ⟨(), rfl⟩
  have hc : ∀ (D : Domain m) (g : Rule m), cost (fun _ : Unit => D) (fun _ => 1) g =
      distortion g D := fun D g => by simp [cost]
  rw [known_value (expo_mem p) hs.2.1] at h₁ h₂
  rw [hc] at h₁
  constructor
  · refine le_iInf₂ fun g hg => (h₂ g hg).trans ?_
    rw [hc]
    exact distortion_mono ((powNorm p m).flatDomain_subset b)
  · exact (iInf₂_le f hf).trans h₁

theorem onePower_target (p : Powers) (m : ℕ) : powTarget (expo p) m = 1 / (2 * √(onePower p m)) := rfl

/-- Targets of powers are bounded. -/
theorem target_bound {e η : ℝ} {r m : ℕ} (h : Near e r m η) (he : 1 ≤ e) (he' : e ≤ 1.004) {β : ℝ}
    (hβ : β ∈ Set.Icc (0:ℝ) 1) : 0 < powTarget β m ∧ powTarget β m ≤ 5 / 4 := by
  have hV := powValue_pos (α := powRatio β (longLen m)) hβ.1 (by have := h.size; omega : 2 ≤ m)
  refine ⟨one_div_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hV)), ?_⟩
  have h₁ := h.second.trans (mul_le_mul_of_nonneg_left
    (powValue_ge hβ (powRatio_pos h.len β).le m).2 (sq_nonneg e))
  have h₂ : 0.16 ≤ powValue β (powRatio β (longLen m)) m := by
    have h₃ : e ^ 2 ≤ 1.008016 := by nlinarith
    have := mul_le_mul_of_nonneg_right h₃ hV.le
    have := second_num.1
    linarith
  have h₄ : 0.4 ≤ √(powValue β (powRatio β (longLen m)) m) := by
    refine Real.le_sqrt_of_sq_le (le_trans (by norm_num) h₂)
  rw [powTarget, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- **One rule for all powers.** -/
theorem all_rule {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (_ : NeZero m) (z : Powers → Bool),
    ∃ f : Rule m, f.Valid ∧ ∀ p, Meets f (powerDomain m z p)
      ((allPowersConst + ε) * (2 * √(onePower p m) * √m)) := by
  set δ := min (ε / 4) ((ε / 8) ^ 2) with hδ
  have hδ₀ : 0 < δ := lt_min (by linarith) (by positivity)
  filter_upwards [power_norm hδ₀, all_value hδ₀, near_eventually (show (1:ℝ) < 1.004 by norm_num)
    one_pos 0, longLen_le] with m h₁ h₂ h₃ hLm hz z
  have hm₀ : (0:ℝ) < m := by have := h₃.size; exact_mod_cast (by omega : 0 < m)
  have hsm : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm₀
  refine compact_family _ _ fun s => ?_
  -- add one power, so the list is not empty
  classical
  let Λ : Type := {p : Powers // p ∈ insert ⟨1, le_rfl⟩ s}
  let _ : Fintype Λ := Finset.Subtype.fintype _
  have : Nonempty Λ := ⟨⟨⟨1, le_rfl⟩, Finset.mem_insert_self _ _⟩⟩
  have hd := fun l : Λ => target_bound h₃ (by norm_num) le_rfl (expo_mem l.1)
  obtain ⟨l₀, hl₀⟩ := Finite.exists_max fun l : Λ => powTarget (expo l.1) m
  set T := powTarget (expo l₀.1) m with hT
  have hT₀ : 0 < T := (hd l₀).1
  have hT₁ : T ≤ 5 / 4 := (hd l₀).2
  obtain ⟨⟨f, hf, h₄⟩, _⟩ := h₁ hz Λ inferInstance inferInstance (fun l => l.1) (fun l => z l.1)
    (fun l => powTarget (expo l.1) m / T) (fun l => div_pos (hd l).1 hT₀)
    (fun l => (div_le_one hT₀).mpr (hl₀ l)) ⟨l₀, div_self hT₀.ne'⟩
  have h₅ := h₂ Λ inferInstance inferInstance (fun l => expo l.1) (fun l => expo_mem _) T hT₀ hT₁ hl₀
  refine ⟨f, hf, fun p hp => ?_⟩
  set W := mixValue (powScale fun l : Λ => expo l.1) (fun l => powTarget (expo l.1) m / T)
    (powRatios (fun l : Λ => expo l.1) m) m with hW
  have hW₀ := Real.sqrt_nonneg W
  have hcpos : 0 < (2 * √W + δ) * √(m:ℝ) := mul_pos (by linarith) hsm
  have h₆ := (cost_le_iff (fun l : Λ => div_pos (hd l).1 hT₀) hf hcpos).mp h₄
    ⟨p, Finset.mem_insert_of_mem hp⟩
  refine Meets.mono hf h₆ ?_
  change (2 * √W + δ) * √(m:ℝ) / (powTarget (expo p) m / T) ≤ _
  have hV : 0 < √(onePower p m) := by
    have := (hd ⟨p, Finset.mem_insert_of_mem hp⟩).1
    rw [onePower_target] at this
    by_contra hn
    have : √(onePower p m) = 0 := le_antisymm (not_lt.mp hn) (Real.sqrt_nonneg _)
    simp_all
  have hTW : T * √W ≤ √critK + ε / 8 := by
    have hK : 0 ≤ critK := by linarith [critK_num]
    have h₇ : √W ≤ √((critK + δ) / T ^ 2) := Real.sqrt_le_sqrt h₅
    rw [Real.sqrt_div' _ (sq_nonneg T), Real.sqrt_sq hT₀.le, le_div_iff₀ hT₀] at h₇
    have h₈ : √(critK + δ) ≤ √critK + √δ := sqrt_add_le_add hK hδ₀.le
    have h₉ : √δ ≤ ε / 8 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, min_le_right _ _⟩
    linarith
  have hTd : T * δ ≤ 5 / 4 * (ε / 4) := mul_le_mul hT₁ (min_le_left _ _) hδ₀.le (by norm_num)
  have e : (2 * √W + δ) * √(m:ℝ) / (powTarget (expo p) m / T) =
      (2 * (T * √W) + T * δ) * (2 * √(onePower p m) * √m) := by
    rw [onePower_target]; field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [allPowersConst_eq]
  linarith

end Voting
