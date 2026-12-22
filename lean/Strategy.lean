import SPMain
import FullSum

/-! # Truthfulness through prefixes, and strict utilities

Two remarks of Section 2 and one of Section 6. A lottery rule is truthful exactly when no
misreport raises the probability of a true prefix, and one domain that contains a positive multiple
of every proper prefix already gives this. Requiring strictly different utilities does not change
the distortion of any rule under unit sum or unit range. -/

noncomputable section
open scoped ENNReal
open Filter Topology
namespace Voting
variable {m : ℕ}

/-- The mean of a consistent utility is a nonnegative combination of prefix probabilities. -/
theorem layers (p : Ballot m) (u : Util m) (q : Fin m → ℝ) :
    ∑ x, q x * u x = ∑ l ∈ Finset.range m,
      ((if h : l < m then u (p.symm ⟨l, h⟩) else 0) -
        (if h : l + 1 < m then u (p.symm ⟨l + 1, h⟩) else 0)) *
          ∑ x with (p x : ℕ) < l + 1, q x := by
  set U : ℕ → ℝ := fun l => if h : l < m then u (p.symm ⟨l, h⟩) else 0 with hU
  have h₁ : ∀ x, u x = ∑ l ∈ Finset.range m, if (p x : ℕ) < l + 1 then U l - U (l + 1) else 0 := by
    intro x
    have h₂ : (Finset.range m).filter (fun l => (p x : ℕ) < l + 1) = Finset.Ico (p x : ℕ) m := by
      ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    have h₃ := Finset.sum_Ico_sub U (p x).isLt.le
    have h₄ : U m = 0 := by simp [hU]
    have h₅ : U (p x) = u x := by simp [hU]
    rw [← Finset.sum_filter, h₂, ← h₅]
    have h₆ : ∑ l ∈ Finset.Ico (p x : ℕ) m, (U l - U (l + 1)) =
        -∑ l ∈ Finset.Ico (p x : ℕ) m, (U (l + 1) - U l) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h₆, h₃, h₄]; ring
  change _ = ∑ l ∈ Finset.range m, (U l - U (l + 1)) * ∑ x with (p x : ℕ) < l + 1, q x
  simp only [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h₁ x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-- If no misreport raises the probability of a true prefix, the rule is truthful for every
domain of weakly decreasing nonnegative utilities. -/
theorem truthful_of_ordinal {f : Rule m} (h : ∀ n, OrdinalSP (f n)) (D : Domain m) :
    Truthful f D := by
  intro n P i p u _ hu
  rw [layers (P i) u, layers (P i) u]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (h n P i p (l + 1)) ?_
  have hlm := Finset.mem_range.mp hl
  rw [dif_pos hlm, sub_nonneg]
  split_ifs with h₂
  · refine hu.2 _ _ ?_
    simp only [Equiv.apply_symm_apply, Fin.mk_le_mk]; omega
  · exact hu.1 _

/-- **Strategyproofness through prefixes.** In a domain that contains a positive multiple of every
proper prefix, truthfulness says exactly that no misreport raises the probability of a true
prefix. -/
theorem truthful_iff {f : Rule m} (hf : f.Valid) {D : Domain m}
    (hD : ∀ l, 1 ≤ l → l < m → ∃ c, 0 < c ∧ Flat D l c) :
    Truthful f D ↔ ∀ n, OrdinalSP (f n) :=
  ⟨fun h => h.ordinal hf hD, fun h => truthful_of_ordinal h D⟩

theorem binary_flat {l : ℕ} (hl : 1 ≤ l) (hlm : l < m) : Flat (binary m) l 1 := by
  intro S hS
  refine ⟨fun a => ?_, ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨a, if_pos ha⟩
  · by_contra h
    push Not at h
    have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a => by
      by_contra ha; exact h a (if_neg ha)
    rw [this, Finset.card_univ, Fintype.card_fin] at hS
    omega

/-- The equivalence in the main domains: unit sum, unit range, binary utilities, and every
normalization by a symmetric norm. Hence truthfulness in any one of them gives it in all. -/
theorem truthful_domains [NeZero m] {f : Rule m} (hf : f.Valid) :
    (Truthful f (unitSum m) ↔ ∀ n, OrdinalSP (f n)) ∧
    (Truthful f (unitRange m) ↔ ∀ n, OrdinalSP (f n)) ∧
    (Truthful f (binary m) ↔ ∀ n, OrdinalSP (f n)) ∧
    ∀ (N : SymNorm m) (z : Bool), Truthful f (N.domain z) ↔ ∀ n, OrdinalSP (f n) := by
  refine ⟨truthful_iff hf fun l hl _ => ⟨1 / l, by positivity, unitSum_flat hl⟩,
    truthful_iff hf fun l hl hlm => ⟨1, one_pos, fun S hS =>
      binary_subset_unitRange (binary_flat hl hlm S hS)⟩,
    truthful_iff hf fun l hl hlm => ⟨1, one_pos, binary_flat hl hlm⟩, fun N z =>
    truthful_iff hf fun l hl hlm => ⟨1 / N.prefixNorm l, one_div_pos.mpr (N.prefixNorm_pos hl), ?_⟩⟩
  intro S hS
  exact N.flatDomain_subset z (N.flatDomain_flat hl hlm S hS)

section
variable {n : ℕ}

/-- The mixture of two utilities. -/
def blendUtil (t : ℝ) (u v : Util m) : Util m := fun a => (1 - t) * u a + t * v a

theorem welfare_blend (t : ℝ) (u v : Fin n → Util m) (a : Fin m) :
    welfare (fun i => blendUtil t (u i) (v i)) a = (1 - t) * welfare u a + t * welfare v a := by
  unfold welfare blendUtil
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem expected_blend (t : ℝ) (q : Fin m → ℝ) (u v : Fin n → Util m) :
    expected q (fun i => blendUtil t (u i) (v i)) =
      (1 - t) * expected q u + t * expected q v := by
  unfold expected
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [welfare_blend]; ring

/-- A part of a domain that can be reached from every utility along a segment has the same
worst case. -/
theorem distortion_dense {f : Rule m} (hf : f.Valid) {D E : Domain m} (hED : E ⊆ D)
    (h : ∀ (p : Ballot m) (u : Util m), u ∈ D → Consistent p u → ∃ v : Util m,
      ∀ t : ℝ, 0 < t → t ≤ 1 → blendUtil t u v ∈ E ∧ Consistent p (blendUtil t u v)) :
    distortion f E = distortion f D := by
  refine le_antisymm (distortion_mono hED) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  set c : ℝ := (distortion f E).toReal + ε with hc
  have hc₀ : 0 < c := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hε)
  have e : ENNReal.ofReal c = distortion f E + ε := by
    rw [hc, ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε), ENNReal.ofReal_toReal hfin.ne,
      ENNReal.ofReal_coe_nnreal]
  rw [← e, distortion_le_iff hf hc₀]
  have hE : Meets f E c := (distortion_le_iff hf hc₀).mp (by rw [e]; exact le_self_add)
  intro n hn P u hu a
  choose v hv using fun i => h (P i) (u i) (hu i).1 (hu i).2
  set x := welfare u a - c * expected (f n P) u with hx
  set y := welfare v a - c * expected (f n P) v with hy
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → x ≤ (x - y) * t := by
    intro t ht ht₁
    have h₁ := hE n hn P (fun i => blendUtil t (u i) (v i))
      (fun i => hv i t ht ht₁) a
    rw [welfare_blend, expected_blend] at h₁
    rw [hx, hy]; linarith
  have h₂ : x ≤ 0 := by
    have h₃ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x - y)
    rw [mul_zero] at h₃
    refine ge_of_tendsto' h₃ fun k => key _ (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  linarith

/-- Mixing in a strictly decreasing utility makes the utility strictly decreasing. -/
theorem blend_strict {p : Ballot m} {u v : Util m} (hu : Consistent p u) (hv₀ : ∀ a, 0 ≤ v a)
    (hv : ∀ a b, p a < p b → v b < v a) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    Function.Injective (blendUtil t u v) ∧ Consistent p (blendUtil t u v) := by
  have h₁ : ∀ a b, p a < p b → blendUtil t u v b < blendUtil t u v a := fun a b hab =>
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hu.2 a b hab.le) (by linarith))
      (mul_lt_mul_of_pos_left (hv a b hab) ht)
  refine ⟨fun a b hab => ?_, fun a => add_nonneg (mul_nonneg (by linarith) (hu.1 a))
    (mul_nonneg ht.le (hv₀ a)), fun a b hab => ?_⟩
  · rcases lt_trichotomy (p a) (p b) with h | h | h
    · exact absurd hab (h₁ a b h).ne'
    · exact p.injective h
    · exact absurd hab (h₁ b a h).ne
  · rcases hab.lt_or_eq with h | h
    · exact (h₁ a b h).le
    · rw [p.injective h]

/-- **Strict utilities.** Under unit sum and under unit range, allowing only utilities that differ
strictly between candidates leaves the distortion of every rule unchanged. -/
theorem strict_utilities {f : Rule m} (hf : f.Valid) :
    distortion f {u ∈ unitSum m | Function.Injective u} = distortion f (unitSum m) ∧
    distortion f {u ∈ unitRange m | Function.Injective u} = distortion f (unitRange m) := by
  constructor
  · refine distortion_dense hf (fun u hu => hu.1) fun p u huD hu => ?_
    set S : ℝ := ∑ b, ((m:ℝ) - (p b : ℕ)) with hS
    have hpos : ∀ b, 0 < (m:ℝ) - (p b : ℕ) := fun b =>
      sub_pos.mpr (Nat.cast_lt.mpr (p b).isLt)
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h₂ : ∑ a, u a = 1 := huD
      rw [h, Finset.sum_empty] at h₂
      exact zero_ne_one h₂
    have hSp : 0 < S := Finset.sum_pos (fun b _ => hpos b) hne
    refine ⟨fun a => ((m:ℝ) - (p a : ℕ)) / S, fun t ht ht₁ => ?_⟩
    obtain ⟨h₁, h₂⟩ := blend_strict (v := fun a => ((m:ℝ) - (p a : ℕ)) / S) hu
      (fun a => (div_pos (hpos a) hSp).le) (fun a b hab =>
        div_lt_div_of_pos_right (sub_lt_sub_left (Nat.cast_lt.mpr hab) _) hSp) ht ht₁
    refine ⟨⟨?_, h₁⟩, h₂⟩
    have h₃ : ∑ a, u a = 1 := huD
    change ∑ a, ((1 - t) * u a + t * (((m:ℝ) - (p a : ℕ)) / S)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, h₃, ← hS,
      div_self hSp.ne']
    ring
  · refine distortion_dense hf (fun u hu => hu.1) fun p u huD hu => ?_
    obtain ⟨hle, ⟨a₁, ha₁⟩, a₀, ha₀⟩ := huD
    have hne : a₁ ≠ a₀ := fun h => by rw [h, ha₀] at ha₁; exact zero_ne_one ha₁
    have hm : 2 ≤ m := by
      by_contra h
      have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr (by omega)
      exact hne (Subsingleton.elim _ _)
    have hd : (0:ℝ) < m - 1 := by
      have : (2:ℝ) ≤ m := by exact_mod_cast hm
      linarith
    set v : Util m := fun a => 1 - (p a : ℕ) / ((m:ℝ) - 1) with hv
    have hv₀ : ∀ a, 0 ≤ v a := fun a => by
      rw [hv]; dsimp only
      rw [sub_nonneg, div_le_one hd, le_sub_iff_add_le]
      exact_mod_cast (p a).isLt
    have hv₁ : ∀ a, v a ≤ 1 := fun a => sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hd.le)
    refine ⟨v, fun t ht ht₁ => ?_⟩
    obtain ⟨h₁, h₂⟩ := blend_strict (v := v) hu hv₀ (fun a b hab =>
      sub_lt_sub_left (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hd) _) ht ht₁
    refine ⟨⟨⟨fun a => ?_, ?_, ?_⟩, h₁⟩, h₂⟩
    · have := mul_le_mul_of_nonneg_left (hle a) (by linarith : 0 ≤ 1 - t)
      have := mul_le_mul_of_nonneg_left (hv₁ a) ht.le
      unfold blendUtil; linarith
    · refine ⟨p.symm ⟨0, by omega⟩, ?_⟩
      have h₃ : u (p.symm ⟨0, by omega⟩) = 1 := le_antisymm (hle _)
        (ha₁ ▸ hu.2 _ _ (by rw [Equiv.apply_symm_apply]; exact Nat.zero_le _))
      have h₄ : v (p.symm ⟨0, by omega⟩) = 1 := by simp [hv]
      unfold blendUtil; rw [h₃, h₄]; ring
    · refine ⟨p.symm ⟨m - 1, by omega⟩, ?_⟩
      have h₃ : u (p.symm ⟨m - 1, by omega⟩) = 0 := le_antisymm
        (ha₀ ▸ hu.2 _ _ (by
          rw [Equiv.apply_symm_apply]; exact Nat.le_sub_one_of_lt (p a₀).isLt)) (hu.1 _)
      have h₄ : v (p.symm ⟨m - 1, by omega⟩) = 0 := by
        simp only [hv, Equiv.apply_symm_apply]
        rw [Nat.cast_sub (by omega), Nat.cast_one, div_self hd.ne', sub_self]
      unfold blendUtil; rw [h₃, h₄]; ring

end
end Voting
#print axioms Voting.truthful_domains
#print axioms Voting.strict_utilities
