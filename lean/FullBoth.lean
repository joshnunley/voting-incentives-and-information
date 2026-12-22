import FullSum
import FullRange
import FullTail

/-! # One rule for both normalizations (Theorem 2, unrestricted rules) -/

noncomputable section
open scoped ENNReal
open Filter Topology
namespace Voting
variable {m n : ℕ}

/-- Maximum exactly one. A final zero is not required. -/
def topOne (m : ℕ) : Domain m := {u | (∀ a, u a ≤ 1) ∧ ∃ a, u a = 1}

theorem unitRange_subset_topOne : unitRange m ⊆ topOne m := fun _ h => ⟨h.1, h.2.1⟩

theorem topOne_sum {u : Util m} (h : u ∈ topOne m) (h₀ : ∀ a, 0 ≤ u a) : 1 ≤ ∑ a, u a := by
  obtain ⟨_, a, ha⟩ := h
  exact ha ▸ Finset.single_le_sum (fun b _ => h₀ b) (Finset.mem_univ a)

/-- The favorite of a voter is worth one. -/
theorem topOne_first {p : Ballot m} {u : Util m} (h : u ∈ topOne m) (hc : Consistent p u)
    {c : Fin m} (hp : (p c : ℕ) = 0) : 1 ≤ u c := by
  obtain ⟨_, a, ha⟩ := h
  exact ha ▸ hc.2 c a (by rw [Fin.le_def, hp]; exact Nat.zero_le _)

/-- Number of voters who rank `c` first. -/
def firsts (P : Profile n m) (c : Fin m) : ℕ := (Finset.univ.filter fun i => (P i c : ℕ) = 0).card

/-- The two domains and their caps, indexed by `Bool`: `true` is unit sum. -/
def pairDomain (m : ℕ) : Bool → Domain m
  | true => unitSum m
  | false => topOne m
def pairCap : Bool → ℕ → ℝ
  | true => recip
  | false => fun _ => 1
def pairTarget : Bool → ℝ
  | true => 1 / kappa
  | false => 1 / √2

theorem pairCap_pos (l : Bool) (j : ℕ) : 0 < pairCap l j := by
  cases l
  · exact one_pos
  · exact recip_pos j
theorem pairCap_le (l : Bool) (j : ℕ) : pairCap l j ≤ 1 := by
  cases l
  · exact le_rfl
  · exact recip_le_one j
theorem pair_capped (l : Bool) : Capped (pairDomain m l) (pairCap l) := by
  cases l
  · exact fun p u hu _ a => hu.1 a
  · exact unitSum_capped
theorem pair_sum {l : Bool} {u : Util m} (hu : u ∈ pairDomain m l) (h₀ : ∀ a, 0 ≤ u a) :
    1 ≤ ∑ a, u a := by
  cases l
  · exact topOne_sum hu h₀
  · exact le_of_eq (Eq.symm hu)
theorem kappa_pos : 0 < kappa := by linarith [kappa_bounds.1]
theorem pairTarget_pos (l : Bool) : 0 < pairTarget l := by
  cases l
  · exact one_div_pos.mpr (Real.sqrt_pos.mpr two_pos)
  · exact one_div_pos.mpr kappa_pos
theorem pairTarget_le (l : Bool) : pairTarget l ≤ 1 := by
  cases l
  · exact (div_le_one (Real.sqrt_pos.mpr two_pos)).mpr (Real.one_le_sqrt.mpr one_le_two)
  · exact (div_le_one kappa_pos).mpr kappa_bounds.1

theorem target_order : pairTarget false ≤ pairTarget true ∧
    pairTarget true ≤ √2 * pairTarget false := by
  constructor
  · exact one_div_le_one_div_of_le kappa_pos kappa_bounds.2
  · rw [show √2 * pairTarget false = 1 from mul_one_div_cancel (Real.sqrt_pos.mpr two_pos).ne']
    exact pairTarget_le true

theorem target_sum : pairTarget true ^ 2 * expConst = 1 / 4 := by
  have h : kappa ^ 2 = 4 * expConst := by
    rw [kappa, mul_pow, Real.sq_sqrt expConst_pos.le]; norm_num
  have := expConst_pos
  simp only [pairTarget]
  rw [div_pow, h]
  field_simp

theorem target_range : pairTarget false ^ 2 / 2 = 1 / 4 := by
  simp only [pairTarget]
  rw [div_pow, Real.sq_sqrt two_pos.le]; norm_num

/-- The two separate lists have value at most `1/4`. -/
theorem pair_list (l : Bool) (k : ℕ) :
    ListBound (capReward (pairCap l) (pairTarget l)) k (1 / 4) := by
  intro x hx
  cases l
  · rw [← target_range]
    exact flat_bound k (pairTarget_pos false).le x hx
  · rw [← target_sum]
    refine (capValue_bound recip_pos recip_antitone k (pairTarget_pos true).le x hx).trans ?_
    exact mul_le_mul_of_nonneg_left (capValue_recip k).1 (sq_nonneg _)

/-- Rewards after the first position for the two domains together. -/
def lateReward (j : ℕ) (X : ℝ) : ℝ :=
  if j = 0 then 0 else
    max (max ((pairTarget true - X) / (j + 1)) (pairTarget false - X)) 0

theorem late_list [NeZero m] : ListBound lateReward m (1 / 4) := by
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  rw [hk, score, Finset.sum_range_succ', ← target_range]
  simp only [lateReward, if_true, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    if_false]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (tail_inequality (pairTarget_pos false).le
    target_order.1 target_order.2 k (fun i => x (i + 1)) fun i => hx _)
  refine mul_le_mul_of_nonneg_left ?_ (hx _)
  rw [cum_shift]
  have h0 := hx 0
  refine max_le_max (max_le_max ?_ (by linarith)) le_rfl
  push_cast
  rw [show (i:ℝ) + 1 + 1 = i + 2 by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem lottery_single [NeZero m] (c : Fin m) : Lottery (Pi.single c (1:ℝ)) := by
  refine ⟨fun a => ?_, by simp⟩
  by_cases h : a = c
  · subst h; simp
  · simp [h]

theorem expected_single (c : Fin m) (u : Fin n → Util m) :
    expected (Pi.single c (1:ℝ)) u = welfare u c := by
  simp [expected, Pi.single_apply]

/-- One measure meets both targets at total mass `√m + m^{1/3}`. -/
theorem both_measure [NeZero m] (hn : 0 < n) (P : Profile n m) :
    ∃ μ : Fin m → ℝ, (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = √m + (m:ℝ) ^ (1 / 3 : ℝ) ∧
      ∀ l (u : Fin n → Util m), Admissible (pairDomain m l) P u →
        ∀ a, pairTarget l * welfare u a ≤ expected μ u := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
  set s := √(m:ℝ) with hs
  set q := (m:ℝ) ^ (1 / 3 : ℝ) with hq
  have hsp : 0 < s := Real.sqrt_pos.mpr hmR
  have hqp : 0 < q := Real.rpow_pos_of_pos hmR _
  have hs2 : (m:ℝ) = s * s := (Real.mul_self_sqrt hmR.le).symm
  have hq3 : (m:ℝ) = q ^ 3 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hmR.le]; norm_num
  have hmi : (0:ℝ) < (m:ℝ)⁻¹ := inv_pos.mpr hmR
  by_cases hbig : ∃ c, (n:ℝ) / q ^ 2 ≤ firsts P c
  · -- a candidate with many first places serves unit range
    obtain ⟨c, hc⟩ := hbig
    obtain ⟨μ, hμ, hsμ, h₁⟩ := sufficient (Λ := Unit) hn P (D := fun _ => unitSum m)
      (g := fun _ => recip) (fun _ j => (recip_pos j).le) (fun _ => unitSum_capped)
      (fun _ => pairTarget true) uniform_lottery hmi
      (fun _ u hu => uniform_welfare hn hu fun i => le_of_eq (Eq.symm (hu i).1))
      (φ := capReward recip (pairTarget true)) (fun _ _ _ => le_rfl) (F := 1 / 4) (by norm_num)
      (pair_list true m) (half_pos hsp)
    obtain ⟨ν, hν, hsν, h₂⟩ := sufficient (Λ := Unit) hn P (D := fun _ => topOne m)
      (g := fun _ _ => 1) (fun _ j => zero_le_one) (fun _ => pair_capped false)
      (fun _ => pairTarget false) (lottery_single c) (p₀ := 1 / q ^ 2) (by positivity)
      (fun _ u hu => by
        rw [expected_single, welfare, le_div_iff₀ hnR, one_div, inv_mul_eq_div]
        refine hc.trans ?_
        rw [firsts, Finset.card_filter]
        push_cast
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h
        · exact topOne_first (hu i).1 (hu i).2 h
        · exact (hu i).2.1 c)
      (φ := capReward (fun _ => 1) (pairTarget false)) (fun _ _ _ => le_rfl) (F := 1 / 4)
      (by norm_num) (pair_list false m) (half_pos hqp)
    refine ⟨fun a => μ a + ν a, fun a => add_nonneg (hμ a) (hν a), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, hsμ, hsν]
      have e₁ : 1 / 4 / (s / 2 * (m:ℝ)⁻¹) = s / 2 := by rw [hs2]; field_simp; norm_num
      have e₂ : 1 / 4 / (q / 2 * (1 / q ^ 2)) = q / 2 := by field_simp; norm_num
      rw [e₁, e₂]; ring
    · intro l u hu a
      rw [expected_add]
      have p₁ := expected_nonneg hu hμ
      have p₂ := expected_nonneg hu hν
      cases l
      · linarith [h₂ () u hu a]
      · linarith [h₁ () u hu a]
  · -- all first-place shares are small
    push Not at hbig
    obtain ⟨y, hy, hsy, h⟩ := measure_exists (Λ := Bool) P
      (fun _ l j => if j = 0 then 0 else pairCap l j)
      (fun _ l j => by split_ifs; exacts [le_rfl, (pairCap_pos l j).le]) pairTarget
      (fun _ => lateReward) (fun _ l j X => by
        by_cases hj : j = 0
        · simp [lateReward, hj]
        simp only [lateReward, if_neg hj]
        cases l
        · simp only [pairCap, one_mul]
          exact max_le_max (le_max_right _ _) le_rfl
        · simp only [pairCap, recip]
          rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, one_div_mul_eq_div]
          exact max_le_max (le_max_left _ _) le_rfl)
      (fun _ => 1 / 4) (fun _ => late_list) (half_pos hsp)
    refine ⟨fun a => y a + (s / 2 + q) * uniform m a, fun a => add_nonneg (hy a)
      (mul_nonneg (by positivity) (uniform_lottery.1 a)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, uniform_lottery.2, hsy]; ring
    intro l u hu a
    rw [expected_add, expected_smul]
    have h₁ : (s / 2 + q) * (m:ℝ)⁻¹ ≤ (s / 2 + q) * expected (uniform m) u :=
      mul_le_mul_of_nonneg_left (uniform_welfare hn hu fun i => pair_sum (hu i).1 (hu i).2.1)
        (by positivity)
    have h₂ : pairTarget l * welfare u a - expected y u ≤ (s / 2 + q) * (m:ℝ)⁻¹ := by
      have hpt : ∀ i, pairTarget l * u i a - ∑ b, y b * u i b ≤
          (if (P i a : ℕ) = 0 then 1 else 0) +
            (if (P i a : ℕ) = 0 then 0 else pairCap l (P i a)) *
              max (pairTarget l - ∑ b with P i b ≤ P i a, y b) 0 := by
        intro i
        have hcap := pair_capped l (P i) (u i) (hu i).1 (hu i).2 a
        by_cases h0 : (P i a : ℕ) = 0
        · simp only [h0, if_true, zero_mul, add_zero]
          have : 0 ≤ ∑ b, y b * u i b := Finset.sum_nonneg fun b _ =>
            mul_nonneg (hy b) ((hu i).2.1 b)
          have : pairTarget l * u i a ≤ 1 * 1 := mul_le_mul (pairTarget_le l)
            (hcap.trans (pairCap_le l _)) ((hu i).2.1 a) zero_le_one
          linarith
        · simp only [h0, if_false, zero_add]
          exact shortfall (hu i).2 hy _ a hcap
      have hsum : ∑ i, (pairTarget l * u i a - ∑ b, y b * u i b) ≤
          n * ((s / 2 + q) * (m:ℝ)⁻¹) := by
        refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
        rw [Finset.sum_add_distrib]
        have h₃ := h a l
        have h₄ : ∑ i, (if (P i a : ℕ) = 0 then (1:ℝ) else 0) = firsts P a := by
          rw [firsts, Finset.card_filter]; push_cast; rfl
        rw [h₄]
        have e₁ : (∑ _i : Fin n, (1 / 4 : ℝ)) / (s / 2) = n * (s / 2 * (m:ℝ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs2]
          field_simp; norm_num
        have e₂ : (n:ℝ) / q ^ 2 = n * (q * (m:ℝ)⁻¹) := by rw [hq3]; field_simp
        rw [e₁] at h₃
        have h₅ := (hbig a).le
        rw [e₂] at h₅
        linarith
      rw [expected_sum, welfare, ← mul_div_assoc, ← sub_div, div_le_iff₀ hnR, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      linarith
    linarith

/-- **Theorem 2 for unrestricted rules**, at every finite `m`: one rule has distortion at most
`κ(√m + m^{1/3})` under unit sum and `√2(√m + m^{1/3})` whenever every favorite is worth one. -/
theorem one_rule [NeZero m] : ∃ f : Rule m, f.Valid ∧
    distortion f (unitSum m) ≤ ENNReal.ofReal (kappa * (√m + (m:ℝ) ^ (1 / 3 : ℝ))) ∧
    distortion f (topOne m) ≤ ENNReal.ofReal (√2 * (√m + (m:ℝ) ^ (1 / 3 : ℝ))) := by
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hM : 0 < √(m:ℝ) + (m:ℝ) ^ (1 / 3 : ℝ) :=
    add_pos (Real.sqrt_pos.mpr hmR) (Real.rpow_pos_of_pos hmR _)
  obtain ⟨f, hf, h⟩ := exists_rule (m := m) (D := pairDomain m)
    (c := fun l => (√(m:ℝ) + (m:ℝ) ^ (1 / 3 : ℝ)) / pairTarget l) (by
      intro n hn P
      obtain ⟨μ, hμ, hs, h⟩ := both_measure hn P
      have hz := fun l => normalize (D := pairDomain m l) (P := P) hμ hM hs
      exact ⟨_, (hz true).1, fun l u hu a => (hz l).2 _ (pairTarget_pos l) u hu a (h l u hu a)⟩)
  refine ⟨f, hf, (distortion_le_iff hf (mul_pos kappa_pos hM)).mpr ?_,
    (distortion_le_iff hf (mul_pos (Real.sqrt_pos.mpr two_pos) hM)).mpr ?_⟩
  · have h' : Meets f (unitSum m) ((√(m:ℝ) + (m:ℝ) ^ (1 / 3 : ℝ)) / pairTarget true) := h true
    rwa [pairTarget, div_div_eq_mul_div, div_one, mul_comm] at h'
  · have h' : Meets f (topOne m) ((√(m:ℝ) + (m:ℝ) ^ (1 / 3 : ℝ)) / pairTarget false) := h false
    rwa [pairTarget, div_div_eq_mul_div, div_one, mul_comm] at h'

/-- **Theorem 1, first row, unit range and binary utilities**: `optimal ~ √(2m)`. -/
theorem unit_range_leading {D : ∀ m, Domain m} (hb : ∀ m, binary m ⊆ D m)
    (h : ∀ m, ∀ u ∈ D m, (∀ a, 0 ≤ u a) → u ∈ balanced m) :
    Tendsto (fun m => (optimal (D m)).toReal / √m) atTop (𝓝 √2) := by
  refine leading (K := 3) (Real.sqrt_nonneg _) fun m hm => ?_
  have : NeZero m := ⟨hm.ne'⟩
  rw [← Real.sqrt_mul two_pos.le]
  exact unit_range_optimal (hb m) (h m)

/-- **Theorem 2 for unrestricted rules**, asymptotic form: a single rule attains both
entries of the first row of Table 1 to leading order. -/
theorem one_rule_leading : ∃ f : ∀ m, Rule m, (∀ m, 0 < m → (f m).Valid) ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, distortion (f m) (unitSum m) ≤ ENNReal.ofReal ((1 + ε) * (kappa * √m)) ∧
      distortion (f m) (unitRange m) ≤ ENNReal.ofReal ((1 + ε) * √(2 * m)) := by
  classical
  have key : ∀ m : ℕ, ∃ f : Rule m, 0 < m → f.Valid ∧
      distortion f (unitSum m) ≤ ENNReal.ofReal (kappa * (√m + (m:ℝ) ^ (1 / 3 : ℝ))) ∧
      distortion f (topOne m) ≤ ENNReal.ofReal (√2 * (√m + (m:ℝ) ^ (1 / 3 : ℝ))) := by
    intro m
    by_cases hm : 0 < m
    · have : NeZero m := ⟨hm.ne'⟩
      obtain ⟨f, hf⟩ := one_rule (m := m)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ _ _ => 0, fun h => absurd h hm⟩
  choose f hf using key
  refine ⟨f, fun m hm => (hf m hm).1, fun ε hε => ?_⟩
  have h₁ : Tendsto (fun m : ℕ => ((m:ℝ) ^ (1 / 6 : ℝ))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp h₁).2 ε hε] with m hm hlt
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs : √(m:ℝ) + (m:ℝ) ^ (1 / 3 : ℝ) ≤ (1 + ε) * √m := by
    have h6 : 0 < (m:ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hmR _
    have e : √(m:ℝ) = (m:ℝ) ^ (1 / 3 : ℝ) * (m:ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hmR, Real.sqrt_eq_rpow]; norm_num
    have h3 : 0 < (m:ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hmR _
    have h1 : 1 ≤ ε * (m:ℝ) ^ (1 / 6 : ℝ) := by
      rw [inv_lt_iff_one_lt_mul₀ h6] at hlt; linarith
    have := mul_le_mul_of_nonneg_left h1 h3.le
    rw [add_mul, one_mul]
    have e' : ε * √(m:ℝ) = (m:ℝ) ^ (1 / 3 : ℝ) * (ε * (m:ℝ) ^ (1 / 6 : ℝ)) := by rw [e]; ring
    linarith
  obtain ⟨_, h₂, h₃⟩ := hf m hm
  refine ⟨h₂.trans (ENNReal.ofReal_le_ofReal ?_),
    (distortion_mono unitRange_subset_topOne).trans (h₃.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  · have := mul_le_mul_of_nonneg_left hs kappa_pos.le
    linarith
  · rw [Real.sqrt_mul two_pos.le]
    have := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg 2)
    linarith

end Voting
#print axioms Voting.unit_range_leading
#print axioms Voting.one_rule
#print axioms Voting.one_rule_leading
