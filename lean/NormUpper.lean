import NormMix
import NormLayer

/-! # A lottery for every profile, for symmetric norms

Names that many voters rank first receive extra weight in the baseline lottery. On a ballot with
such a favorite the baseline is worth more, by the layer bound for the norm. On every other ballot
the first rank can be left out of the list program at a small cost. -/

noncomputable section
namespace Voting
variable {m n : ℕ}

section
variable [NeZero m] (P : Profile n m) (θ : ℝ)

/-- The favorite on ballot `i`. -/
def favorite (i : Fin n) : Fin m := (P i).symm 0

/-- The number of ballots with favorite `a`. -/
def topCount (a : Fin m) : ℕ := (Finset.univ.filter fun i => favorite P i = a).card

/-- The name is first on more than a share `θ` of the ballots. -/
def Frequent (a : Fin m) : Prop := θ * n < topCount P a

open Classical in
/-- The number of ballots with a frequent favorite. -/
def often : ℕ := (Finset.univ.filter fun i => Frequent P θ (favorite P i)).card

theorem favorite_eq {i : Fin n} {a : Fin m} : favorite P i = a ↔ (P i a : ℕ) = 0 := by
  unfold favorite
  rw [Equiv.symm_apply_eq, Fin.ext_iff, eq_comm]
  simp

open Classical in
/-- Few names are frequent. -/
theorem card_frequent (hn : 0 < n) (hθ : 0 < θ) :
    ((Finset.univ.filter fun a => Frequent P θ a).card : ℝ) ≤ 1 / θ := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ : ∑ a, topCount P a = n := by
    unfold topCount
    rw [← Finset.card_eq_sum_card_fiberwise (f := favorite P) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    simp
  have h₂ : ((Finset.univ.filter fun a => Frequent P θ a).card : ℝ) * (θ * n) ≤ n := by
    calc _ = ∑ a with Frequent P θ a, θ * n := by simp
      _ ≤ ∑ a with Frequent P θ a, (topCount P a : ℝ) :=
        Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2.le
      _ ≤ ∑ a, (topCount P a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      _ = n := by exact_mod_cast h₁
  rw [le_div_iff₀ hθ]
  refine le_of_mul_le_mul_right ?_ hn'
  linarith

/-- A name that is not frequent is first on few ballots. -/
theorem topCount_le {a : Fin m} (h : ¬ Frequent P θ a) : (topCount P a : ℝ) ≤ θ * n := not_lt.mp h

open Classical in
/-- The baseline weights, with `K` extra copies of every frequent name. -/
def heavy (K : ℕ) (a : Fin m) : ℝ := 1 + if Frequent P θ a then (K:ℝ) else 0

theorem heavy_nonneg (K : ℕ) (a : Fin m) : 0 ≤ heavy P θ K a := by
  unfold heavy; split_ifs <;> positivity

theorem sum_heavy (hn : 0 < n) (hθ : 0 < θ) (K : ℕ) : ∑ a, heavy P θ K a ≤ m + K / θ := by
  classical
  unfold heavy
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right (card_frequent P θ hn hθ) (Nat.cast_nonneg (α := ℝ) K)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h₂ : 1 / θ * (K:ℝ) = K / θ := by ring
  linarith

open Classical in
/-- The baseline on one ballot. -/
theorem heavy_ballot (N : SymNorm m) {K : ℕ} (hK : 1 ≤ K) {i : Fin n} {u : Util m}
    (hu : Consistent (P i) u) (h1 : N.N u = 1) :
    (if Frequent P θ (favorite P i) then 1 / (N.prefixNorm K / K) else 1) ≤
      ∑ b, heavy P θ K b * u b := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hs := N.le_sum hu.1
  have h₁ : ∑ b, heavy P θ K b * u b = ∑ b, u b +
      ∑ b, (if Frequent P θ b then (K:ℝ) else 0) * u b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by unfold heavy; ring
  have h₂ : ∀ b, 0 ≤ (if Frequent P θ b then (K:ℝ) else 0) * u b := fun b =>
    mul_nonneg (by split_ifs <;> positivity) (hu.1 b)
  rw [h₁]
  split_ifs with hf
  · have hβ : 0 < N.prefixNorm K / K := div_pos (N.prefixNorm_pos hK) hK'
    have h₃ := N.baseline hK hu
    rw [h1] at h₃
    have h₄ : (K:ℝ) * u (favorite P i) ≤ ∑ b, (if Frequent P θ b then (K:ℝ) else 0) * u b := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun b _ => h₂ b)
        (Finset.mem_univ (favorite P i)))
      rw [if_pos hf]
    rw [div_le_iff₀ hβ]
    refine h₃.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by unfold favorite at h₄; linarith) hβ.le
  · have := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => h₂ b
    linarith

end

open Classical in
/-- **A measure for every profile.** Its mass is close to `L + W m / L` when `θ` and `K` are
chosen well. -/
theorem norm_profile [NeZero m] (hn : 0 < n) {Λ : Type*} [Fintype Λ] [Nonempty Λ]
    (P : Profile n m) (N : Λ → SymNorm m) (z : Λ → Bool) {d : Λ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (h : Mixed (fun l => (N l).prefixNorm) d fun l => (N l).prefixNorm K / K) {θ : ℝ} (hθ : 0 < θ)
    {W : ℝ} (hW : mixValue (fun l => (N l).prefixNorm) d (fun l => (N l).prefixNorm K / K) m ≤ W)
    {L : ℝ} (hL : 0 < L) :
    ∃ μ : Fin m → ℝ, (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a ≤ L + (W / L + θ) * (m + K / θ) ∧
      ∀ l (u : Fin n → Util m), Admissible ((N l).domain (z l)) P u →
        ∀ a, d l * welfare u a ≤ expected μ u := by
  set a₀ : Λ → ℕ → ℝ := fun l => (N l).prefixNorm with ha₀
  set β : Λ → ℝ := fun l => (N l).prefixNorm K / K with hβ
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  set ρ : ℝ := often P θ / n with hρdef
  have hle : (often P θ : ℝ) ≤ n := by
    have : often P θ ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    exact_mod_cast this
  have hρ : ρ ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hle hn'.le⟩
  have hR := h.reward hρ
  have hW₀ : 0 ≤ W := (h.value_nonneg m).trans hW
  set F₁ := listValue (mixReward a₀ d β ρ) m with hF₁
  set F₂ := listValue (fun j => mixReward a₀ d β ρ (j + 1)) (m - 1) with hF₂
  let fr : Fin n → Prop := fun i => Frequent P θ (favorite P i)
  let k : Fin n → Λ → ℕ → ℝ := fun i l j => if j = 0 ∧ ¬ fr i then 0 else mixCap a₀ β ρ l j
  have hcap₀ := h.cap_nonneg hρ
  have hk : ∀ i l j, 0 ≤ k i l j := fun i l j => by
    simp only [k]; split_ifs; exacts [le_rfl, hcap₀ l j]
  let φ : Fin n → ℕ → ℝ → ℝ := fun i j X =>
    if fr i then mixReward a₀ d β ρ j X else if j = 0 then 0 else mixReward a₀ d β ρ j X
  obtain ⟨y, hy, hys, hym⟩ := measure_exists P k hk d φ (by
      intro i l j X
      have h₁ := manyReward_ge (mixCap a₀ β ρ) d l j X
      simp only [k, φ]
      by_cases hi : fr i
      · simp only [hi, not_true_eq_false, and_false, if_false, if_true]; exact h₁
      · simp only [hi, not_false_eq_true, and_true, if_false]
        split_ifs
        · rw [zero_mul]
        · exact h₁)
    (fun i => if fr i then F₁ else F₂) (by
      intro i
      by_cases hi : fr i
      · simp only [φ, hi, if_true]; exact hR.le_value le_rfl m
      · simp only [φ, hi, if_false]; exact skip_bound hR m) hL
  have hV : (∑ i, if fr i then F₁ else F₂) ≤ n * W := by
    have h₁ : (∑ i, if fr i then F₁ else F₂) = n * mixAt a₀ d β m ρ := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h₂ : ((Finset.univ.filter fun i => fr i).card : ℝ) = n * ρ := by
        rw [hρdef, mul_div_cancel₀ _ hn'.ne']; rfl
      have h₃ : ((Finset.univ.filter fun i => ¬ fr i).card : ℝ) = n * (1 - ρ) := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fr
        rw [Finset.card_univ, Fintype.card_fin] at this
        have h₄ : ((Finset.univ.filter fun i => fr i).card : ℝ) +
            (Finset.univ.filter fun i => ¬ fr i).card = n := by exact_mod_cast this
        rw [h₂] at h₄; linarith
      rw [h₂, h₃, mixAt]; ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left ((h.at_le hρ m).trans hW) hn'.le
  have hc : 0 ≤ W / L + θ := by positivity
  refine ⟨fun a => y a + (W / L + θ) * heavy P θ K a, fun a => add_nonneg (hy a)
    (mul_nonneg hc (heavy_nonneg P θ K a)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, hys, ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_heavy P θ hn hθ K) hc)
  intro l u hu a
  rw [expected_add, expected_smul]
  set b := blend (β l) ρ with hb
  have hb₁ : 1 ≤ b := one_le_blend (h.ratio_pos l) (h.ratio_le l) hρ.1
  -- the baseline
  have hbase : b ≤ expected (heavy P θ K) u := by
    rw [expected_sum, le_div_iff₀ hn']
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
      heavy_ballot P θ (N l) hK (hu i).2 (hu i).1.1)
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h₂ : ((Finset.univ.filter fun i => Frequent P θ (favorite P i)).card : ℝ) = n * ρ := by
      rw [hρdef, mul_div_cancel₀ _ hn'.ne']; rfl
    have h₃ : ((Finset.univ.filter fun i => ¬ Frequent P θ (favorite P i)).card : ℝ) =
        n * (1 - ρ) := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        fun i => Frequent P θ (favorite P i)
      rw [Finset.card_univ, Fintype.card_fin] at this
      have h₄ : ((Finset.univ.filter fun i => Frequent P θ (favorite P i)).card : ℝ) +
          (Finset.univ.filter fun i => ¬ Frequent P θ (favorite P i)).card = n := by
        exact_mod_cast this
      rw [h₂] at h₄; linarith
    rw [h₂, h₃, hb, blend]
    simp only [hβ]
    ring
  -- the shortfall
  have hshort : d l * welfare u a - expected y u ≤ b * (W / L + θ) := by
    have h₁ : ∀ i, d l * u i a - ∑ c, y c * u i c ≤
        b * (k i l (P i a) * max (d l - ∑ c with P i c ≤ P i a, y c) 0) +
          if (P i a : ℕ) = 0 ∧ ¬ fr i then 1 else 0 := by
      intro i
      set M := max (d l - ∑ c with P i c ≤ P i a, y c) 0 with hM
      have hM₀ : 0 ≤ M := le_max_right _ _
      have hM₁ : M ≤ 1 := max_le (by
        have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ.filter fun c => P i c ≤ P i a) => hy c
        linarith [h.le_one l]) zero_le_one
      have hg : u i a ≤ 1 / a₀ l (P i a + 1) := by
        rw [le_div_iff₀ (h.scales.pos l (Nat.succ_pos _))]
        exact ((N l).domain_ranked (z l)).cap (P i) (u i) (hu i).1 (hu i).2 a
      refine (shortfall (hu i).2 hy (d l) a hg).trans ?_
      rw [← hM]
      have h₂ : b * mixCap a₀ β ρ l (P i a) = 1 / a₀ l (P i a + 1) := by
        rw [mixCap, ← hb, mul_div_cancel₀ _ (by linarith)]
      by_cases hi : (P i a : ℕ) = 0 ∧ ¬ fr i
      · simp only [k, if_pos hi]
        rw [hi.1, zero_add, h.scales.one l]
        linarith
      · simp only [k, if_neg hi, add_zero]
        rw [← h₂, mul_assoc]
    have h₂ : ∑ i, (if (P i a : ℕ) = 0 ∧ ¬ fr i then (1:ℝ) else 0) ≤ θ * n := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      by_cases ha : Frequent P θ a
      · refine le_trans (le_of_eq ?_) (by positivity : (0:ℝ) ≤ θ * n)
        rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro i _ ⟨h₃, h₄⟩
        exact h₄ (by simp only [fr]; rw [(favorite_eq P).mpr h₃]; exact ha)
      · refine le_trans ?_ (topCount_le P θ ha)
        refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, (favorite_eq P).mpr hi.2.1⟩
    have h₃ : ∑ i, (d l * u i a - ∑ c, y c * u i c) ≤ b * (n * W / L) + θ * n := by
      refine (Finset.sum_le_sum fun i _ => h₁ i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) h₂
      exact (hym a l).trans (div_le_div_of_nonneg_right hV hL.le)
    have h₄ : θ * n ≤ b * (θ * n) := le_mul_of_one_le_left (by positivity) hb₁
    rw [expected_sum, welfare, ← mul_div_assoc, ← sub_div, div_le_iff₀ hn', Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine h₃.trans ((add_le_add le_rfl h₄).trans (le_of_eq ?_))
    ring
  have := mul_le_mul_of_nonneg_left hbase hc
  linarith

end Voting

#print axioms Voting.norm_profile
