import ThreeTests
import RankDual
import FullMinimax

/-! # The optimal distortion for three candidates from complete rankings or from rank counts -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting
namespace Triple
open Three.Rank

theorem value_pos : 0 < value := by
  unfold value
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- Some lottery passes the three tests at `10 - 6√2` on every profile. -/
theorem exists_lottery {n : ℕ} (hn : 0 < n) (P : Profile n 3) : ∃ q : Fin 3 → ℝ, Lottery q ∧
    ∀ a, (first P a : ℝ) + second P a ≤ value * (∑ x, q x * first P x + q a * second P a) := by
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hv := value_pos
  set f : Fin 3 → ℝ := fun x => first P x / n with hf
  set s : Fin 3 → ℝ := fun x => second P x / n with hs
  have hf₁ : f 0 + f 1 + f 2 = 1 := by
    have := sum_first P
    rw [Fin.sum_univ_three] at this
    simp only [hf]; field_simp; linarith
  have hs₁ : s 0 + s 1 + s 2 = 1 := by
    have := sum_second P
    rw [Fin.sum_univ_three] at this
    simp only [hs]; field_simp; linarith
  have hs₀ : ∀ x, 0 ≤ s x := fun x => by simp only [hs]; positivity
  obtain ⟨q, hq, h⟩ := minimax_simplex (C := Fin 3) (T := Fin 3)
    (fun a q => f a + s a - value * (∑ x, q x * f x + q a * s a))
    (fun a => ⟨convex_stdSimplex ℝ _, fun x _ y _ t r _ _ htr => le_of_eq (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      linear_combination (-(f a + s a)) * htr)⟩)
    (fun a => by fun_prop) 0 (by
      intro l hl
      -- best response to weights `l`
      obtain ⟨x, hx⟩ := Finite.exists_max fun x => f x + l x * s x
      refine ⟨Pi.single x 1, single_mem_stdSimplex ℝ x, ?_⟩
      have hl₁ : l 0 + l 1 + l 2 = 1 := by have := hl.2; rwa [Fin.sum_univ_three] at this
      have h₁ := upper (hl.1 0) (hl.1 1) (hl.1 2) hl₁ (hs₀ 0) (hs₀ 1) (hs₀ 2) hs₁ hf₁
        (hx 0) (hx 1) (hx 2)
      have h₂ : ∑ a, l a * (f a + s a - value * (∑ y, (Pi.single x 1 : Fin 3 → ℝ) y * f y +
          (Pi.single x 1 : Fin 3 → ℝ) a * s a)) =
            (∑ a, l a * (f a + s a)) - value * (f x * (∑ a, l a) + l x * s x) := by
        have e₁ : ∑ y, (Pi.single x 1 : Fin 3 → ℝ) y * f y = f x := by
          simp [Pi.single_apply]
        have e₂ : ∑ a, l a * ((Pi.single x 1 : Fin 3 → ℝ) a * s a) = l x * s x := by
          simp [Pi.single_apply]
        rw [e₁, ← e₂, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [h₂, hl.2, mul_one, Fin.sum_univ_three]
      linarith)
  refine ⟨q, hq, fun a => ?_⟩
  have h₁ := h a
  have h₂ : ∑ x, q x * f x + q a * s a = (∑ x, q x * first P x + q a * second P a) / n := by
    simp only [hf, hs]
    rw [add_div, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by ring
    · ring
  have h₃ : f a + s a = ((first P a : ℝ) + second P a) / n := by simp only [hf, hs]; ring
  rw [h₂, h₃, mul_div_assoc', ← sub_div, div_le_iff₀ hnr, zero_mul] at h₁
  linarith

/-- One rule that sees only the rank counts meets the bound for every electorate. -/
theorem exists_position_rule : ∃ f : Rule 3, f.Valid ∧ PositionRule f ∧
    Meets f (unitRange 3) value := by
  classical
  let good : ℕ → (Fin 3 → Fin 3 → ℕ) → (Fin 3 → ℝ) → Prop := fun n T q => Lottery q ∧
    (0 < n → ∀ a, (T a 0 : ℝ) + T a 1 ≤ value * (∑ x, q x * T x 0 + q a * T a 1))
  have hun : Lottery (Pi.single 0 1 : Fin 3 → ℝ) := by
    refine ⟨fun a => ?_, by simp⟩
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]
  let pick : ℕ → (Fin 3 → Fin 3 → ℕ) → Fin 3 → ℝ := fun n T =>
    if h : ∃ q, good n T q then h.choose else Pi.single 0 1
  have hpick : ∀ n (P : Profile n 3), good n (positions P) (pick n (positions P)) := by
    intro n P
    have hex : ∃ q, good n (positions P) q := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact ⟨_, hun, fun h' => absurd h' (by omega)⟩
      · obtain ⟨q, hq, h₁⟩ := exists_lottery h P
        exact ⟨q, hq, fun _ => h₁⟩
    simp only [pick, dif_pos hex]
    exact hex.choose_spec
  refine ⟨fun n P => pick n (positions P), fun n P => (hpick n P).1,
    fun n P Q h => by simp only [h], fun n hn P u hu a => ?_⟩
  exact (tests_iff hn P (hpick n P).1 value_pos).mpr ((hpick n P).2 hn) u hu a

/-- The four orders of the sharp profile, by the name in first, second and third place. -/
def sharpBallot (b N : ℕ) (i : ℕ) : Ballot 3 :=
  if i < N - b then 1 else if i < 2 * (N - b) then Equiv.swap 0 1
    else if i < 2 * (N - b) + b then (finRotate 3) else Equiv.swap 0 2

theorem count_range {n : ℕ} (F : ℕ → Prop) [DecidablePred F] :
    (∑ i : Fin n, if F i then 1 else 0 : ℕ) = ((Finset.range n).filter F).card := by
  rw [Fin.sum_univ_eq_sum_range fun i => if F i then 1 else 0, Finset.sum_boole]
  simp

theorem sharp_counts {b N : ℕ} (hb : b ≤ N) :
    let P : Profile (2 * N) 3 := fun i => sharpBallot b N i
    first P 0 = N - b ∧ first P 1 = N - b ∧ first P 2 = 2 * b ∧
      second P 0 = N ∧ second P 1 = N ∧ second P 2 = 0 := by
  intro P
  have hrot : (finRotate 3) 0 = 1 ∧ (finRotate 3) 1 = 2 ∧ (finRotate 3) 2 = 0 := by decide
  have key : ∀ (x j : Fin 3) (c : ℕ) (lo₁ hi₁ lo₂ hi₂ : ℕ), lo₁ ≤ hi₁ → hi₁ ≤ lo₂ → lo₂ ≤ hi₂ →
      hi₂ ≤ 2 * N → c = (hi₁ - lo₁) + (hi₂ - lo₂) →
      (∀ i, i < 2 * N → (sharpBallot b N i x = j ↔ (lo₁ ≤ i ∧ i < hi₁) ∨ (lo₂ ≤ i ∧ i < hi₂))) →
      positions P x j = c := by
    intro x j c lo₁ hi₁ lo₂ hi₂ h₁ h₂ h₃ h₄ hc h
    unfold positions
    rw [count_range (n := 2 * N) fun i => sharpBallot b N i x = j]
    have : (Finset.range (2 * N)).filter (fun i => sharpBallot b N i x = j) =
        Finset.Ico lo₁ hi₁ ∪ Finset.Ico lo₂ hi₂ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro ⟨hi, h'⟩; exact (h i hi).mp h'
      · intro h'; have hi : i < 2 * N := by omega
        exact ⟨hi, (h i hi).mpr h'⟩
    rw [this, Finset.card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico, hc]
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [Finset.mem_Ico] at hi hi'
    omega
  have hcase : ∀ i, i < 2 * N → (i < N - b ∧ sharpBallot b N i = 1) ∨
      (N - b ≤ i ∧ i < 2 * (N - b) ∧ sharpBallot b N i = Equiv.swap 0 1) ∨
      (2 * (N - b) ≤ i ∧ i < 2 * (N - b) + b ∧ sharpBallot b N i = finRotate 3) ∨
      (2 * (N - b) + b ≤ i ∧ sharpBallot b N i = Equiv.swap 0 2) := by
    intro i _
    unfold sharpBallot
    by_cases h₁ : i < N - b
    · left; exact ⟨h₁, by rw [if_pos h₁]⟩
    by_cases h₂ : i < 2 * (N - b)
    · right; left; exact ⟨by omega, h₂, by rw [if_neg h₁, if_pos h₂]⟩
    by_cases h₃ : i < 2 * (N - b) + b
    · right; right; left; exact ⟨by omega, h₃, by rw [if_neg h₁, if_neg h₂, if_pos h₃]⟩
    · right; right; right; exact ⟨by omega, by rw [if_neg h₁, if_neg h₂, if_neg h₃]⟩
  have hs01 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hs02 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  refine ⟨key 0 0 _ 0 (N - b) (N - b) (N - b) (by omega) (by omega) (by omega) (by omega)
      (by omega) ?_,
    key 1 0 _ (N - b) (2 * (N - b)) (2 * (N - b)) (2 * (N - b)) (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_,
    key 2 0 _ (2 * (N - b)) (2 * N) (2 * N) (2 * N) (by omega) (by omega) (by omega) (by omega)
      (by omega) ?_,
    key 0 1 _ (N - b) (2 * (N - b) + b) (2 * N) (2 * N) (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_,
    key 1 1 _ 0 (N - b) (2 * (N - b) + b) (2 * N) (by omega) (by omega) (by omega) (by omega)
      (by omega) ?_,
    key 2 1 _ 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) ?_⟩ <;>
  · intro i hi
    rcases hcase i hi with ⟨h₁, h⟩ | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩ | ⟨h₁, h⟩ <;> rw [h] <;>
      simp [hrot, hs01, hs02] <;> omega

/-- **No rule does better**, even with complete rankings. -/
theorem value_le {f : Rule 3} (hf : f.Valid) {c : ℝ} (hc : 0 < c)
    (h : Meets f (unitRange 3) c) : value ≤ c := by
  set z := √2 - 1 with hz
  set M := (1 + z) / 3 with hM
  obtain ⟨hz₀, hz₁, hM₀, hM₁, _, heq⟩ := equality
  change 0 < z at hz₀
  change 0 < 1 - 2 * z at hz₁
  change 0 < M at hM₀
  change M < 1 at hM₁
  change z * ((1 - M) / 2 + 1 / 2) + z * ((1 - M) / 2 + 1 / 2) + (1 - 2 * z) * M = value * M at heq
  -- each size gives the bound up to the rounding of one share
  have key : ∀ N : ℕ, 0 < N → N * (value * M - c * M) ≤ 1 + c / 2 := by
    intro N hN
    have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
    set b := ⌊M * N⌋₊ with hb
    have hb₁ : (b:ℝ) ≤ M * N := Nat.floor_le (by positivity)
    have hb₂ : M * N < b + 1 := Nat.lt_floor_add_one _
    have hbN : b ≤ N := by
      have : (b:ℝ) ≤ N := hb₁.trans (by nlinarith)
      exact_mod_cast this
    let P : Profile (2 * N) 3 := fun i => sharpBallot b N i
    have hq := hf (2 * N) P
    have htest := (tests_iff (by omega) P hq hc).mp fun u hu a => h (2 * N) (by omega) P u hu a
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := sharp_counts hbN
    change first P 0 = _ at h₁
    change first P 1 = _ at h₂
    change first P 2 = _ at h₃
    change second P 0 = _ at h₄
    change second P 1 = _ at h₅
    change second P 2 = _ at h₆
    set q := f (2 * N) P
    have hsum : q 0 + q 1 + q 2 = 1 := by have := hq.2; rwa [Fin.sum_univ_three] at this
    have t₀ := htest 0
    have t₁ := htest 1
    have t₂ := htest 2
    rw [Fin.sum_univ_three, h₁, h₂, h₃, h₄, Nat.cast_sub hbN] at t₀
    rw [Fin.sum_univ_three, h₁, h₂, h₃, h₅, Nat.cast_sub hbN] at t₁
    rw [Fin.sum_univ_three, h₁, h₂, h₃, h₆, Nat.cast_sub hbN] at t₂
    push_cast at t₀ t₁ t₂
    -- weights `z, z, 1 - 2 z`
    have hq₀ := hq.1 0
    have hq₁ := hq.1 1
    have hq₂ := hq.1 2
    have hw : z * (N - b + N) + z * (N - b + N) + (1 - 2 * z) * (2 * b) ≤
        c * ((q 0 + q 1) * (N - b + z * N) + q 2 * (2 * b)) := by nlinarith
    have h3M : 3 * M = 1 + z := by rw [hM]; ring
    have hup : (q 0 + q 1) * (N - b + z * N) + q 2 * (2 * b) ≤ 2 * M * N + (N * M - b) := by
      have e₁ : N - b + z * N = 2 * M * N + (N * M - b) := by linear_combination (-(N:ℝ)) * h3M
      rw [e₁]
      have : q 2 = 1 - (q 0 + q 1) := by linarith
      nlinarith
    have hlow : 2 * N * (value * M) - 2 ≤
        z * (N - b + N) + z * (N - b + N) + (1 - 2 * z) * (2 * b) := by
      have e₁ : 2 * N * (value * M) = z * (N - M * N + N) + z * (N - M * N + N) +
          (1 - 2 * z) * (2 * (M * N)) := by rw [← heq]; ring
      rw [e₁]
      nlinarith
    have hup' := mul_le_mul_of_nonneg_left hup hc.le
    nlinarith
  by_contra hlt
  push Not at hlt
  have hgap : 0 < value * M - c * M := by nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + c / 2) / (value * M - c * M))
  have hN₀ : 0 < N := by
    have : (0:ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  rw [div_lt_iff₀ hgap] at hN
  exact absurd (key N hN₀) (not_le.mpr hN)

/-- **Theorem 17, the first three classes.** For any class of rules that contains the rules that
see the rank counts, the optimal distortion for three candidates under unit range is
`10 - 6√2`. -/
theorem three_ranks {C : Rule 3 → Prop} (hC : ∀ f, PositionRule f → C f) :
    optimalIn C (unitRange 3) = ENNReal.ofReal (10 - 6 * √2) := by
  refine le_antisymm ?_ (le_iInf₂ fun f hf => le_distortion hf.1 fun c hc h => value_le hf.1 hc h)
  obtain ⟨f, hv, hp, h⟩ := exists_position_rule
  exact (iInf₂_le f ⟨hv, hC f hp⟩).trans ((distortion_le_iff hv value_pos).mpr h)

theorem three_all : optimalIn (fun f : Rule 3 => PositionRule f) (unitRange 3) =
      ENNReal.ofReal (10 - 6 * √2) ∧
    optimalIn (fun f : Rule 3 => TableRule f) (unitRange 3) = ENNReal.ofReal (10 - 6 * √2) ∧
    optimal (unitRange 3) = ENNReal.ofReal (10 - 6 * √2) := by
  refine ⟨three_ranks fun _ h => h, three_ranks fun _ h => h.table, ?_⟩
  rw [← three_ranks (C := fun _ => True) fun _ _ => trivial]
  unfold optimal optimalIn
  simp

end Triple
end Voting

#print axioms Voting.Triple.three_all
