import FullSum
import ThreeTickets

/-! # Budgets for the sum of utilities, the uniform list, and fair bits

Three remarks of Sections 3, 4 and 7: the example of Theorem 7 with total utility between one and
`T`, the list that attains the constant caps, and the consequence of Corollary 18 for rules that
draw a bounded number of fair bits. -/

noncomputable section
open scoped ENNReal
namespace Voting

/-- Utilities at most one whose sum lies between one and `T`. -/
def budget (m : ℕ) (T : ℝ) : Domain m := {u | (∀ a, u a ≤ 1) ∧ 1 ≤ ∑ a, u a ∧ ∑ a, u a ≤ T}

/-- The cap at rank `j + 1` for total utility at most `T`. -/
def budgetCap (T : ℝ) (j : ℕ) : ℝ := min 1 (T / (j + 1))

/-- **Every budget has a computable sharp leading term.** -/
theorem budget_optimal {m : ℕ} [NeZero m] {T : ℝ} (hT : 1 ≤ T) :
    ENNReal.ofReal (2 * √(m * capValue (budgetCap T) m) - 10 * (m:ℝ) ^ (1 / 4 : ℝ)) ≤
        optimal (budget m T) ∧
      optimal (budget m T) ≤ ENNReal.ofReal (2 * √(m * capValue (budgetCap T) m)) := by
  have hflat : ∀ (k : ℕ) (h : ℝ), h ≤ 1 → 1 ≤ k * h → k * h ≤ T → Flat (budget m T) k h := by
    intro k h h₁ h₂ h₃ S hS
    refine ⟨fun a => ?_, ?_, ?_⟩
    · dsimp only; split_ifs; exacts [h₁, zero_le_one]
    · rw [flat_sum, hS]; exact h₂
    · rw [flat_sum, hS]; exact h₃
  have hcap : Capped (budget m T) (budgetCap T) := fun p u hu hc a => by
    refine le_min (hu.1 a) ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (prefix_mass hc a).trans hu.2.2
  have hanti : Antitone (budgetCap T) := fun i j hij => min_le_min le_rfl
    (div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.succ_le_succ hij))
  refine rank_caps hanti (fun j => ?_) (fun j => min_le_left _ _) hcap
    (fun u hu _ => hu.2.1) (fun j _ => ?_) fun k hk _ => ?_
  · refine le_min ?_ (div_le_div_of_nonneg_right hT (by positivity))
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  · have hj : (0:ℝ) < j + 1 := by positivity
    have h₂ : ((j:ℝ) + 1) * budgetCap T j = min ((j:ℝ) + 1) T := by
      rw [budgetCap, mul_min_of_nonneg _ _ hj.le, mul_one, mul_div_cancel₀ _ hj.ne']
    refine hflat _ _ (min_le_left _ _) ?_ ?_ <;> push_cast <;> rw [h₂]
    · exact le_min (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) hT
    · exact min_le_right _ _
  · have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
    refine hflat _ _ ?_ ?_ ?_
    · rw [div_le_one hk']; exact_mod_cast hk
    · rw [mul_one_div_cancel hk'.ne']
    · rw [mul_one_div_cancel hk'.ne']; exact hT

theorem back_congr {g h : ℕ → ℝ} : ∀ (k s : ℕ), (∀ i < k, g (s + i) = h (s + i)) →
    back g k s = back h k s
  | 0, _, _ => rfl
  | k + 1, s, H => by
    have h₁ : g s = h s := H 0 (Nat.succ_pos k)
    have h₂ : back g k (s + 1) = back h k (s + 1) := back_congr k (s + 1) fun i hi => by
      have := H (i + 1) (by omega)
      rwa [show s + (i + 1) = s + 1 + i by ring] at this
    rw [back, back, h₁, h₂]

/-- With `T = 1` the caps are the reciprocal ranks, and with `T = m` they are constant through the
last rank, with value `m / (2 (m + 1))`. -/
theorem budget_ends (m : ℕ) : budgetCap 1 = recip ∧
    capValue (budgetCap m) m = m / (2 * (m + 1)) := by
  constructor
  · funext j
    refine min_eq_right ?_
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  · rw [← capValue_one]
    refine back_congr m 0 fun i hi => ?_
    refine min_eq_left ?_
    rw [one_le_div (by positivity)]
    push_cast
    rw [zero_add]
    exact_mod_cast hi

/-- The list with all `m` entries equal to `1 / (m + 1)` attains the constant caps. -/
theorem uniform_list (m : ℕ) :
    score (capReward (fun _ => 1) 1) m (fun _ => 1 / ((m:ℝ) + 1)) = capValue (fun _ => 1) m := by
  have hm : (0:ℝ) < m + 1 := by positivity
  have h₁ : ∀ j ∈ Finset.range m, 1 / ((m:ℝ) + 1) *
      capReward (fun _ => 1) 1 j (cum (fun _ => 1 / ((m:ℝ) + 1)) j) =
        (1 / ((m:ℝ) + 1)) ^ 2 * (m - j) := by
    intro j hj
    have hj' : (j:ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
    have h₂ : cum (fun _ => 1 / ((m:ℝ) + 1)) j = (j + 1) / (m + 1) := by
      simp [cum, div_eq_mul_inv]
    rw [capReward, h₂, max_eq_left (by rw [sub_nonneg, div_le_one hm]; linarith)]
    field_simp; ring
  have h₃ : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((m:ℝ) - j) = k * m - k * (k - 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [score, Finset.sum_congr rfl h₁, ← Finset.mul_sum, h₃, capValue_one]
  field_simp; ring

namespace Triple

/-- **No bounded number of fair bits suffices.** For eight voters and three candidates a rule whose
lottery is drawn with `k` independent fair bits gives probabilities that are multiples of
`2 ^ (-k)`. Neither the optimal guarantee `2/3` nor the optimal strategyproof guarantee `12/19` can
be attained in this way, whatever `k` is. -/
theorem no_bits (k : ℕ) :
    (¬ ∃ g : Profile 8 3 → Fin 3 → ℝ, (∀ P, Lottery (g P)) ∧ Secures g (2 / 3) ∧
      Ticketed (2 ^ k) g) ∧
    ¬ ∃ g : Profile 8 3 → Fin 3 → ℝ, (∀ P, Lottery (g P)) ∧ OrdinalSP g ∧ Secures g (12 / 19) ∧
      Ticketed (2 ^ k) g := by
  constructor
  · intro h
    have h₁ := ((tickets_all (pow_pos two_pos k)).2.mp h).1
    have h₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h₁)
    omega
  · intro h
    have h₁ : 19 ∣ 2 ^ k := (by norm_num : 19 ∣ 38).trans (tickets_truthful.mp h)
    have hp : Nat.Prime 19 := by norm_num
    have h₂ := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h₁)
    omega

/-- A draw with fewer bits can be padded. -/
theorem Ticketed.pad {n j k : ℕ} (hjk : j ≤ k) {g : Profile n 3 → Fin 3 → ℝ}
    (h : Ticketed (2 ^ j) g) : Ticketed (2 ^ k) g := fun P x => by
  obtain ⟨t, ht⟩ := h P x
  refine ⟨t * 2 ^ (k - j), ?_⟩
  rw [show 2 ^ k = 2 ^ j * 2 ^ (k - j) by rw [← pow_add]; congr 1; omega]
  push_cast at ht ⊢
  rw [← mul_assoc, ht]

end Triple
end Voting
#print axioms Voting.budget_optimal
#print axioms Voting.uniform_list
#print axioms Voting.Triple.no_bits
