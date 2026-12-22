import TableFrontier
import SymNorm

/-! # Theorem 14: the same frontier for three classes of rules -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- Utilities constant on a nonempty proper set, at the height the norm allows, zero elsewhere. -/
def SymNorm.flatDomain {m : ℕ} (N : SymNorm m) : Domain m :=
  {u | ∃ S : Finset (Fin m), S.Nonempty ∧ S.card < m ∧
    u = fun a => if a ∈ S then 1 / N.prefixNorm S.card else 0}

theorem SymNorm.flatDomain_flat {m : ℕ} (N : SymNorm m) {j : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    Flat N.flatDomain j (1 / N.prefixNorm j) := fun S hS =>
  ⟨S, Finset.card_pos.mp (by omega), by omega, by rw [hS]⟩

theorem SymNorm.flatDomain_subset {m : ℕ} [NeZero m] (N : SymNorm m) (z : Bool) :
    N.flatDomain ⊆ N.domain z := by
  rintro u ⟨S, hS, hSm, rfl⟩
  exact N.domain_flat z (Finset.card_pos.mpr hS) hSm S rfl

theorem SymNorm.flatDomain_renamable {m : ℕ} (N : SymNorm m) : Renamable N.flatDomain := by
  classical
  rintro σ u ⟨S, hS, hSm, rfl⟩
  refine ⟨S.map σ.symm.toEmbedding, hS.map, by rwa [Finset.card_map], ?_⟩
  ext a
  simp [Finset.mem_map_equiv]

theorem Meets.anti {m : ℕ} {f : Rule m} {D E : Domain m} {c : ℝ} (h : Meets f E c) (hDE : D ⊆ E) :
    Meets f D c := fun n hn P u hu => h n hn P u fun i => ⟨hDE (hu i).1, (hu i).2⟩

/-- A domain that contains, for some positive height at each size, every utility constant on a set
of that size and zero elsewhere. -/
def Rich {m : ℕ} (D : Domain m) : Prop := ∀ j, 1 ≤ j → j < m → ∃ h : ℝ, 0 < h ∧ Flat D j h

/-- The rule sees only the position matrix and the head-to-head totals, or it is truthful on a
domain that contains a multiple of every proper prefix. -/
def Restricted {m : ℕ} (f : Rule m) : Prop := TableRule f ∨ ∃ D : Domain m, Rich D ∧ Truthful f D

theorem SymNorm.domain_rich {m : ℕ} [NeZero m] (N : SymNorm m) (z : Bool) : Rich (N.domain z) :=
  fun _ hj hjm => ⟨_, one_div_pos.mpr (N.prefixNorm_pos hj), N.domain_flat z hj hjm⟩

theorem Rich.mono {m : ℕ} {D E : Domain m} (h : Rich D) (hDE : D ⊆ E) : Rich E := fun j hj hjm => by
  obtain ⟨x, hx, hf⟩ := h j hj hjm
  exact ⟨x, hx, fun S hS => hDE (hf S hS)⟩

/-- The largest scaled distortion of a rule over the listed domains. -/
def cost {m : ℕ} {L : Type*} (D : L → Domain m) (t : L → ℝ) (f : Rule m) : ℝ≥0∞ :=
  ⨆ l, ENNReal.ofReal (t l) * distortion f (D l)

theorem cost_le_iff {m : ℕ} {L : Type*} {D : L → Domain m} {t : L → ℝ} (ht : ∀ l, 0 < t l)
    {f : Rule m} (hf : f.Valid) {c : ℝ} (hc : 0 < c) :
    cost D t f ≤ ENNReal.ofReal c ↔ ∀ l, Meets f (D l) (c / t l) := by
  unfold cost
  rw [iSup_le_iff]
  refine forall_congr' fun l => ?_
  rw [← distortion_le_iff hf (div_pos hc (ht l)), ENNReal.ofReal_div_of_pos (ht l),
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ht l)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]

theorem le_cost {m : ℕ} {L : Type*} {D : L → Domain m} {t : L → ℝ} (ht : ∀ l, 0 < t l)
    {f : Rule m} (hf : f.Valid) {c₀ : ℝ}
    (h : ∀ c, 0 < c → (∀ l, Meets f (D l) (c / t l)) → c₀ ≤ c) :
    ENNReal.ofReal c₀ ≤ cost D t f := by
  by_contra hn
  obtain ⟨r, hr, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp (not_le.mp hn)
  have hp : 0 < r := by
    rcases hr.eq_or_lt with rfl | hp
    · simp at h₁
    · exact hp
  exact absurd (ENNReal.ofReal_le_ofReal (h r hp ((cost_le_iff ht hf hp).mp h₁.le)))
    (not_le.mpr h₂)

/-- **Theorem 14.** Take norms invariant under permutations and changes of sign, with or without
a zero last utility, and positive targets. All of them may depend on `m`. The least total price
is within a factor `1 ± ε` of the least cost in three classes: fixed nonincreasing rank scores,
strategyproof rules, and rules that see the position matrix and every head-to-head total.
Truthfulness is needed for one domain only, such as one of those listed. The lower bound tests only utilities constant
on a nonempty proper prefix. The family of domains is finite, or is any family for which the
highest price at each rank is attained. -/
theorem same_frontier {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (_ : NeZero m) (L : Type)
    (N : L → SymNorm m) (z : L → Bool) (t : L → ℝ), (∀ l, 0 < t l) →
    Attained m (fun l => (N l).prefixNorm) t →
    (∃ f : Rule m, f.Valid ∧ ScoreRule f ∧ cost (fun l => (N l).domain (z l)) t f ≤
      ENNReal.ofReal ((1 + ε) * frontier m (fun l => (N l).prefixNorm) t)) ∧
    ∀ f : Rule m, f.Valid → Restricted f →
      ENNReal.ofReal ((1 - ε) * frontier m (fun l => (N l).prefixNorm) t) ≤
        cost (fun l => (N l).flatDomain) t f := by
  filter_upwards [table_frontier hε, score_frontier hε, eventually_ge_atTop 2] with m h₁ h₂ hm
  intro _ L N z t ht hatt
  have hs := SymNorm.scales N
  constructor
  · obtain ⟨f, hf, hM⟩ := h₂ L _ t (fun l => (N l).domain (z l)) hatt hs
      (fun l => (N l).domain_ranked (z l)) ht
    obtain ⟨l₀, _⟩ := hatt 1 one_pos 1 le_rfl
    have hT := (target_le hatt hs hm l₀ (ht l₀)).1
    exact ⟨f, hf.valid, hf, (cost_le_iff ht hf.valid (by positivity)).mpr hM⟩
  · intro f hf hclass
    refine le_cost ht hf fun c hc hM => ?_
    obtain ⟨f', hf', ht', hM'⟩ : ∃ f' : Rule m, f'.Valid ∧ TableRule f' ∧
        ∀ D : Domain m, Renamable D → ∀ c, Meets f D c → Meets f' D c := by
      rcases hclass with h | ⟨D₀, hD₀, h⟩
      · exact ⟨f, hf, h, fun _ _ _ h => h⟩
      · exact truthful_table hf h hD₀
    exact h₁ L _ t (fun l => (N l).flatDomain) hatt hs (fun l _ hj hjm => (N l).flatDomain_flat hj hjm)
      ht f' hf' ht' c hc fun l => hM' _ (N l).flatDomain_renamable _ (hM l)

/-- The three classes are nested through fixed scores. -/
theorem scores_in_both {m : ℕ} {f : Rule m} (h : ScoreRule f) :
    PositionRule f ∧ TableRule f ∧ Truthful f Set.univ :=
  ⟨h.position, h.position.table, h.truthful⟩

end Voting

#print axioms Voting.same_frontier
