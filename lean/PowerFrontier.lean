import PowerCross
import SameFrontier

/-! # Limits of the frontier for finitely many power norms (Corollary on power norms) -/

noncomputable section
open Filter Topology
open scoped ENNReal
namespace Voting

/-- The limiting least total price of a family of power norms. -/
def powerLimit {L : Type*} [Fintype L] (β c : L → ℝ) : ℝ :=
  ⨅ B : Set.Ioi (0:ℝ), ((B:ℝ) + ∑ l, powerTerm (β l) (c l) B)

variable {L : Type} [Fintype L] [Nonempty L] {β c : L → ℝ}

theorem powerTerm_nonneg {β c B : ℝ} (hβ : β ≤ 1) (hc : 0 < c) (hB : 0 < B) :
    0 ≤ powerTerm β c B := by
  unfold powerTerm
  split_ifs with h
  · positivity
  · have h₁ : 0 < 1 - β := by have := lt_of_le_of_ne hβ h; linarith
    have h₂ : 0 < 2 - β := by linarith
    have h₃ : 0 < 3 - β := by linarith
    positivity

omit [Nonempty L] in
theorem powerLimit_bdd (hβ : ∀ l, β l ≤ 1) (hc : ∀ l, 0 < c l) :
    BddBelow (Set.range fun B : Set.Ioi (0:ℝ) => (B:ℝ) + ∑ l, powerTerm (β l) (c l) B) :=
  ⟨0, Set.forall_mem_range.mpr fun B => add_nonneg (le_of_lt B.2)
    (Finset.sum_nonneg fun l _ => powerTerm_nonneg (hβ l) (hc l) B.2)⟩

omit [Nonempty L] in
theorem powerLimit_le (hβ : ∀ l, β l ≤ 1) (hc : ∀ l, 0 < c l) {B : ℝ} (hB : 0 < B) :
    powerLimit β c ≤ B + ∑ l, powerTerm (β l) (c l) B :=
  ciInf_le (powerLimit_bdd hβ hc) (⟨B, hB⟩ : Set.Ioi (0:ℝ))

omit [Nonempty L] in
theorem le_powerLimit {x : ℝ} (h : ∀ B, 0 < B → x ≤ B + ∑ l, powerTerm (β l) (c l) B) :
    x ≤ powerLimit β c := le_ciInf fun B => h B B.2

theorem top_sum_tendsto (hinj : Function.Injective β) (hβ₀ : ∀ l, 0 ≤ β l) (hβ : ∀ l, β l ≤ 1)
    (hc : ∀ l, 0 < c l) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.Icc 1 (Nat.sqrt m),
      topPrice m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B j) atTop
        (𝓝 (∑ l, powerTerm (β l) (c l) B)) := by
  refine sum_iSup_tendsto (p := fun m l j => price m (fun l (j : ℕ) => (j:ℝ) ^ β l)
    (fun l => powerTarget (β l) (c l) m) B l j) (J := Nat.sqrt) ?_ (fun l => ?_) fun l l' hll => ?_
  · refine Eventually.of_forall fun m l j _ => ?_
    unfold price
    positivity
  · exact power_sum_tendsto (hβ₀ l) (hβ l) (hc l) hB
  · rcases lt_or_gt_of_ne (hinj.ne hll) with h | h
    · exact cross_tendsto (hβ₀ l) h (hβ l') (hc l) (hc l') hB
    · refine (cross_tendsto (hβ₀ l') h (hβ l) (hc l') (hc l) hB).congr fun m => ?_
      exact Finset.sum_congr rfl fun j _ => min_comm _ _

/-- **The least total price converges.** -/
theorem frontier_tendsto (hinj : Function.Injective β) (hβ₀ : ∀ l, 0 ≤ β l) (hβ : ∀ l, β l ≤ 1)
    (hc : ∀ l, 0 < c l) : Tendsto (fun m : ℕ => frontier m (fun l (j : ℕ) => (j:ℝ) ^ β l)
      (fun l => powerTarget (β l) (c l) m)) atTop (𝓝 (powerLimit β c)) := by
  have hs : Scales fun l (j : ℕ) => (j:ℝ) ^ β l := power_scales fun l => ⟨hβ₀ l, hβ l⟩
  have hatt : ∀ m : ℕ, Attained m (fun l (j : ℕ) => (j:ℝ) ^ β l)
      (fun l => powerTarget (β l) (c l) m) := fun m => attained_of_finite
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h₁ := inf_lower (S := fun m B => ∑ j ∈ Finset.Icc 1 (Nat.sqrt m),
      topPrice m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) B j)
      (S₀ := fun B => ∑ l, powerTerm (β l) (c l) B) (Λ := powerLimit β c) ?_ ?_
      (fun B hB => top_sum_tendsto hinj hβ₀ hβ hc hB) (fun B hB => powerLimit_le hβ hc hB)
      (half_pos (sub_pos.mpr hx))
    · filter_upwards [h₁] with m hm
      have := le_frontier (m := m) (a := fun l (j : ℕ) => (j:ℝ) ^ β l)
        (t := fun l => powerTarget (β l) (c l) m) fun B hB => hm B hB
      linarith
    · filter_upwards [eventually_gt_atTop 0] with m hm B B' hB hBB
      exact Finset.sum_le_sum fun j hj =>
        (hatt m).top_antitone hs hm hB hBB (Finset.mem_Icc.mp hj).1
    · refine Eventually.of_forall fun m B hB => Finset.sum_nonneg fun j hj => ?_
      exact (hatt m).top_nonneg hs hB (Finset.mem_Icc.mp hj).1
  · obtain ⟨B, hB⟩ := exists_lt_of_ciInf_lt hx
    have h₁ := (tendsto_const_nhds (x := (B:ℝ))).add (top_sum_tendsto hinj hβ₀ hβ hc B.2)
    filter_upwards [h₁.eventually_lt_const hB] with m hm
    exact ((hatt m).frontier_le hs B.2).trans_lt hm

/-- Only ranks through `√m` matter. -/
theorem frontier_congr {L : Type*} {m : ℕ} {a a' : L → ℕ → ℝ} {t : L → ℝ}
    (h : ∀ l, ∀ j ∈ Finset.Icc 1 (Nat.sqrt m), a l j = a' l j) :
    frontier m a t = frontier m a' t := by
  unfold frontier totalPrice topPrice price rest₀
  refine iInf_congr fun B => ?_
  congr 1
  refine Finset.sum_congr rfl fun j hj => iSup_congr fun l => ?_
  rw [h l j hj]

theorem powerTarget_pos {β c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m) : 0 < powerTarget β c m := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  unfold powerTarget
  split_ifs
  · positivity
  · have := scale_pos (β := β) (m := m) (by omega)
    positivity

/-- **Power norms.** Any finite family of symmetric norms whose prefixes of `j` ones have norm
`j ^ β l` has limiting cost `powerLimit β c` in all three classes. -/
theorem power_norms (hinj : Function.Injective β) (hβ₀ : ∀ l, 0 ≤ β l) (hβ : ∀ l, β l ≤ 1)
    (hc : ∀ l, 0 < c l) (N : ∀ m : ℕ, L → SymNorm m) (z : L → Bool)
    (hN : ∀ m l j, 1 ≤ j → j ≤ m → (N m l).prefixNorm j = (j:ℝ) ^ β l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (∃ f : Rule m, f.Valid ∧ ScoreRule f ∧ (∀ l, Pays f (fun j => (N m l).prefixNorm j)
        ((powerLimit β c + ε) / powerTarget (β l) (c l) m)) ∧
        cost (fun l => (N m l).domain (z l)) (fun l => powerTarget (β l) (c l) m) f ≤
          ENNReal.ofReal (powerLimit β c + ε)) ∧
      ∀ f : Rule m, f.Valid → Restricted f →
        ENNReal.ofReal (powerLimit β c - ε) ≤
          cost (fun l => (N m l).flatDomain) (fun l => powerTarget (β l) (c l) m) f := by
  have hΛ : 0 ≤ powerLimit β c := le_powerLimit fun B hB => add_nonneg hB.le
    (Finset.sum_nonneg fun l _ => powerTerm_nonneg (hβ l) (hc l) hB)
  set Λ := powerLimit β c with hΛdef
  set δ := ε / (2 * (Λ + ε + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ₂ : δ * (Λ + ε + 1) = ε / 2 := by rw [hδdef]; field_simp
  have hF := frontier_tendsto hinj hβ₀ hβ hc
  filter_upwards [same_frontier hδ, score_frontier_pays hδ, eventually_ge_atTop 2,
    hF.eventually_lt_const (by linarith : Λ < Λ + ε / 2),
    hF.eventually_const_lt (by linarith : Λ - ε / 2 < Λ)] with m h₁ h₂ hm h₃ h₄
  have hne : NeZero m := ⟨by omega⟩
  have ht : ∀ l, 0 < powerTarget (β l) (c l) m := fun l => powerTarget_pos (hc l) hm
  have hs := SymNorm.scales (N m)
  have hcongr : frontier m (fun l => (N m l).prefixNorm) (fun l => powerTarget (β l) (c l) m) =
      frontier m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m) :=
    frontier_congr fun l j hj => hN m l j (Finset.mem_Icc.mp hj).1
      ((Finset.mem_Icc.mp hj).2.trans (Nat.sqrt_le_self m))
  have hatt : Attained m (fun l => (N m l).prefixNorm) (fun l => powerTarget (β l) (c l) m) :=
    attained_of_finite
  obtain ⟨_, h₅⟩ := h₁ hne L (N m) z _ ht hatt
  rw [hcongr] at h₅
  set F := frontier m (fun l (j : ℕ) => (j:ℝ) ^ β l) (fun l => powerTarget (β l) (c l) m)
  constructor
  · obtain ⟨f, hf, hp⟩ := h₂ L _ _ hatt hs ht
    rw [hcongr] at hp
    have hle : (1 + δ) * F ≤ Λ + ε := by nlinarith
    have hp' : ∀ l, Pays f (fun j => (N m l).prefixNorm j)
        ((Λ + ε) / powerTarget (β l) (c l) m) := fun l =>
      (hp l).mono hf.valid (div_le_div_of_nonneg_right hle (ht l).le)
    exact ⟨f, hf.valid, hf, hp', (cost_le_iff ht hf.valid (by positivity)).mpr
      fun l => (hp' l).meets ((N m l).domain_ranked (z l))⟩
  · intro f hf hclass
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h₅ f hf hclass)
    nlinarith

end Voting

#print axioms Voting.power_norms
