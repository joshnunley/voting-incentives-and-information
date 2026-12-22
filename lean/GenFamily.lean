import GenProfile
import GenUpper
import PowerCompact

/-! # Arbitrary symmetric normalizations -/

noncomputable section
open Finset Filter Topology
namespace Voting

namespace Plan
variable {L L' A : Type*} [Fintype A] {m R : ℕ}

/-- A plan for a part of a family is a plan for the family. -/
def map (P : Plan L' A m R) (f : L' ↪ L) : Plan L A m R where
  prob := P.prob
  step := P.step
  scen := fun s j => f (P.scen s j)
  len := fun s => Function.extend f (P.len s) fun _ => P.len s (P.scen s 0)
  used := P.used.map f
  prob_nonneg := P.prob_nonneg
  prob_sum := P.prob_sum
  step_nonneg := P.step_nonneg
  step_sum := P.step_sum
  few := P.few
  used_card := by rw [card_map]; exact P.used_card
  scen_mem := fun s j hj h => mem_map_of_mem f (P.scen_mem s j hj h)
  len_pos := fun s l => by
    by_cases h : ∃ l', f l' = l
    · obtain ⟨l', rfl⟩ := h
      rw [f.injective.extend_apply]; exact P.len_pos _ _
    · rw [Function.extend_apply' _ _ _ h]; exact P.len_pos _ _
  len_lt := fun s l => by
    by_cases h : ∃ l', f l' = l
    · obtain ⟨l', rfl⟩ := h
      rw [f.injective.extend_apply]; exact P.len_lt _ _
    · rw [Function.extend_apply' _ _ _ h]; exact P.len_lt _ _

theorem map_cost (P : Plan L' A m R) (f : L' ↪ L) (g a : L → ℕ → ℝ) (d : L → ℝ) (t : ℝ) :
    (P.map f).cost g a d t = P.cost (fun l => g (f l)) (fun l => a (f l)) (fun l => d (f l)) t := by
  classical
  unfold cost
  congr 1
  change ∑ l ∈ P.used.map f, _ = _
  rw [sum_map]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [map, f.injective.eq_iff]
  · refine sum_congr rfl fun s _ => ?_
    simp only [map, f.injective.extend_apply]

end Plan

section
variable {L L' : Type*} {m R : ℕ} {g a : L → ℕ → ℝ} {d : L → ℝ} (h : Caps m g a d)
include h

theorem Caps.comp (f : L' → L) : Caps m (fun l => g (f l)) (fun l => a (f l)) fun l => d (f l) :=
  { g_le := fun _ => h.g_le _, inv_le := fun _ => h.inv_le _, g_anti := fun _ => h.g_anti _
    a_one := fun _ => h.a_one _, one_le := fun _ => h.one_le _, a_mono := fun _ => h.a_mono _
    a_le := fun _ => h.a_le _, ratio := fun _ => h.ratio _, d_pos := fun _ => h.d_pos _
    d_le := fun _ => h.d_le _ }

theorem genValue_comp [Nonempty L'] (hm : 2 ≤ m) (f : L' ↪ L) :
    genValue m R (fun l => g (f l)) (fun l => a (f l)) (fun l => d (f l)) ≤ genValue m R g a d := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', h₁, h₂⟩ := exists_between hc
  obtain ⟨P, hP⟩ := exists_plan (h.comp f) hm h₂
  refine h₁.trans_le (le_genValue h (Fintype.card_fin _).le hm (P.map f) fun t ht => ?_)
  rw [P.map_cost]
  exact (hP t ht).le

theorem genValue_nonneg [Nonempty L] (hm : 2 ≤ m) : 0 ≤ genValue m R g a d := by
  let P : Plan L (Fin (4 * R + 1)) m R :=
    { prob := Pi.single 0 1
      step := fun _ _ => 0
      scen := fun _ _ => Classical.arbitrary L
      len := fun _ _ => 1
      used := ∅
      prob_nonneg := fun s => by
        by_cases hs : s = 0
        · subst hs; simp
        · simp [hs]
      prob_sum := by simp
      step_nonneg := fun _ _ => le_rfl
      step_sum := fun _ => by simp [mass]
      few := fun _ => by simp
      used_card := by simp
      scen_mem := fun _ _ _ h => absurd rfl h
      len_pos := fun _ _ => le_rfl
      len_lt := fun _ _ => by omega }
  exact le_genValue h (Fintype.card_fin _).le hm P fun t ht => ht.le.trans (P.le_cost h ht)

end

section
variable {m : ℕ}

/-- Utilities normalized by some norm of a collection. -/
def anyNorm (𝒩 : Set (SymNorm m)) (z : Bool) : Domain m := {u | ∃ N ∈ 𝒩, u ∈ N.domain z}

/-- The same with utilities constant on a proper prefix. -/
def anyFlat (𝒩 : Set (SymNorm m)) : Domain m := {u | ∃ N ∈ 𝒩, u ∈ N.flatDomain}

/-- The highest utility at rank `j`. -/
def highest (𝒩 : Set (SymNorm m)) (j : ℕ) : ℝ := sSup ((fun N : SymNorm m => 1 / N.prefixNorm j) '' 𝒩)

/-- The largest norm of a prefix of length `j`. -/
def largest (𝒩 : Set (SymNorm m)) (j : ℕ) : ℝ := sSup ((fun N : SymNorm m => N.prefixNorm j) '' 𝒩)

variable [NeZero m] {𝒩 : Set (SymNorm m)}

theorem highest_bdd {j : ℕ} (hj : 1 ≤ j) : BddAbove ((fun N : SymNorm m => 1 / N.prefixNorm j) '' 𝒩) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨N, _, rfl⟩
  exact div_le_one_of_le₀ ((SymNorm.scales fun _ : Unit => N).one_le () hj) (N.prefixNorm_pos hj).le

theorem largest_bdd {j : ℕ} (hj : 1 ≤ j) : BddAbove ((fun N : SymNorm m => N.prefixNorm j) '' 𝒩) := by
  refine ⟨j, ?_⟩
  rintro _ ⟨N, _, rfl⟩
  exact (SymNorm.scales fun _ : Unit => N).le_self () hj

theorem le_highest {N : SymNorm m} (hN : N ∈ 𝒩) {j : ℕ} (hj : 1 ≤ j) :
    1 / N.prefixNorm j ≤ highest 𝒩 j := le_csSup (highest_bdd hj) ⟨N, hN, rfl⟩

theorem le_largest {N : SymNorm m} (hN : N ∈ 𝒩) {j : ℕ} (hj : 1 ≤ j) :
    N.prefixNorm j ≤ largest 𝒩 j := le_csSup (largest_bdd hj) ⟨N, hN, rfl⟩

omit [NeZero m] in
theorem highest_le (h : 𝒩.Nonempty) {j : ℕ} {c : ℝ} (hc : ∀ N ∈ 𝒩, 1 / N.prefixNorm j ≤ c) :
    highest 𝒩 j ≤ c := csSup_le (h.image _) (by rintro _ ⟨N, hN, rfl⟩; exact hc N hN)

omit [NeZero m] in
theorem largest_le (h : 𝒩.Nonempty) {j : ℕ} {c : ℝ} (hc : ∀ N ∈ 𝒩, N.prefixNorm j ≤ c) :
    largest 𝒩 j ≤ c := csSup_le (h.image _) (by rintro _ ⟨N, hN, rfl⟩; exact hc N hN)

/-- The prefix norms of any collections satisfy the standing assumptions. -/
theorem family_caps {Λ : Type*} {𝒩 : Λ → Set (SymNorm m)} {d : Λ → ℝ} (h : ∀ l, (𝒩 l).Nonempty)
    (hd₀ : ∀ l, 0 < d l) (hd₁ : ∀ l, d l ≤ 1) :
    Caps m (fun l => highest (𝒩 l)) (fun l => largest (𝒩 l)) d := by
  have hs : ∀ N : SymNorm m, Scales fun _ : Unit => N.prefixNorm := fun N => SymNorm.scales fun _ => N
  have hpos : ∀ l j, 1 ≤ j → 1 ≤ largest (𝒩 l) j := fun l j hj => by
    obtain ⟨N, hN⟩ := h l
    exact ((hs N).one_le () hj).trans (le_largest hN hj)
  refine ⟨fun l j hj => ?_, fun l j hj => ?_, fun l j hj => ?_, fun l => ?_, hpos, fun l j hj => ?_,
    fun l j hj => ?_, fun l j hj hjm => ?_, hd₀, hd₁⟩
  · exact highest_le (h l) fun N _ =>
      div_le_one_of_le₀ ((hs N).one_le () hj) (N.prefixNorm_pos hj).le
  · obtain ⟨N, hN⟩ := h l
    exact (one_div_le_one_div_of_le (N.prefixNorm_pos hj) (le_largest hN hj)).trans (le_highest hN hj)
  · exact highest_le (h l) fun N hN =>
      (one_div_le_one_div_of_le (N.prefixNorm_pos hj) ((hs N).mono () j hj)).trans (le_highest hN hj)
  · refine le_antisymm (largest_le (h l) fun N _ => ((hs N).one ()).le) (hpos l 1 le_rfl)
  · exact largest_le (h l) fun N hN =>
      ((hs N).mono () j hj).trans (le_largest hN (Nat.le_succ_of_le hj))
  · exact largest_le (h l) fun N _ => (hs N).le_self () hj
  · have hj₀ : (0:ℝ) < j := by exact_mod_cast hj
    rw [← le_div_iff₀' hj₀]
    refine largest_le (h l) fun N hN => ?_
    rw [le_div_iff₀' hj₀]
    exact (N.ratio_step hjm).trans (mul_le_mul_of_nonneg_left (le_largest hN hj) (by positivity))

/-- **The value `U_m` of a family** of collections of norms with targets `d`. -/
def normValue {Λ : Type*} (R : ℕ) (𝒩 : Λ → Set (SymNorm m)) (d : Λ → ℝ) : ℝ :=
  genValue m R (fun l => highest (𝒩 l)) (fun l => largest (𝒩 l)) d

end

/-- **Upper bound of Theorem 22.** -/
theorem norms_upper {ε : ℝ} (hε : 0 < ε) : ∃ R₀ M₀ : ℕ, ∀ {m R : ℕ}, M₀ ≤ m → R₀ ≤ R →
    ∀ (_ : NeZero m) {Λ : Type*} [Nonempty Λ] (𝒩 : Λ → Set (SymNorm m)) (z : Λ → Bool) (d : Λ → ℝ),
      (∀ l, (𝒩 l).Nonempty) → (∀ l, 0 < d l) → (∀ l, d l ≤ 1) →
      ∃ f : Rule m, f.Valid ∧ cost (fun l => anyNorm (𝒩 l) (z l)) d f ≤
        ENNReal.ofReal ((normValue R 𝒩 d + ε) * √(m:ℝ)) := by
  set δ := min (ε / 8) 1 with hδ
  have hδ₀ : 0 < δ := lt_min (by linarith) one_pos
  have hδ₁ : 8 * δ ≤ ε := by linarith [min_le_left (ε / 8) 1]
  obtain ⟨R₀, hR₀⟩ := Gen.gen_measure hδ₀ (min_le_right _ _)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (sqrt_tendsto.eventually_ge_atTop (20 / δ ^ 3))
  refine ⟨R₀, max M₁ 2, fun {m R} hm hR _ Λ _ 𝒩 z d hne hd₀ hd₁ => ?_⟩
  have hm₂ : 2 ≤ m := (le_max_right _ _).trans hm
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hmR
  have hcaps := family_caps hne hd₀ hd₁
  have hU : 0 ≤ normValue R 𝒩 d := genValue_nonneg hcaps hm₂
  have hT : 0 < (normValue R 𝒩 d + ε) * √(m:ℝ) := mul_pos (by linarith) hs
  have key : ∀ s : Finset Λ, ∃ f : Rule m, f.Valid ∧
      ∀ l ∈ s, Meets f (anyNorm (𝒩 l) (z l)) ((normValue R 𝒩 d + ε) * √(m:ℝ) / d l) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · obtain ⟨f, hf, _⟩ := exists_rule (L := Empty) (D := fun _ => (∅ : Domain m)) (c := fun _ => 0)
        fun n _ P => ⟨uniform m, uniform_lottery, fun l => l.elim⟩
      exact ⟨f, hf, by simp⟩
    · let e : Fin #s ≃ s := s.equivFin.symm
      let ι : Fin #s ↪ Λ := e.toEmbedding.trans (Function.Embedding.subtype _)
      have : Nonempty (Fin #s) := ⟨⟨0, hs'.card_pos⟩⟩
      have hle : genValue m R (fun i => highest (𝒩 (ι i))) (fun i => largest (𝒩 (ι i)))
          (fun i => d (ι i)) ≤ normValue R 𝒩 d := genValue_comp hcaps hm₂ ι
      have hc : ∃ f : Rule m, f.Valid ∧ ∀ i, Meets f (anyNorm (𝒩 (ι i)) (z (ι i)))
          ((normValue R 𝒩 d + ε) * √(m:ℝ) / d (ι i)) := by
        refine exists_rule fun n hn P => ?_
        obtain ⟨μ, hμ, hμs, h⟩ := hR₀ (hcaps.comp ι) (hM₁ m ((le_max_left _ _).trans hm)) hR
          (genValue_nonneg (hcaps.comp ι) hm₂) (fun i => 𝒩 (ι i))
          (fun i N hN j hj => ⟨le_highest hN hj, le_largest hN hj⟩) hn P
        refine lottery_of_measure hμ hT (hμs.trans ?_) (fun i => hd₀ (ι i)) fun i u hu a => ?_
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) hs.le
        · refine h i u (fun v => (hu v).2) (fun v => ?_) a
          obtain ⟨N, hN, h'⟩ := (hu v).1
          exact ⟨N, hN, h'.1⟩
      obtain ⟨f, hf, h⟩ := hc
      refine ⟨f, hf, fun l hl => ?_⟩
      have h₁ := h (e.symm ⟨l, hl⟩)
      have h₂ : ι (e.symm ⟨l, hl⟩) = l := by simp [ι]
      rwa [h₂] at h₁
  obtain ⟨f, hf, h⟩ := compact_family _ _ key
  exact ⟨f, hf, (cost_le_iff hd₀ hf hT).mpr h⟩

/-- **Lower bound of Theorem 22.** -/
theorem norms_lower {ε : ℝ} (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ ∀ {m R : ℕ}, 2 ≤ m → 1 ≤ R →
    (R:ℝ) ^ 2 ≤ κ * √(m:ℝ) →
    ∀ (_ : NeZero m) {Λ : Type*} [Nonempty Λ] (𝒩 : Λ → Set (SymNorm m)) (d : Λ → ℝ),
      (∀ l, (𝒩 l).Nonempty) → (∀ l, 0 < d l) → (∀ l, d l ≤ 1) → ∀ f : Rule m, f.Valid →
      ENNReal.ofReal ((normValue R 𝒩 d - ε) * √(m:ℝ)) ≤ cost (fun l => anyFlat (𝒩 l)) d f := by
  set η := min ε 1 / 65 with hη
  have hη₀ : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have hη₁ : 65 * η ≤ ε := by rw [hη]; linarith [min_le_left ε 1]
  have hη₂ : 65 * η ≤ 1 := by rw [hη]; linarith [min_le_right ε 1]
  refine ⟨η ^ 2 / 20, by positivity, fun {m R} hm hR hRm _ Λ _ 𝒩 d hne hd₀ hd₁ f hf => ?_⟩
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hmR
  have hss : √(m:ℝ) * √(m:ℝ) = m := Real.mul_self_sqrt hmR.le
  have hcaps := family_caps hne hd₀ hd₁
  refine le_cost hd₀ hf fun c hc hmeet => ?_
  rcases le_or_gt (normValue R 𝒩 d) ε with hU | hU
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le).trans hc.le
  have hU₂ : normValue R 𝒩 d ≤ 2 := genValue_le hcaps hm
  obtain ⟨P, hP⟩ := exists_plan (R := R) (c := normValue R 𝒩 d - η) hcaps hm (by
    change _ < normValue R 𝒩 d; linarith)
  have hRR : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hs1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ m by omega))
  have hcard : (Fintype.card (Fin (4 * R + 1)) : ℝ) * R ≤ 5 * R ^ 2 := by
    rw [Fintype.card_fin]
    push_cast
    have := mul_le_mul_of_nonneg_right hRR (by linarith : (0:ℝ) ≤ R)
    linarith [sq (R:ℝ)]
  have hR₂ : (R:ℝ) ≤ R ^ 2 := le_self_pow₀ hRR two_ne_zero
  have hηs : η ^ 2 ≤ η := by
    rw [sq]; exact mul_le_of_le_one_left hη₀.le (by linarith)
  have h5 : 5 * (R:ℝ) ^ 2 ≤ η ^ 2 / 4 * √(m:ℝ) := by linarith
  have hsm : √(m:ℝ) ≤ m := by exact (le_mul_of_one_le_left hs.le hs1).trans hss.le
  have s₂ : (Fintype.card (Fin (4 * R + 1)) : ℝ) * R ≤ η * √(m:ℝ) := by
    refine hcard.trans (h5.trans (mul_le_mul_of_nonneg_right ?_ hs.le))
    linarith
  have s₁ : (1 + η) * (2 * (√(m:ℝ) * R / η) + Fintype.card (Fin (4 * R + 1)) * R) ≤ η * m := by
    have h₁ : √(m:ℝ) * R / η ≤ η / 20 * m := by
      rw [div_le_iff₀ hη₀]
      have := mul_le_mul_of_nonneg_left (hR₂.trans hRm) hs.le
      calc √(m:ℝ) * R ≤ √(m:ℝ) * (η ^ 2 / 20 * √(m:ℝ)) := this
        _ = η / 20 * (√(m:ℝ) * √(m:ℝ)) * η := by ring
        _ = _ := by rw [hss]
    have h₂ : (Fintype.card (Fin (4 * R + 1)) : ℝ) * R ≤ η / 4 * m := by
      refine hcard.trans (h5.trans ?_)
      exact mul_le_mul (by linarith) hsm hs.le (by linarith)
    have h₃ : 2 * (√(m:ℝ) * R / η) + Fintype.card (Fin (4 * R + 1)) * R ≤ η / 2 * m := by
      have := mul_pos hη₀ hmR
      linarith
    have h₄ : 0 ≤ 2 * (√(m:ℝ) * R / η) + Fintype.card (Fin (4 * R + 1)) * R := by positivity
    calc _ ≤ 2 * (2 * (√(m:ℝ) * R / η) + Fintype.card (Fin (4 * R + 1)) * R) :=
          mul_le_mul_of_nonneg_right (by linarith) h₄
      _ ≤ 2 * (η / 2 * m) := by linarith
      _ = η * m := by ring
  obtain ⟨n, hn, Q, hQ⟩ := Gen.elect hcaps (by omega) hR P hη₀ hη₀ (fun t ht => (hP t ht).le)
    (by linarith) (D := fun l => anyFlat (𝒩 l))
    (fun l j hj hjm => by
      have h₁ : highest (𝒩 l) j / (1 + η) < highest (𝒩 l) j :=
        div_lt_self (hcaps.g_pos l hj) (by linarith)
      obtain ⟨_, ⟨N, hN, rfl⟩, h₂⟩ := exists_lt_of_lt_csSup ((hne l).image _) h₁
      refine ⟨1 / N.prefixNorm j, (one_div_pos.mpr (N.prefixNorm_pos hj)).le, ?_, fun S hS =>
        ⟨N, hN, N.flatDomain_flat hj hjm S hS⟩⟩
      rw [div_lt_iff₀ (by linarith)] at h₂
      linarith)
    (fun l j hj hjm => by
      have h₁ : largest (𝒩 l) j / (1 + η) < largest (𝒩 l) j :=
        div_lt_self (hcaps.a_pos l hj) (by linarith)
      obtain ⟨_, ⟨N, hN, rfl⟩, h₂⟩ := exists_lt_of_lt_csSup ((hne l).image _) h₁
      refine ⟨1 / N.prefixNorm j, (one_div_pos.mpr (N.prefixNorm_pos hj)).le, ?_, fun S hS =>
        ⟨N, hN, N.flatDomain_flat hj hjm S hS⟩⟩
      rw [div_lt_iff₀ (by linarith)] at h₂
      rw [one_div_mul_eq_div, div_le_iff₀ (N.prefixNorm_pos hj)]
      linarith) s₁ s₂
  obtain ⟨l, u, hu, b, h₁, h₂⟩ := hQ (f n Q) (hf n Q)
  have h₃ := hmeet l n hn Q u hu b
  have hE := expected_nonneg hu (hf n Q).1
  have hEp : 0 < expected (f n Q) u := by
    rcases hE.eq_or_lt with h₄ | h₄
    · rw [← h₄, mul_zero] at h₃; linarith
    · exact h₄
  have h₄ : d l * welfare u b ≤ c * expected (f n Q) u := by
    have := mul_le_mul_of_nonneg_left h₃ (hd₀ l).le
    calc _ ≤ d l * (c / d l * expected (f n Q) u) := this
      _ = _ := by have := (hd₀ l).ne'; field_simp
  refine le_trans ?_ (le_of_mul_le_mul_right (h₁.trans h₄) hEp)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  rw [le_div_iff₀ (by positivity)]
  have h₅ : (1 + η) ^ 5 ≤ 1 + 31 * η := by
    have e : (1 + η) ^ 5 = 1 + η * (5 + 10 * η + 10 * η ^ 2 + 5 * η ^ 3 + η ^ 4) := by ring
    have h1 : η ≤ 1 := by linarith
    have : 5 + 10 * η + 10 * η ^ 2 + 5 * η ^ 3 + η ^ 4 ≤ 31 := by
      linarith [pow_le_one₀ (n := 2) hη₀.le h1, pow_le_one₀ (n := 3) hη₀.le h1,
        pow_le_one₀ (n := 4) hη₀.le h1]
    rw [e]
    linarith [mul_le_mul_of_nonneg_left this hη₀.le]
  have h₆ := mul_le_mul_of_nonneg_left h₅ (by linarith : 0 ≤ normValue R 𝒩 d - ε)
  have h₇ := mul_le_mul_of_nonneg_right (by linarith : normValue R 𝒩 d - ε ≤ 2) hη₀.le
  linarith

/-- **Theorem 22.** Take any family of scenarios. In each scenario every voter may use any norm of
a nonempty collection of norms invariant under permutations and changes of sign, with or without a
zero last utility. The targets are positive and at most one. Everything may depend on `m`. Then the
least cost over all rules is `(U_m + o(1)) √m`, uniformly in the family, where `U_m` uses at most
`R m` scenarios, at most `R m` positive steps in a list and at most `4 R m + 1` types, for any
`R m → ∞` with `R m ^ 2 = o(√m)`. The lower bound tests only utilities constant on a proper
prefix. -/
theorem arbitrary_norms {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (hR' : Tendsto (fun m : ℕ => (R m : ℝ) ^ 2 / √(m:ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (_ : NeZero m) (Λ : Type*) (_ : Nonempty Λ) (𝒩 : Λ → Set (SymNorm m))
      (z : Λ → Bool) (d : Λ → ℝ), (∀ l, (𝒩 l).Nonempty) → (∀ l, 0 < d l) → (∀ l, d l ≤ 1) →
      (∃ f : Rule m, f.Valid ∧ cost (fun l => anyNorm (𝒩 l) (z l)) d f ≤
        ENNReal.ofReal ((normValue (R m) 𝒩 d + ε) * √(m:ℝ))) ∧
      ∀ f : Rule m, f.Valid →
        ENNReal.ofReal ((normValue (R m) 𝒩 d - ε) * √(m:ℝ)) ≤ cost (fun l => anyFlat (𝒩 l)) d f := by
  obtain ⟨R₀, M₀, h₁⟩ := norms_upper hε
  obtain ⟨κ, hκ, h₂⟩ := norms_lower hε
  filter_upwards [eventually_ge_atTop M₀, eventually_ge_atTop 2, hR.eventually_ge_atTop R₀,
    hR.eventually_ge_atTop 1, hR'.eventually (gt_mem_nhds hκ)] with m a₁ a₂ a₃ a₄ a₅
  intro hz Λ _ 𝒩 z d hne hd₀ hd₁
  have hs : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
  exact ⟨h₁ a₁ a₃ hz 𝒩 z d hne hd₀ hd₁, h₂ a₂ a₄ ((div_lt_iff₀ hs).mp a₅).le hz 𝒩 d hne hd₀ hd₁⟩

/-- Theorem 22 with `R = ⌊m ^ θ⌋` for any fixed exponent strictly between zero and `1/4`. -/
theorem arbitrary_norms_power {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (_ : NeZero m) (Λ : Type*) (_ : Nonempty Λ) (𝒩 : Λ → Set (SymNorm m))
      (z : Λ → Bool) (d : Λ → ℝ), (∀ l, (𝒩 l).Nonempty) → (∀ l, 0 < d l) → (∀ l, d l ≤ 1) →
      (∃ f : Rule m, f.Valid ∧ cost (fun l => anyNorm (𝒩 l) (z l)) d f ≤
        ENNReal.ofReal ((normValue ⌊(m:ℝ) ^ θ⌋₊ 𝒩 d + ε) * √(m:ℝ))) ∧
      ∀ f : Rule m, f.Valid → ENNReal.ofReal ((normValue ⌊(m:ℝ) ^ θ⌋₊ 𝒩 d - ε) * √(m:ℝ)) ≤
        cost (fun l => anyFlat (𝒩 l)) d f := by
  refine arbitrary_norms (tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop)) ?_ hε
  have h₁ : Tendsto (fun m : ℕ => (m:ℝ) ^ (-(1 / 2 - 2 * θ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ h₁
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have h₂ : (⌊(m:ℝ) ^ θ⌋₊ : ℝ) ≤ (m:ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hmR.le _)
  have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2
  have h₄ : ((m:ℝ) ^ θ) ^ 2 = (m:ℝ) ^ (2 * θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmR.le]; congr 1; push_cast; ring
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hmR), Real.sqrt_eq_rpow, ← Real.rpow_add hmR]
  refine h₃.trans (h₄.le.trans (le_of_eq ?_))
  congr 1; ring

end Voting

#print axioms Voting.arbitrary_norms
