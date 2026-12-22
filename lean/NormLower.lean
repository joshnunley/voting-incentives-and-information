import NormElection
import NormMax
import SameFrontier

/-! # A matching profile for symmetric norms

A share `ρ` of the ballots shows its first group at the first rank, and approves long prefixes in
the comparisons it does not decide. The other ballots start their groups at the second rank and
approve only their favorite, a filler. -/

noncomputable section
namespace Voting

/-- **A bad profile from two lists.** The lists have `r` steps with values `V₁` and `V₂`, and
`V = ρ V₁ + (1 - ρ) V₂`. Every number in the hypotheses is explicit, and the bound tends to
`2 √(m V)`. -/
theorem norm_lower [NeZero m] {Λ : Type*} [Fintype Λ] [Nonempty Λ] (N : Λ → SymNorm m)
    {d : Λ → ℝ} (hd₀ : ∀ l, 0 < d l) {K : ℕ} (hK : 1 ≤ K)
    (h : Mixed (fun l => (N l).prefixNorm) d fun l => (N l).prefixNorm K / K)
    {c M : ℕ} (hM : 0 < M) (hcM : c ≤ M) {ρ : ℝ} (hρe : ρ = c / M) {r : ℕ} {V : ℝ} (hV₀ : 0 < V)
    (hV : V = ρ * listValue (mixReward (fun l => (N l).prefixNorm) d
        (fun l => (N l).prefixNorm K / K) ρ) r +
      (1 - ρ) * listValue (fun j => mixReward (fun l => (N l).prefixNorm) d
        (fun l => (N l).prefixNorm K / K) ρ (j + 1)) r)
    {σ κ ε : ℝ} (hσ : 0 < σ) (hσV : σ ^ 2 * V = m) (hκ : 1 ≤ κ) (hε : 0 ≤ ε)
    (h₁ : m + 2 * σ * (κ + 1) ≤ κ * K)
    (h₂ : m + σ * (2 * (κ + 1) + (r + 1)) ≤ (1 + ε) * (m - 2 * r * (σ + κ + 1)))
    (h₃ : (K:ℝ) + r + 1 ≤ m - 2 * r * (σ + κ + 1)) {f : Rule m} (hf : f.Valid) {C : ℝ}
    (hC : ∀ l, Meets f (N l).flatDomain (C / d l)) : 2 * (σ * V) / (1 + ε) ≤ C := by
  classical
  set a₀ : Λ → ℕ → ℝ := fun l => (N l).prefixNorm with ha₀
  set α : Λ → ℝ := fun l => (N l).prefixNorm K / K with hα
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  have hρ : ρ ∈ Set.Icc (0:ℝ) 1 := by
    rw [hρe]
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hcM) hMR.le⟩
  have hρ' : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hg₀ := h.cap_nonneg hρ
  have hg₁ := h.cap_le_one hρ
  have hga : ∀ l j, mixCap a₀ α ρ l (j + 1) ≤ mixCap a₀ α ρ l j := fun l j =>
    div_le_div_of_nonneg_right (one_div_le_one_div_of_le (h.scales.pos l (Nat.succ_pos j))
      (h.scales.mono l (j + 1) (Nat.succ_pos j)))
        (zero_le_one.trans (one_le_blend (h.ratio_pos l) (h.ratio_le l) hρ.1))
  obtain ⟨x₁, l₁, hx₁, hc₁, hA₁, hQ₁⟩ := list_maximizer hg₀ hg₁ hga h.le_one r
  obtain ⟨x₂, l₂, hx₂, hc₂, hA₂, hQ₂⟩ := list_maximizer (g := fun l j => mixCap a₀ α ρ l (j + 1))
    (fun l j => hg₀ l _) (fun l j => hg₁ l _) (fun l j => hga l _) h.le_one r
  -- the data of the two types
  let off : Bool → ℕ := fun s => if s then 0 else 1
  let x : Bool → ℕ → ℝ := fun s => if s then x₁ else x₂
  let l : Bool → ℕ → Λ := fun s => if s then l₁ else l₂
  let π : Bool → ℝ := fun s => if s then ρ else 1 - ρ
  let g : Bool → ℕ → ℝ := fun s i => mixCap a₀ α ρ (l s i) (i + off s)
  let val : Bool → ℝ := fun s => if s then listValue (mixReward a₀ d α ρ) r else
    listValue (fun j => mixReward a₀ d α ρ (j + 1)) r
  have hx : ∀ s j, 0 ≤ x s j := by rintro (_ | _) j; exacts [hx₂ j, hx₁ j]
  have hxc : ∀ s j, cum (x s) j ≤ 1 := by rintro (_ | _) j; exacts [hc₂ j, hc₁ j]
  have hπ₀ : ∀ s, 0 ≤ π s := by rintro (_ | _); exacts [hρ', hρ.1]
  have hπ₁ : ∀ s, π s ≤ 1 := by
    rintro (_ | _)
    · simp only [π]; simpa using hρ.1
    · exact hρ.2
  have hg0 : ∀ s i, 0 ≤ g s i := fun s i => hg₀ _ _
  have hg1 : ∀ s i, g s i ≤ 1 := fun s i => hg₁ _ _
  have hA : ∀ s, ∑ i : Fin r, g s i * x s i * d (l s i) = 2 * val s := by
    intro s
    rw [Fin.sum_univ_eq_sum_range (fun i => g s i * x s i * d (l s i)) r]
    rcases s with _ | _
    · exact hA₂
    · exact hA₁
  have hQ : ∀ s, ∑ i : Fin r, g s i * x s i * cum (x s) i = val s := by
    intro s
    rw [Fin.sum_univ_eq_sum_range (fun i => g s i * x s i * cum (x s) i) r]
    rcases s with _ | _
    · exact hQ₂
    · exact hQ₁
  have hVs : V = ∑ s, π s * val s := by rw [Fintype.sum_bool, hV]; simp [π, val]
  have hxs : ∀ s, ∑ i : Fin r, x s i ≤ 1 := by
    intro s
    rw [Fin.sum_univ_eq_sum_range (fun i => x s i) r]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      exact hxc s t
  let D : (s : Bool) × Fin r → ℝ := fun c =>
    tail (fun j : Fin r => g c.1 j) (fun j => x c.1 j) c.2
  have hD₀ : ∀ c, 0 ≤ D c := fun c => tail_nonneg (fun j => hg0 _ _) (fun j => hx _ _) _
  have hD₁ : ∀ c, D c ≤ 1 := by
    intro c
    refine le_trans ?_ (hxs c.1)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => mul_nonneg (hg0 _ _) (hx _ _)) (Finset.sum_le_sum fun j _ => ?_)
    exact mul_le_of_le_one_left (hx _ _) (hg1 _ _)
  have hxD : ∀ s, ∑ i : Fin r, x s i * D ⟨s, i⟩ = val s := by
    intro s
    show ∑ i : Fin r, x s i * tail (fun j : Fin r => g s j) (fun j => x s j) i = val s
    rw [sum_tail, ← hQ s]
    exact Finset.sum_congr rfl fun j _ => by rw [sum_fin_le]
  -- group sizes
  let k : (s : Bool) × Fin r → ℕ := fun c => ⌈σ * (π c.1 * D c) + κ⌉₊
  have hk₁ : ∀ c, σ * (π c.1 * D c) + κ ≤ k c := fun c => Nat.le_ceil _
  have hπD : ∀ c, 0 ≤ π c.1 * D c := fun c => mul_nonneg (hπ₀ _) (hD₀ _)
  have hk₂ : ∀ c, (k c : ℝ) ≤ σ * (π c.1 * D c) + κ + 1 := fun c =>
    (Nat.ceil_lt_add_one (by have := mul_nonneg hσ.le (hπD c); linarith)).le
  have hkpos : ∀ c, 0 < k c := fun c => by
    have h₄ := mul_nonneg hσ.le (hπD c)
    have : (0:ℝ) < k c := by linarith [hk₁ c]
    exact_mod_cast this
  have hksum : ∑ c, (k c : ℝ) ≤ 2 * r * (σ + κ + 1) := by
    calc ∑ c, (k c : ℝ) ≤ ∑ _c : (s : Bool) × Fin r, (σ + κ + 1) := by
          refine Finset.sum_le_sum fun c _ => (hk₂ c).trans ?_
          have := mul_le_mul_of_nonneg_left (mul_le_one₀ (hπ₁ c.1) (hD₀ c) (hD₁ c)) hσ.le
          linarith
      _ = 2 * r * (σ + κ + 1) := by simp [Fintype.card_sigma]; ring
  have hkm : ∑ c, k c ≤ m := by
    have h₄ : (0:ℝ) ≤ (K:ℝ) + r + 1 := by positivity
    have : ((∑ c, k c : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨F, hF⟩ := Nat.exists_eq_add_of_le hkm
  have hFR : (m:ℝ) = ∑ c, (k c : ℝ) + F := by rw [hF]; push_cast; ring
  have hFge : (m:ℝ) - 2 * r * (σ + κ + 1) ≤ F := by linarith
  have hKF : K + r + 1 ≤ F := by
    have : ((K + r + 1 : ℕ) : ℝ) ≤ F := by push_cast; linarith
    exact_mod_cast this
  have hFm : F ≤ m := by omega
  -- weights
  let b : (s : Bool) × Fin r → ℝ := fun c => blend (α (l c.1 c.2)) ρ
  have hb : ∀ c, 1 ≤ b c := fun c => one_le_blend (h.ratio_pos _) (h.ratio_le _) hρ.1
  have hb₀ : ∀ c, 0 < b c := fun c => one_pos.trans_le (hb c)
  let e : (s : Bool) × Fin r → ℝ := fun c => 1 / a₀ (l c.1 c.2) (c.2 + off c.1 + 1)
  let ω : (s : Bool) × Fin r → ℝ := fun c => x c.1 c.2 / b c
  have hωe : ∀ c, ω c * e c = g c.1 c.2 * x c.1 c.2 := fun c => by
    simp only [ω, e, g, mixCap, b]; ring
  have hω₀ : ∀ c, 0 ≤ ω c := fun c => div_nonneg (hx _ _) (hb₀ c).le
  have he₀ : ∀ c, 0 ≤ e c := fun c => one_div_nonneg.mpr (h.scales.pos _ (Nat.succ_pos _)).le
  let len : (s : Bool) × Fin r → Bool → ℕ := fun _ s => if s then K else 1
  let ht : (s : Bool) × Fin r → Bool → ℝ := fun c s => 1 / a₀ (l c.1 c.2) (if s then K else 1)
  have hlen₁ : ∀ (s : Bool), 1 ≤ (if s then K else 1) := by rintro (_ | _); exacts [le_rfl, hK]
  -- total weight of the groups
  have hT : ∑ c, k c * x c.1 c.2 ≤ σ * V + 2 * (κ + 1) := by
    have h₄ : ∑ c : (s : Bool) × Fin r, (k c : ℝ) * x c.1 c.2 ≤
        ∑ c : (s : Bool) × Fin r, (σ * (π c.1 * (x c.1 c.2 * D c)) + (κ + 1) * x c.1 c.2) := by
      refine Finset.sum_le_sum fun c _ => ?_
      have := mul_le_mul_of_nonneg_right (hk₂ c) (hx c.1 c.2)
      linarith
    refine h₄.trans ?_
    rw [Fintype.sum_sigma]
    have h₅ : ∀ s : Bool, ∑ i : Fin r, (σ * (π s * (x s i * D ⟨s, i⟩)) + (κ + 1) * x s i) ≤
        σ * (π s * val s) + (κ + 1) := by
      intro s
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hxD s]
      have := mul_le_mul_of_nonneg_left (hxs s) (by linarith : 0 ≤ κ + 1)
      linarith
    refine (Finset.sum_le_sum fun s _ => h₅ s).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hVs]
    simp; ring
  have hT₀ : 0 ≤ ∑ c, k c * x c.1 c.2 :=
    Finset.sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (hx _ _)
  have hm' : σ * (σ * V) = m := by rw [← hσV]; ring
  have hreward : ∑ c : (s : Bool) × Fin r, ω c * (d (l c.1 c.2) * (π c.1 * e c)) = 2 * V := by
    have h₄ : ∀ c : (s : Bool) × Fin r, ω c * (d (l c.1 c.2) * (π c.1 * e c)) =
        π c.1 * (g c.1 c.2 * x c.1 c.2 * d (l c.1 c.2)) := fun c => by
      rw [← hωe c]; ring
    rw [Finset.sum_congr rfl fun c _ => h₄ c, Fintype.sum_sigma]
    simp only [← Finset.mul_sum, hA]
    rw [hVs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hε' : 0 < 1 + ε := by linarith
  -- the two column bounds
  have hKa : ∀ l', a₀ l' K = α l' * K := fun l' => (div_mul_cancel₀ _ hKR.ne').symm
  have hb' : ∀ c : (s : Bool) × Fin r, ρ * (ω c * (1 / a₀ (l c.1 c.2) K)) ≤ x c.1 c.2 / K := by
    intro c
    have hα := h.ratio_pos (l c.1 c.2)
    have h₄ : ρ ≤ α (l c.1 c.2) * b c := by
      rw [blend_mul hα]; linarith [mul_nonneg hα.le hρ']
    have h₅ : ρ * (ω c * (1 / a₀ (l c.1 c.2) K)) =
        x c.1 c.2 / K * (ρ / (α (l c.1 c.2) * b c)) := by
      rw [hKa]
      have := (hb₀ c).ne'
      have := hα.ne'
      simp only [ω]
      field_simp
    rw [h₅]
    exact mul_le_of_le_one_right (div_nonneg (hx _ _) hKR.le)
      (div_le_one_of_le₀ h₄ (mul_pos hα (hb₀ c)).le)
  have hcolumn : ∀ c₀ : (s : Bool) × Fin r, π c₀.1 * (D c₀ +
      ∑ c, k c * (ω c * if (c₀.2 : ℕ) + off c₀.1 < len c c₀.1 then ht c c₀.1 else 0)) ≤
        (1 + ε) / σ * k c₀ := by
    intro c₀
    have hB : 1 / σ * k c₀ ≤ (1 + ε) / σ * k c₀ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hσ.le) (Nat.cast_nonneg _)
    refine le_trans ?_ hB
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hσ]
    have hk := hk₁ c₀
    obtain ⟨s, i⟩ := c₀
    rcases s with _ | _
    · have h₄ : ∑ c : (s : Bool) × Fin r, (k c : ℝ) *
          (ω c * if (i : ℕ) + off false < len c false then ht c false else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [off, len]
      simp only at hk ⊢
      rw [h₄, add_zero]
      linarith
    · have h₄ : ρ * ∑ c : (s : Bool) × Fin r, (k c : ℝ) *
          (ω c * if (i : ℕ) + off true < len c true then ht c true else 0) ≤
            (∑ c, k c * x c.1 c.2) / K := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun c _ => ?_
        have h₅ : ω c * (if (i : ℕ) + off true < len c true then ht c true else 0) ≤
            ω c * (1 / a₀ (l c.1 c.2) K) := by
          refine mul_le_mul_of_nonneg_left ?_ (hω₀ c)
          have h₆ : (0:ℝ) ≤ 1 / a₀ (l c.1 c.2) K := one_div_nonneg.mpr (h.scales.pos _ hK).le
          split_ifs
          · exact le_rfl
          · exact h₆
        have h₆ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₅ hρ.1).trans (hb' c))
          (Nat.cast_nonneg (α := ℝ) (k c))
        refine le_trans (le_of_eq ?_) (h₆.trans (le_of_eq ?_)) <;> ring
      have h₅ : (∑ c, k c * x c.1 c.2) / K * σ ≤ κ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hKR]
        have := mul_le_mul_of_nonneg_right hT hσ.le
        linarith
      have h₆ := mul_le_mul_of_nonneg_right h₄ hσ.le
      have h₇ : π true = ρ := rfl
      simp only [h₇] at hk ⊢
      linarith
  have htotal : ∑ c : (s : Bool) × Fin r, ω c * (π c.1 * (e c * (((c.2 : ℕ) + off c.1 : ℕ) + 1)) +
      k c * ∑ s, π s * (ht c s * len c s)) ≤ (1 + ε) / σ * F := by
    have h₄ : ∀ c : (s : Bool) × Fin r, ω c * (π c.1 * (e c * (((c.2 : ℕ) + off c.1 : ℕ) + 1)) +
        k c * ∑ s, π s * (ht c s * len c s)) ≤ π c.1 * (x c.1 c.2 * (r + 1)) + k c * x c.1 c.2 := by
      intro c
      have h₅ : ∑ s, π s * (ht c s * len c s) = b c := by
        rw [Fintype.sum_bool]
        simp only [π, ht, len, if_true, Bool.false_eq_true, if_false, b, blend, hKa,
          h.scales.one, Nat.cast_one]
        have := (h.ratio_pos (l c.1 c.2)).ne'
        field_simp
        ring
      have h₆ : ω c * b c = x c.1 c.2 := div_mul_cancel₀ _ (hb₀ c).ne'
      have h₇ : (((c.2 : ℕ) + off c.1 : ℕ) : ℝ) + 1 ≤ r + 1 := by
        have h₈ := c.2.isLt
        have h₉ : off c.1 ≤ 1 := by rcases c.1 with _ | _ <;> simp [off]
        have : ((c.2 : ℕ) + off c.1 : ℕ) ≤ r := by omega
        have : ((((c.2 : ℕ) + off c.1 : ℕ)) : ℝ) ≤ r := by exact_mod_cast this
        linarith
      rw [h₅, mul_add]
      refine add_le_add ?_ (le_of_eq (by rw [← h₆]; ring))
      have h₈ : ω c * (π c.1 * (e c * (((c.2 : ℕ) + off c.1 : ℕ) + 1))) =
          π c.1 * (g c.1 c.2 * x c.1 c.2 * (((c.2 : ℕ) + off c.1 : ℕ) + 1)) := by
        rw [← hωe c]; ring
      rw [h₈]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_of_le_one_left (hx _ _) (hg1 _ _)) h₇
        (by positivity) (hx _ _)) (hπ₀ _)
    refine (Finset.sum_le_sum fun c _ => h₄ c).trans ?_
    rw [Finset.sum_add_distrib]
    have h₅ : ∑ c : (s : Bool) × Fin r, π c.1 * (x c.1 c.2 * ((r:ℝ) + 1)) ≤ r + 1 := by
      rw [Fintype.sum_sigma]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      have h₆ : ∀ s : Bool, π s * ((∑ i : Fin r, x s i) * ((r:ℝ) + 1)) ≤ π s * (r + 1) := fun s =>
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) (hxs s)) (hπ₀ s)
      refine (Finset.sum_le_sum fun s _ => h₆ s).trans (le_of_eq ?_)
      rw [Fintype.sum_bool]
      simp [π]; ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
    have h₆ := mul_le_mul_of_nonneg_right hT hσ.le
    have h₇ := mul_le_mul_of_nonneg_right h₅ hσ.le
    have h₈ := mul_le_mul_of_nonneg_left hFge hε'.le
    linarith
  obtain ⟨n, hn, P, hP⟩ := typed_groups (m := m) (S := Bool) (r := fun _ => r)
    (pos := fun s i => i + off s) (k := k) (F := F) (n := fun s => if s then c else M - c)
    hF.symm (by omega) hkpos (by rw [Fintype.sum_bool]; simp; omega) (π := π)
    (by
      have h₄ : ∑ s : Bool, (((if s then c else M - c : ℕ)) : ℝ) = M := by
        rw [Fintype.sum_bool]; simp [Nat.cast_sub hcM]
      rw [h₄]
      rintro (_ | _)
      · simp only [π, Bool.false_eq_true, if_false, Nat.cast_sub hcM, hρe, sub_mul, one_mul,
          div_mul_cancel₀ _ hMR.ne']
      · simp only [π, if_true, hρe, div_mul_cancel₀ _ hMR.ne'])
    (fun s i j hij => by simp only [add_lt_add_iff_right]; exact hij)
    (fun s i => by
      have := i.isLt
      have : off s ≤ 1 := by rcases s with _ | _ <;> simp [off]
      show (i:ℕ) + off s < F
      omega)
    (D := fun c => (N (l c.1 c.2)).flatDomain) (e := e) (d := fun c => d (l c.1 c.2)) (ω := ω)
    (len := len) (h := ht) he₀ (fun c => (hd₀ _).le) hω₀
    (fun c s => one_div_nonneg.mpr (h.scales.pos _ (hlen₁ s)).le)
    (fun c s => by rcases s with _ | _ <;> simp [len] <;> omega)
    (fun c => (N _).flatDomain_flat (Nat.succ_pos _) (by
      have h₄ : (c.2 : ℕ) < r := c.2.isLt
      have : off c.1 ≤ 1 := by rcases c.1 with _ | _ <;> simp [off]
      show (c.2:ℕ) + off c.1 + 1 < m
      omega))
    (fun c s => (N _).flatDomain_flat (hlen₁ s) (by
      rcases s with _ | _
      · show 1 < m; omega
      · show K < m; omega))
    (B := (1 + ε) / σ) (div_pos hε' hσ)
    (fun c₀ => by
      have h₄ : ∑ j with c₀.2 ≤ j, ω ⟨c₀.1, j⟩ * e ⟨c₀.1, j⟩ = D c₀ :=
        Finset.sum_congr rfl fun j _ => hωe ⟨c₀.1, j⟩
      rw [h₄]
      exact hcolumn c₀)
    htotal
    (by rw [hreward]; linarith)
  obtain ⟨c₀, u, hu, y, h₄, h₅⟩ := hP (f n P) (hf n P)
  have h₆ := hC (l c₀.1 c₀.2) n hn P u hu y
  have hdp := hd₀ (l c₀.1 c₀.2)
  have h₇ : 0 < expected (f n P) u := by
    have h0 := expected_nonneg hu (hf n P).1
    refine h0.lt_of_ne fun h8 => ?_
    rw [← h8, mul_zero] at h₆
    linarith
  rw [hreward] at h₄
  have h₈ : 2 * V / ((1 + ε) / σ) * expected (f n P) u ≤ C * expected (f n P) u := by
    refine h₄.trans ((mul_le_mul_of_nonneg_left h₆ hdp.le).trans (le_of_eq ?_))
    field_simp
  have h₉ := le_of_mul_le_mul_right h₈ h₇
  refine le_trans (le_of_eq ?_) h₉
  field_simp

end Voting

#print axioms Voting.norm_lower
