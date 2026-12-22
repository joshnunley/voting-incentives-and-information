import CoverLeaf

/-! # Soundness of the cover -/

noncomputable section
namespace Three.Cert
open Dec Three.Bellman Three.Cover

variable {v l r : ℝ} {i j : Bool}

/-- The real point lies between two integer coordinates. -/
def In (a b : ℤ) (x : ℝ) : Prop := (a:ℝ) ≤ x * 10000000000 ∧ x * 10000000000 ≤ b

theorem lin_exists {a b : ℤ} {x : ℝ} (h : In a b x) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ lin a b s = x := by
  obtain ⟨h₁, h₂⟩ := h
  rcases (h₁.trans h₂).eq_or_lt with hab | hab
  · exact ⟨0, le_rfl, zero_le_one, by unfold lin; linarith⟩
  · have hd := sub_pos.mpr hab
    refine ⟨(x * 10000000000 - a) / (b - a), div_nonneg (by linarith) hd.le,
      (div_le_one hd).mpr (by linarith), ?_⟩
    unfold lin; field_simp; ring

theorem lin_re (a b : ℤ) (s : ℝ) : lin a b s = re a + s * (re b - re a) := by unfold lin re; ring

theorem lin_zero (a b : ℤ) : re a + 0 * (re b - re a) = re a := by ring
theorem lin_one (a b : ℤ) : re a + 1 * (re b - re a) = re b := by ring

theorem rise_sound {v v' V V' : ℤ} (h : rise v v' V V' = true) :
    0 ≤ re v' - re v ∧ |re V' - re V| ≤ 2.51 * (re v' - re v) := by
  have h' : V ≤ V' ∧ 100 * (V' - V) ≤ 251 * (v' - v) := by
    unfold rise at h
    simp only [Bool.and_eq_true, le_iff] at h
    exact h
  have h₁ : (V:ℝ) ≤ V' := by exact_mod_cast h'.1
  have h₂ : (100:ℝ) * (V' - V) ≤ 251 * (v' - v) := by exact_mod_cast h'.2
  unfold re
  rw [abs_of_nonneg (by linarith)]
  constructor <;> linarith

/-- The box of ballot data for a cell and fixed shares. -/
theorem box {d : Bool} {v v' l l' r r' : ℤ} {τ ζ : ℝ} (hd : (d = true ∧ τ = 0 ∧ ζ = 1) ∨
      (d = false ∧ 0 ≤ τ ∧ τ ≤ 1 ∧ ζ = 0))
    (hv : -40000000000 ≤ v ∧ v' ≤ 40000000000) (hl : -40000000000 ≤ l ∧ l' ≤ 40000000000)
    (hr : -40000000000 ≤ r ∧ r' ≤ 40000000000)
    (h : leaf i j d v v' l l' r r' (resp v) (resp v') (resp l) (resp l') (resp r) (resp r') = true)
    {e : ℝ} (he : insideRange e) :
    Box e (re v' - re v) (re l' - re l) (re r' - re r) (fun x y z => fam (bit i) (bit j) τ ζ
      (re v + x * (re v' - re v)) (re l + y * (re l' - re l)) (re r + z * (re r' - re r))
      (re (resp v) + x * (re (resp v') - re (resp v))) (re (resp l) + y * (re (resp l') - re (resp l)))
      (re (resp r) + z * (re (resp r') - re (resp r)))) := by
  have hs : Share (bit i) (bit j) τ ζ := by
    refine ⟨bit_or i, bit_or j, ?_, ?_, ?_⟩ <;>
      rcases hd with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂, h₃⟩ <;> linarith
  simp only [leaf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, h₁⟩, h₂⟩, h₃⟩ := h
  obtain ⟨a₀, a₁⟩ := rise_sound h₁
  obtain ⟨b₀, b₁⟩ := rise_sound h₂
  obtain ⟨c₀, c₁⟩ := rise_sound h₃
  have size : ∀ n m : ℤ, -40000000000 ≤ n → m ≤ 40000000000 → 0 ≤ re m - re n →
      |re n| ≤ 4 ∧ |re m| ≤ 4 := by
    intro n m hn hm hnm
    have hn' : (-40000000000 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (m:ℝ) ≤ 40000000000 := by exact_mod_cast hm
    unfold re at hnm ⊢
    rw [abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨v₁, v₂⟩ := size v v' hv.1 hv.2 a₀
  obtain ⟨l₁, l₂⟩ := size l l' hl.1 hl.2 b₀
  obtain ⟨r₁, r₂⟩ := size r r' hr.1 hr.2 c₀
  have test : ∀ v₀ l₀ r₀ V L R : ℤ, |re v₀| ≤ 4 → |re l₀| ≤ 4 → |re r₀| ≤ 4 →
      (bif d then diag i j else edge i j) (level (sb v' v) (sb l' l) (sb r' r)) v₀ l₀ r₀ V L R = true →
      pad (re v' - re v) (re l' - re l) (re r' - re r) ≤
        phi e (fam (bit i) (bit j) τ ζ (re v₀) (re l₀) (re r₀) (re V) (re L) (re R)) := by
    intro v₀ l₀ r₀ V L R hv₀ hl₀ hr₀ ht
    obtain ⟨s₁, s₂, s₃, s₄⟩ := fam_size (V := re V) (L := re L) (R := re R) hs hv₀ hl₀ hr₀
    refine le_trans ?_ (phi_param he s₁ s₂ s₃ s₄)
    have hT : ((level (sb v' v) (sb l' l) (sb r' r) : ℤ) : ℝ) / 24000000000000000000000000000000 =
        1.1 / 10 ^ 6 + 5 * ((re v' - re v) ^ 2 + (re l' - re l) ^ 2 + (re r' - re r) ^ 2) := by
      simp only [level, sb_eq, Int.mul_def, Int.add_def, Int.ofNat_eq_natCast, re]
      push_cast; ring
    have ht' : ((level (sb v' v) (sb l' l) (sb r' r) : ℤ) : ℝ) / 24000000000000000000000000000000 ≤
        phi eR (fam (bit i) (bit j) τ ζ (re v₀) (re l₀) (re r₀) (re V) (re L) (re R)) := by
      rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, k₁, k₂, rfl⟩
      · exact diag_sound ht
      · exact edge_sound ht k₁ k₂
    rw [hT] at ht'
    unfold pad; linarith
  simp only [corners, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨t₁, t₂⟩, t₃⟩, t₄⟩, t₅⟩, t₆⟩, t₇⟩, t₈⟩ := hc
  refine ⟨fun y z => axis_v hs a₀ a₁, fun x z => axis_l hs b₀ b₁, fun x y => axis_r hs c₀ c₁, ?_⟩
  rintro x y z (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> simp only [lin_zero, lin_one]
  · exact test _ _ _ _ _ _ v₁ l₁ r₁ t₁
  · exact test _ _ _ _ _ _ v₁ l₁ r₂ t₅
  · exact test _ _ _ _ _ _ v₁ l₂ r₁ t₃
  · exact test _ _ _ _ _ _ v₁ l₂ r₂ t₇
  · exact test _ _ _ _ _ _ v₂ l₁ r₁ t₂
  · exact test _ _ _ _ _ _ v₂ l₁ r₂ t₆
  · exact test _ _ _ _ _ _ v₂ l₂ r₁ t₄
  · exact test _ _ _ _ _ _ v₂ l₂ r₂ t₈

/-- An interval with the chord bound that lies in the ballot range. -/
structure Good (a b : ℤ) : Prop where
  seg : Seg a b
  lo : -40000000000 ≤ a
  hi : b ≤ 40000000000

theorem Good.chord {a b : ℤ} (h : Good a b) (hab : 0 ≤ re b - re a) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1) {x : ℝ} (hx : lin a b s = x) :
    Three.Bellman.chord P x (re b - re a) (re (resp a) + s * (re (resp b) - re (resp a))) := by
  have hab' : a ≤ b := by
    unfold re at hab
    have : (a:ℝ) ≤ b := by linarith
    exact_mod_cast this
  have := h.seg a b le_rfl hab' le_rfl s hs hs'
  rw [hx, lin_re] at this
  unfold Three.Bellman.chord
  refine this.trans (le_of_eq ?_)
  unfold re; ring

/-- A cell that passes the corner tests gives the box condition at each of its points. -/
theorem leaf_regular {d : Bool} {v₀ v₁ l₀ l₁ r₀ r₁ : ℤ} {τ ζ : ℝ}
    (hd : (d = true ∧ τ = 0 ∧ ζ = 1) ∨ (d = false ∧ 0 ≤ τ ∧ τ ≤ 1 ∧ ζ = 0))
    (gv : Good v₀ v₁) (gl : Good l₀ l₁) (gr : Good r₀ r₁)
    (h : leaf i j d v₀ v₁ l₀ l₁ r₀ r₁ (resp v₀) (resp v₁) (resp l₀) (resp l₁) (resp r₀) (resp r₁) = true)
    (hv : In v₀ v₁ v) (hl : In l₀ l₁ l) (hr : In r₀ r₁ r) {e : ℝ} (he : insideRange e) :
    Regular P e v l r (low' (bit i) l r + τ * (high' (bit j) v r - low' (bit i) l r))
      (ζ * (high' (bit j) v r - low' (bit i) l r)) := by
  have hb := box hd ⟨gv.lo, gv.hi⟩ ⟨gl.lo, gl.hi⟩ ⟨gr.lo, gr.hi⟩ h he
  simp only [leaf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩ := h
  obtain ⟨x, x₀, x₁, hx⟩ := lin_exists hv
  obtain ⟨y, y₀, y₁, hy⟩ := lin_exists hl
  obtain ⟨z, z₀, z₁, hz⟩ := lin_exists hr
  refine ⟨_, _, _, _, x, y, z, hb, ⟨x₀, x₁⟩, ⟨y₀, y₁⟩, ⟨z₀, z₁⟩, _, _, _, ?_,
    gv.chord (rise_sound h₁).1 x₀ x₁ hx, gl.chord (rise_sound h₂).1 y₀ y₁ hy,
    gr.chord (rise_sound h₃).1 z₀ z₁ hz⟩
  simp only [fam]
  rw [← lin_re v₀ v₁ x, ← lin_re l₀ l₁ y, ← lin_re r₀ r₁ z, hx, hy, hz]

/-! ### Empty boxes and charts -/

/-- The case of the two ends of the segment of masses. -/
structure Case (i j : Bool) (v l r : ℝ) : Prop where
  order : v ≤ l
  first : bif i then r ≤ l else l ≤ r
  second : bif j then 0 ≤ v + r else v + r ≤ 0
  left : l - r ≤ 4 + v
  right : l - r ≤ 4 - r

theorem void_sound {v₀ v₁ l₀ l₁ r₀ r₁ : ℤ} (h : void i j v₀ v₁ l₀ l₁ r₀ r₁ = true)
    (hv : In v₀ v₁ v) (hl : In l₀ l₁ l) (hr : In r₀ r₁ r) (hc : Case i j v l r) : False := by
  obtain ⟨hv, hv'⟩ := hv
  obtain ⟨hl, hl'⟩ := hl
  obtain ⟨hr, hr'⟩ := hr
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := hc
  have nle : ∀ {a b : ℤ}, (!le a b) = true → (b:ℝ) < a := by
    intro a b h
    rw [Bool.not_eq_true', ← Bool.not_eq_true, le_iff, not_le] at h
    exact_mod_cast h
  simp only [void, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · have := nle h; linarith
  · cases i
    · have := nle h; simp only [cond_false] at c₂; linarith
    · have := nle h; simp only [cond_true] at c₂; linarith
  · cases j
    · simp only [cond_false, Bool.and_eq_true] at h c₃
      have h₁ := nle h.2
      change ((0:ℤ):ℝ) < ((v₀ + r₀ : ℤ) : ℝ) at h₁
      push_cast at h₁; linarith
    · simp only [cond_true] at h c₃
      rw [Bool.not_eq_true', ← Bool.not_eq_true, nng_iff, not_le] at h
      have h₁ : ((v₁ + r₁ : ℤ) : ℝ) < 0 := by exact_mod_cast h
      push_cast at h₁; linarith
  · have h₁ := nle h
    change ((40000000000 + v₁ : ℤ):ℝ) < ((l₀ - r₁ : ℤ) : ℝ) at h₁
    push_cast at h₁; linarith
  · have h₁ := nle h
    change ((40000000000 - r₀ : ℤ):ℝ) < ((l₀ - r₁ : ℤ) : ℝ) at h₁
    push_cast at h₁; linarith

/-- The regions with separate proofs. -/
def Region' (i d : Bool) (v l r : ℝ) : Prop :=
  bif d then |v| ≤ 0.004 ∧ |l| ≤ 0.004 ∧ |r| ≤ 0.004 else
    (Band 0 0.18 v ∧ Band 0.65 0.8 l ∧ Band 0.84 1.2 r) ∨
      (Diagonal v l r ∧ (i = true ∨ Guard P v l r))

theorem Good.top {a b : ℤ} (h : Good a b) (hab : a ≤ b) : proxy P (re b) ≤ re (resp b) + 1 / 10 ^ 8 := by
  have := (abs_le.mp (h.seg b b hab le_rfl le_rfl 0 le_rfl zero_le_one)).1
  have e₁ : lin (resp b) (resp b) 0 = re (resp b) := by unfold lin re; ring
  have e₂ : lin b b 0 = re b := by unfold lin re; ring
  rw [e₁, e₂] at this
  norm_num at this ⊢; linarith

theorem chart_sound {d : Bool} {v₀ v₁ l₀ l₁ r₀ r₁ : ℤ} (gv : Good v₀ v₁) (gr : Good r₀ r₁)
    (h : chart i d v₀ v₁ l₀ l₁ r₀ r₁ (resp v₁) (resp r₁) = true)
    (hv : In v₀ v₁ v) (hl : In l₀ l₁ l) (hr : In r₀ r₁ r) : Region' i d v l r := by
  have hvv : v₀ ≤ v₁ := by exact_mod_cast hv.1.trans hv.2
  have hrr : r₀ ≤ r₁ := by exact_mod_cast hr.1.trans hr.2
  have tv := gv.top hvv
  have tr := gr.top hrr
  obtain ⟨hv, hv'⟩ := hv
  obtain ⟨hl, hl'⟩ := hl
  obtain ⟨hr, hr'⟩ := hr
  have le' : ∀ {a b : ℤ}, le a b = true → (a:ℝ) ≤ b := fun h => by exact_mod_cast (le_iff _ _).mp h
  have nn' : ∀ {a : ℤ}, nng a = true → (0:ℝ) ≤ a := fun h => by exact_mod_cast (nng_iff _).mp h
  cases d
  · simp only [chart, cond_false, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Region', cond_false]
    rcases h with ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ | ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
    · have k₁ := nn' h₁
      have k₂ := le' h₂
      have k₃ := le' h₃
      have k₄ := le' h₄
      have k₅ := le' h₅
      have k₆ := le' h₆
      norm_num at k₂ k₃ k₄ k₅ k₆
      left
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith
    · right
      have k₁ := le' h₁
      have k₂ := le' h₂
      have k₃ := le' h₃
      have k₄ := le' h₄
      norm_num at k₁ k₂ k₃ k₄
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · rcases h₅ with ⟨h₅, h₇⟩ | ⟨⟨⟨h₅, h₇⟩, h₈⟩, h₉⟩
        · have k₅ := nn' h₅
          have k₇ := le' h₇
          change (0:ℝ) ≤ ((v₀ + 11000000000 : ℤ) : ℝ) at k₅
          change (v₁:ℝ) ≤ ((0:ℤ):ℝ) at k₇
          push_cast at k₅ k₇
          left; constructor <;> norm_num <;> linarith
        · have k₅ := nn' h₅
          have k₇ := le' h₇
          have k₈ := le' h₈
          have k₉ := le' h₉
          norm_num at k₇ k₈ k₉
          right
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [Three.left, Three.right] <;> linarith
      · rcases h₆ with h₆ | h₆
        · exact Or.inl h₆
        right
        have k₆ := (le_iff _ _).mp h₆
        refine ⟨re v₁, re r₁, re (resp v₁), re (resp r₁), if v₁ ≤ 0 then 0.5 else 0.51,
          if 9030000000 ≤ l₀ then 1.42 else 2.45, ?_, ?_, tv, tr, ?_, ?_, ?_⟩
        · unfold re; linarith
        · unfold re; linarith
        · split_ifs with hc
          · left; refine ⟨rfl, ?_⟩
            have : (v₁:ℝ) ≤ 0 := by exact_mod_cast hc
            unfold re; linarith
          · right; refine ⟨rfl, ?_⟩
            have : (0:ℝ) ≤ v₁ := by exact_mod_cast (not_le.mp hc).le
            unfold re; positivity
        · split_ifs with hc
          · right; refine ⟨rfl, ?_⟩
            have : (9030000000:ℝ) ≤ l₀ := by exact_mod_cast hc
            norm_num; linarith
          · left; rfl
        · have e₁ : (bif le v₁ (Int.ofNat 0) then Int.ofNat 50 else Int.ofNat 51 : ℤ) =
              if v₁ ≤ 0 then 50 else 51 := by
            by_cases hc : v₁ ≤ 0
            · rw [if_pos hc, (le_iff v₁ (Int.ofNat 0)).mpr hc]; rfl
            · rw [if_neg hc, not_le_of (b := Int.ofNat 0) (not_le.mp hc)]; rfl
          have e₂ : (bif le (Int.ofNat 9030000000) l₀ then Int.ofNat 284 else Int.ofNat 490 : ℤ) =
              if 9030000000 ≤ l₀ then 284 else 490 := by
            by_cases hc : 9030000000 ≤ l₀
            · rw [if_pos hc, (le_iff (Int.ofNat 9030000000) l₀).mpr hc]; rfl
            · rw [if_neg hc, not_le_of (a := Int.ofNat 9030000000) (not_le.mp hc)]; rfl
          rw [e₁, e₂] at k₆
          have k₇ : (((if v₁ ≤ 0 then 50 else 51 : ℤ) * v₁ + 100 * (resp v₁ + resp r₁) +
              (if 9030000000 ≤ l₀ then 284 else 490 : ℤ) * r₁ : ℤ) : ℝ) ≤ ((4999900000000 : ℤ) : ℝ) :=
            Int.cast_le.mpr k₆
          split_ifs at k₇ ⊢ <;> push_cast at k₇ <;> unfold re <;> linarith
  · simp only [chart, cond_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
    have k₁ := le' h₁
    have k₂ := le' h₂
    have k₃ := le' h₃
    have k₄ := le' h₄
    have k₅ := le' h₅
    have k₆ := le' h₆
    change ((0:ℤ):ℝ) ≤ ((v₀ + 40000000 : ℤ) : ℝ) at k₁
    change ((0:ℤ):ℝ) ≤ ((l₀ + 40000000 : ℤ) : ℝ) at k₃
    change ((0:ℤ):ℝ) ≤ ((r₀ + 40000000 : ℤ) : ℝ) at k₅
    push_cast at k₁ k₃ k₅
    norm_num at k₂ k₄ k₆
    simp only [Region', cond_true]
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith

/-! ### Bisection -/

/-- What the cover shows at a point: a region with its own proof, or the box condition for all
masses in question. -/
def Goal (i j d : Bool) (v l r : ℝ) : Prop :=
  Region' i d v l r ∨ ∀ e, insideRange e → ∀ τ ζ : ℝ,
    ((d = true ∧ τ = 0 ∧ ζ = 1) ∨ (d = false ∧ 0 ≤ τ ∧ τ ≤ 1 ∧ ζ = 0)) →
      Regular P e v l r (low' (bit i) l r + τ * (high' (bit j) v r - low' (bit i) l r))
        (ζ * (high' (bit j) v r - low' (bit i) l r))

theorem Good.halves {a b : ℤ} (h : Good a b) (hab : a ≤ b) : Good a (mid a b) ∧ Good (mid a b) b := by
  have e : mid a b = (a + b) / 2 := rfl
  have h₁ : a ≤ mid a b := by rw [e]; omega
  have h₂ : mid a b ≤ b := by rw [e]; omega
  exact ⟨⟨h.seg.sub le_rfl h₂, h.lo, h₂.trans h.hi⟩, ⟨h.seg.sub h₁ le_rfl, h.lo.trans h₁, h.hi⟩⟩

theorem In.halves {a b : ℤ} {x : ℝ} (h : In a b x) (m : ℤ) : In a m x ∨ In m b x :=
  (le_total (x * 10000000000) m).imp (fun hm => ⟨h.1, hm⟩) fun hm => ⟨hm, h.2⟩

theorem In.le {a b : ℤ} {x : ℝ} (h : In a b x) : a ≤ b := by exact_mod_cast h.1.trans h.2

theorem cover_sound {d : Bool} (n : ℕ) {v₀ v₁ l₀ l₁ r₀ r₁ : ℤ}
    (gv : Good v₀ v₁) (gl : Good l₀ l₁) (gr : Good r₀ r₁)
    (h : cover i j d n v₀ v₁ l₀ l₁ r₀ r₁ (resp v₀) (resp v₁) (resp l₀) (resp l₁) (resp r₀)
      (resp r₁) = true)
    (hv : In v₀ v₁ v) (hl : In l₀ l₁ l) (hr : In r₀ r₁ r) (hc : Case i j v l r) : Goal i j d v l r := by
  induction n generalizing v₀ v₁ l₀ l₁ r₀ r₁ with
  | zero => exact absurd h (by simp [cover])
  | succ n ih =>
    have h' : (void i j v₀ v₁ l₀ l₁ r₀ r₁ || (chart i d v₀ v₁ l₀ l₁ r₀ r₁ (resp v₁) (resp r₁) ||
      (leaf i j d v₀ v₁ l₀ l₁ r₀ r₁ (resp v₀) (resp v₁) (resp l₀) (resp l₁) (resp r₀) (resp r₁) ||
        bif le (sb v₁ v₀) (sb r₁ r₀) && le (sb l₁ l₀) (sb r₁ r₀) then
          cover i j d n v₀ v₁ l₀ l₁ r₀ (mid r₀ r₁) (resp v₀) (resp v₁) (resp l₀) (resp l₁) (resp r₀)
            (resp (mid r₀ r₁)) &&
          cover i j d n v₀ v₁ l₀ l₁ (mid r₀ r₁) r₁ (resp v₀) (resp v₁) (resp l₀) (resp l₁)
            (resp (mid r₀ r₁)) (resp r₁)
        else bif le (sb v₁ v₀) (sb l₁ l₀) then
          cover i j d n v₀ v₁ l₀ (mid l₀ l₁) r₀ r₁ (resp v₀) (resp v₁) (resp l₀) (resp (mid l₀ l₁))
            (resp r₀) (resp r₁) &&
          cover i j d n v₀ v₁ (mid l₀ l₁) l₁ r₀ r₁ (resp v₀) (resp v₁) (resp (mid l₀ l₁)) (resp l₁)
            (resp r₀) (resp r₁)
        else
          cover i j d n v₀ (mid v₀ v₁) l₀ l₁ r₀ r₁ (resp v₀) (resp (mid v₀ v₁)) (resp l₀) (resp l₁)
            (resp r₀) (resp r₁) &&
          cover i j d n (mid v₀ v₁) v₁ l₀ l₁ r₀ r₁ (resp (mid v₀ v₁)) (resp v₁) (resp l₀) (resp l₁)
            (resp r₀) (resp r₁)))) = true := h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h'
    rcases h' with h' | h' | h' | h'
    · exact (void_sound h' hv hl hr hc).elim
    · exact Or.inl (chart_sound gv gr h' hv hl hr)
    · exact Or.inr fun e he τ ζ hd => leaf_regular hd gv gl gr h' hv hl hr he
    cases hb : (le (sb v₁ v₀) (sb r₁ r₀) && le (sb l₁ l₀) (sb r₁ r₀)) with
    | true =>
      rw [hb, cond_true, Bool.and_eq_true] at h'
      obtain ⟨g₁, g₂⟩ := gr.halves hr.le
      rcases hr.halves (mid r₀ r₁) with hr | hr
      · exact ih gv gl g₁ h'.1 hv hl hr
      · exact ih gv gl g₂ h'.2 hv hl hr
    | false =>
      rw [hb, cond_false] at h'
      cases hb' : le (sb v₁ v₀) (sb l₁ l₀) with
      | true =>
        rw [hb', cond_true, Bool.and_eq_true] at h'
        obtain ⟨g₁, g₂⟩ := gl.halves hl.le
        rcases hl.halves (mid l₀ l₁) with hl | hl
        · exact ih gv g₁ gr h'.1 hv hl hr
        · exact ih gv g₂ gr h'.2 hv hl hr
      | false =>
        rw [hb', cond_false, Bool.and_eq_true] at h'
        obtain ⟨g₁, g₂⟩ := gv.halves hv.le
        rcases hv.halves (mid v₀ v₁) with hv | hv
        · exact ih g₁ gl gr h'.1 hv hl hr
        · exact ih g₂ gl gr h'.2 hv hl hr

/-! ### All boxes -/

theorem good_ends (a : ℕ) (ha : a < 12) : Good (ends a) (ends (a + 1)) :=
  ⟨seg_ends a ha, by interval_cases a <;> decide, by interval_cases a <;> decide⟩

theorem in_ends {x : ℝ} (h₀ : -4 ≤ x) (h₁ : x ≤ 4) : ∃ a < 12, In (ends a) (ends (a + 1)) x := by
  have key : ∀ n : ℕ, x * 10000000000 ≤ ends (n + 1) → ∃ a ≤ n, In (ends a) (ends (a + 1)) x := by
    intro n
    induction n with
    | zero => exact fun h => ⟨0, le_rfl, by norm_num [ends]; linarith, h⟩
    | succ n ih =>
      intro h
      rcases le_total (x * 10000000000) (ends (n + 1)) with h' | h'
      · obtain ⟨a, ha, hx⟩ := ih h'
        exact ⟨a, by omega, hx⟩
      · exact ⟨n + 1, le_rfl, h', h⟩
  obtain ⟨a, ha, hx⟩ := key 11 (by norm_num [ends]; linarith)
  exact ⟨a, by omega, hx⟩

theorem slab_sound {d : Bool} (h : ∀ a < 12, slab i j d a = true) (hv : -4 ≤ v ∧ v ≤ 4)
    (hl : -4 ≤ l ∧ l ≤ 4) (hr : -4 ≤ r ∧ r ≤ 4) (hc : Case i j v l r) : Goal i j d v l r := by
  obtain ⟨a, ha, va⟩ := in_ends hv.1 hv.2
  obtain ⟨b, hb, lb⟩ := in_ends hl.1 hl.2
  obtain ⟨c, hc', rc⟩ := in_ends hr.1 hr.2
  have h₁ := h a ha
  rw [slab, List.all_eq_true] at h₁
  have h₂ := h₁ b (List.mem_range.mpr hb)
  rw [List.all_eq_true] at h₂
  exact cover_sound 60 (good_ends a ha) (good_ends b hb) (good_ends c hc')
    (h₂ c (List.mem_range.mpr hc')) va lb rc hc

end Three.Cert
