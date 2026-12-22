import NormOne

/-! # The constants of the unit-sum list -/

noncomputable section
open Filter Topology
namespace Voting

theorem recip_half (k s : ℕ) : back recip k s ≤ 1 / (s + 1) / 2 :=
  (back_bounds recip_pos recip_antitone k s).2

/-- One step of the recursion, from above. -/
theorem recip_up {s : ℕ} {v w : ℝ} (h : ∀ k, back recip k (s + 1) ≤ v) (hv : (s + 1) * v < 1)
    (hw : 1 ≤ 4 * (s + 1) * (1 - (s + 1) * v) * w) (k : ℕ) : back recip k s ≤ w := by
  have hs : (0:ℝ) < s + 1 := by positivity
  have hc : 0 < 4 * ((s:ℝ) + 1) * (1 - (s + 1) * v) := mul_pos (by positivity) (by linarith)
  have hw₀ : 0 ≤ w := by
    by_contra hneg
    push Not at hneg
    linarith [mul_neg_of_pos_of_neg hc hneg]
  rcases k with _ | k
  · exact hw₀
  · have h₁ := h k
    have h₂ : 0 < 1 / ((s:ℝ) + 1) - back recip k (s + 1) := by
      have : v < 1 / (s + 1) := by rw [lt_div_iff₀ hs]; linarith
      linarith
    simp only [back, recip]
    rw [div_le_iff₀ (mul_pos four_pos h₂)]
    have h₃ : 1 / ((s:ℝ) + 1) - v ≤ 1 / ((s:ℝ) + 1) - back recip k (s + 1) := by linarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hw₀ four_pos.le)
    refine le_trans ?_ (h₄.trans (le_of_eq (by ring)))
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    refine hw.trans (le_of_eq ?_)
    field_simp

/-- One step of the recursion, from below. -/
theorem recip_down {k s : ℕ} {v w : ℝ} (h : v ≤ back recip k (s + 1)) (hv : (s + 1) * v < 1)
    (hw : 4 * (s + 1) * (1 - (s + 1) * v) * w ≤ 1) : w ≤ back recip (k + 1) s := by
  have hs : (0:ℝ) < s + 1 := by positivity
  have hc : 0 < 4 * ((s:ℝ) + 1) * (1 - (s + 1) * v) := mul_pos (by positivity) (by linarith)
  have h₂ : 0 < 1 / ((s:ℝ) + 1) - back recip k (s + 1) := by
    have h₁ := recip_half k (s + 1)
    have h₃ : 1 / (((s + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((s:ℝ) + 1) :=
      one_div_le_one_div_of_le hs (by push_cast; linarith)
    have h₄ : 0 < 1 / ((s:ℝ) + 1) := by positivity
    linarith
  have h₅ : w ≤ 1 / (4 * (s + 1) * (1 - (s + 1) * v)) := by rw [le_div_iff₀ hc]; linarith
  refine h₅.trans ?_
  simp only [back, recip]
  rw [div_le_div_iff₀ hc (mul_pos four_pos h₂)]
  have h₃ : 1 / ((s:ℝ) + 1) - back recip k (s + 1) ≤ 1 / ((s:ℝ) + 1) - v := by linarith
  refine le_trans (by linarith : 1 * (4 * (1 / ((s:ℝ) + 1) - back recip k (s + 1))) ≤
    4 * (1 / ((s:ℝ) + 1) - v)) (le_of_eq ?_)
  field_simp

/-- The value of the reciprocal caps from the second rank, `D` in Theorem 21. -/
def secondConst : ℝ := 1 - 1 / (4 * expConst)

theorem second_eq (k : ℕ) : back recip k 1 = 1 - 1 / (4 * capValue recip (k + 1)) := by
  have h₁ := recip_half k 1
  have h₂ : 0 < 1 - back recip k 1 := by norm_num at h₁; linarith
  have h₃ : capValue recip (k + 1) = 1 / (4 * (1 - back recip k 1)) := by
    simp [capValue, back, recip]
  rw [h₃]; field_simp; ring

theorem second_le (k : ℕ) : back recip k 1 ≤ secondConst := by
  have h₁ : 0 < capValue recip (k + 1) := back_pos recip_pos recip_antitone k 0
  rw [second_eq, secondConst]
  have := one_div_le_one_div_of_le (mul_pos four_pos h₁)
    (mul_le_mul_of_nonneg_left (capValue_recip (k + 1)).1 four_pos.le)
  linarith

theorem second_tendsto : Tendsto (fun k => back recip k 1) atTop (𝓝 secondConst) := by
  simp only [second_eq]
  refine tendsto_const_nhds.sub (tendsto_const_nhds.div
    ((capValue_recip_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul 4) ?_)
  exact (mul_pos four_pos expConst_pos).ne'

/-- Upper bounds for the values from the second and the third rank. -/
theorem recip_upper : (∀ k, back recip k 1 ≤ 323124974449/2000000000000) ∧ ∀ k, back recip k 2 ≤ 1131527740523/10000000000000 := by
  have h35 : ∀ k, back recip k 34 ≤ 1/70 := fun k => by
    have := recip_half k 34; norm_num at this ⊢; linarith
  have h34 := recip_up (s := 33) (w := 14297385621/1000000000000) h35 (by norm_num) (by norm_num)
  have h33 := recip_up (s := 32) (w := 1120544189/78125000000) h34 (by norm_num) (by norm_num)
  have h32 := recip_up (s := 31) (w := 144401803121/10000000000000) h33 (by norm_num) (by norm_num)
  have h31 := recip_up (s := 30) (w := 36500641519/2500000000000) h32 (by norm_num) (by norm_num)
  have h30 := recip_up (s := 29) (w := 29656396741/2000000000000) h31 (by norm_num) (by norm_num)
  have h29 := recip_up (s := 28) (w := 2363201249/156250000000) h30 (by norm_num) (by norm_num)
  have h28 := recip_up (s := 27) (w := 154871628827/10000000000000) h29 (by norm_num) (by norm_num)
  have h27 := recip_up (s := 26) (w := 7956787257/500000000000) h28 (by norm_num) (by norm_num)
  have h26 := recip_up (s := 25) (w := 164015911179/10000000000000) h27 (by norm_num) (by norm_num)
  have h25 := recip_up (s := 24) (w := 42375738339/2500000000000) h26 (by norm_num) (by norm_num)
  have h24 := recip_up (s := 23) (w := 175603356967/10000000000000) h25 (by norm_num) (by norm_num)
  have h23 := recip_up (s := 22) (w := 182340904571/10000000000000) h24 (by norm_num) (by norm_num)
  have h22 := recip_up (s := 21) (w := 18975763839/1000000000000) h23 (by norm_num) (by norm_num)
  have h21 := recip_up (s := 20) (w := 98957477849/5000000000000) h22 (by norm_num) (by norm_num)
  have h20 := recip_up (s := 19) (w := 206895379891/10000000000000) h21 (by norm_num) (by norm_num)
  have h19 := recip_up (s := 18) (w := 54201356179/2500000000000) h20 (by norm_num) (by norm_num)
  have h18 := recip_up (s := 17) (w := 227779967601/10000000000000) h19 (by norm_num) (by norm_num)
  have h17 := recip_up (s := 16) (w := 239988658643/10000000000000) h18 (by norm_num) (by norm_num)
  have h16 := recip_up (s := 15) (w := 253645125507/10000000000000) h17 (by norm_num) (by norm_num)
  have h15 := recip_up (s := 14) (w := 269020135849/10000000000000) h16 (by norm_num) (by norm_num)
  have h14 := recip_up (s := 13) (w := 143230272657/5000000000000) h15 (by norm_num) (by norm_num)
  have h13 := recip_up (s := 12) (w := 76604245019/2500000000000) h14 (by norm_num) (by norm_num)
  have h12 := recip_up (s := 11) (w := 65897029021/2000000000000) h13 (by norm_num) (by norm_num)
  have h11 := recip_up (s := 10) (w := 356469143487/10000000000000) h12 (by norm_num) (by norm_num)
  have h10 := recip_up (s := 9) (w := 77696352077/2000000000000) h11 (by norm_num) (by norm_num)
  have h9 := recip_up (s := 8) (w := 106777414659/2500000000000) h10 (by norm_num) (by norm_num)
  have h8 := recip_up (s := 7) (w := 474698730031/10000000000000) h9 (by norm_num) (by norm_num)
  have h7 := recip_up (s := 6) (w := 267438245383/5000000000000) h8 (by norm_num) (by norm_num)
  have h6 := recip_up (s := 5) (w := 38348784697/625000000000) h7 (by norm_num) (by norm_num)
  have h5 := recip_up (s := 4) (w := 721282439969/10000000000000) h6 (by norm_num) (by norm_num)
  have h4 := recip_up (s := 3) (w := 878441881449/10000000000000) h5 (by norm_num) (by norm_num)
  have h3 := recip_up (s := 2) (w := 1131527740523/10000000000000) h4 (by norm_num) (by norm_num)
  have h2 := recip_up (s := 1) (w := 323124974449/2000000000000) h3 (by norm_num) (by norm_num)
  exact ⟨h2, h3⟩

theorem recip_lower : 807812422407/5000000000000 ≤ back recip 33 1 := by
  have l35 : (0:ℝ) ≤ back recip 0 34 := le_rfl
  have l34 := recip_down (k := 0) (s := 33) (w := 18382352941/2500000000000) l35 (by norm_num) (by norm_num)
  have l33 := recip_down (k := 1) (s := 32) (w := 100029420417/10000000000000) l34 (by norm_num) (by norm_num)
  have l32 := recip_down (k := 2) (s := 31) (w := 28726403613/2500000000000) l33 (by norm_num) (by norm_num)
  have l31 := recip_down (k := 3) (s := 30) (w := 125265748459/10000000000000) l32 (by norm_num) (by norm_num)
  have l30 := recip_down (k := 4) (s := 29) (w := 5340145183/400000000000) l31 (by norm_num) (by norm_num)
  have l29 := recip_down (k := 5) (s := 28) (w := 70333994607/5000000000000) l30 (by norm_num) (by norm_num)
  have l28 := recip_down (k := 6) (s := 27) (w := 147304652069/10000000000000) l29 (by norm_num) (by norm_num)
  have l27 := recip_down (k := 7) (s := 26) (w := 153737441473/10000000000000) l28 (by norm_num) (by norm_num)
  have l26 := recip_down (k := 8) (s := 25) (w := 1601809511/100000000000) l27 (by norm_num) (by norm_num)
  have l25 := recip_down (k := 9) (s := 24) (w := 166792421967/10000000000000) l26 (by norm_num) (by norm_num)
  have l24 := recip_down (k := 10) (s := 23) (w := 173698485131/10000000000000) l25 (by norm_num) (by norm_num)
  have l23 := recip_down (k := 11) (s := 22) (w := 45252635971/2500000000000) l24 (by norm_num) (by norm_num)
  have l22 := recip_down (k := 12) (s := 21) (w := 188834735709/10000000000000) l23 (by norm_num) (by norm_num)
  have l21 := recip_down (k := 13) (s := 20) (w := 39455862137/2000000000000) l22 (by norm_num) (by norm_num)
  have l20 := recip_down (k := 14) (s := 19) (w := 51615236591/2500000000000) l21 (by norm_num) (by norm_num)
  have l19 := recip_down (k := 15) (s := 18) (w := 10825547753/500000000000) l20 (by norm_num) (by norm_num)
  have l18 := recip_down (k := 16) (s := 17) (w := 227582134369/10000000000000) l19 (by norm_num) (by norm_num)
  have l17 := recip_down (k := 17) (s := 16) (w := 239857014899/10000000000000) l18 (by norm_num) (by norm_num)
  have l16 := recip_down (k := 18) (s := 15) (w := 25355842837/1000000000000) l17 (by norm_num) (by norm_num)
  have l15 := recip_down (k := 19) (s := 14) (w := 134481838911/5000000000000) l16 (by norm_num) (by norm_num)
  have l14 := recip_down (k := 20) (s := 13) (w := 286424227781/10000000000000) l15 (by norm_num) (by norm_num)
  have l13 := recip_down (k := 21) (s := 12) (w := 153196965433/5000000000000) l14 (by norm_num) (by norm_num)
  have l12 := recip_down (k := 22) (s := 11) (w := 164735366437/5000000000000) l13 (by norm_num) (by norm_num)
  have l11 := recip_down (k := 23) (s := 10) (w := 44557534987/1250000000000) l12 (by norm_num) (by norm_num)
  have l10 := recip_down (k := 24) (s := 9) (w := 388476409753/10000000000000) l11 (by norm_num) (by norm_num)
  have l9 := recip_down (k := 25) (s := 8) (w := 427106496171/10000000000000) l10 (by norm_num) (by norm_num)
  have l8 := recip_down (k := 26) (s := 7) (w := 237348452857/5000000000000) l9 (by norm_num) (by norm_num)
  have l7 := recip_down (k := 27) (s := 6) (w := 133718866949/2500000000000) l8 (by norm_num) (by norm_num)
  have l6 := recip_down (k := 28) (s := 5) (w := 306790000283/5000000000000) l7 (by norm_num) (by norm_num)
  have l5 := recip_down (k := 29) (s := 4) (w := 360641075723/5000000000000) l6 (by norm_num) (by norm_num)
  have l4 := recip_down (k := 30) (s := 3) (w := 439220869479/5000000000000) l5 (by norm_num) (by norm_num)
  have l3 := recip_down (k := 31) (s := 2) (w := 282881918711/2500000000000) l4 (by norm_num) (by norm_num)
  have l2 := recip_down (k := 32) (s := 1) (w := 807812422407/5000000000000) l3 (by norm_num) (by norm_num)
  exact l2

theorem second_bounds : 807812422407/5000000000000 ≤ secondConst ∧ secondConst ≤ 323124974449/2000000000000 :=
  ⟨recip_lower.trans (second_le _), le_of_tendsto' second_tendsto recip_upper.1⟩

end Voting
