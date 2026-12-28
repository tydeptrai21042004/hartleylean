import KQ6_2_DinhLy_jet_ideals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# các bước hữu hạn/bất đẳng thức của Định lý jet:order

Phần đầu là các bước hữu hạn; định lý đầy đủ trên `A_s` là `AS.jet_order`, `AS.jet_order_exact`
ở cuối tệp.
* công thức sai phân lặp của đa thức Hartley `U(t)=Σ u_n cas(nt)` và cận
  `|Δ_a^κ U(ξ)| ≤ √2 Σ |u_n| min(2,|n|a)^κ ≤ √2·2^{κ-s} a^s Σ |u_n|(1+|n|)^s`
  (cận dưới trong Định lý jet:order), cho dãy có giá hữu hạn.
-/

open Complex Real Finset

namespace S6Order

/-- [Định lý jet:order] `min(2,y)^κ ≤ 2^{κ-s} y^s` khi `y ≥ 0`, `0 ≤ s ≤ κ`. -/
theorem min_pow_le {y s : ℝ} (κ : ℕ) (hκ : 0 < κ) (hy : 0 ≤ y) (hs : 0 ≤ s) (hsk : s ≤ κ) :
    (min 2 y) ^ κ ≤ (2:ℝ) ^ ((κ:ℝ) - s) * y ^ s := by
  rcases le_total y 2 with h | h
  · rw [min_eq_right h, ← Real.rpow_natCast]
    have : y ^ (κ:ℝ) = y ^ ((κ:ℝ) - s) * y ^ s := by
      rw [← Real.rpow_add' hy (by simp; omega)]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hy h (by linarith)) (Real.rpow_nonneg hy _)
  · rw [min_eq_left h, ← Real.rpow_natCast]
    have : (2:ℝ) ^ (κ:ℝ) = 2 ^ ((κ:ℝ) - s) * 2 ^ s := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) h hs)
      (Real.rpow_nonneg (by norm_num) _)

/-- [Định lý jet:order] `|e^{ina}-1| ≤ min(2,|n|a)`. -/
theorem exp_sub_one_le (n a : ℝ) (ha : 0 ≤ a) :
    ‖Complex.exp (I * ((n * a : ℝ) : ℂ)) - 1‖ ≤ min 2 (|n| * a) := by
  refine le_min ?_ ?_
  · calc _ ≤ ‖Complex.exp (I * ((n * a : ℝ) : ℂ))‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
  · calc _ ≤ ‖(n * a : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |n| * a := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]

/-- hàm `cas x = cos x + sin x`. -/
noncomputable def cas (x : ℝ) : ℝ := Real.cos x + Real.sin x

/-- toán tử sai phân tiến `Δ_a U(t) = U(t+a) - U(t)`. -/
def Δ (a : ℝ) (U : ℝ → ℝ) : ℝ → ℝ := fun t => U (t + a) - U t

theorem cas_eq_re (x : ℝ) :
    cas x = ((1 - I) * Complex.exp (I * (x : ℂ))).re := by
  rw [cas, mul_comm I, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- [Định lý jet:order] công thức đóng của sai phân lặp cho đa thức Hartley
`U(t)=Σ_{n∈S} u_n cas(nt)`. -/
theorem iter_Δ_cas (S : Finset ℤ) (u : ℤ → ℝ) (a : ℝ) (k : ℕ) (t : ℝ) :
    (Δ a)^[k] (fun t => ∑ n ∈ S, u n * cas (n * t)) t =
      (∑ n ∈ S, (u n : ℂ) * (1 - I) * (Complex.exp (I * ((n * a : ℝ) : ℂ)) - 1) ^ k *
        Complex.exp (I * ((n * t : ℝ) : ℂ))).re := by
  induction k generalizing t with
  | zero =>
    simp only [Function.iterate_zero, id, pow_zero, mul_one, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cas_eq_re, mul_assoc, Complex.re_ofReal_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Δ, ih, ih, ← Complex.sub_re, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have : Complex.exp (I * ((n * (t + a) : ℝ) : ℂ)) =
        Complex.exp (I * ((n * a : ℝ) : ℂ)) * Complex.exp (I * ((n * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring

theorem norm_one_sub_I : ‖(1 - I : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]; norm_num

/-- [Định lý jet:order, cận dưới] với `U = Hu`, `u` có giá hữu hạn,
`|Δ_a^κ U(ξ)| ≤ √2 Σ |u(n)| min(2,|n|a)^κ`. -/
theorem iter_Δ_bound (S : Finset ℤ) (u : ℤ → ℝ) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (ξ : ℝ) :
    |(Δ a)^[k] (fun t => ∑ n ∈ S, u n * cas (n * t)) ξ| ≤
      Real.sqrt 2 * ∑ n ∈ S, |u n| * (min 2 (|(n:ℝ)| * a)) ^ k := by
  rw [iter_Δ_cas]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have he : ‖Complex.exp (I * ((n * ξ : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, norm_one_sub_I,
    he, mul_one, Real.norm_eq_abs]
  have h1 := exp_sub_one_le (n:ℝ) a ha
  have h0 : 0 ≤ ‖Complex.exp (I * ((n * a : ℝ) : ℂ)) - 1‖ := norm_nonneg _
  have := pow_le_pow_left₀ h0 h1 k
  have hs := Real.sqrt_nonneg 2
  calc |u n| * Real.sqrt 2 * ‖Complex.exp (I * ((n * a : ℝ) : ℂ)) - 1‖ ^ k
      ≤ |u n| * Real.sqrt 2 * (min 2 (|(n:ℝ)| * a)) ^ k :=
        mul_le_mul_of_nonneg_left this (mul_nonneg (abs_nonneg _) hs)
    _ = _ := by ring

/-- [Định lý jet:order, cận dưới, dạng cuối]
`|Δ_a^κ U(ξ)| ≤ √2·2^{κ-s} a^s Σ |u(n)|(1+|n|)^s = √2·2^{κ-s} a^s |U|_s` với `0≤s≤κ`. -/
theorem iter_Δ_weighted (S : Finset ℤ) (u : ℤ → ℝ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (κ : ℕ) (hκ : 0 < κ) (hsk : s ≤ κ) (ξ : ℝ) :
    |(Δ a)^[κ] (fun t => ∑ n ∈ S, u n * cas (n * t)) ξ| ≤
      Real.sqrt 2 * (2:ℝ) ^ ((κ:ℝ) - s) * a ^ s * ∑ n ∈ S, |u n| * (1 + |(n:ℝ)|) ^ s := by
  refine (iter_Δ_bound S u ha κ ξ).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hn := abs_nonneg (n:ℝ)
  have h1 := min_pow_le κ hκ (mul_nonneg hn ha) hs hsk
  have h2 : (|(n:ℝ)| * a) ^ s ≤ a ^ s * (1 + |(n:ℝ)|) ^ s := by
    rw [Real.mul_rpow hn ha, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn (by linarith) hs)
      (Real.rpow_nonneg ha _)
  have h2' := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) ((κ:ℝ)-s))
  calc |u n| * (min 2 (|(n:ℝ)| * a)) ^ κ
      ≤ |u n| * ((2:ℝ) ^ ((κ:ℝ) - s) * (a ^ s * (1 + |(n:ℝ)|) ^ s)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2') (abs_nonneg _)
    _ = _ := by ring

end S6Order

#print axioms S6Order.min_pow_le
#print axioms S6Order.iter_Δ_cas
#print axioms S6Order.iter_Δ_bound
#print axioms S6Order.iter_Δ_weighted

/-!
# Định lý 6.3 đầy đủ

`|X|_s = ‖J X‖` (vì `X = Hu` nghĩa là `X = J⁻¹u`, xem `cas_fs`), `dE E ε X = d_ε`.
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology

variable {s : ℝ} [hs : Fact (0 ≤ s)]

theorem norm_R (u : As s) : ‖R u‖ = ‖u‖ := by
  refine (norm_def (w := ws s) _).trans (Eq.trans ?_ (norm_def (w := ws s) u).symm)
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  show ‖u (- -n)‖ * ws s (-n) = _
  rw [neg_neg]; congr 1
  unfold ws; rw [Int.cast_neg, abs_neg]

theorem norm_ab : ‖α‖ + ‖β‖ = Real.sqrt 2 := by
  have h1 : ‖α‖ = Real.sqrt 2 / 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    unfold α
    rw [show Real.sqrt 2 / 2 = Real.sqrt (1 / 2) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      have h0 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; linarith]
    congr 1
    simp; norm_num
  have h2 : ‖β‖ = Real.sqrt 2 / 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    unfold β
    rw [show Real.sqrt 2 / 2 = Real.sqrt (1 / 2) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      have h0 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; linarith]
    congr 1
    simp; norm_num
  rw [h1, h2]; ring

/-- (jet:norm), cận trên. -/
theorem norm_J_le (X : As s) : ‖J X‖ ≤ Real.sqrt 2 * ‖X‖ := by
  rw [J_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_R, ← add_mul, norm_ab]

/-- (jet:norm), cận dưới dạng `‖X‖ ≤ √2 |X|_s`. -/
theorem le_norm_J (X : As s) : ‖X‖ ≤ Real.sqrt 2 * ‖J X‖ := by
  have h : X = J.symm (J X) := (J.symm_apply_apply X).symm
  have h2 : ‖J.symm (J X)‖ ≤ Real.sqrt 2 * ‖J X‖ := by
    rw [Jsymm_eq, norm_R]; exact norm_J_le _
  rwa [← h] at h2

/-- `G|_{E_ε} = 0`. -/
def OnZ (E : Finset ℝ) (ε : ℝ) (G : As s) : Prop := ∀ ξ ∈ E, ∀ x, |x| < ε / 2 → fs (ξ + x) G = 0

/-- `d_ε`, tính theo `X = Hf`. -/
noncomputable def dE (E : Finset ℝ) (ε : ℝ) (X : As s) : ℝ :=
  sInf ((fun G : As s => ‖J (X - G)‖) '' {G | OnZ E ε G})

theorem OnZ.zero (E : Finset ℝ) (ε : ℝ) : OnZ E ε (0 : As s) := fun _ _ _ _ => map_zero _

theorem dE_le {E : Finset ℝ} {ε : ℝ} {X G : As s} (h : OnZ E ε G) : dE E ε X ≤ ‖J (X - G)‖ :=
  csInf_le ⟨0, by rintro _ ⟨G, _, rfl⟩; exact norm_nonneg _⟩ ⟨G, h, rfl⟩

theorem le_dE {E : Finset ℝ} {ε c : ℝ} {X : As s} (h : ∀ G : As s, OnZ E ε G → c ≤ ‖J (X - G)‖) :
    c ≤ dE E ε X :=
  le_csInf ⟨_, 0, OnZ.zero E ε, rfl⟩ (by rintro _ ⟨G, hG, rfl⟩; exact h G hG)

theorem dE_nonneg (E : Finset ℝ) (ε : ℝ) (X : As s) : 0 ≤ dE E ε X := le_dE fun _ _ => norm_nonneg _

/-- Cắt `Y` quanh từng điểm của `E`. -/
theorem onZ_cut {E : Finset ℝ} {δ ε : ℝ}
    (hfar : ∀ ξ ∈ E, ∀ η ∈ E, ξ ≠ η → Far (2 * δ) ξ η) (hε : 0 < ε) (hεδ : ε ≤ δ) (hε1 : ε ≤ 1)
    {χ : ℝ → ℂ} (h1 : ∀ x, |x| ≤ 1 / 2 → χ x = 1) (h0 : ∀ x, 1 ≤ |x| → χ x = 0)
    (Y : As s) (G : ℝ → As s)
    (hG : ∀ ξ ∈ E, ∀ x, |x| ≤ Real.pi → fs (ξ + x) (G ξ) = χ (x / ε) * fs (ξ + x) Y) :
    OnZ E ε (Y - ∑ ξ ∈ E, G ξ) := by
  intro ξ hξ y hy
  have hpi := Real.pi_gt_three
  rw [map_sub, map_sum, Finset.sum_eq_single ξ]
  · rw [hG ξ hξ y (by linarith), h1 _ (by rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]; linarith),
      one_mul, sub_self]
  · intro ζ hζ hne
    have hf : Far δ ζ (ξ + y) := (hfar ζ hζ ξ hξ hne).near (by rw [add_sub_cancel_left]; linarith)
    obtain ⟨x, hx, k, e⟩ := exists_loc ζ (ξ + y)
    rw [e] at hf ⊢
    have h := hf (-k)
    rw [show ζ + x + 2 * Real.pi * k - ζ + 2 * Real.pi * ((-k : ℤ) : ℝ) = x by push_cast; ring] at h
    rw [fs_period, hG ζ hζ x hx, h0, zero_mul]
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]; linarith
  · exact fun h => absurd hξ h

/-- Cận trên trong (jet:bounds). -/
theorem dE_upper {E : Finset ℝ} (hE : Set.InjOn ze E) {κ : ℕ} (hsκ : s < κ) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ F : As (κ:ℝ), (∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t F) ξ = 0) →
      ∀ ε, 0 < ε → ε ≤ ε₀ → dE E ε (incl hsκ.le F) ≤ C * ‖F‖ * ε ^ ((κ:ℝ) - s) := by
  obtain ⟨δ, hδ, hδ2, hfar⟩ := uniform_far E hE
  obtain ⟨C, hC, ε₀, hε₀, hcut⟩ := jet_tail (s := s) (κ := κ) hsκ bp_smooth bp_cpt
  refine ⟨Real.sqrt 2 * (E.card + 1) * C, by positivity, min ε₀ δ, by positivity,
    fun F hF ε hε hεm => ?_⟩
  have hεε : ε ≤ ε₀ := hεm.trans (min_le_left _ _)
  have hεδ : ε ≤ δ := hεm.trans (min_le_right _ _)
  choose! G hG1 hG2 using fun ξ (hξ : ξ ∈ E) => hcut ξ ε hε hεε F (hF ξ hξ)
  have hZ := onZ_cut hfar hε hεδ (by linarith) (fun x hx => bp_one hx) (fun x hx => bp_zero hx)
    (incl hsκ.le F) G (fun ξ hξ x hx => by rw [incl_fs]; exact hG1 ξ hξ x hx)
  refine (dE_le hZ).trans ?_
  rw [sub_sub_cancel]
  have hp : 0 ≤ C * ε ^ ((κ:ℝ) - s) * ‖F‖ := by positivity
  have h1 : ‖∑ ξ ∈ E, G ξ‖ ≤ (E.card + 1) * (C * ε ^ ((κ:ℝ) - s) * ‖F‖) := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hG2)).trans ?_
    rw [nsmul_eq_mul]; nlinarith
  calc _ ≤ Real.sqrt 2 * ‖∑ ξ ∈ E, G ξ‖ := norm_J_le _
    _ ≤ Real.sqrt 2 * ((E.card + 1) * (C * ε ^ ((κ:ℝ) - s) * ‖F‖)) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-! ### Sai phân -/

/-- `Δ_a^k X (ξ) = Σ_i (-1)^{k-i} C(k,i) X(ξ+ia)`. -/
noncomputable def Dl (k : ℕ) (a ξ : ℝ) (X : As s) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), ((-1:ℂ) ^ (k - i) * (k.choose i : ℂ)) * fs (ξ + i * a) X

theorem Dl_tsum (k : ℕ) (a ξ : ℝ) (X : As s) :
    Dl k a ξ X = ∑' n : ℤ, X n * ze ξ ^ n * (ze a ^ n - 1) ^ k := by
  unfold Dl
  simp only [fs_apply]
  have hsum : ∀ t : ℝ, Summable fun n : ℤ => X n * ze t ^ n := fun t =>
    Summable.of_norm_bounded (summ_abs X) fun n => by rw [norm_mul, ze_norm, mul_one]
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun i _ => (hsum _).mul_left _]
  refine tsum_congr fun n => ?_
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ze (ξ + i * a) = ze ξ * ze a ^ i := by
    rw [ze_add]; congr 1
    unfold ze; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [this, mul_zpow, ← zpow_natCast (ze a) i, zpow_comm, zpow_natCast]; ring

theorem ze_sub_one (a : ℝ) (n : ℤ) (ha : 0 ≤ a) : ‖ze a ^ n - 1‖ ≤ min 2 (|(n:ℝ)| * a) := by
  have := S6Order.exp_sub_one_le (n:ℝ) a ha
  rwa [show Complex.exp (Complex.I * ((n * a : ℝ) : ℂ)) = ze a ^ n by
    rw [ze_zpow]; congr 1; push_cast; ring] at this

/-- Cận trên của sai phân theo `|X|_s`. -/
theorem Dl_le {k : ℕ} (hk : 0 < k) (hsk : s ≤ k) {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) (X : As s) :
    ‖Dl k a ξ X‖ ≤ (2:ℝ) ^ ((k:ℝ) - s) * a ^ s * (Real.sqrt 2 * ‖J X‖) := by
  have h1 : ‖Dl k a ξ X‖ ≤ (2:ℝ) ^ ((k:ℝ) - s) * a ^ s * ‖X‖ := by
    rw [Dl_tsum]
    refine tsum_of_norm_bounded ((X.summ.hasSum).mul_left _) fun n => ?_
    rw [norm_mul, norm_mul, ze_norm, mul_one, norm_pow]
    have hn := abs_nonneg (n:ℝ)
    have h2 := S6Order.min_pow_le k hk (mul_nonneg hn ha) hs.out hsk
    have h3 : (|(n:ℝ)| * a) ^ s ≤ a ^ s * ws s n := by
      rw [Real.mul_rpow hn ha, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn (by linarith) hs.out)
        (Real.rpow_nonneg ha _)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (ze_sub_one a n ha) k
    calc ‖X n‖ * ‖ze a ^ n - 1‖ ^ k ≤ ‖X n‖ * ((2:ℝ) ^ ((k:ℝ) - s) * (a ^ s * ws s n)) :=
          mul_le_mul_of_nonneg_left (h4.trans (h2.trans
            (mul_le_mul_of_nonneg_left h3 (by positivity)))) (norm_nonneg _)
      _ = _ := by ring
  exact h1.trans (mul_le_mul_of_nonneg_left (le_norm_J X) (by positivity))

/-- `a^{-κ} Δ_a^κ F(ξ) → F^{(κ)}(ξ)`. -/
theorem Dl_tendsto (κ : ℕ) (ξ : ℝ) (F : As (κ:ℝ)) :
    Tendsto (fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) ^ κ * Dl κ a ξ F) (𝓝[>] 0)
      (𝓝 (iteratedDeriv κ (fun t => fs t F) ξ)) := by
  rw [iter_fs le_rfl]
  have e : (fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) ^ κ * Dl κ a ξ F) = fun a : ℝ =>
      ∑' n : ℤ, F n * (((a⁻¹ : ℝ) : ℂ) * (ze a ^ n - 1)) ^ κ * ze ξ ^ n := by
    funext a
    rw [Dl_tsum, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mul_pow]; ring
  rw [e]
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => ‖F n‖ * ws (κ:ℝ) n) F.summ
    (fun n => ?_) ?_
  · refine ((Tendsto.pow ?_ κ).const_mul _).mul_const _
    have h := (ze_deriv n 0).tendsto_slope_zero_right
    have h0 : ze 0 = 1 := by simp [ze]
    simp only [zero_add, h0, one_zpow, mul_one] at h
    refine h.congr fun a => ?_
    rw [Complex.real_smul]
  · filter_upwards [self_mem_nhdsWithin] with a ha n
    have ha' : (0:ℝ) < a := ha
    rw [norm_mul, ze_norm, mul_one, norm_mul, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.2 ha').le]
    refine mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left₀ (by positivity) ?_ κ)
      (pow_le_ws le_rfl n)) (norm_nonneg _)
    rw [inv_mul_le_iff₀ ha', mul_comm]
    exact (ze_sub_one a n ha'.le).trans (min_le_right _ _)

/-- Cận dưới theo sai phân. -/
theorem dE_lower {E : Finset ℝ} {κ : ℕ} (hsκ : s < κ) (F : As (κ:ℝ)) {ξ : ℝ} (hξ : ξ ∈ E)
    {ε : ℝ} (hε : 0 < ε) :
    (Real.sqrt 2 * (8 * κ) ^ ((κ:ℝ) - s))⁻¹ *
      ‖(((ε / (4 * κ))⁻¹ : ℝ) : ℂ) ^ κ * Dl κ (ε / (4 * κ)) ξ F‖ * ε ^ ((κ:ℝ) - s) ≤
      dE E ε (incl hsκ.le F) := by
  have hκr : (0:ℝ) < κ := hs.out.trans_lt hsκ
  have hκ : 0 < κ := by exact_mod_cast hκr
  set a := ε / (4 * κ) with ha
  have ha0 : 0 < a := by positivity
  refine le_dE fun G hG => ?_
  have h1 : Dl κ a ξ (incl hsκ.le F - G) = Dl κ a ξ F := by
    unfold Dl
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sub, incl_fs, hG ξ hξ _ ?_, sub_zero]
    have hi' : (i:ℝ) ≤ κ := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [abs_of_nonneg (by positivity)]
    calc (i:ℝ) * a ≤ κ * a := mul_le_mul_of_nonneg_right hi' ha0.le
      _ = ε / 4 := by rw [ha]; field_simp
      _ < _ := by linarith
  have h2 := Dl_le hκ hsκ.le ha0.le ξ (incl hsκ.le F - G)
  rw [h1] at h2
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 ha0).le]
  have e1 : ε = 4 * κ * a := by rw [ha]; field_simp
  have e2 : ε ^ ((κ:ℝ) - s) = (4 * κ : ℝ) ^ ((κ:ℝ) - s) * (a ^ κ / a ^ s) := by
    rw [e1, Real.mul_rpow (by positivity) ha0.le, Real.rpow_sub ha0, Real.rpow_natCast]
  have e3 : (8 * κ : ℝ) ^ ((κ:ℝ) - s) = 2 ^ ((κ:ℝ) - s) * (4 * κ : ℝ) ^ ((κ:ℝ) - s) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  rw [e2, e3]
  have p1 : (0:ℝ) < 2 ^ ((κ:ℝ) - s) := by positivity
  have p2 : (0:ℝ) < (4 * κ : ℝ) ^ ((κ:ℝ) - s) := by positivity
  have p3 : 0 < a ^ s := by positivity
  have p4 : 0 < a ^ κ := by positivity
  have p5 : 0 < Real.sqrt 2 := by positivity
  have h5 : (Real.sqrt 2 * (2 ^ ((κ:ℝ) - s) * (4 * κ : ℝ) ^ ((κ:ℝ) - s)))⁻¹ *
      (a⁻¹ ^ κ * ‖Dl κ a ξ F‖) * ((4 * κ : ℝ) ^ ((κ:ℝ) - s) * (a ^ κ / a ^ s)) =
      ‖Dl κ a ξ F‖ / (2 ^ ((κ:ℝ) - s) * a ^ s * Real.sqrt 2) := by
    rw [inv_pow]; field_simp
  rw [h5, div_le_iff₀ (by positivity)]
  linarith

/-- [Định lý 6.3, (jet:bounds)] -/
theorem jet_order {E : Finset ℝ} (hE : Set.InjOn ze E) (hne : E.Nonempty) {κ : ℕ} (hsκ : s < κ) :
    ∃ c > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ f : As (κ:ℝ),
      (∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t (J.symm f)) ξ = 0) →
      (∀ ε, 0 < ε → ε ≤ ε₀ → dE E ε (incl hsκ.le (J.symm f)) ≤ C * ‖f‖ * ε ^ ((κ:ℝ) - s)) ∧
      ∃ r : ℝ → ℝ, Tendsto r (𝓝[>] 0) (𝓝 0) ∧ ∀ ε, 0 < ε →
        c * ((E.sup' hne fun ξ => ‖iteratedDeriv κ (fun t => fs t (J.symm f)) ξ‖) - r ε) *
          ε ^ ((κ:ℝ) - s) ≤ dE E ε (incl hsκ.le (J.symm f)) := by
  have hκr : (0:ℝ) < κ := hs.out.trans_lt hsκ
  obtain ⟨C, hC, ε₀, hε₀, hup⟩ := dE_upper hE hsκ
  refine ⟨(Real.sqrt 2 * (8 * κ) ^ ((κ:ℝ) - s))⁻¹, by positivity, C * Real.sqrt 2, by positivity,
    ε₀, hε₀, fun f hf => ⟨fun ε hε hε1 => ?_, ?_⟩⟩
  · refine (hup _ hf ε hε hε1).trans ?_
    have h1 := le_norm_J (J.symm f)
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 : 0 ≤ ε ^ ((κ:ℝ) - s) := by positivity
    calc _ ≤ C * (Real.sqrt 2 * ‖f‖) * ε ^ ((κ:ℝ) - s) := by gcongr
      _ = _ := by ring
  · obtain ⟨ξ, hξ, e⟩ := E.exists_mem_eq_sup' hne
      fun ξ => ‖iteratedDeriv κ (fun t => fs t (J.symm f)) ξ‖
    rw [e]
    refine ⟨fun ε => ‖iteratedDeriv κ (fun t => fs t (J.symm f)) ξ‖ -
      ‖(((ε / (4 * κ))⁻¹ : ℝ) : ℂ) ^ κ * Dl κ (ε / (4 * κ)) ξ (J.symm f)‖, ?_, fun ε hε => ?_⟩
    · have h1 : Tendsto (fun ε : ℝ => ε / (4 * κ)) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun ε : ℝ => ε / (4 * κ)) (𝓝 0) (𝓝 (0 / (4 * κ))) :=
            tendsto_id.div_const _
          rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          have : (0:ℝ) < ε := hε
          show (0:ℝ) < _; positivity
      have h2 := ((Dl_tendsto κ ξ (J.symm f)).comp h1).norm
      have h3 := h2.const_sub ‖iteratedDeriv κ (fun t => fs t (J.symm f)) ξ‖
      rw [sub_self] at h3; exact h3
    · rw [sub_sub_cancel]
      exact dE_lower hsκ (J.symm f) hξ hε

/-- [Định lý 6.3] Khi `v ≠ 0`, `κ - s` là đúng bậc. -/
theorem jet_order_exact {E : Finset ℝ} (hE : Set.InjOn ze E) {κ : ℕ} (hsκ : s < κ) (f : As (κ:ℝ))
    (hf : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t (J.symm f)) ξ = 0)
    (hv : ∃ ξ ∈ E, iteratedDeriv κ (fun t => fs t (J.symm f)) ξ ≠ 0) :
    (fun ε => dE E ε (incl hsκ.le (J.symm f))) =Θ[𝓝[>] 0] fun ε => ε ^ ((κ:ℝ) - s) := by
  obtain ⟨ξ, hξ, hv⟩ := hv
  have hne : E.Nonempty := ⟨ξ, hξ⟩
  obtain ⟨c, hc, C, hC, ε₀, hε₀, h⟩ := jet_order hE hne hsκ
  obtain ⟨h1, r, hr, h2⟩ := h f hf
  set V := E.sup' hne fun ξ => ‖iteratedDeriv κ (fun t => fs t (J.symm f)) ξ‖
  have hV : 0 < V := (norm_pos_iff.2 hv).trans_le
    (Finset.le_sup' (fun ξ => ‖iteratedDeriv κ (fun t => fs t (J.symm f)) ξ‖) hξ)
  constructor
  · refine Asymptotics.IsBigO.of_bound (C * ‖f‖) ?_
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    rw [Real.norm_of_nonneg (dE_nonneg _ _ _), Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _)]
    exact h1 ε hε.1 hε.2
  · refine Asymptotics.IsBigO.of_bound (c * (V / 2))⁻¹ ?_
    filter_upwards [self_mem_nhdsWithin, hr.eventually (gt_mem_nhds (half_pos hV))] with ε hε hrε
    have hε' : (0:ℝ) < ε := hε
    rw [Real.norm_of_nonneg (dE_nonneg _ _ _), Real.norm_of_nonneg (Real.rpow_nonneg hε'.le _),
      ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (h2 ε hε')
    have : 0 ≤ ε ^ ((κ:ℝ) - s) := by positivity
    have h3 : c * (V / 2) ≤ c * (V - r ε) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    nlinarith

end AS

#print axioms AS.jet_order
#print axioms AS.jet_order_exact
