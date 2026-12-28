import KQ6_3e_BoTro_gauge
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Định lý jet:fracthm

Định lý đầy đủ là `AS.jet_fracthm` ở cuối tệp; phần đầu là các bước định lượng.

Định lý jet:fracthm:
* phép đổi tỉ lệ `V ↦ ρ^κ V(·/ρ)` giữ `p = x^κ/κ!` và biến `K_λ` thành `ρ^{κ-s}K_{λ/ρ}`;
* với `η` chẵn, khả tích: `∫η(y)P(λ(x-y))dy = a(λ)P(λx)`, `a(λ)=∫η(y)cos(λy)dy`, `|a| ≤ 1`.

Các bước của Định lý jet:rate nằm ở file KQ6_6.
-/

open Real MeasureTheory Finset

namespace S6Frac

/-- hạt nhân `K_λ(x) = λ^{-s} T(λx)` với `T = R_m P` (phần dư Taylor cấp `m` của `P`). -/
noncomputable def K (T : ℝ → ℝ) (s l x : ℝ) : ℝ := l ^ (-s) * T (l * x)

/-- [Định lý jet:fracthm, (jet:smoothed)] `ρ^κ K_λ(x/ρ) = ρ^{κ-s} K_{λ/ρ}(x)`. -/
theorem kernel_rescale (T : ℝ → ℝ) {s l ρ x : ℝ} (κ : ℝ) (hl : 0 < l) (hρ : 0 < ρ) :
    ρ ^ κ * K T s l (x / ρ) = ρ ^ (κ - s) * K T s (l / ρ) x := by
  unfold K
  have h1 : l * (x / ρ) = l / ρ * x := by ring
  rw [h1, Real.div_rpow hl.le hρ.le, Real.rpow_neg hl.le, Real.rpow_neg hρ.le,
    Real.rpow_sub hρ]
  have : 0 < ρ ^ s := Real.rpow_pos_of_pos hρ s
  field_simp

/-- [Định lý jet:fracthm] `ρ^κ p(x/ρ) = p(x)` với `p(x)=x^κ/κ!`. -/
theorem p_rescale (κ : ℕ) {ρ x : ℝ} (hρ : 0 < ρ) :
    ρ ^ κ * ((x / ρ) ^ κ / κ.factorial) = x ^ κ / κ.factorial := by
  rw [div_pow]; field_simp

/-- [Định lý jet:fracthm] tích phân của hàm lẻ theo `η` chẵn bằng 0:
`∫ η(y) sin(λy) dy = 0`. -/
theorem even_sin_zero (η : ℝ → ℝ) (heven : ∀ y, η (-y) = η y) (l : ℝ) :
    ∫ y, η y * Real.sin (l * y) = 0 := by
  have h : ∫ y, η y * Real.sin (l * y) = ∫ y, η (-y) * Real.sin (l * -y) :=
    (integral_neg_eq_self (fun y => η y * Real.sin (l * y)) volume).symm
  simp only [heven, mul_neg, Real.sin_neg, integral_neg] at h
  linarith

/-- [Định lý jet:fracthm] với `η` chẵn và khả tích:
`∫ η(y) cos(λ(x-y)) dy = a(λ) cos(λx)` và `∫ η(y) sin(λ(x-y)) dy = a(λ) sin(λx)`,
`a(λ) = ∫ η(y) cos(λy) dy`. Do đó `R_m(η*K_λ) = a(λ) K_λ` cho phần lượng giác. -/
theorem conv_trig (η : ℝ → ℝ) (hη : Integrable η) (heven : ∀ y, η (-y) = η y) (l x : ℝ) :
    (∫ y, η y * Real.cos (l * (x - y))) = (∫ y, η y * Real.cos (l * y)) * Real.cos (l * x) ∧
    (∫ y, η y * Real.sin (l * (x - y))) = (∫ y, η y * Real.cos (l * y)) * Real.sin (l * x) := by
  have hc : Integrable (fun y => η y * Real.cos (l * y)) :=
    hη.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun y => by
      simpa using Real.abs_cos_le_one (l * y))
  have hs : Integrable (fun y => η y * Real.sin (l * y)) :=
    hη.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun y => by
      simpa using Real.abs_sin_le_one (l * y))
  have h0 := even_sin_zero η heven l
  constructor
  · have : (fun y => η y * Real.cos (l * (x - y))) =
        fun y => Real.cos (l * x) * (η y * Real.cos (l * y)) +
          Real.sin (l * x) * (η y * Real.sin (l * y)) := by
      funext y; rw [mul_sub, Real.cos_sub]; ring
    rw [this, integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul,
      integral_const_mul, h0]; ring
  · have : (fun y => η y * Real.sin (l * (x - y))) =
        fun y => Real.sin (l * x) * (η y * Real.cos (l * y)) -
          Real.cos (l * x) * (η y * Real.sin (l * y)) := by
      funext y; rw [mul_sub, Real.sin_sub]; ring
    rw [this, integral_sub (hc.const_mul _) (hs.const_mul _), integral_const_mul,
      integral_const_mul, h0]; ring

/-- [Định lý jet:fracthm / jet:rate] `|a(u)| ≤ 1` khi `η ≥ 0`, `∫η = 1`. -/
theorem a_le_one (η : ℝ → ℝ) (hη : Integrable η) (hpos : ∀ y, 0 ≤ η y)
    (h1 : ∫ y, η y = 1) (u : ℝ) : |∫ y, η y * Real.cos (u * y)| ≤ 1 := by
  rw [← Real.norm_eq_abs, ← h1]
  refine norm_integral_le_of_norm_le hη (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hpos y)]
  exact mul_le_of_le_one_right (hpos y) (Real.abs_cos_le_one _)

end S6Frac

#print axioms S6Frac.kernel_rescale
#print axioms S6Frac.p_rescale
#print axioms S6Frac.even_sin_zero
#print axioms S6Frac.conv_trig
#print axioms S6Frac.a_le_one

/-!
# Định lý 6.5 đầy đủ

`AS.jet_fracthm`: với `m < s < m+1`, `lim ε^{s-κ} d_ε(f;E) = β_{s,κ} γ_E(v)`.
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology ComplexConjugate

variable {s : ℝ} [hs : Fact (0 ≤ s)]

/-- Công thức Taylor, đều theo `|x| ≤ 1`. -/
theorem taylor_unif {κ : ℕ} (F : As (κ:ℝ)) (ξ : ℝ)
    (hF : ∀ j < κ, iteratedDeriv j (fun t => fs t F) ξ = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x, |x| ≤ 1 → ‖((ε⁻¹ : ℝ) : ℂ) ^ κ * fs (ξ + ε * x) F -
      iteratedDeriv κ (fun t => fs t F) ξ * pk κ x‖ ≤ η := by
  have hle : ∀ j < κ, (j:ℝ) ≤ κ := fun j hj => by exact_mod_cast hj.le
  let bd : ℝ → ℤ → ℝ := fun ε n => ‖F n‖ * ((4 + κ) * |(n:ℝ)| ^ κ * min 1 (ε * |(n:ℝ)|))
  have hbd0 : ∀ ε ≥ 0, ∀ n, 0 ≤ bd ε n := fun ε hε n => by
    have : 0 ≤ min 1 (ε * |(n:ℝ)|) := le_min zero_le_one (by positivity)
    positivity
  have hbd1 : ∀ ε ≥ 0, ∀ n, bd ε n ≤ (4 + κ) * (‖F n‖ * ws (κ:ℝ) n) := fun ε hε n => by
    have h1 := pow_le_ws (s := (κ:ℝ)) le_rfl n
    calc bd ε n ≤ ‖F n‖ * ((4 + κ) * ws (κ:ℝ) n * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (min_le_left _ _)
            (le_min zero_le_one (by positivity)) (mul_nonneg (by positivity) ((by positivity : (0:ℝ) ≤ _).trans h1))
      _ = _ := by ring
  have hlim : Tendsto (fun ε => ∑' n, bd ε n) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := bd) (g := fun _ : ℤ => (0:ℝ))
      (bound := fun n => (4 + κ) * (‖F n‖ * ws (κ:ℝ) n)) (𝓕 := 𝓝[>] (0:ℝ)) (F.summ.mul_left _)
      (fun n => by
        have h1 : Tendsto (fun ε : ℝ => min 1 (ε * |(n:ℝ)|)) (𝓝 0) (𝓝 (min 1 (0 * |(n:ℝ)|))) :=
          tendsto_const_nhds.min (tendsto_id.mul_const _)
        rw [zero_mul, min_eq_right zero_le_one] at h1
        have h2 := ((h1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul ((4 + κ) * |(n:ℝ)| ^ κ)).const_mul ‖F n‖
        rw [mul_zero, mul_zero] at h2
        exact h2)
      (by
        filter_upwards [self_mem_nhdsWithin] with ε hε n
        have hε' : (0:ℝ) < ε := hε
        rw [Real.norm_of_nonneg (hbd0 ε hε'.le n)]; exact hbd1 ε hε'.le n)
    simpa using h
  filter_upwards [hlim.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with ε h1 hε x hx
  have hε' : (0:ℝ) < ε := hε
  have hr := rem_series F hle ξ (ε * x)
  rw [Finset.sum_eq_zero fun j hj => by
    rw [← iter_fs (hle j (Finset.mem_range.1 hj)), hF j (Finset.mem_range.1 hj), zero_mul], sub_zero] at hr
  have hv := (Dj_summ (s := (κ:ℝ)) (j := κ) le_rfl F ξ).hasSum
  rw [iter_fs le_rfl]
  have hs1 := (hr.mul_left (((ε⁻¹ : ℝ) : ℂ) ^ κ)).sub (hv.mul_right (pk κ x))
  have hsb : Summable (bd ε) := Summable.of_nonneg_of_le (hbd0 ε hε'.le) (hbd1 ε hε'.le) (F.summ.mul_left _)
  refine le_trans ?_ h1.le
  have hee : ((ε⁻¹ : ℝ) : ℂ) ^ κ * (ε:ℂ) ^ κ = 1 := by
    rw [← mul_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ hε'.ne', Complex.ofReal_one, one_pow]
  have := tsum_of_norm_bounded hsb.hasSum (f := fun n : ℤ => ((ε⁻¹ : ℝ) : ℂ) ^ κ *
    (F n * ze ξ ^ n * gr κ (n * (ε * x))) - F n * ((n:ℂ) * Complex.I) ^ κ * ze ξ ^ n * pk κ x)
    (fun n => ?_)
  · rw [hs1.tsum_eq] at this
    push_cast at this ⊢; exact this
  · have e : ((ε⁻¹ : ℝ) : ℂ) ^ κ * (F n * ze ξ ^ n * gr κ (n * (ε * x))) -
        F n * ((n:ℂ) * Complex.I) ^ κ * ze ξ ^ n * pk κ x =
        F n * ze ξ ^ n * (((ε⁻¹ : ℝ) : ℂ) ^ κ * gr (κ + 1) (n * (ε * x))) := by
      rw [gr_succ κ]
      unfold pk
      push_cast at hee ⊢
      linear_combination (F n * ze ξ ^ n * (n:ℂ) ^ κ * Complex.I ^ κ * (x:ℂ) ^ κ / (κ.factorial : ℂ)) * hee
    rw [e, norm_mul, norm_mul, ze_norm, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hε').le]
    set w := (n:ℝ) * (ε * x)
    have hw : |w| ≤ ε * |(n:ℝ)| := by
      simp only [w]; rw [abs_mul, abs_mul, abs_of_pos hε']
      have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ |(n:ℝ)| * ε)
      nlinarith
    have hw0 := abs_nonneg w
    have b1 : ‖gr (κ + 1) w‖ ≤ (4 + κ) * |w| ^ κ := by
      have h2 := gr_succ κ w
      have h3 : gr (κ + 1) w = gr κ w - (Complex.I * w) ^ κ / (κ.factorial : ℂ) := by rw [h2]; ring
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_natCast, Real.norm_eq_abs]
      have hf : (1:ℝ) ≤ κ.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 κ.factorial_ne_zero
      have h4 := div_le_self (pow_nonneg hw0 κ) hf
      have h5 := gr_pow κ w
      linarith
    have b2 : ‖gr (κ + 1) w‖ ≤ (4 + κ) * |w| ^ κ * |w| := by
      have := gr_pow (κ + 1) w
      rw [pow_succ] at this; push_cast at this
      linarith
    have b3 : ‖gr (κ + 1) w‖ ≤ (4 + κ) * |w| ^ κ * min 1 |w| := by
      rcases le_total 1 |w| with h | h
      · rw [min_eq_left h, mul_one]; exact b1
      · rw [min_eq_right h]; exact b2
    calc ε⁻¹ ^ κ * ‖gr (κ + 1) w‖ ≤ ε⁻¹ ^ κ * ((4 + κ) * (ε * |(n:ℝ)|) ^ κ * min 1 (ε * |(n:ℝ)|)) := by
          refine mul_le_mul_of_nonneg_left (b3.trans ?_) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw κ) (by positivity))
            (min_le_min_left _ hw) (le_min zero_le_one hw0) (by positivity)
      _ = _ := by
          rw [mul_pow, inv_pow]
          have : ε ^ κ ≠ 0 := by positivity
          field_simp

/-- Cận dưới. -/
theorem lower_frac {E : Finset ℝ} (hE : Set.InjOn ze E) {κ : ℕ} (hν : 0 < ⌈s⌉₊) (hsκ : s < κ)
    (F : As (κ:ℝ)) (hF : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t F) ξ = 0) {τ : ℝ}
    (hτ : 0 < τ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (beta s κ * gam (fun ξ : E => iteratedDeriv κ (fun t => fs t F) ξ) - τ) *
      ε ^ ((κ:ℝ) - s) ≤ dE E ε (incl hsκ.le F) := by
  set v : E → ℂ := fun ξ => iteratedDeriv κ (fun t => fs t F) ξ
  set γ := gam v
  set r1 := beta s κ * γ - τ
  by_contra hcon
  rw [not_eventually] at hcon
  have hcon' : ∃ᶠ ε in 𝓝[>] (0:ℝ), dE E ε (incl hsκ.le F) < r1 * ε ^ ((κ:ℝ) - s) :=
    hcon.mono fun ε h => not_le.1 h
  have hνκ : ⌈s⌉₊ ≤ κ := Nat.ceil_le.2 hsκ.le
  have hr1 : 0 < r1 := by
    obtain ⟨ε, h1, h2⟩ := (hcon'.and_eventually self_mem_nhdsWithin).exists
    have h2' : (0:ℝ) < ε := h2
    have := (dE_nonneg _ _ _).trans_lt h1
    exact (pos_iff_pos_of_mul_pos this).2 (Real.rpow_pos_of_pos h2' _)
  have hγ : 0 < γ := by
    rcases (gam_nonneg v).lt_or_eq with h | h
    · exact h
    · exfalso
      have : r1 = -τ := by show beta s κ * gam v - τ = _; rw [← h]; ring
      linarith
  obtain ⟨l, hl1, hl2⟩ := gam_dual hE v
  suffices H : InB s κ (r1 / γ) (pk κ) by
    have h1 := beta_le (by positivity) H
    rw [le_div_iff₀ hγ] at h1
    have : r1 = beta s κ * γ - τ := rfl
    linarith
  intro η hη
  set η1 := γ * η / (2 * (‖l‖ + 1))
  have hη1 : 0 < η1 := by positivity
  have hT : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ξ ∈ E, ∀ x, |x| ≤ 1 → ‖((ε⁻¹ : ℝ) : ℂ) ^ κ * fs (ξ + ε * x) F -
      iteratedDeriv κ (fun t => fs t F) ξ * pk κ x‖ ≤ η1 :=
    (Finset.eventually_all _).2 fun ξ hξ => taylor_unif F ξ (hF ξ hξ) hη1
  obtain ⟨ε, h1, h2, h3⟩ := (hcon'.and_eventually (hT.and (Ioc_mem_nhdsGT one_pos))).exists
  have hε := h3.1
  obtain ⟨_, ⟨G, hG, rfl⟩, h4⟩ := exists_lt_of_csInf_lt
    (s := (fun G : As s => ‖J (incl hsκ.le F - G)‖) '' {G | OnZ E ε G}) ⟨_, 0, OnZ.zero E ε, rfl⟩ h1
  set u : As s := J (incl hsκ.le F - G) with hu
  have hU : J.symm u = incl hsκ.le F - G := J.symm_apply_apply _
  have hjet : ∀ ξ ∈ E, ∀ j < ⌈s⌉₊, Dj j (J.symm u) ξ = 0 := by
    intro ξ hξ j hj
    rw [← iter_fs (lt_nu hj)]
    have : (fun t => fs t (J.symm u)) =ᶠ[𝓝 ξ] fun t => fs t F := by
      filter_upwards [Metric.ball_mem_nhds ξ (half_pos hε)] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := hG ξ hξ (t - ξ) ht
      rw [add_sub_cancel] at this
      rw [hU, map_sub, this, sub_zero, incl_fs]
    rw [this.iteratedDeriv_eq]; exact hF ξ hξ j (hj.trans_le hνκ)
  let w : ℤ → E → ℂ := fun n ξ => it κ * bt κ (ze ξ ^ n)
  have hw : ∀ n, ‖l (w n)‖ ≤ 1 := fun n =>
    (hl1 _).trans (gam_bt (z := fun ξ : E => ze ξ ^ n) (subset_closure ⟨n, rfl⟩))
  set D : ℂ := ((ε⁻¹ : ℝ) : ℂ) ^ κ / (γ : ℂ)
  have hDn : ‖D‖ = ε⁻¹ ^ κ / γ := by
    rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hε).le,
      Real.norm_of_nonneg hγ.le]
  obtain ⟨N, a', l', k1, k2, k3⟩ := series_fin (κ := κ) hν u hε h3.2 (fun n => l (w n)) hw D (half_pos hη)
  refine ⟨N, a', l', k1, k2.trans ?_, fun x hx => ?_⟩
  · rw [hDn]
    have e1 : ε⁻¹ ^ κ * ε ^ s * ε ^ ((κ:ℝ) - s) = 1 := by
      rw [mul_assoc, ← Real.rpow_add hε, add_sub_cancel, Real.rpow_natCast, inv_pow,
        inv_mul_cancel₀ (by positivity)]
    calc _ ≤ ε⁻¹ ^ κ / γ * ε ^ s * (r1 * ε ^ ((κ:ℝ) - s)) := by
          refine mul_le_mul_of_nonneg_left h4.le (by positivity)
      _ = (ε⁻¹ ^ κ * ε ^ s * ε ^ ((κ:ℝ) - s)) * r1 / γ := by ring
      _ = _ := by rw [e1, one_mul]
  · have hx1 : |x| ≤ 1 := by linarith
    have hy : |ε * x| ≤ ε / 2 := by rw [abs_mul, abs_of_pos hε]; nlinarith
    have hy1 : |ε * x| ≤ 1 := by linarith [h3.2]
    let Sv : E → ℂ := fun ξ => (fs (ξ + ε * x) F + (-1) ^ κ * fs (ξ - ε * x) F) / 2
    have hS : HasSum (fun n : ℤ => (u n * (it κ)⁻¹ * gp κ ⌈s⌉₊ (n * (ε * x))) • w n) Sv := by
      rw [Pi.hasSum]; intro ξ
      have h := half_series κ u (fun j hj => lt_nu hj) (ξ:ℝ) hy1 (hjet ξ ξ.2)
      rw [hU, map_sub, map_sub, incl_fs, incl_fs, hG.closed hε ξ.2 hy, sub_eq_add_neg (ξ:ℝ),
        hG.closed hε ξ.2 (y := -(ε * x)) (by rwa [abs_neg]), sub_zero, sub_zero, ← sub_eq_add_neg] at h
      refine (hs_congr fun n => ?_).1 h
      simp only [Pi.smul_apply, smul_eq_mul, w]
      have := mul_inv_cancel₀ (it_ne κ)
      linear_combination -(u n * bt κ (ze ξ ^ n) * gp κ ⌈s⌉₊ (n * (ε * x))) * this
    have hlS := l.hasSum hS
    have e1 : ∑' n : ℤ, u n * l (w n) * (it κ)⁻¹ * gp κ ⌈s⌉₊ (n * (ε * x)) = l Sv := by
      rw [← hlS.tsum_eq]
      refine tsum_congr fun n => ?_
      rw [map_smul, smul_eq_mul]; ring
    have k4 := k3 x hx
    rw [e1] at k4
    have k5 : ‖D * l Sv - pk κ x‖ ≤ η / 2 := by
      have e2 : D * l Sv - pk κ x = (γ:ℂ)⁻¹ * l ((((ε⁻¹ : ℝ) : ℂ) ^ κ) • Sv - pk κ x • v) := by
        have hγc : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
        rw [map_sub, map_smul, map_smul, hl2, smul_eq_mul, smul_eq_mul]
        show D * l Sv - pk κ x = (γ:ℂ)⁻¹ * (((ε⁻¹ : ℝ) : ℂ) ^ κ * l Sv - pk κ x * (γ:ℂ))
        simp only [D, div_eq_mul_inv]
        linear_combination (pk κ x) * inv_mul_cancel₀ hγc
      have e3 : ‖(((ε⁻¹ : ℝ) : ℂ) ^ κ) • Sv - pk κ x • v‖ ≤ η1 := by
        rw [pi_norm_le_iff_of_nonneg hη1.le]
        intro ξ
        have q1 := h2 ξ ξ.2 x hx1
        have q2 := h2 ξ ξ.2 (-x) (by rwa [abs_neg])
        rw [half_ev, mul_neg, ← sub_eq_add_neg] at q2
        have hσ : ((-1:ℂ) ^ κ) * (-1) ^ κ = 1 := by rw [← mul_pow]; simp
        have e4 : ((((ε⁻¹ : ℝ) : ℂ) ^ κ) • Sv - pk κ x • v) ξ =
            ((((ε⁻¹ : ℝ) : ℂ) ^ κ * fs (ξ + ε * x) F - v ξ * pk κ x) +
            (-1) ^ κ * (((ε⁻¹ : ℝ) : ℂ) ^ κ * fs (ξ - ε * x) F - v ξ * ((-1) ^ κ * pk κ x))) / 2 := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Sv]
          linear_combination (v ξ * pk κ x / 2) * hσ
        rw [e4, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have q1' : ‖((ε⁻¹ : ℝ) : ℂ) ^ κ * fs (ξ + ε * x) F - v ξ * pk κ x‖ ≤ η1 := q1
        have q2' : ‖((ε⁻¹ : ℝ) : ℂ) ^ κ * fs (ξ - ε * x) F - v ξ * ((-1) ^ κ * pk κ x)‖ ≤ η1 := q2
        linarith
      rw [e2, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ.le]
      calc _ ≤ γ⁻¹ * (‖l‖ * η1) := by
            refine mul_le_mul_of_nonneg_left ((l.le_opNorm _).trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left e3 (norm_nonneg _)
        _ ≤ γ⁻¹ * ((‖l‖ + 1) * η1) := by gcongr; linarith
        _ = _ := by simp only [η1]; field_simp
    calc _ = ‖(∑ j, a' j * (Kf s κ (l' j) x : ℂ) - D * l Sv) + (D * l Sv - pk κ x)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add k4 k5
      _ = η := add_halves η

/-- Cận trên theo `β`. -/
theorem upper_frac {E : Finset ℝ} (hE : Set.InjOn ze E) {κ : ℕ} (hν : 0 < ⌈s⌉₊) (hsκ : s < κ)
    (F : As (κ:ℝ)) (hF : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t F) ξ = 0) {τ : ℝ}
    (hτ : 0 < τ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), dE E ε (incl hsκ.le F) ≤
      (beta s κ * gam (fun ξ : E => iteratedDeriv κ (fun t => fs t F) ξ) + τ) * ε ^ ((κ:ℝ) - s) := by
  set v : E → ℂ := fun ξ => iteratedDeriv κ (fun t => fs t F) ξ
  have hb := beta_nonneg (s := s) κ
  have hg := gam_nonneg v
  set B := beta s κ
  set γ := gam v
  set η := min 1 (τ / (2 * (B + γ + 1)))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (B + γ + 1) ≤ τ / 2 := by
    calc _ ≤ τ / (2 * (B + γ + 1)) * (B + γ + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  obtain ⟨r, ⟨hr0, hrB⟩, hr⟩ := exists_lt_of_csInf_lt (beta_ne hν hsκ) (lt_add_of_pos_right (beta s κ) hη)
  obtain ⟨R, c, z, hz, hrep, hc⟩ := gam_rep hE κ v hη
  have := upper_core hE hsκ F hF hr0.le hrB c z hz hrep hc (half_pos hτ)
  filter_upwards [this, self_mem_nhdsWithin] with ε h hε
  have hε' : (0:ℝ) < ε := hε
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε'.le _))
  have hr' : r ≤ B + η := hr.le
  have h1 : r * (γ + η) ≤ (B + η) * (γ + η) := mul_le_mul_of_nonneg_right hr' (by positivity)
  nlinarith

/-- Giới hạn, với mọi `s > 0`. -/
theorem jet_limit {E : Finset ℝ} (hE : Set.InjOn ze E) {κ : ℕ} (hν : 0 < ⌈s⌉₊) (hsκ : s < κ)
    (F : As (κ:ℝ)) (hF : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t F) ξ = 0) :
    Tendsto (fun ε => ε ^ (s - κ) * dE E ε (incl hsκ.le F)) (𝓝[>] 0)
      (𝓝 (beta s κ * gam (fun ξ : E => iteratedDeriv κ (fun t => fs t F) ξ))) := by
  rw [Metric.tendsto_nhds]
  intro τ hτ
  filter_upwards [lower_frac hE hν hsκ F hF (half_pos hτ), upper_frac hE hν hsκ F hF (half_pos hτ),
    self_mem_nhdsWithin] with ε h1 h2 hε
  have hε' : (0:ℝ) < ε := hε
  have e : ε ^ (s - κ) * ε ^ ((κ:ℝ) - s) = 1 := by
    rw [← Real.rpow_add hε', show s - κ + ((κ:ℝ) - s) = 0 by ring, Real.rpow_zero]
  have hp : 0 ≤ ε ^ (s - κ) := Real.rpow_nonneg hε'.le _
  have h3 := mul_le_mul_of_nonneg_left h1 hp
  have h4 := mul_le_mul_of_nonneg_left h2 hp
  rw [mul_left_comm, e, mul_one] at h3 h4
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- [Định lý 6.5, (jet:fraclim)] -/
theorem jet_fracthm {m : ℕ} (hm : (m:ℝ) < s) (_hm1 : s < m + 1) {E : Finset ℝ} (hE : Set.InjOn ze E)
    {κ : ℕ} (hsκ : s < κ) (f : As (κ:ℝ))
    (hf : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t (J.symm f)) ξ = 0) :
    Tendsto (fun ε => ε ^ (s - κ) * dE E ε (incl hsκ.le (J.symm f))) (𝓝[>] 0)
      (𝓝 (beta s κ * gam (fun ξ : E => iteratedDeriv κ (fun t => fs t (J.symm f)) ξ))) :=
  jet_limit hE (Nat.ceil_pos.2 (lt_of_le_of_lt (Nat.cast_nonneg m) hm)) hsκ _ hf

/-- Khi `m < s < m+1` thì `⌈s⌉ = m+1`: `K_λ` đúng là `λ^{-s}𝓡_m[P(λ·)]`. -/
theorem ceil_eq {m : ℕ} (hm : (m:ℝ) < s) (hm1 : s < m + 1) : ⌈s⌉₊ = m + 1 :=
  (Nat.ceil_eq_iff (Nat.succ_ne_zero m)).2 ⟨by simpa using hm, by push_cast; exact hm1.le⟩

end AS

#print axioms AS.jet_fracthm
