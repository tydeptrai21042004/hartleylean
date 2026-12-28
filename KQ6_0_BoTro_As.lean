import KQ5_1_DinhLy_spec
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Bổ trợ mục 6: đại số `A_s`

`As s` là `ℓ¹_{w_s}(ℤ)`, `w_s(n) = (1+|n|)^s`; hàm ứng với `F` là `fs t F = Σ F(n) e^{int}` (bài viết
dùng `e^{-int}`; đổi `n ↦ -n` không đổi chuẩn). Kết quả chính:
* `iter_fs`: đạo hàm cấp `j ≤ s` tính từng số hạng, `‖F^{(j)}‖_∞ ≤ ‖F‖`;
* `cut`: với `φ ∈ C^L_c`, phần tử của `A_s` bằng `φ((t-ξ)/ε)` trên `|t-ξ| ≤ π`;
* `cut_weighted`: ước lượng hệ số, dùng cho (jet:local) và (jet:tail);
* `cas_fs`: `Hf(t) = fs t (J⁻¹f)`.
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology
open scoped FourierTransform

/-- `w_s(n) = (1+|n|)^s`. -/
noncomputable def ws (s : ℝ) : ℤ → ℝ := fun n => (1 + |(n:ℝ)|) ^ s

theorem base_pos (x : ℝ) : 0 < 1 + |x| := by positivity
theorem base_ge (x : ℝ) : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]

theorem ws_isW {s : ℝ} (hs : 0 ≤ s) : IsW (ws s) where
  one_le n := Real.one_le_rpow (base_ge _) hs
  zero := by simp [ws]
  submul m n := by
    unfold ws
    rw [← Real.mul_rpow (base_pos _).le (base_pos _).le]
    refine Real.rpow_le_rpow (base_pos _).le ?_ hs
    push_cast
    nlinarith [abs_add_le (m:ℝ) n, abs_nonneg (m:ℝ), abs_nonneg (n:ℝ),
      mul_nonneg (abs_nonneg (m:ℝ)) (abs_nonneg (n:ℝ))]

instance {s : ℝ} [h : Fact (0 ≤ s)] : Fact (IsW (ws s)) := ⟨ws_isW h.out⟩
instance {s : ℝ} : Fact (∃ ρ, QuasiSym (ws s) ρ) := ⟨⟨1, fun n => by simp [ws]⟩⟩

/-- Đại số `A_s`. -/
abbrev As (s : ℝ) [Fact (0 ≤ s)] : Type := A (ws s)

variable {s : ℝ} [hs : Fact (0 ≤ s)]

/-- `ζ_t = e^{it}`. -/
noncomputable def ze (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

/-- Giá trị của `F` tại `t`. -/
noncomputable def fs (t : ℝ) : As s →ₐ[ℂ] ℂ := chiHom (adm_circle (w := ws s) t)

theorem fs_apply (t : ℝ) (F : As s) : fs t F = ∑' n, F n * ze t ^ n := rfl
theorem fs_E (t : ℝ) (n : ℤ) : fs t (E n : As s) = ze t ^ n := chi_E _ _
theorem ze_norm (t : ℝ) (n : ℤ) : ‖ze t ^ n‖ = 1 := by
  rw [norm_zpow, ze, Complex.norm_exp_ofReal_mul_I, one_zpow]
theorem ze_ne (t : ℝ) : ze t ≠ 0 := Complex.exp_ne_zero _
theorem ze_zpow (t : ℝ) (n : ℤ) : ze t ^ n = Complex.exp ((n : ℂ) * Complex.I * t) := by
  unfold ze; rw [← Complex.exp_int_mul]; congr 1; ring
theorem ze_add (t u : ℝ) : ze (t + u) = ze t * ze u := by
  unfold ze; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem ze_period (t : ℝ) (k : ℤ) : ze (t + 2 * Real.pi * k) = ze t := by
  unfold ze
  rw [show ((t + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I =
    t * Complex.I + k * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem fs_le (t : ℝ) (F : As s) : ‖fs t F‖ ≤ ‖F‖ := chi_norm_le (adm_circle t) F
theorem fs_period (t : ℝ) (k : ℤ) (F : As s) : fs (t + 2 * Real.pi * k) F = fs t F := by
  rw [fs_apply, fs_apply, ze_period]
theorem ext_fs {F G : As s} (h : ∀ t, fs t F = fs t G) : F = G := ext_fourier h

/-- Mọi `t` viết được `ξ + x + 2πk`, `|x| ≤ π`. -/
theorem exists_loc (ξ t : ℝ) : ∃ x : ℝ, |x| ≤ Real.pi ∧ ∃ k : ℤ, t = ξ + x + 2 * Real.pi * k := by
  have hp := Real.pi_pos
  set k := round ((t - ξ) / (2 * Real.pi))
  have h := abs_sub_round ((t - ξ) / (2 * Real.pi))
  refine ⟨t - ξ - 2 * Real.pi * k, ?_, k, by ring⟩
  have e : t - ξ - 2 * Real.pi * k = 2 * Real.pi * ((t - ξ) / (2 * Real.pi) - k) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi)]
  nlinarith

theorem ext_loc (ξ : ℝ) {F G : As s} (h : ∀ x, |x| ≤ Real.pi → fs (ξ + x) F = fs (ξ + x) G) :
    F = G := ext_fs fun t => by
  obtain ⟨x, hx, k, rfl⟩ := exists_loc ξ t
  rw [fs_period, fs_period, h x hx]

theorem summ_abs (F : As s) : Summable fun n => ‖F n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => le_mul_of_one_le_right (norm_nonneg _) ((ws_isW hs.out).one_le n)) F.summ

/-! ### Đạo hàm -/

/-- `Σ F(n)(in)^j e^{int}`. -/
noncomputable def Dj (j : ℕ) (F : As s) (t : ℝ) : ℂ :=
  ∑' n : ℤ, F n * ((n : ℂ) * Complex.I) ^ j * ze t ^ n

theorem pow_le_ws {j : ℕ} (hj : (j:ℝ) ≤ s) (n : ℤ) : |(n:ℝ)| ^ j ≤ ws s n := by
  unfold ws
  calc |(n:ℝ)| ^ j ≤ (1 + |(n:ℝ)|) ^ j :=
        pow_le_pow_left₀ (abs_nonneg _) (by linarith) j
    _ = (1 + |(n:ℝ)|) ^ (j:ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (base_ge _) hj

theorem Dj_term {j : ℕ} (hj : (j:ℝ) ≤ s) (F : As s) (t : ℝ) (n : ℤ) :
    ‖F n * ((n : ℂ) * Complex.I) ^ j * ze t ^ n‖ ≤ ‖F n‖ * ws s n := by
  rw [norm_mul, ze_norm, mul_one, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (pow_le_ws hj n) (norm_nonneg _)

theorem Dj_summ {j : ℕ} (hj : (j:ℝ) ≤ s) (F : As s) (t : ℝ) :
    Summable fun n : ℤ => F n * ((n : ℂ) * Complex.I) ^ j * ze t ^ n :=
  Summable.of_norm_bounded F.summ (Dj_term hj F t)

theorem Dj_le {j : ℕ} (hj : (j:ℝ) ≤ s) (F : As s) (t : ℝ) : ‖Dj j F t‖ ≤ ‖F‖ :=
  tsum_of_norm_bounded F.summ.hasSum (Dj_term hj F t)

theorem Dj_zero (F : As s) (t : ℝ) : Dj 0 F t = fs t F := by
  rw [fs_apply]; unfold Dj; simp

theorem Dj_add {j : ℕ} (hj : (j:ℝ) ≤ s) (F G : As s) (t : ℝ) :
    Dj j (F + G) t = Dj j F t + Dj j G t := by
  unfold Dj
  rw [← (Dj_summ hj F t).tsum_add (Dj_summ hj G t)]
  exact tsum_congr fun n => by rw [L1w.add_apply]; ring

theorem Dj_smul (j : ℕ) (c : ℂ) (F : As s) (t : ℝ) : Dj j (c • F) t = c * Dj j F t := by
  unfold Dj
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by rw [L1w.smul_apply]; ring

theorem Dj_sub {j : ℕ} (hj : (j:ℝ) ≤ s) (F G : As s) (t : ℝ) :
    Dj j (F - G) t = Dj j F t - Dj j G t := by
  rw [show F - G = F + (-1 : ℂ) • G by rw [neg_one_smul, sub_eq_add_neg], Dj_add hj, Dj_smul]; ring

theorem Dj_E (j : ℕ) (n : ℤ) (t : ℝ) :
    Dj j (E n : As s) t = ((n : ℂ) * Complex.I) ^ j * ze t ^ n := by
  unfold Dj
  rw [tsum_eq_single n fun k hk => by rw [E_apply, if_neg hk]; simp, E_apply, if_pos rfl, one_mul]

theorem ze_deriv (n : ℤ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ze t ^ n) ((n : ℂ) * Complex.I * ze t ^ n) t := by
  have h : HasDerivAt (fun t : ℝ => (n : ℂ) * Complex.I * (t : ℂ)) ((n : ℂ) * Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((n : ℂ) * Complex.I)
  have h2 := h.cexp
  simp only [ze_zpow]
  convert h2 using 1; ring

theorem Dj_deriv {j : ℕ} (hj : ((j + 1 : ℕ) : ℝ) ≤ s) (F : As s) (t : ℝ) :
    HasDerivAt (Dj j F) (Dj (j + 1) F t) t := by
  have hj' : (j:ℝ) ≤ s := le_trans (by push_cast; linarith) hj
  refine hasDerivAt_tsum (g := fun (n : ℤ) (t : ℝ) => F n * ((n : ℂ) * Complex.I) ^ j * ze t ^ n)
    F.summ (fun n y => ?_) (fun n y => Dj_term hj F y n) (Dj_summ hj' F 0) t
  convert (ze_deriv n y).const_mul (F n * ((n : ℂ) * Complex.I) ^ j) using 1
  rw [pow_succ]; ring

theorem Dj_cont {j : ℕ} (hj : (j:ℝ) ≤ s) (F : As s) : Continuous (Dj j F) := by
  refine continuous_tsum (fun n => ?_) F.summ fun n t => Dj_term hj F t n
  simp only [ze_zpow]; fun_prop

/-- Đạo hàm cấp `j ≤ s` tính từng số hạng. -/
theorem iter_fs {j : ℕ} (hj : (j:ℝ) ≤ s) (F : As s) :
    iteratedDeriv j (fun t => fs t F) = Dj j F := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; funext t; exact (Dj_zero F t).symm
  | succ j ih =>
    have hj' : (j:ℝ) ≤ s := le_trans (by push_cast; linarith) hj
    rw [iteratedDeriv_succ, ih hj']
    funext t; exact (Dj_deriv hj F t).deriv

theorem fs_contDiff {m : ℕ} (hm : (m:ℝ) ≤ s) (F : As s) : ContDiff ℝ m (fun t => fs t F) := by
  refine contDiff_iff_iteratedDeriv.2 ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h : (j:ℝ) ≤ s := le_trans (by exact_mod_cast hj) hm
    rw [iter_fs h]; exact Dj_cont h F
  · have h : ((j + 1 : ℕ):ℝ) ≤ s := le_trans (by exact_mod_cast hj) hm
    have h' : (j:ℝ) ≤ s := le_trans (by push_cast; linarith) h
    rw [iter_fs h']; exact fun t => (Dj_deriv h F t).differentiableAt

/-! ### Hartley -/

/-- `Hu(t) = Σ u(n) cas(nt)` là hàm ứng với `J⁻¹u ∈ A_s`. -/
theorem cas_fs (u : As s) (t : ℝ) : fs t (J.symm u) = ∑' n : ℤ, u n * ccas (n * t) := by
  have h1 := chi_summable (adm_circle (w := ws s) t) u
  have h2 := chi_summable (adm_circle (w := ws s) (-t)) u
  have e : J.symm u = β • u + α • R u := rfl
  rw [e, map_add, map_smul, map_smul]
  have e3 : fs t (R u) = fs (-t) u := by
    show chi _ _ = chi _ _
    rw [chi_R, ← Complex.exp_neg]; congr 2; push_cast; ring
  rw [e3, smul_eq_mul, smul_eq_mul]
  show β * (∑' n, _) + α * (∑' n, _) = _
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (h1.of_norm.mul_left β).tsum_add (h2.of_norm.mul_left α)]
  refine tsum_congr fun n => ?_
  rw [← alpha_beta_cas]
  show β * (u n * ze t ^ n) + α * (u n * ze (-t) ^ n) = _
  rw [ze_zpow, ze_zpow]
  rw [show (n : ℂ) * Complex.I * t = n * t * Complex.I by ring,
    show (n : ℂ) * Complex.I * ((-t : ℝ) : ℂ) = -(n * t * Complex.I) by push_cast; ring]
  ring

/-! ### Tổng `ε Σ (1+ε|n|)^{-p}` -/

theorem ker_step {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (k : ℕ) :
    ε * (1 + ε * ((k:ℝ) + 1)) ^ (-p) ≤
      1 / (p - 1) * ((1 + ε * k) ^ (1 - p) - (1 + ε * ((k:ℝ) + 1)) ^ (1 - p)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  set y := 1 + ε * ((k:ℝ) + 1) with hy
  have hy0 : 0 < y := by positivity
  have hz : 1 + ε * k = y * (1 - ε / y) := by field_simp; rw [hy]; ring
  have hz0 : 0 < 1 + ε * (k:ℝ) := by positivity
  have hr : 0 < 1 - ε / y := by
    rw [hz] at hz0; exact (pos_iff_pos_of_mul_pos hz0).1 hy0
  have h1 : 1 + (p - 1) * (ε / y) ≤ (1 - ε / y) ^ (1 - p) := by
    rw [Real.rpow_def_of_pos hr]
    have h2 := Real.log_le_sub_one_of_pos hr
    have h3 := Real.add_one_le_exp (Real.log (1 - ε / y) * (1 - p))
    nlinarith
  rw [hz, Real.mul_rpow hy0.le hr.le]
  have hyp : 0 < y ^ (1 - p) := Real.rpow_pos_of_pos hy0 _
  have e : y ^ (-p) = y ^ (1 - p) / y := by
    rw [show -p = (1 - p) - 1 by ring, Real.rpow_sub_one hy0.ne']
  rw [e, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left h1 hyp.le
  calc ε * (y ^ (1 - p) / y) * (p - 1) = y ^ (1 - p) * (1 + (p - 1) * (ε / y)) - y ^ (1 - p) := by
        ring
    _ ≤ _ := by linarith

theorem ker_sum {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Summable (fun n : ℤ => ε * (1 + ε * |(n:ℝ)|) ^ (-p)) ∧
      ∑' n : ℤ, ε * (1 + ε * |(n:ℝ)|) ^ (-p) ≤ 1 + 2 / (p - 1) := by
  set g : ℕ → ℝ := fun k => ε * (1 + ε * ((k:ℝ) + 1)) ^ (-p)
  have hg0 : ∀ k, 0 ≤ g k := fun k => by positivity
  have hpart : ∀ N, ∑ k ∈ Finset.range N, g k ≤ 1 / (p - 1) := fun N => by
    have h1 : ∑ k ∈ Finset.range N, g k ≤ 1 / (p - 1) * (1 - (1 + ε * N) ^ (1 - p)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have := ker_step hp hε N
        push_cast
        have e : 1 / (p - 1) * (1 - (1 + ε * ((N:ℝ) + 1)) ^ (1 - p)) =
          1 / (p - 1) * (1 - (1 + ε * N) ^ (1 - p)) +
          1 / (p - 1) * ((1 + ε * N) ^ (1 - p) - (1 + ε * ((N:ℝ) + 1)) ^ (1 - p)) := by ring
        rw [e]; exact add_le_add ih this
    refine h1.trans ?_
    have : 0 < (1 + ε * (N:ℝ)) ^ (1 - p) := by positivity
    have h2 : 0 < 1 / (p - 1) := by have : 0 < p - 1 := by linarith
                                    positivity
    nlinarith
  have hgs : Summable g := summable_of_sum_range_le hg0 hpart
  have hgt : ∑' k, g k ≤ 1 / (p - 1) := Real.tsum_le_of_sum_range_le hg0 hpart
  set f : ℤ → ℝ := fun n => ε * (1 + ε * |(n:ℝ)|) ^ (-p)
  have h1 : HasSum (fun n : ℕ => f n) (∑' k, g k + ε) := by
    have : HasSum (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) (∑' k, g k) := by
      convert hgs.hasSum using 2 with n
      simp only [f, g]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; push_cast; rfl
    have := (hasSum_nat_add_iff (f := fun n : ℕ => f n) 1).1 this
    simpa [f] using this
  have h2 : HasSum (fun n : ℕ => f (-((n:ℤ) + 1))) (∑' k, g k) := by
    convert hgs.hasSum using 2 with n
    simp only [f, g]
    rw [show ((-((n:ℤ) + 1) : ℤ) : ℝ) = -((n:ℝ) + 1) by push_cast; ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have h := HasSum.of_nat_of_neg_add_one h1 h2
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  have : 2 / (p - 1) = 1 / (p - 1) + 1 / (p - 1) := by ring
  linarith

/-! ### Hàm cắt ở tỉ lệ `ε` -/

/-- `φ ∈ C^L`, giá trong `[-R,R]`, `|φ|, |φ^{(L)}| ≤ M`. -/
structure Cut (L : ℕ) (R M : ℝ) (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ L φ
  supp : ∀ x, R < |x| → φ x = 0
  b0 : ∀ x, ‖φ x‖ ≤ M
  bL : ∀ x, ‖iteratedDeriv L φ x‖ ≤ M

theorem iter_zero {R : ℝ} {φ : ℝ → ℂ} (h : ∀ x, R < |x| → φ x = 0) (n : ℕ) {x : ℝ} (hx : R < |x|) :
    iteratedDeriv n φ x = 0 := by
  have h1 : φ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact h y hy
  rw [h1.iteratedDeriv_eq n]; simp [iteratedDeriv_const]

theorem supp_cpt {R : ℝ} {g : ℝ → ℂ} (h : ∀ x, R < |x| → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx => h x (by
    by_contra hc; exact hx (abs_le.1 (not_lt.1 hc)))

theorem four_le {R M : ℝ} (hR : 0 ≤ R) {g : ℝ → ℂ} (h : ∀ x, R < |x| → g x = 0)
    (hM : ∀ x, ‖g x‖ ≤ M) (y : ℝ) : ‖𝓕 g y‖ ≤ 2 * R * M := by
  refine (Real.norm_fourier_le_integral_norm g y).trans ?_
  have h1 : ∫ x in Set.Icc (-R) R, ‖g x‖ = ∫ x, ‖g x‖ :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [h x (by by_contra hc; exact hx (abs_le.1 (not_lt.1 hc))), norm_zero]
  rw [← h1]
  have h2 := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := Set.Icc (-R) R) (f := fun x => ‖g x‖) (C := M) (by simp) fun x _ => by
      rw [norm_norm]; exact hM x
  refine (le_abs_self _).trans (h2.trans (le_of_eq ?_))
  rw [Real.volume_real_Icc_of_le (by linarith)]; ring

theorem four_decay {L : ℕ} {R M : ℝ} (hR : 0 ≤ R) {φ : ℝ → ℂ} (h : Cut L R M φ) (y : ℝ) :
    ‖𝓕 φ y‖ * (1 + |2 * Real.pi * y|) ^ L ≤ 2 ^ (L + 2) * R * M := by
  have hint : ∀ n : ℕ, n ≤ (L : ℕ∞) → MeasureTheory.Integrable (iteratedDeriv n φ) := fun n hn =>
    (h.smooth.continuous_iteratedDeriv n (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      (supp_cpt fun x hx => iter_zero h.supp n hx)
  have h1 := congrFun (Real.fourier_iteratedDeriv (N := L) (by exact_mod_cast h.smooth) hint
    (n := L) le_rfl) y
  have h2 := four_le hR (fun x hx => iter_zero h.supp L hx) h.bL y
  have h3 := four_le hR h.supp h.b0 y
  rw [h1, norm_smul, norm_pow, show 2 * (Real.pi : ℂ) * Complex.I * y =
    ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs] at h2
  set u := |2 * Real.pi * y|
  have hu : 0 ≤ u := abs_nonneg _
  have h4 : (1 + u) ^ L ≤ 2 ^ L * (1 + u ^ L) := by
    rcases le_total u 1 with h | h
    · calc (1 + u) ^ L ≤ 2 ^ L := pow_le_pow_left₀ (by positivity) (by linarith) L
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hu L])
    · calc (1 + u) ^ L ≤ (2 * u) ^ L := pow_le_pow_left₀ (by positivity) (by linarith) L
        _ = 2 ^ L * u ^ L := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ‖𝓕 φ y‖ * (1 + u) ^ L ≤ ‖𝓕 φ y‖ * (2 ^ L * (1 + u ^ L)) :=
        mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = 2 ^ L * (‖𝓕 φ y‖ + u ^ L * ‖𝓕 φ y‖) := by ring
    _ ≤ 2 ^ L * (2 * R * M + 2 * R * M) :=
        mul_le_mul_of_nonneg_left (add_le_add h3 h2) (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- Hệ số Fourier của `φ((t-ξ)/ε)`. -/
noncomputable def cf (φ : ℝ → ℂ) (ε ξ : ℝ) (n : ℤ) : ℂ :=
  ((ε / (2 * Real.pi) : ℝ) : ℂ) * 𝓕 φ (ε * n / (2 * Real.pi)) * ze ξ ^ (-n)

theorem cf_le {L : ℕ} {R M : ℝ} (hR : 0 ≤ R) {φ : ℝ → ℂ} (h : Cut L R M φ) {ε : ℝ} (hε : 0 < ε)
    (ξ : ℝ) (n : ℤ) :
    ‖cf φ ε ξ n‖ ≤ 2 ^ (L + 2) * R * M * (ε * (1 + ε * |(n:ℝ)|) ^ (-(L:ℝ))) := by
  have hp := Real.pi_gt_three
  have h1 := four_decay hR h (ε * n / (2 * Real.pi))
  have e : |2 * Real.pi * (ε * n / (2 * Real.pi))| = ε * |(n:ℝ)| := by
    rw [show 2 * Real.pi * (ε * n / (2 * Real.pi)) = ε * n by field_simp, abs_mul, abs_of_pos hε]
  rw [e] at h1
  have hb : 0 < 1 + ε * |(n:ℝ)| := by positivity
  rw [cf, norm_mul, ze_norm, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), Real.rpow_neg hb.le, Real.rpow_natCast]
  have h2 : ‖𝓕 φ (ε * n / (2 * Real.pi))‖ ≤ 2 ^ (L + 2) * R * M * ((1 + ε * |(n:ℝ)|) ^ L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact h1
  have h3 : ε / (2 * Real.pi) ≤ ε := div_le_self hε.le (by linarith)
  calc _ ≤ ε * (2 ^ (L + 2) * R * M * ((1 + ε * |(n:ℝ)|) ^ L)⁻¹) :=
        mul_le_mul h3 h2 (norm_nonneg _) hε.le
    _ = _ := by ring

/-- Hằng số `C_{L,s}`. -/
noncomputable def CL (L : ℕ) (s : ℝ) : ℝ := 1 + 2 / (L - s - 1)

/-- `Σ |c_l|(1+|l+k|)^s ≤ C ε^{-s}(1+ε|k|)^s`. -/
theorem cut_weighted {L : ℕ} (hL : s + 1 < L) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) {φ : ℝ → ℂ}
    (h : Cut L R M φ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ξ : ℝ) (k : ℤ) :
    Summable (fun n : ℤ => ‖cf φ ε ξ n‖ * ws s (n + k)) ∧
      ∑' n : ℤ, ‖cf φ ε ξ n‖ * ws s (n + k) ≤
        2 ^ (L + 2) * R * M * CL L s * (ε ^ (-s) * (1 + ε * |(k:ℝ)|) ^ s) := by
  obtain ⟨g1, g2⟩ := ker_sum (p := L - s) (by linarith) hε hε1
  set B := 2 ^ (L + 2) * R * M * (ε ^ (-s) * (1 + ε * |(k:ℝ)|) ^ s)
  have hB : 0 ≤ B := by positivity
  have hle : ∀ n : ℤ, ‖cf φ ε ξ n‖ * ws s (n + k) ≤
      B * (ε * (1 + ε * |(n:ℝ)|) ^ (-(L - s))) := fun n => by
    have hb : 0 < 1 + ε * |(n:ℝ)| := by positivity
    have h1 : ws s (n + k) ≤ ε ^ (-s) * (1 + ε * |(k:ℝ)|) ^ s * (1 + ε * |(n:ℝ)|) ^ s := by
      unfold ws
      rw [Real.rpow_neg hε.le, ← Real.inv_rpow hε.le, ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hs.out
      rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hε]
      push_cast
      have h0 := abs_add_le (n:ℝ) k
      have := mul_nonneg (mul_nonneg hε.le (abs_nonneg (k:ℝ))) (mul_nonneg hε.le (abs_nonneg (n:ℝ)))
      nlinarith
    calc _ ≤ 2 ^ (L + 2) * R * M * (ε * (1 + ε * |(n:ℝ)|) ^ (-(L:ℝ))) *
          (ε ^ (-s) * (1 + ε * |(k:ℝ)|) ^ s * (1 + ε * |(n:ℝ)|) ^ s) :=
          mul_le_mul (cf_le hR h hε ξ n) h1 (zero_le_one.trans ((ws_isW hs.out).one_le _))
            (by positivity)
      _ = B * (ε * ((1 + ε * |(n:ℝ)|) ^ (-(L:ℝ)) * (1 + ε * |(n:ℝ)|) ^ s)) := by simp only [B]; ring
      _ = _ := by rw [← Real.rpow_add hb]; congr 3; ring
  have hsum : Summable (fun n : ℤ => ‖cf φ ε ξ n‖ * ws s (n + k)) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _)
      (zero_le_one.trans ((ws_isW hs.out).one_le _))) hle (g1.mul_left B)
  refine ⟨hsum, (hsum.tsum_le_tsum hle (g1.mul_left B)).trans ?_⟩
  rw [tsum_mul_left]
  calc B * _ ≤ B * CL L s := mul_le_mul_of_nonneg_left (by unfold CL; exact g2) hB
    _ = _ := by simp only [B]; ring

open Classical in
variable (s) in
/-- Phần tử của `A_s` có hệ số `cf`. -/
noncomputable def cut (φ : ℝ → ℂ) (ε ξ : ℝ) : As s :=
  if h : Summable (fun n : ℤ => ‖cf φ ε ξ n‖ * ws s n) then ⟨cf φ ε ξ, h⟩ else 0

theorem cut_apply {L : ℕ} (hL : s + 1 < L) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) {φ : ℝ → ℂ}
    (h : Cut L R M φ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ξ : ℝ) (n : ℤ) :
    cut s φ ε ξ n = cf φ ε ξ n := by
  have := (cut_weighted (s := s) hL hR hM h hε hε1 ξ 0).1
  simp only [add_zero] at this
  exact congrArg (fun x : As s => x n) (dif_pos this)

/-- (jet:local) ở dạng gọn: `‖φ((t-ξ)/ε)‖_{A_s} ≤ C ε^{-s} M`. -/
theorem cut_norm {L : ℕ} (hL : s + 1 < L) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) {φ : ℝ → ℂ}
    (h : Cut L R M φ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ξ : ℝ) :
    ‖cut s φ ε ξ‖ ≤ 2 ^ (L + 2) * R * M * CL L s * ε ^ (-s) := by
  have := (cut_weighted (s := s) hL hR hM h hε hε1 ξ 0).2
  simp only [add_zero, Int.cast_zero, abs_zero, mul_zero, Real.one_rpow, mul_one] at this
  rw [norm_def]
  simpa only [cut_apply hL hR hM h hε hε1] using this

/-- `cut φ` đúng là `φ((t-ξ)/ε)` trên cung `|t-ξ| ≤ π`. -/
theorem cut_fs {L : ℕ} (hL : s + 1 < L) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) {φ : ℝ → ℂ}
    (h : Cut L R M φ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hRε : R * ε < Real.pi) (ξ : ℝ) {x : ℝ}
    (hx : |x| ≤ Real.pi) : fs (ξ + x) (cut s φ ε ξ) = φ (x / ε) := by
  have hp := Real.pi_pos
  set c := 2 * Real.pi / ε with hc
  have hc0 : 0 < c := by positivity
  set f : ℝ → ℂ := fun y => φ (c * y)
  have hf : ∀ n : ℤ, 𝓕 f n = ((ε / (2 * Real.pi) : ℝ) : ℂ) * 𝓕 φ (ε * n / (2 * Real.pi)) := fun n => by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    have := MeasureTheory.Measure.integral_comp_mul_left
      (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * (ε * n / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) •
        φ v) c
    rw [show |c⁻¹| = ε / (2 * Real.pi) by rw [abs_of_pos (by positivity), hc, inv_div]] at this
    rw [← Complex.real_smul, ← this]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v => ?_)
    show Complex.exp _ • φ (c * v) = Complex.exp _ • φ (c * v)
    congr 3
    have : -2 * Real.pi * v * (n:ℝ) = -2 * Real.pi * (c * v) * (ε * n / (2 * Real.pi)) := by
      rw [hc]; field_simp
    exact_mod_cast this
  have hcont : Continuous f := h.smooth.continuous.comp (by fun_prop)
  have hsupp : HasCompactSupport f := supp_cpt (R := R / c) fun y hy => h.supp _ (by
    rw [abs_mul, abs_of_pos hc0]; rwa [div_lt_iff₀' hc0] at hy)
  have hO : f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2:ℝ)) := by
    have := hasCompactSupport_iff_eventuallyEq.1 hsupp
    rw [coclosedCompact_eq_cocompact] at this
    exact this.trans_isBigO (Asymptotics.isBigO_zero _ _)
  have hsum0 : Summable fun n : ℤ => ‖cf φ ε ξ n‖ := by
    have := (cut_weighted (s := s) hL hR hM h hε hε1 ξ 0).1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) this
    exact le_mul_of_one_le_right (norm_nonneg _) ((ws_isW hs.out).one_le _)
  have hsum : Summable fun n : ℤ => 𝓕 f n := by
    refine Summable.of_norm (hsum0.congr fun n => ?_)
    rw [hf, cf, norm_mul _ (ze ξ ^ (-n)), ze_norm, mul_one]
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcont one_lt_two hO hsum
    (x / (2 * Real.pi))
  have hL' : ∑' k : ℤ, f (x / (2 * Real.pi) + k) = φ (x / ε) := by
    rw [tsum_eq_single 0]
    · show φ (c * (x / (2 * Real.pi) + ((0:ℤ):ℝ))) = _
      congr 1; rw [hc]; push_cast; field_simp; ring
    · intro k hk
      refine h.supp _ ?_
      rw [show c * (x / (2 * Real.pi) + k) = (x + 2 * Real.pi * k) / ε by rw [hc]; field_simp,
        abs_div, abs_of_pos hε, lt_div_iff₀ hε]
      refine hRε.trans_le ?_
      have hk1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have h2 := abs_sub_abs_le_abs_sub (2 * Real.pi * k) (-x)
      rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi),
        add_comm] at h2
      nlinarith
  rw [← hL', hP, fs_apply]
  refine tsum_congr fun n => ?_
  rw [cut_apply hL hR hM h hε hε1, hf, cf, fourier_coe_apply, mul_assoc]
  congr 1
  rw [ze_zpow, ze_zpow, ← Complex.exp_add]
  congr 1; push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp; ring

end AS

#print axioms AS.iter_fs
#print axioms AS.cas_fs
#print axioms AS.cut_norm
#print axioms AS.cut_fs
