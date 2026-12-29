import KQ6_9a_BoSung_dich_bac
import Mathlib.Analysis.Fourier.AddCircle

/-!
# `β_{s,κ}` khi `s` giảm tới số nguyên `m`

Đặt `q = κ − m`. Hằng số ở Định lý 6.4 (`s = m`) là `2^{-q}/q!`.

* `beta_odd`: nếu `q` lẻ thì `β_{s,κ} → 2^{-q}/q!` khi `s ↓ m`;
* `beta_even`: nếu `q` chẵn thì `limsup_{s↓m} β_{s,κ} ≤ (q/(q+1)) 2^{-q}/q!`, nhỏ hơn hẳn: có bước nhảy tại `s = m`;
* `beta_low_odd`, `beta_low_even`: cận dưới tường minh với mọi `m < s ≤ m + 1`.
-/

open Real Finset Filter Topology MeasureTheory

namespace AS

/-! ### Khai triển cosin của `p_q(1/2 − y)` trên `[0,1]` -/

/-- `c_n = ∫₀¹ p_q(1/2 − y) cos(πny) dy`. -/
noncomputable def cq (q : ℕ) (n : ℤ) : ℝ := ∫ y in (0:ℝ)..1, pr q (1 / 2 - y) * cos (π * n * y)

theorem pr_cont (q : ℕ) : Continuous (pr q) := by
  have : pr q = fun x : ℝ => x ^ q / (q.factorial : ℝ) := rfl
  rw [this]; fun_prop

theorem pr_neg (q : ℕ) (x : ℝ) : pr q (-x) = (-1) ^ q * pr q x := by
  show (-x) ^ q / _ = _ * (x ^ q / _); rw [neg_pow]; ring

theorem pr_abs (q : ℕ) (x : ℝ) : |pr q x| = pr q |x| := by
  show |x ^ q / _| = |x| ^ q / _; rw [abs_div, abs_pow, Nat.abs_cast]

theorem pr_nonneg (q : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ pr q x := by
  show 0 ≤ x ^ q / _; positivity

theorem pr_zero {q : ℕ} (hq : 0 < q) : pr q 0 = 0 := by
  show (0:ℝ) ^ q / _ = 0; rw [zero_pow hq.ne', zero_div]

theorem int_half (k : ℕ) : ∫ y in (0:ℝ)..(1 / 2), pr k (1 / 2 - y) = pr (k + 1) (1 / 2) := by
  have h : ∀ y : ℝ, HasDerivAt (fun y => -pr (k + 1) (1 / 2 - y)) (pr k (1 / 2 - y)) y := fun y => by
    have := ((pr_deriv k (1 / 2 - y)).comp_const_sub (1 / 2) y).neg
    rwa [neg_neg] at this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y)
    (((pr_cont k).comp (by fun_prop : Continuous fun y : ℝ => 1 / 2 - y)).intervalIntegrable _ _)]
  rw [sub_self, pr_zero (Nat.succ_pos k), sub_zero]; ring

/-- `∫₀¹ |p_k(1/2 − y)| dy = 2 p_{k+1}(1/2)`. -/
theorem int_abs (k : ℕ) : ∫ y in (0:ℝ)..1, |pr k (1 / 2 - y)| = 2 * pr (k + 1) (1 / 2) := by
  have hc : Continuous fun y : ℝ => |pr k (1 / 2 - y)| := ((pr_cont k).comp (by fun_prop : Continuous fun y : ℝ => 1 / 2 - y)).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ y in (0:ℝ)..(1 / 2), |pr k (1 / 2 - y)| = pr (k + 1) (1 / 2) := by
    rw [← int_half]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    exact abs_of_nonneg (pr_nonneg k (by linarith [hy.2]))
  have h2 : ∫ y in (1 / 2 : ℝ)..1, |pr k (1 / 2 - y)| = ∫ y in (0:ℝ)..(1 / 2), |pr k (1 / 2 - y)| := by
    have := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1 / 2) (fun y => |pr k (1 / 2 - y)|) 1
    rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun y _ => ?_
    show |pr k (1 / 2 - (1 - y))| = |pr k (1 / 2 - y)|
    rw [pr_abs, pr_abs, show (1:ℝ) / 2 - (1 - y) = -(1 / 2 - y) by ring, abs_neg]
  rw [h2, h1]; ring

/-- Đạo hàm bậc hai của `p_{p+1}`. -/
noncomputable def p2 (p : ℕ) (z : ℝ) : ℝ := if p = 0 then 0 else pr (p - 1) z

theorem p2_deriv (p : ℕ) (x : ℝ) : HasDerivAt (pr p) (p2 p x) x := by
  unfold p2
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have : pr 0 = fun _ => 1 := by funext x; show x ^ 0 / _ = 1; simp
    rw [this, ite_eq_left rfl]; exact hasDerivAt_const _ _
  · rw [ite_eq_right hp.ne']
    have := pr_deriv (p - 1) x
    rwa [Nat.sub_add_cancel hp] at this

theorem p2_cont (p : ℕ) : Continuous (p2 p) := by
  unfold p2
  split_ifs
  · exact continuous_const
  · exact pr_cont _

theorem p2_int (p : ℕ) : ∫ y in (0:ℝ)..1, |p2 p (1 / 2 - y)| ≤ 2 * pr p (1 / 2) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [p2, ite_true, abs_zero, intervalIntegral.integral_const, smul_zero]
    exact mul_nonneg zero_le_two (pr_nonneg 0 (by norm_num))
  · have := int_abs (p - 1)
    rw [Nat.sub_add_cancel hp] at this
    simp only [p2, ite_eq_right hp.ne']
    exact this.le

/-- Tích phân từng phần hai lần. -/
theorem cq_parts (p : ℕ) {n : ℤ} (hn : n ≠ 0) :
    cq (p + 1) n * (π * n) ^ 2 = pr p (1 / 2) - (-1) ^ p * pr p (1 / 2) * cos (π * n) -
      ∫ y in (0:ℝ)..1, p2 p (1 / 2 - y) * cos (π * n * y) := by
  set a : ℝ := π * n with ha
  have ha0 : a ≠ 0 := mul_ne_zero pi_ne_zero (by exact_mod_cast hn)
  have c1 : Continuous fun y : ℝ => pr (p + 1) (1 / 2 - y) * cos (a * y) :=
    ((pr_cont _).comp (by fun_prop : Continuous fun y : ℝ => 1 / 2 - y)).mul (by fun_prop)
  have c2 : Continuous fun y : ℝ => p2 p (1 / 2 - y) * cos (a * y) :=
    ((p2_cont _).comp (by fun_prop : Continuous fun y : ℝ => 1 / 2 - y)).mul (by fun_prop)
  let H : ℝ → ℝ := fun y => pr (p + 1) (1 / 2 - y) * (a * sin (a * y)) - pr p (1 / 2 - y) * cos (a * y)
  have hH : ∀ y : ℝ, HasDerivAt H (a ^ 2 * (pr (p + 1) (1 / 2 - y) * cos (a * y)) + p2 p (1 / 2 - y) * cos (a * y)) y := fun y => by
    have d1 := (pr_deriv p (1 / 2 - y)).comp_const_sub (1 / 2) y
    have d2 := (p2_deriv p (1 / 2 - y)).comp_const_sub (1 / 2) y
    have hx : HasDerivAt (fun y : ℝ => a * y) a y := by simpa using (hasDerivAt_id y).const_mul a
    have d3 := ((Real.hasDerivAt_sin (a * y)).comp y hx).const_mul a
    have d4 := (Real.hasDerivAt_cos (a * y)).comp y hx
    refine ((d1.mul d3).sub (d2.mul d4)).congr_deriv ?_
    simp only [Function.comp]; ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun y _ => hH y)
    (((c1.const_smul (a ^ 2)).add c2).intervalIntegrable _ _)
  have c1' : Continuous fun y : ℝ => a ^ 2 * (pr (p + 1) (1 / 2 - y) * cos (a * y)) := c1.const_smul (a ^ 2)
  rw [intervalIntegral.integral_add (c1'.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h1
  have s1 : sin (a * 1) = 0 := by rw [mul_one, ha, mul_comm]; exact sin_int_mul_pi n
  have e1 : H 1 = -((-1) ^ p * pr p (1 / 2) * cos a) := by
    simp only [H]; rw [s1, show (1:ℝ) / 2 - 1 = -(1 / 2) by norm_num, pr_neg p, mul_one]; ring
  have e0 : H 0 = -pr p (1 / 2) := by simp [H]
  rw [e1, e0] at h1
  unfold cq
  linarith

/-- `c_n ≥ 0` khi `n ≡ q (mod 2)`, và `|c_n| ≤ 4 p_{q−1}(1/2)/(πn)²`. -/
theorem cq_sign (p : ℕ) {n : ℤ} (hn : n ≠ 0) (hpar : cos (π * n) = (-1) ^ (p + 1)) : 0 ≤ cq (p + 1) n := by
  have h := cq_parts p hn
  have h2 : |∫ y in (0:ℝ)..1, p2 p (1 / 2 - y) * cos (π * n * y)| ≤ 2 * pr p (1 / 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans (le_trans ?_ (p2_int p))
    have c0 : Continuous fun y : ℝ => p2 p (1 / 2 - y) := (p2_cont p).comp (by fun_prop)
    refine intervalIntegral.integral_mono_on zero_le_one ((c0.mul (by fun_prop)).abs.intervalIntegrable _ _)
      (c0.abs.intervalIntegrable _ _) fun y _ => ?_
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have e : (-1:ℝ) ^ p * (-1) ^ (p + 1) = -1 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; simp
  rw [hpar, show (-1:ℝ) ^ p * pr p (1 / 2) * (-1) ^ (p + 1) = pr p (1 / 2) * ((-1) ^ p * (-1) ^ (p + 1)) by ring, e] at h
  have h3 := (abs_le.1 h2).2
  have h4 : 0 ≤ cq (p + 1) n * (π * n) ^ 2 := by linarith
  have h5 : 0 < (π * n) ^ 2 := by have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
                                  positivity
  exact nonneg_of_mul_nonneg_left h4 h5

theorem cq_bd (p : ℕ) {n : ℤ} (hn : n ≠ 0) : |cq (p + 1) n| ≤ 4 * pr p (1 / 2) * (1 / (n:ℝ) ^ 2) := by
  have h := cq_parts p hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have h0 : 0 ≤ pr p (1 / 2) := pr_nonneg p (by norm_num)
  have h2 : |∫ y in (0:ℝ)..1, p2 p (1 / 2 - y) * cos (π * n * y)| ≤ 2 * pr p (1 / 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans (le_trans ?_ (p2_int p))
    have c0 : Continuous fun y : ℝ => p2 p (1 / 2 - y) := (p2_cont p).comp (by fun_prop)
    refine intervalIntegral.integral_mono_on zero_le_one ((c0.mul (by fun_prop)).abs.intervalIntegrable _ _)
      (c0.abs.intervalIntegrable _ _) fun y _ => ?_
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have h3 : |(-1:ℝ) ^ p * pr p (1 / 2) * cos (π * n)| ≤ pr p (1 / 2) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (abs_cos_le_one _)
  have h4 : |cq (p + 1) n| * (π * n) ^ 2 ≤ 4 * pr p (1 / 2) := by
    have : |cq (p + 1) n| * (π * n) ^ 2 = |cq (p + 1) n * (π * n) ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg (π * n))]
    rw [this, h]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) h2).trans ?_)
    rw [abs_of_nonneg h0]; linarith
  have h5 : (1:ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
  have h6 : 0 < (n:ℝ) ^ 2 := by positivity
  rw [mul_one_div, le_div_iff₀ h6]
  refine le_trans ?_ h4
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h6.le h5) (abs_nonneg _)

theorem cq_summable (p : ℕ) : Summable (cq (p + 1)) := by
  have h : Summable fun n : ℤ => 1 / (n:ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => 4 * pr p (1 / 2) * (1 / (n:ℝ) ^ 2)) (h.mul_left _) ?_
  refine (Set.finite_singleton (0:ℤ)).subset fun n hn => ?_
  by_contra h0
  exact hn (show ‖cq (p + 1) n‖ ≤ _ by rw [Real.norm_eq_abs]; exact cq_bd p h0)

/-- `p_q(1/2 − y) = Σ_{n∈ℤ} c_n cos(πny)`, `0 ≤ y ≤ 1`. -/
theorem cos_series (p : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    HasSum (fun n : ℤ => cq (p + 1) n * cos (π * n * y)) (pr (p + 1) (1 / 2 - y)) := by
  have : Fact ((0:ℝ) < 2) := ⟨two_pos⟩
  let g : ℝ → ℂ := fun x => ((pr (p + 1) (1 / 2 - |x|) : ℝ) : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp ((pr_cont _).comp (by fun_prop))
  let G : C(AddCircle (2:ℝ), ℂ) := ⟨AddCircle.liftIco 2 (-1) g, AddCircle.liftIco_continuous
    (by simp only [g]; norm_num) hg.continuousOn⟩
  have hc : ∀ n : ℤ, fourierCoeff G n = ((cq (p + 1) n : ℝ) : ℂ) := fun n => by
    show fourierCoeff (AddCircle.liftIco 2 (-1) g) n = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    have e : ∀ x : ℝ, fourier (-n) (x : AddCircle (-1 + 2 - (-1) : ℝ)) • g x =
        Complex.exp (((-(π * n * x) : ℝ) : ℂ) * Complex.I) * g x := fun x => by
      rw [fourier_coe_apply, smul_eq_mul]; congr 2; push_cast; ring
    simp only [e]
    have hE : Continuous fun x : ℝ => Complex.exp (((-(π * n * x) : ℝ) : ℂ) * Complex.I) * g x :=
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (((-(π * n * x) : ℝ) : ℂ) * Complex.I)).mul hg
    have hE' : Continuous fun x : ℝ => Complex.exp (((-(π * n * -x) : ℝ) : ℂ) * Complex.I) * g (-x) :=
      hE.comp continuous_neg
    rw [show (-1:ℝ) + 2 = 1 by norm_num,
      ← intervalIntegral.integral_add_adjacent_intervals (hE.intervalIntegrable (-1) 0) (hE.intervalIntegrable 0 1)]
    have e2 := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1)
      (fun x : ℝ => Complex.exp (((-(π * n * x) : ℝ) : ℂ) * Complex.I) * g x)
    rw [neg_zero] at e2
    rw [← e2, ← intervalIntegral.integral_add (hE'.intervalIntegrable _ _) (hE.intervalIntegrable _ _)]
    have e3 : ∫ x in (0:ℝ)..1, (Complex.exp (((-(π * n * -x) : ℝ) : ℂ) * Complex.I) * g (-x) +
        Complex.exp (((-(π * n * x) : ℝ) : ℂ) * Complex.I) * g x) =
        ∫ x in (0:ℝ)..1, ((2 * (pr (p + 1) (1 / 2 - x) * cos (π * n * x)) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      have a1 : g (-x) = ((pr (p + 1) (1 / 2 - x) : ℝ) : ℂ) := by simp only [g, abs_neg, abs_of_nonneg hx.1]
      have a2 : g x = ((pr (p + 1) (1 / 2 - x) : ℝ) : ℂ) := by simp only [g, abs_of_nonneg hx.1]
      simp only [a1, a2]
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      simp only [mul_neg, neg_neg, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [e3, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    unfold cq
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1; ring
  have hs : Summable (fourierCoeff G) := by
    simp only [funext hc]; exact Complex.summable_ofReal.2 (cq_summable p)
  have h := has_pointwise_sum_fourier_series_of_summable hs (y : AddCircle (2:ℝ))
  have hGy : G (y : AddCircle (2:ℝ)) = ((pr (p + 1) (1 / 2 - y) : ℝ) : ℂ) := by
    show AddCircle.liftIco 2 (-1) g (y : AddCircle (2:ℝ)) = _
    rcases hy1.lt_or_eq with h1 | h1
    · rw [AddCircle.liftIco_coe_apply ⟨by linarith, by linarith⟩]
      simp only [g, abs_of_nonneg hy0]
    · have e : ((y:ℝ) : AddCircle (2:ℝ)) = ((-1 : ℝ) : AddCircle (2:ℝ)) := by
        have := AddCircle.coe_add_period (2:ℝ) (-1)
        rw [← this, h1]; norm_num
      rw [e, AddCircle.liftIco_coe_apply ⟨le_rfl, by norm_num⟩, h1]
      simp only [g]; norm_num
  rw [hGy] at h
  have h2 := Complex.hasSum_re h
  rw [Complex.ofReal_re] at h2
  refine h2.congr_fun ?_ |> id
  intro n
  rw [hc, fourier_coe_apply, smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  rw [show (2 * (π:ℂ) * Complex.I * (n:ℂ) * (y:ℂ) / ((2:ℝ):ℂ)) = ((π * n * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- `T_n = P_q(πn/2)`. -/
noncomputable def Tn (q : ℕ) (n : ℤ) : ℝ := Pk q (π * n * (1 / 2))

/-- `p_q(x) = Σ_n c_n T_n P_q(πnx)` trên `[−1/2, 1/2]`. -/
theorem pr_series (p : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    HasSum (fun n : ℤ => cq (p + 1) n * Tn (p + 1) n * Pk (p + 1) (π * n * x)) (pr (p + 1) x) := by
  have hx' := abs_le.1 hx
  have h1 := cos_series p (y := 1 / 2 - x) (by linarith [hx'.2]) (by linarith [hx'.1])
  have h2 := cos_series p (y := 1 / 2 + x) (by linarith [hx'.1]) (by linarith [hx'.2])
  rw [show (1:ℝ) / 2 - (1 / 2 - x) = x by ring] at h1
  rw [show (1:ℝ) / 2 - (1 / 2 + x) = -x by ring, pr_neg] at h2
  have h3 := (h1.add (h2.mul_left ((-1) ^ (p + 1)))).mul_left (1 / 2)
  have e0 : (-1:ℝ) ^ (p + 1) * (-1) ^ (p + 1) = 1 := by rw [← mul_pow]; simp
  have e1 : 1 / 2 * (pr (p + 1) x + (-1) ^ (p + 1) * ((-1) ^ (p + 1) * pr (p + 1) x)) = pr (p + 1) x := by
    linear_combination (1 / 2 * pr (p + 1) x) * e0
  rw [e1] at h3
  refine h3.congr_fun ?_ |> id
  intro n
  have c1 : cos (π * n * (1 / 2 - x)) = cos (π * n * (1 / 2)) * cos (π * n * x) + sin (π * n * (1 / 2)) * sin (π * n * x) := by
    rw [mul_sub, cos_sub]
  have c2 : cos (π * n * (1 / 2 + x)) = cos (π * n * (1 / 2)) * cos (π * n * x) - sin (π * n * (1 / 2)) * sin (π * n * x) := by
    rw [mul_add, cos_add]
  rw [c1, c2]
  unfold Tn Pk
  by_cases h : Even (p + 1)
  · rw [h.neg_one_pow]; simp only [ite_eq_left h]; ring
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; simp only [ite_eq_right h]; ring

/-- `T_n ∈ {0, ±1}`, và `T_n ≠ 0` chỉ khi `cos πn = (−1)^q`. -/
theorem Tn_cases (q : ℕ) (n : ℤ) : Tn q n = 0 ∨ (Tn q n * Tn q n = 1 ∧ |Tn q n| = 1 ∧ cos (π * n) = (-1) ^ q) := by
  set u := π * n * (1 / 2) with hu
  have h2 : cos (π * n) = 2 * cos u ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; rw [hu]; ring
  have h3 := sin_sq_add_cos_sq u
  have h4 : sin u * cos u = 0 := by
    have : sin (2 * u) = 0 := by
      rw [show 2 * u = n * π by rw [hu]; ring]; exact sin_int_mul_pi n
    rw [sin_two_mul] at this; linarith
  have habs : ∀ t : ℝ, t * t = 1 → |t| = 1 := fun t ht => by
    have := abs_mul_abs_self t; rw [ht] at this
    nlinarith [abs_nonneg t]
  unfold Tn Pk
  rw [← hu]
  by_cases h : Even q
  · rw [ite_eq_left h, h.neg_one_pow]
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rw [h5] at h3
      have : cos u * cos u = 1 := by nlinarith
      exact Or.inr ⟨this, habs _ this, by rw [h2]; nlinarith⟩
    · exact Or.inl h5
  · rw [ite_eq_right h, (Nat.not_even_iff_odd.1 h).neg_one_pow]
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Or.inl h5
    · rw [h5] at h3 h2
      have : sin u * sin u = 1 := by nlinarith
      exact Or.inr ⟨this, habs _ this, by rw [h2]; norm_num⟩

/-- Trọng số `|c_n T_n| (π|n|)^θ`, `n ≠ 0`. -/
noncomputable def wq (q : ℕ) (θ : ℝ) (n : ℤ) : ℝ := if n = 0 then 0 else |cq q n * Tn q n| * (π * |(n:ℝ)|) ^ θ

theorem wq_nonneg (q : ℕ) (θ : ℝ) (n : ℤ) : 0 ≤ wq q θ n := by
  unfold wq; split_ifs
  · exact le_rfl
  · have := pi_pos; positivity

/-- `Σ_{n≠0} |c_n T_n| = p_q(1/2) − c_0 T_0²`. -/
theorem wq_zero (p : ℕ) : HasSum (wq (p + 1) 0) (pr (p + 1) (1 / 2) - cq (p + 1) 0 * Tn (p + 1) 0 * Tn (p + 1) 0) := by
  have h := pr_series p (x := 1 / 2) (by rw [abs_of_pos (by norm_num)])
  have h2 := h.update 0 0
  have e : Function.update (fun n : ℤ => cq (p + 1) n * Tn (p + 1) n * Pk (p + 1) (π * n * (1 / 2))) 0 0 = wq (p + 1) 0 := by
    funext n
    by_cases hn : n = 0
    · subst hn; simp [wq]
    · rw [Function.update_of_ne hn]
      show cq (p + 1) n * Tn (p + 1) n * Tn (p + 1) n = _
      unfold wq
      rw [ite_eq_right hn, rpow_zero, mul_one]
      rcases Tn_cases (p + 1) n with h0 | ⟨h1, h3, h4⟩
      · rw [h0]; simp
      · rw [mul_assoc, h1, mul_one, abs_mul, h3, mul_one, abs_of_nonneg (cq_sign p hn h4)]
  rw [e] at h2
  convert h2 using 1
  show _ = 0 - cq (p + 1) 0 * Tn (p + 1) 0 * Tn (p + 1) 0 + _
  ring

theorem wq_summable (p : ℕ) {θ : ℝ} (hθ : θ < 1) : Summable (wq (p + 1) θ) := by
  have h : Summable fun n : ℤ => |(n:ℝ)| ^ (-(2 - θ)) := Real.summable_abs_int_rpow (by linarith)
  refine Summable.of_nonneg_of_le (wq_nonneg _ _) (fun n => ?_) (h.mul_left (4 * pr p (1 / 2) * π ^ θ))
  have hp : 0 ≤ pr p (1 / 2) := pr_nonneg p (by norm_num)
  have hπ := pi_pos
  unfold wq
  split_ifs with hn
  · positivity
  · have hn' : 0 < |(n:ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    have h1 : |cq (p + 1) n * Tn (p + 1) n| ≤ 4 * pr p (1 / 2) * (1 / (n:ℝ) ^ 2) := by
      rw [abs_mul]
      refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) (cq_bd p hn)
      rcases Tn_cases (p + 1) n with h0 | ⟨_, h3, _⟩
      · rw [h0]; simp
      · exact h3.le
    have h2 : 1 / (n:ℝ) ^ 2 * |(n:ℝ)| ^ θ = |(n:ℝ)| ^ (-(2 - θ)) := by
      rw [← sq_abs, show -(2 - θ) = -(2:ℝ) + θ by ring, rpow_add hn', rpow_neg hn'.le, one_div]
      norm_num
    rw [mul_rpow hπ.le hn'.le]
    calc _ ≤ 4 * pr p (1 / 2) * (1 / (n:ℝ) ^ 2) * (π ^ θ * |(n:ℝ)| ^ θ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by rw [← h2]; ring

/-- `Σ w_n(θ) → Σ w_n(0)` khi `θ ↓ 0`. -/
theorem wq_tendsto (p : ℕ) : Tendsto (fun θ => ∑' n, wq (p + 1) θ n) (𝓝[>] 0) (𝓝 (∑' n, wq (p + 1) 0 n)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := wq (p + 1) (1 / 2)) (wq_summable p (by norm_num)) (fun n => ?_) ?_
  · unfold wq
    split_ifs with hn
    · exact tendsto_const_nhds
    · have hn' : 0 < π * |(n:ℝ)| := mul_pos pi_pos (abs_pos.2 (by exact_mod_cast hn))
      exact ((continuous_const.rpow continuous_id fun _ => Or.inl hn'.ne').tendsto (0:ℝ)).const_mul _ |>.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num)] with θ hθ n
    rw [Real.norm_eq_abs, abs_of_nonneg (wq_nonneg _ _ _)]
    unfold wq
    split_ifs with hn
    · exact le_rfl
    · have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h2 : 1 ≤ π * |(n:ℝ)| := by nlinarith [pi_gt_three]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h2 hθ.2.le) (abs_nonneg _)

theorem ceil_unit {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : ⌈θ⌉₊ = 1 := by
  rw [Nat.ceil_eq_iff one_ne_zero]; constructor <;> simp [h0, h1]

theorem Kf_unit {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (q : ℕ) (l x : ℝ) :
    Kf θ q l x = l ^ (-θ) * (Pk q (l * x) - Pk q 0) := by
  rw [Kf_tay, ceil_unit h0 h1]; simp [tay]

/-- [Cận trên] `β_{θ,q} ≤ Σ_{n≠0} |c_n T_n| (π|n|)^θ`, `0 < θ < 1`. -/
theorem beta_le_series (p : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : beta θ (p + 1) ≤ ∑' n, wq (p + 1) θ n := by
  have : Fact (0 ≤ θ) := ⟨h0.le⟩
  choose σ hσ hσP using fun n : ℤ => Pk_abs (p + 1) (π * n) 0
  let l : ℤ → ℝ := fun n => if n = 0 then 1 else |π * n|
  let a : ℤ → ℝ := fun n => if n = 0 then 0 else cq (p + 1) n * Tn (p + 1) n * σ n * |π * n| ^ θ
  have hl0 : ∀ n : ℤ, n ≠ 0 → 0 < |π * n| := fun n hn =>
    abs_pos.2 (mul_ne_zero pi_ne_zero (by exact_mod_cast hn))
  have hl : ∀ n, 0 < l n := fun n => by
    simp only [l]; split_ifs with hn
    · exact one_pos
    · exact hl0 n hn
  have ha : ∀ n, ‖((a n : ℝ) : ℂ)‖ = wq (p + 1) θ n := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp only [a]; unfold wq
    split_ifs with hn
    · exact abs_zero
    · rw [abs_mul, abs_mul _ (σ n), hσ, mul_one, abs_of_pos (rpow_pos_of_pos (hl0 n hn) _), abs_mul π, abs_of_pos pi_pos]
  have hs := wq_summable p h1
  have hB : InB θ (p + 1) (∑' n, ‖((a n : ℝ) : ℂ)‖) (pk (p + 1)) := by
    refine InB.hasSum (by rw [ceil_unit h0 h1.le]; exact one_pos) (fun n => ((a n : ℝ) : ℂ)) l hl (by simpa only [ha] using hs) fun x hx => ?_
    have e1 := (pr_series p hx).sub (pr_series p (x := 0) (by rw [abs_zero]; norm_num))
    rw [pr_zero (Nat.succ_pos p), sub_zero] at e1
    have e2 : HasSum (fun n => a n * Kf θ (p + 1) (l n) x) (pr (p + 1) x) := by
      convert e1 using 1
      funext n
      by_cases hn : n = 0
      · subst hn; simp [a]
      · simp only [a, l, ite_eq_right hn]
        rw [Kf_unit h0 h1.le]
        have e3 := hσP n x
        have e4 := hσP n 0
        rw [mul_zero, mul_zero] at e4
        have e5 : |π * n| ^ θ * |π * n| ^ (-θ) = 1 := by rw [← rpow_add (hl0 n hn), add_neg_cancel, rpow_zero]
        rw [mul_zero, ← e3]
        linear_combination (cq (p + 1) n * Tn (p + 1) n * σ n * (Pk (p + 1) (|π * n| * x) - Pk (p + 1) 0)) * e5 -
          (cq (p + 1) n * Tn (p + 1) n) * e4
    have := Complex.hasSum_ofReal.2 e2
    rw [pr_pk]
    convert this using 1
    funext n; push_cast; rfl
  simp only [ha] at hB
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h2 : 0 ≤ ∑' n, wq (p + 1) θ n := tsum_nonneg (wq_nonneg _ _)
  exact beta_le (by linarith) (hB.mono (by linarith))

/-! ### Cận dưới -/

theorem beta_low_of {s M : ℝ} [Fact (0 ≤ s)] {κ : ℕ} (hν : 0 < ⌈s⌉₊) (hsκ : s < κ) (hM : 0 < M)
    (h : ∀ l : ℝ, 0 < l → |Kf s κ l (1 / 2)| ≤ M) : pr κ (1 / 2) / M ≤ beta s κ := by
  refine le_csInf (beta_ne hν hsκ) ?_
  rintro r ⟨hr, hB⟩
  rw [div_le_iff₀ hM]
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨N, a, l, h1, h2, h3⟩ := hB.real hη
  have h4 := (abs_le.1 (h3 (1 / 2) (by rw [abs_of_pos (by norm_num)]))).1
  have h5 : ∑ j, a j * Kf s κ (l j) (1 / 2) ≤ r * M := by
    refine (Finset.sum_le_sum (g := fun j => |a j| * M) fun j _ => ?_).trans ?_
    · exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h _ (h1 j)) (abs_nonneg _))
    · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h2 hM.le
  linarith

theorem abs_sin_le_rpow {θ u : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hu : 0 < u) : |sin u| ≤ u ^ θ := by
  rcases le_total u 1 with h | h
  · refine (abs_sin_le_abs).trans ?_
    rw [abs_of_pos hu]
    calc u = u ^ (1:ℝ) := (rpow_one u).symm
      _ ≤ u ^ θ := rpow_le_rpow_of_exponent_ge hu h h1
  · exact (abs_sin_le_one u).trans (one_le_rpow h h0.le)

/-- `β_{θ,q} ≥ 2^θ · 2^{-q}/q!`, `q` lẻ, `0 < θ ≤ 1`, `θ < q`. -/
theorem beta_low_odd0 {q : ℕ} (hq : ¬ Even q) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hθq : θ < q) :
    2 ^ θ * ((1 / 2) ^ q / (q.factorial : ℝ)) ≤ beta θ q := by
  have : Fact (0 ≤ θ) := ⟨h0.le⟩
  have h2 : (0:ℝ) < 2 ^ θ := by positivity
  have := beta_low_of (s := θ) (M := (2 ^ θ)⁻¹) (κ := q) (by rw [ceil_unit h0 h1]; exact one_pos) hθq (inv_pos.2 h2) fun l hl => by
    rw [Kf_unit h0 h1]
    have e : ∀ u, Pk q u = sin u := fun u => ite_eq_right hq
    rw [e, e, sin_zero, sub_zero, abs_mul, abs_of_pos (rpow_pos_of_pos hl _)]
    refine (mul_le_mul_of_nonneg_left (abs_sin_le_rpow h0 h1 (by positivity)) (rpow_pos_of_pos hl _).le).trans (le_of_eq ?_)
    rw [mul_rpow hl.le (by norm_num), ← mul_assoc, ← rpow_add hl, neg_add_cancel, rpow_zero, one_mul, one_div, inv_rpow zero_le_two]
  rw [div_inv_eq_mul, mul_comm] at this
  exact this

/-- `β_{θ,q} ≥ (4^θ/2) · 2^{-q}/q!`, `q` chẵn. -/
theorem beta_low_even0 {q : ℕ} (hq : Even q) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hθq : θ < q) :
    4 ^ θ / 2 * ((1 / 2) ^ q / (q.factorial : ℝ)) ≤ beta θ q := by
  have : Fact (0 ≤ θ) := ⟨h0.le⟩
  have h2 : (0:ℝ) < 4 ^ θ / 2 := by positivity
  have := beta_low_of (s := θ) (M := (4 ^ θ / 2)⁻¹) (κ := q) (by rw [ceil_unit h0 h1]; exact one_pos) hθq (inv_pos.2 h2) fun l hl => by
    rw [Kf_unit h0 h1]
    have e : ∀ u, Pk q u = cos u := fun u => ite_eq_left hq
    have e2 : cos (l * (1 / 2)) - 1 = -(2 * (sin (l / 4) * sin (l / 4))) := by
      have : l * (1 / 2) = 2 * (l / 4) := by ring
      rw [this, cos_two_mul]; nlinarith [sin_sq_add_cos_sq (l / 4)]
    rw [e, e, cos_zero, e2, abs_mul, abs_of_pos (rpow_pos_of_pos hl _), abs_neg, abs_mul, abs_two, abs_mul]
    have h3 := abs_sin_le_rpow h0 h1 (show 0 < l / 4 by positivity)
    have h4 : |sin (l / 4)| * |sin (l / 4)| ≤ (l / 4) ^ θ :=
      (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans h3
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 zero_le_two) (rpow_pos_of_pos hl _).le).trans (le_of_eq ?_)
    rw [div_rpow hl.le (by norm_num), inv_div]
    have : l ^ (-θ) * l ^ θ = 1 := by rw [← rpow_add hl, neg_add_cancel, rpow_zero]
    linear_combination (2 / 4 ^ θ) * this
  rw [div_inv_eq_mul, mul_comm] at this
  exact this

/-- Cận dưới với mọi `m < s ≤ m + 1`, `κ − m` lẻ. -/
theorem beta_low_odd {s : ℝ} {m κ : ℕ} (hm : (m:ℝ) < s) (hm1 : s ≤ m + 1) (hsκ : s < κ) (hq : ¬ Even (κ - m)) :
    2 ^ (s - m) * ((1 / 2) ^ (κ - m) / ((κ - m).factorial : ℝ)) ≤ beta s κ := by
  have hmκ : m ≤ κ := by have : (m:ℝ) < κ := hm.trans hsκ; exact_mod_cast this.le
  rw [beta_reduce hm hsκ]
  exact beta_low_odd0 hq (by linarith) (by linarith) (by rw [Nat.cast_sub hmκ]; linarith)

/-- Cận dưới với mọi `m < s ≤ m + 1`, `κ − m` chẵn. -/
theorem beta_low_even {s : ℝ} {m κ : ℕ} (hm : (m:ℝ) < s) (hm1 : s ≤ m + 1) (hsκ : s < κ) (hq : Even (κ - m)) :
    4 ^ (s - m) / 2 * ((1 / 2) ^ (κ - m) / ((κ - m).factorial : ℝ)) ≤ beta s κ := by
  have hmκ : m ≤ κ := by have : (m:ℝ) < κ := hm.trans hsκ; exact_mod_cast this.le
  rw [beta_reduce hm hsκ]
  exact beta_low_even0 hq (by linarith) (by linarith) (by rw [Nat.cast_sub hmκ]; linarith)

/-! ### Giới hạn khi `s ↓ m` -/

theorem sub_tendsto (m : ℕ) : Tendsto (fun s : ℝ => s - m) (𝓝[>] (m:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℝ => s - m) (𝓝 (m:ℝ)) (𝓝 ((m:ℝ) - m)) := (continuous_id.sub continuous_const).tendsto _
    rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.2 (show (m:ℝ) < s from hs)

/-- Với `s` gần `m` từ bên phải: `β_{s,κ} ≤ Σ w_n(s − m)`. -/
theorem beta_near {m κ : ℕ} (hmκ : m < κ) :
    ∀ᶠ s in 𝓝[>] (m:ℝ), beta s κ ≤ ∑' n, wq (κ - m) (s - m) n := by
  filter_upwards [Ioo_mem_nhdsGT (show (m:ℝ) < m + 1 by linarith)] with s hs
  have hκ : (m:ℝ) + 1 ≤ κ := by exact_mod_cast hmκ
  rw [beta_reduce hs.1 (hs.2.trans_le hκ)]
  obtain ⟨p, hp⟩ : ∃ p, κ - m = p + 1 := ⟨κ - m - 1, by omega⟩
  rw [hp]; exact beta_le_series p (by linarith [hs.1]) (by linarith [hs.2])

/-- [`κ − m` lẻ] `β_{s,κ} → 2^{-(κ−m)}/(κ−m)!` khi `s ↓ m`: đúng hằng số của Định lý 6.4 tại `s = m`. -/
theorem beta_odd {m κ : ℕ} (hmκ : m < κ) (hq : ¬ Even (κ - m)) :
    Tendsto (fun s => beta s κ) (𝓝[>] (m:ℝ)) (𝓝 ((1 / 2) ^ (κ - m) / ((κ - m).factorial : ℝ))) := by
  obtain ⟨p, hp⟩ : ∃ p, κ - m = p + 1 := ⟨κ - m - 1, by omega⟩
  have hκ : (m:ℝ) + 1 ≤ κ := by exact_mod_cast hmκ
  have hup := (wq_tendsto p).comp (sub_tendsto m)
  have h0 : Tn (p + 1) 0 = 0 := by
    unfold Tn Pk; rw [← hp, ite_eq_right hq]; simp
  have hv := (wq_zero p).tsum_eq
  rw [h0, mul_zero, sub_zero] at hv
  rw [hv, ← hp] at hup
  have hlo : Tendsto (fun s : ℝ => (2:ℝ) ^ (s - m) * ((1 / 2) ^ (κ - m) / ((κ - m).factorial : ℝ))) (𝓝[>] (m:ℝ))
      (𝓝 ((1 / 2) ^ (κ - m) / ((κ - m).factorial : ℝ))) := by
    have hc : Continuous fun s : ℝ => (2:ℝ) ^ (s - m) * ((1 / 2) ^ (κ - m) / ((κ - m).factorial : ℝ)) :=
      (continuous_const.rpow (continuous_id.sub continuous_const) fun _ => Or.inl two_ne_zero).mul continuous_const
    have := hc.tendsto (m:ℝ)
    rw [sub_self, rpow_zero, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ (beta_near hmκ)
  filter_upwards [Ioo_mem_nhdsGT (show (m:ℝ) < m + 1 by linarith)] with s hs
  exact beta_low_odd hs.1 hs.2.le (hs.2.trans_le hκ) hq

/-- [`κ − m` chẵn] `limsup_{s↓m} β_{s,κ} ≤ (q/(q+1)) · 2^{-q}/q!`, `q = κ − m`. -/
theorem beta_even {m κ : ℕ} (hmκ : m < κ) (hq : Even (κ - m)) {c : ℝ}
    (hc : ((κ - m : ℕ) : ℝ) / ((κ - m : ℕ) + 1) * ((1 / 2) ^ (κ - m) / ((κ - m).factorial : ℝ)) < c) :
    ∀ᶠ s in 𝓝[>] (m:ℝ), beta s κ < c := by
  obtain ⟨p, hp⟩ : ∃ p, κ - m = p + 1 := ⟨κ - m - 1, by omega⟩
  have hup := (wq_tendsto p).comp (sub_tendsto m)
  have h0 : Tn (p + 1) 0 = 1 := by
    unfold Tn Pk; rw [← hp, ite_eq_left hq]; simp
  have h1 : cq (p + 1) 0 = 2 * pr (p + 2) (1 / 2) := by
    rw [← int_abs (p + 1)]
    unfold cq
    refine intervalIntegral.integral_congr fun y _ => ?_
    have h2 : 0 ≤ pr (p + 1) (1 / 2 - y) := by
      show 0 ≤ (1 / 2 - y) ^ (p + 1) / _
      rw [← hp]; exact div_nonneg (hq.pow_nonneg _) (Nat.cast_nonneg _)
    simp only [Int.cast_zero, mul_zero, zero_mul, cos_zero, mul_one]
    exact (abs_of_nonneg h2).symm
  have hv := (wq_zero p).tsum_eq
  have h3 : pr (p + 1) (1 / 2) - 2 * pr (p + 2) (1 / 2) * 1 * 1 =
      ((κ - m : ℕ) : ℝ) / ((κ - m : ℕ) + 1) * ((1 / 2) ^ (κ - m) / ((κ - m).factorial : ℝ)) := by
    rw [hp]
    show (1 / 2 : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ) - 2 * ((1 / 2 : ℝ) ^ (p + 2) / ((p + 2).factorial : ℝ)) * 1 * 1 = _
    have hf : ((p + 1).factorial : ℝ) ≠ 0 := by positivity
    have hj : ((p + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ (p + 1), Nat.cast_mul, pow_succ _ (p + 1), Nat.cast_add_one (p + 1)]
    field_simp; ring
  rw [h0, h1, h3] at hv
  rw [hv] at hup
  filter_upwards [beta_near hmκ, hup.eventually (gt_mem_nhds hc)] with s h4 h5
  rw [hp] at h4
  exact h4.trans_lt h5

/-- [Bước nhảy] `κ − m` chẵn: khi `s ↓ m`, `β_{s,κ}` ở dưới hẳn hằng số `2^{-q}/q!` của `s = m`. -/
theorem beta_jump {m κ : ℕ} (hmκ : m < κ) (hq : Even (κ - m)) :
    ∃ c < (1 / 2 : ℝ) ^ (κ - m) / ((κ - m).factorial : ℝ), ∀ᶠ s in 𝓝[>] (m:ℝ), beta s κ < c := by
  have h0 : (0:ℝ) < (1 / 2) ^ (κ - m) / ((κ - m).factorial : ℝ) := by positivity
  have h1 : ((κ - m : ℕ) : ℝ) / ((κ - m : ℕ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨c, c1, c2⟩ := exists_between (mul_lt_of_lt_one_left h0 h1)
  exact ⟨c, c2, beta_even hmκ hq c1⟩

end AS

#print axioms AS.beta_odd
#print axioms AS.beta_even
#print axioms AS.beta_jump
#print axioms AS.beta_low_odd
#print axioms AS.beta_low_even
