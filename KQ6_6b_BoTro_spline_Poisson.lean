import KQ6_5b_BoTro_hieu_chinh
import KQ6_5c_BoSung_spline
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries

/-!
# Bổ trợ cho Định lý 6.7: công thức Poisson cho spline và DST

* `Hat.cos_sum`, `Hat.orth`: trực giao của `sin(π l j/(n+1))`;
* `Hat.sinc_sq_sum`: `Σ_k sinc²((y+2πk)/2) = 1`;
* `Hat.spline_sin`: `Σ_j sin(yj) N(u-j) = Σ_k sinc³(v_k/2) sin(v_k u)`, `N` là trung bình trên
  `[-1/2,1/2]` của hàm mũ `φ` (B-spline bậc hai `S6Spline.N`);
* `Hat.spline_id`: `Σ_j j N(u-j) = u`;
* `AS.InB.hasSum`: chuỗi `Σ a_k K_{λ_k}` với `Σ|a_k| < ∞` thuộc `(Σ|a_k|)B`.
-/

namespace Hat

open Finset Real MeasureTheory Filter Topology
open scoped FourierTransform

/-! ### Trực giao -/

theorem cos_tel (θ : ℝ) (k : ℕ) : 2 * sin (θ / 2) * ∑ j ∈ range k, cos (j * θ) =
    sin ((k - 1 / 2) * θ) + sin (θ / 2) := by
  induction k with
  | zero =>
    rw [sum_range_zero, mul_zero, show ((0:ℕ) - 1 / 2 : ℝ) * θ = -(θ / 2) by push_cast; ring, sin_neg]; ring
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih,
      show ((k + 1 : ℕ) - 1 / 2 : ℝ) * θ = k * θ + θ / 2 by push_cast; ring,
      show ((k:ℝ) - 1 / 2) * θ = k * θ - θ / 2 by ring, sin_add, sin_sub]
    ring

theorem cos_sum {N : ℕ} (hN : 0 < N) {p : ℤ} (hp : p ≠ 0) (hp1 : |(p:ℝ)| < 2 * N) :
    ∑ j ∈ range N, cos (j * (π * p / N)) = (1 - cos (p * π)) / 2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hπ := pi_pos
  have h := cos_tel (π * p / N) N
  have hp' := abs_lt.1 hp1
  have hs : sin (π * p / N / 2) ≠ 0 := by
    intro h0
    have h1 : π * p / N / 2 = 0 := by
      refine (sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 h0
      · rw [lt_div_iff₀ two_pos, lt_div_iff₀ hN']; nlinarith
      · rw [div_lt_iff₀ two_pos, div_lt_iff₀ hN']; nlinarith
    have : (p:ℝ) ≠ 0 := by exact_mod_cast hp
    have : π * p / N / 2 ≠ 0 := by positivity
    exact this h1
  rw [show ((N:ℝ) - 1 / 2) * (π * p / N) = p * π - π * p / N / 2 by field_simp, sin_sub, sin_int_mul_pi] at h
  have h2 : 2 * sin (π * p / N / 2) * (∑ j ∈ range N, cos (j * (π * p / N)) - (1 - cos (p * π)) / 2) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (mul_ne_zero two_ne_zero hs)
  · linarith

noncomputable def Mt (n : ℕ) (l j : Fin n) : ℝ := sin (π * ((l:ℕ) + 1) * ((j:ℕ) + 1) / (n + 1))

theorem Mt_symm (n : ℕ) (l j : Fin n) : Mt n l j = Mt n j l := by unfold Mt; congr 1; ring

theorem orth (n : ℕ) (l q : Fin n) : ∑ j, Mt n l j * Mt n q j = if l = q then ((n:ℝ) + 1) / 2 else 0 := by
  have hN : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have hn0 : (0:ℝ) < n + 1 := by positivity
  let F : ℕ → ℝ := fun j => sin (π * ((l:ℕ) + 1) * j / (n + 1)) * sin (π * ((q:ℕ) + 1) * j / (n + 1))
  have h1 : ∑ j, Mt n l j * Mt n q j = ∑ j ∈ range (n + 1), F j := by
    rw [sum_range_succ', show F 0 = 0 by simp [F], add_zero, ← Fin.sum_univ_eq_sum_range fun j => F (j + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, Mt]; push_cast; rfl
  have h2 : ∀ j : ℕ, F j = (cos (j * (π * (((l:ℕ):ℤ) - ((q:ℕ):ℤ) : ℤ) / (n + 1 : ℕ))) -
      cos (j * (π * (((l:ℕ):ℤ) + ((q:ℕ):ℤ) + 2 : ℤ) / (n + 1 : ℕ)))) / 2 := fun j => by
    simp only [F]
    rw [show (j:ℝ) * (π * (((l:ℕ):ℤ) - ((q:ℕ):ℤ) : ℤ) / (n + 1 : ℕ)) =
        π * ((l:ℕ) + 1) * j / (n + 1) - π * ((q:ℕ) + 1) * j / (n + 1) by push_cast; field_simp; ring,
      show (j:ℝ) * (π * (((l:ℕ):ℤ) + ((q:ℕ):ℤ) + 2 : ℤ) / (n + 1 : ℕ)) =
        π * ((l:ℕ) + 1) * j / (n + 1) + π * ((q:ℕ) + 1) * j / (n + 1) by push_cast; field_simp; ring,
      cos_sub, cos_add]
    ring
  have hl : ((l:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast l.2
  have hq : ((q:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast q.2
  have hl0 : (0:ℝ) ≤ (l:ℕ) := Nat.cast_nonneg _
  have hq0 : (0:ℝ) ≤ (q:ℕ) := Nat.cast_nonneg _
  have h3 := cos_sum (N := n + 1) (p := ((l:ℕ):ℤ) + ((q:ℕ):ℤ) + 2) (Nat.succ_pos n) (by omega)
    (by push_cast; rw [abs_of_nonneg (by linarith)]; linarith)
  rw [h1, Finset.sum_congr rfl fun j _ => h2 j, ← Finset.sum_div, Finset.sum_sub_distrib, h3]
  by_cases hlq : l = q
  · subst hlq
    rw [if_pos rfl, show (((l:ℕ):ℤ) + ((l:ℕ):ℤ) + 2 : ℤ) = (((l:ℕ):ℤ) + 1) * 2 by ring,
      show (((((l:ℕ):ℤ) + 1) * 2 : ℤ) : ℝ) * π = (((l:ℕ):ℤ) + 1 : ℤ) * (2 * π) by push_cast; ring,
      cos_int_mul_two_pi]
    simp
  · rw [if_neg hlq]
    have hne : ((l:ℕ):ℤ) - ((q:ℕ):ℤ) ≠ 0 := fun h => hlq (Fin.ext (by omega))
    have h4 := cos_sum (N := n + 1) (p := ((l:ℕ):ℤ) - ((q:ℕ):ℤ)) (Nat.succ_pos n) hne
      (by push_cast; rw [abs_lt]; constructor <;> linarith)
    rw [h4, show ((((l:ℕ):ℤ) + ((q:ℕ):ℤ) + 2 : ℤ) : ℝ) * π =
      (((l:ℕ):ℤ) - ((q:ℕ):ℤ) : ℤ) * π + (((q:ℕ):ℤ) + 1 : ℤ) * (2 * π) by push_cast; ring,
      cos_add_int_mul_two_pi]
    ring

/-! ### Biến đổi Fourier của spline -/

/-- Nguyên hàm của `(c₀+c₁t+c₂t²)e^{at}`. -/
theorem quad_int {a : ℂ} (ha : a ≠ 0) (c0 c1 c2 : ℂ) (x x' : ℝ) :
    ∫ t in x..x', (c0 + c1 * t + c2 * (t:ℂ) ^ 2) * Complex.exp (a * t) =
      Complex.exp (a * x') * ((c0 + c1 * x' + c2 * (x':ℂ) ^ 2) / a - (c1 + 2 * c2 * x') / a ^ 2 + 2 * c2 / a ^ 3) -
      Complex.exp (a * x) * ((c0 + c1 * x + c2 * (x:ℂ) ^ 2) / a - (c1 + 2 * c2 * x) / a ^ 2 + 2 * c2 / a ^ 3) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Complex.exp (a * t) *
    ((c0 + c1 * t + c2 * (t:ℂ) ^ 2) / a - (c1 + 2 * c2 * t) / a ^ 2 + 2 * c2 / a ^ 3)) (fun t _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h0 : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  have h1 := (h0.const_mul a).cexp
  have h2 := (((h0.const_mul c1).const_add c0).add ((h0.pow 2).const_mul c2)).div_const a
  have h3 := ((h0.const_mul (2 * c2)).const_add c1).div_const (a ^ 2)
  have h4 := h1.mul ((h2.sub h3).add_const (2 * c2 / a ^ 3))
  refine h4.congr_deriv ?_
  show Complex.exp (a * t) * (a * 1) * (((c0 + c1 * t) + c2 * (t:ℂ) ^ 2) / a - (c1 + 2 * c2 * t) / a ^ 2 +
    2 * c2 / a ^ 3) + Complex.exp (a * t) * ((c1 * 1 + c2 * (((2:ℕ):ℂ) * (t:ℂ) ^ (2 - 1) * 1)) / a -
    2 * c2 * 1 / a ^ 2) = (c0 + c1 * t + c2 * (t:ℂ) ^ 2) * Complex.exp (a * t)
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  push_cast
  field_simp
  ring

noncomputable def H (t : ℝ) : ℝ := max (1 - |t|) 0
noncomputable abbrev N : ℝ → ℝ := S6Spline.N
noncomputable def S (v : ℝ) : ℝ := sin (v / 2) / (v / 2)

theorem H_cont : Continuous H := by unfold H; fun_prop
theorem H_zero {t : ℝ} (h : 1 ≤ |t|) : H t = 0 := max_eq_right (by linarith)

theorem N_zero {t : ℝ} (h : 3 / 2 ≤ |t|) : N t = 0 := by
  show S6Spline.N t = 0
  unfold S6Spline.N
  rw [if_neg (by linarith)]
  split_ifs with h1
  · rw [le_antisymm h1 h]; norm_num
  · rfl

theorem N_cont : Continuous N := by
  have h : N = fun t : ℝ => if |t| ≤ 1 / 2 then 3 / 4 - t ^ 2 else if |t| ≤ 3 / 2 then (3 / 2 - |t|) ^ 2 / 2 else 0 := rfl
  rw [h]
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) continuous_const continuous_abs
    continuous_const fun t ht => by rw [ht]; norm_num) continuous_abs continuous_const fun t ht => ?_
  rw [if_pos (by rw [ht]; norm_num), ← sq_abs, ht]; norm_num

theorem S_exp {v : ℝ} (hv : v ≠ 0) : Complex.exp (-(Complex.I * v) / 2) - (Complex.exp (-(Complex.I * v) / 2))⁻¹ =
    -(Complex.I * v) * (S v : ℂ) := by
  have h1 : -(Complex.I * v) / 2 = -((v / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv
  rw [← Complex.exp_neg, h1, show -(-((v / 2 : ℝ) : ℂ) * Complex.I) = ((v / 2 : ℝ) : ℂ) * Complex.I by ring]
  have h2 : (S v : ℂ) = Complex.sin ((v / 2 : ℝ) : ℂ) / ((v / 2 : ℝ) : ℂ) := by unfold S; push_cast; rfl
  rw [h2, Complex.sin]
  generalize Complex.exp (-((v / 2 : ℝ) : ℂ) * Complex.I) = P
  generalize Complex.exp (((v / 2 : ℝ) : ℂ) * Complex.I) = Q
  push_cast
  field_simp
  linear_combination (P - Q) * Complex.I_sq

theorem H_int {v : ℝ} (hv : v ≠ 0) :
    ∫ t : ℝ, (H t : ℂ) * Complex.exp (-(Complex.I * v) * t) = ((S v ^ 2 : ℝ) : ℂ) := by
  set a : ℂ := -(Complex.I * v) with had
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv
  have ha : a ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hv')
  have hc : Continuous fun t : ℝ => (H t : ℂ) * Complex.exp (a * t) :=
    (Complex.continuous_ofReal.comp H_cont).mul (by fun_prop)
  have hsup : Function.support (fun t : ℝ => (H t : ℂ) * Complex.exp (a * t)) ⊆ Set.Ioc (-1) 1 := fun t ht => by
    by_contra h
    refine ht ?_
    have : 1 ≤ |t| := by
      by_contra h1
      have := abs_lt.1 (not_le.1 h1); exact h ⟨this.1, this.2.le⟩
    simp only [H_zero this, Complex.ofReal_zero, zero_mul]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsup,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ t in (-1:ℝ)..0, (H t : ℂ) * Complex.exp (a * t) =
      ∫ t in (-1:ℝ)..0, (1 + 1 * (t:ℂ) + 0 * (t:ℂ) ^ 2) * Complex.exp (a * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have : H t = 1 + t := by unfold H; rw [abs_of_nonpos ht.2, max_eq_left (by linarith [ht.1])]; ring
    beta_reduce; rw [this]; push_cast; ring
  have e2 : ∫ t in (0:ℝ)..1, (H t : ℂ) * Complex.exp (a * t) =
      ∫ t in (0:ℝ)..1, (1 + (-1) * (t:ℂ) + 0 * (t:ℂ) ^ 2) * Complex.exp (a * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have : H t = 1 - t := by unfold H; rw [abs_of_nonneg ht.1, max_eq_left (by linarith [ht.2])]
    beta_reduce; rw [this]; push_cast; ring
  rw [e1, e2, quad_int ha, quad_int ha]
  have hE := S_exp hv
  set X := Complex.exp (-(Complex.I * v) / 2) with hX
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have x1 : Complex.exp (a * ((1:ℝ):ℂ)) = X ^ 2 := by
    rw [hX, ← Complex.exp_nat_mul]; congr 1; simp only [had]; push_cast; ring
  have x2 : Complex.exp (a * ((-1:ℝ):ℂ)) = (X⁻¹) ^ 2 := by
    rw [hX, ← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; simp only [had]; push_cast; ring
  rw [x1, x2, show Complex.exp (a * ((0:ℝ):ℂ)) = 1 by simp]
  have h1 : ((S v ^ 2 : ℝ) : ℂ) = (X - X⁻¹) ^ 2 / a ^ 2 := by
    rw [hE]; simp only [had]; push_cast; field_simp
  rw [h1]
  have hXX : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0
  push_cast
  field_simp
  ring

theorem N_int {v : ℝ} (hv : v ≠ 0) :
    ∫ t : ℝ, (N t : ℂ) * Complex.exp (-(Complex.I * v) * t) = ((S v ^ 3 : ℝ) : ℂ) := by
  set a : ℂ := -(Complex.I * v) with had
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv
  have ha : a ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hv')
  have hc : Continuous fun t : ℝ => (N t : ℂ) * Complex.exp (a * t) :=
    (Complex.continuous_ofReal.comp N_cont).mul (by fun_prop)
  have hsup : Function.support (fun t : ℝ => (N t : ℂ) * Complex.exp (a * t)) ⊆ Set.Ioc (-(3 / 2)) (3 / 2) :=
    fun t ht => by
      by_contra h
      refine ht ?_
      have : 3 / 2 ≤ |t| := by
        by_contra h1
        have := abs_lt.1 (not_le.1 h1); exact h ⟨this.1, this.2.le⟩
      simp only [N_zero this, Complex.ofReal_zero, zero_mul]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsup,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := -(1 / 2)) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hout : ∀ t : ℝ, 1 / 2 ≤ |t| → |t| ≤ 3 / 2 → N t = (3 / 2 - |t|) ^ 2 / 2 := fun t h1 h2 => by
    show S6Spline.N t = _
    unfold S6Spline.N
    split_ifs with h3
    · have h4 := le_antisymm h3 h1
      rw [← sq_abs, h4]; norm_num
    · rfl
  have e1 : ∫ t in (-(3 / 2):ℝ)..(-(1 / 2)), (N t : ℂ) * Complex.exp (a * t) =
      ∫ t in (-(3 / 2):ℝ)..(-(1 / 2)), (9 / 8 + 3 / 2 * (t:ℂ) + 1 / 2 * (t:ℂ) ^ 2) * Complex.exp (a * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h0 : |t| = -t := abs_of_nonpos (by linarith [ht.2])
    beta_reduce
    rw [hout t (by rw [h0]; linarith [ht.2]) (by rw [h0]; linarith [ht.1]), h0]; push_cast; ring
  have e2 : ∫ t in (-(1 / 2):ℝ)..(1 / 2), (N t : ℂ) * Complex.exp (a * t) =
      ∫ t in (-(1 / 2):ℝ)..(1 / 2), (3 / 4 + 0 * (t:ℂ) + (-1) * (t:ℂ) ^ 2) * Complex.exp (a * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have : N t = 3 / 4 - t ^ 2 := S6Spline.N_mid (by linarith [ht.1]) ht.2
    beta_reduce; rw [this]; push_cast; ring
  have e3 : ∫ t in (1 / 2:ℝ)..(3 / 2), (N t : ℂ) * Complex.exp (a * t) =
      ∫ t in (1 / 2:ℝ)..(3 / 2), (9 / 8 + (-(3 / 2)) * (t:ℂ) + 1 / 2 * (t:ℂ) ^ 2) * Complex.exp (a * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h0 : |t| = t := abs_of_nonneg (by linarith [ht.1])
    beta_reduce
    rw [hout t (by rw [h0]; exact ht.1) (by rw [h0]; exact ht.2), h0]; push_cast; ring
  rw [e1, e2, e3, quad_int ha, quad_int ha, quad_int ha]
  have hE := S_exp hv
  set X := Complex.exp (-(Complex.I * v) / 2) with hX
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have x1 : Complex.exp (a * ((1 / 2:ℝ):ℂ)) = X := by
    rw [hX]; congr 1; simp only [had]; push_cast; ring
  have x2 : Complex.exp (a * ((-(1 / 2):ℝ):ℂ)) = X⁻¹ := by
    rw [hX, ← Complex.exp_neg]; congr 1; simp only [had]; push_cast; ring
  have x3 : Complex.exp (a * ((3 / 2:ℝ):ℂ)) = X ^ 3 := by
    rw [hX, ← Complex.exp_nat_mul]; congr 1; simp only [had]; push_cast; ring
  have x4 : Complex.exp (a * ((-(3 / 2):ℝ):ℂ)) = X⁻¹ ^ 3 := by
    rw [hX, ← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; simp only [had]; push_cast; ring
  rw [x1, x2, x3, x4]
  have h1 : ((S v ^ 3 : ℝ) : ℂ) = (X - X⁻¹) ^ 3 / a ^ 3 := by
    rw [hE]; simp only [had]; push_cast; field_simp
  rw [h1]
  push_cast
  field_simp
  ring

/-! ### Poisson -/

theorem S_le (v : ℝ) : |S v| ≤ 1 := by
  unfold S; rw [abs_div]
  exact div_le_one_of_le₀ abs_sin_le_abs (abs_nonneg _)

theorem S_summable (y : ℝ) : Summable fun k : ℤ => S (y + 2 * π * k) ^ 2 := by
  have h := (Real.summable_one_div_int_add_rpow (y / (2 * π)) 2).2 one_lt_two
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (h.mul_left (1 / π ^ 2))
  have hπ := pi_pos
  have e : (y + 2 * π * k) / 2 = π * (k + y / (2 * π)) := by field_simp; ring
  unfold S
  rw [e, div_pow, mul_pow, Real.rpow_two, sq_abs, one_div_mul_one_div]
  exact div_le_div_of_nonneg_right (sin_sq_le_one _) (by positivity)

theorem poisson {G : ℝ → ℝ} (hG : Continuous G) {R : ℝ} (hR : ∀ t, R ≤ |t| → G t = 0) {q : ℕ} (hq : 2 ≤ q)
    (hint : ∀ v : ℝ, v ≠ 0 → ∫ t : ℝ, (G t : ℂ) * Complex.exp (-(Complex.I * v) * t) = ((S v ^ q : ℝ) : ℂ))
    {y : ℝ} (hy : ∀ k : ℤ, y + 2 * π * k ≠ 0) (u : ℝ) :
    ∑' j : ℤ, (G (u - j) : ℂ) * Complex.exp (Complex.I * y * j) =
      ∑' k : ℤ, ((S (y + 2 * π * k) ^ q : ℝ) : ℂ) * Complex.exp (Complex.I * ((y + 2 * π * k : ℝ) : ℂ) * u) := by
  set f : ℝ → ℂ := fun t => (G t : ℂ) * Complex.exp (-(Complex.I * y) * t) with hf
  have hfc : Continuous f := (Complex.continuous_ofReal.comp hG).mul (by fun_prop)
  have hsupp : HasCompactSupport f := AS.supp_cpt (R := R) fun t ht => by
    simp only [hf, hR t ht.le, Complex.ofReal_zero, zero_mul]
  have hO : f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2:ℝ)) := by
    have := hasCompactSupport_iff_eventuallyEq.1 hsupp
    rw [coclosedCompact_eq_cocompact] at this
    exact this.trans_isBigO (Asymptotics.isBigO_zero _ _)
  have hF : ∀ k : ℤ, 𝓕 f k = ((S (y + 2 * π * k) ^ q : ℝ) : ℂ) := fun k => by
    rw [Real.fourier_real_eq_integral_exp_smul, ← hint _ (hy k)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show Complex.exp _ • ((G t : ℂ) * _) = _
    rw [smul_eq_mul, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hsum : Summable fun k : ℤ => 𝓕 f k := by
    refine Summable.of_norm_bounded (S_summable y) fun k => ?_
    rw [hF, Complex.norm_real, Real.norm_eq_abs, abs_pow, ← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) (S_le _) hq
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hfc one_lt_two hO hsum u
  have h1 : ∑' j : ℤ, (G (u - j) : ℂ) * Complex.exp (Complex.I * y * j) =
      Complex.exp (Complex.I * y * u) * ∑' n : ℤ, f (u + n) := by
    rw [← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun j => ?_
    simp only [hf, Equiv.neg_apply]
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    rw [sub_neg_eq_add]; congr 2; ring
  rw [h1, hP, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [hF, fourier_coe_apply, mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem v_ne {y : ℝ} (hy0 : 0 < y) (hyπ : y ≤ π) (k : ℤ) : y + 2 * π * k ≠ 0 := by
  have hπ := pi_pos
  intro h
  have h1 : (k:ℝ) < 0 := by nlinarith
  have h2 : (k:ℝ) ≤ -1 := by
    have : k ≤ -1 := by have : k < 0 := by exact_mod_cast h1
                        omega
    exact_mod_cast this
  nlinarith

theorem sinc_sq_sum {y : ℝ} (hy0 : 0 < y) (hyπ : y ≤ π) : HasSum (fun k : ℤ => S (y + 2 * π * k) ^ 2) 1 := by
  have h := poisson H_cont (R := 1) (fun t => H_zero) le_rfl (fun v => H_int) (v_ne hy0 hyπ) 0
  rw [tsum_eq_single 0 fun j hj => by
    rw [H_zero (by rw [zero_sub, abs_neg]; exact_mod_cast Int.one_le_abs hj), Complex.ofReal_zero, zero_mul]] at h
  have h2 : ∑' k : ℤ, S (y + 2 * π * k) ^ 2 = 1 := by
    have : ((∑' k : ℤ, S (y + 2 * π * k) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_tsum]
      simpa [H] using h.symm
    exact_mod_cast this
  rw [← h2]; exact (S_summable y).hasSum

theorem spline_sin {y : ℝ} (hy0 : 0 < y) (hyπ : y ≤ π) (u : ℝ) (T : Finset ℤ) (hT : ∀ j ∉ T, 3 / 2 ≤ |u - j|) :
    HasSum (fun k : ℤ => S (y + 2 * π * k) ^ 3 * sin ((y + 2 * π * k) * u)) (∑ j ∈ T, sin (y * j) * N (u - j)) := by
  have h := poisson N_cont (R := 3 / 2) (fun t => N_zero) (by norm_num) (fun v => N_int) (v_ne hy0 hyπ) u
  rw [tsum_eq_sum (s := T) fun j hj => by rw [N_zero (hT j hj), Complex.ofReal_zero, zero_mul]] at h
  have hs : Summable fun k : ℤ => ((S (y + 2 * π * k) ^ 3 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((y + 2 * π * k : ℝ) : ℂ) * u) := by
    refine Summable.of_norm_bounded (S_summable y) fun k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, ← sq_abs (S _),
      show Complex.I * ((y + 2 * π * k : ℝ) : ℂ) * u = (((y + 2 * π * k) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact pow_le_pow_of_le_one (abs_nonneg _) (S_le _) (by norm_num)
  have h2 := hs.hasSum
  rw [← h] at h2
  have h3 := Complex.hasSum_im h2
  have him : ∀ (r θ : ℝ), ((r:ℂ) * Complex.exp (θ * Complex.I)).im = r * sin θ := fun r θ => by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  convert h3 using 1
  · funext k
    rw [show Complex.I * ((y + 2 * π * k : ℝ) : ℂ) * u = (((y + 2 * π * k) * u : ℝ) : ℂ) * Complex.I by push_cast; ring, him]
  · rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Complex.I * y * j = ((y * j : ℝ) : ℂ) * Complex.I by push_cast; ring, him]; ring

theorem spline_id (u : ℝ) (T : Finset ℤ) (hT : ∀ j ∉ T, 3 / 2 ≤ |u - j|) : ∑ j ∈ T, (j:ℝ) * N (u - j) = u := by
  set i := round u
  set w := u - i with hw
  have hw1 := abs_le.1 (abs_sub_round u)
  have e1 : ∑' j : ℤ, (j:ℝ) * N (u - j) = ∑ j ∈ T, (j:ℝ) * N (u - j) :=
    tsum_eq_sum fun j hj => by rw [N_zero (hT j hj), mul_zero]
  have e2 : ∑' j : ℤ, (j:ℝ) * N (u - j) = ∑ j ∈ Finset.Icc (-1:ℤ) 1, ((j:ℝ) + i) * N (w - j) := by
    rw [← (Equiv.addRight i).tsum_eq]
    have : ∀ j : ℤ, (((Equiv.addRight i) j : ℤ) : ℝ) * N (u - ((Equiv.addRight i) j : ℤ)) = ((j:ℝ) + i) * N (w - j) :=
      fun j => by simp only [Equiv.coe_addRight, hw]; push_cast; congr 2; ring
    rw [tsum_congr this]
    refine tsum_eq_sum fun j hj => ?_
    have hj' : 2 ≤ |j| := by
      by_contra h
      have := abs_lt.1 (not_le.1 h)
      exact hj (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have : N (w - j) = 0 := S6Spline.N_far (by linarith [hw1.1, hw]) hw1.2 j hj'
    rw [this, mul_zero]
  obtain ⟨m0, m1, -⟩ := S6Spline.moments_r1 (u := w) (by linarith [hw1.1, hw]) hw1.2
  rw [← e1, e2]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  show _ + (i:ℝ) * ∑ j ∈ Finset.Icc (-1:ℤ) 1, S6Spline.N (w - j) = u
  rw [m0]
  show (∑ j ∈ Finset.Icc (-1:ℤ) 1, (j:ℝ) * S6Spline.N (w - j)) + _ = u
  rw [m1, hw]; ring

end Hat

namespace AS

variable {s : ℝ} [hs : Fact (0 ≤ s)]

theorem InB.hasSum {κ : ℕ} (hν : 0 < ⌈s⌉₊) {ι : Type} (a : ι → ℂ) (l : ι → ℝ) (hl : ∀ k, 0 < l k)
    (ha : Summable fun k => ‖a k‖) {V : ℝ → ℂ}
    (hV : ∀ x : ℝ, |x| ≤ 1 / 2 → HasSum (fun k => a k * (Kf s κ (l k) x : ℂ)) (V x)) :
    InB s κ (∑' k, ‖a k‖) V := InB.of fun η hη => by
  classical
  set C : ℝ := 3 + ⌈s⌉₊
  have hC : 0 < C := by positivity
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 ha.hasSum (η / C) (by positivity)
  have h1 := hT T le_rfl
  rw [Real.dist_eq, abs_sub_comm] at h1
  have h2 := (le_abs_self _).trans h1.le
  refine ⟨{k // k ∈ T}, inferInstance, fun k => a k, fun k => l k, fun k => hl _, ?_, fun x hx => ?_⟩
  · rw [Finset.sum_coe_sort T fun k => ‖a k‖]
    exact ha.sum_le_tsum T fun _ _ => norm_nonneg _
  · rw [Finset.sum_coe_sort T fun k => a k * (Kf s κ (l k) x : ℂ), ← (hV x hx).tsum_eq, norm_sub_rev,
      ← (hV x hx).summable.sum_add_tsum_compl (s := T), add_sub_cancel_left]
    have hb : Summable fun k : ((T : Set ι)ᶜ : Set ι) => ‖a k‖ * C := (ha.mul_right C).subtype _
    refine (tsum_of_norm_bounded hb.hasSum fun k => ?_).trans ?_
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (Kf_le κ hν (hl _) hx) (norm_nonneg _)
    · rw [tsum_mul_right]
      have h3 := ha.sum_add_tsum_compl (s := T)
      calc _ ≤ η / C * C := mul_le_mul_of_nonneg_right (by linarith) hC.le
        _ = η := by field_simp

end AS

#print axioms Hat.orth
#print axioms Hat.sinc_sq_sum
#print axioms Hat.spline_sin
#print axioms Hat.spline_id
#print axioms AS.InB.hasSum
