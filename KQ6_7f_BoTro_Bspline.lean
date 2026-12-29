import KQ6_6b_BoTro_spline_Poisson
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# B-spline bậc cao cho (jet:hatk)

`Bs r` là tích chập của `r + 2` hàm chỉ thị của `[−1/2, 1/2]` (`Bs 0` là hàm mũ `H`). Các kết quả:

* `Bs_int`: biến đổi Fourier của `Bs r` là `sinc^{r+2}`;
* `Bs_poly`: `Σ_j j^d Bs r (u − j) = u^d +` (các đơn thức bậc `< d`, cùng tính chẵn lẻ) khi `d < r + 2`.
-/

namespace Hat

open Real Finset MeasureTheory

noncomputable def Bs : ℕ → ℝ → ℝ
  | 0 => H
  | r + 1 => fun t => ∫ x in (t - 1 / 2)..(t + 1 / 2), Bs r x

theorem Bs_cont (r : ℕ) : Continuous (Bs r) := by
  induction r with
  | zero => exact H_cont
  | succ r ih =>
    have h : ∀ t, Bs (r + 1) t = (∫ x in (0:ℝ)..(t + 1 / 2), Bs r x) - ∫ x in (0:ℝ)..(t - 1 / 2), Bs r x := fun t =>
      (intervalIntegral.integral_interval_sub_left (ih.intervalIntegrable _ _) (ih.intervalIntegrable _ _)).symm
    have hc : Continuous fun t => ∫ x in (0:ℝ)..t, Bs r x := intervalIntegral.continuous_primitive
      (fun a b => ih.intervalIntegrable a b) 0
    rw [show Bs (r + 1) = _ from funext h]
    exact (hc.comp (by fun_prop : Continuous fun t : ℝ => t + 1 / 2)).sub
      (hc.comp (by fun_prop : Continuous fun t : ℝ => t - 1 / 2))

theorem Bs_deriv (r : ℕ) (t : ℝ) : HasDerivAt (Bs (r + 1)) (Bs r (t + 1 / 2) - Bs r (t - 1 / 2)) t := by
  have ih := Bs_cont r
  have h : ∀ t, Bs (r + 1) t = (∫ x in (0:ℝ)..(t + 1 / 2), Bs r x) - ∫ x in (0:ℝ)..(t - 1 / 2), Bs r x := fun t =>
    (intervalIntegral.integral_interval_sub_left (ih.intervalIntegrable _ _) (ih.intervalIntegrable _ _)).symm
  have hd : ∀ t, HasDerivAt (fun t => ∫ x in (0:ℝ)..t, Bs r x) (Bs r t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (ih.intervalIntegrable _ _)
      (ih.stronglyMeasurableAtFilter _ _) ih.continuousAt
  rw [show Bs (r + 1) = _ from funext h]
  exact ((hd _).comp_add_const t (1 / 2)).sub ((hd _).comp_sub_const t (1 / 2))

theorem Bs_zero (r : ℕ) {t : ℝ} (h : (r + 2 : ℝ) / 2 ≤ |t|) : Bs r t = 0 := by
  induction r generalizing t with
  | zero => exact H_zero (by simpa using h)
  | succ r ih =>
    show ∫ x in (t - 1 / 2)..(t + 1 / 2), Bs r x = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    refine ih ?_
    push_cast at h
    have h1 : |t - x| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 := abs_sub_abs_le_abs_sub t x
    linarith

theorem Bs_even (r : ℕ) (t : ℝ) : Bs r (-t) = Bs r t := by
  induction r generalizing t with
  | zero => show H (-t) = H t; unfold H; rw [abs_neg]
  | succ r ih =>
    show ∫ x in (-t - 1 / 2)..(-t + 1 / 2), Bs r x = ∫ x in (t - 1 / 2)..(t + 1 / 2), Bs r x
    have h := intervalIntegral.integral_comp_neg (a := t - 1 / 2) (b := t + 1 / 2) (Bs r)
    simp only [ih] at h
    rw [h]; congr 1 <;> ring

theorem Bs_cpt (r : ℕ) : HasCompactSupport (Bs r) :=
  HasCompactSupport.intro (isCompact_closedBall (0:ℝ) ((r + 2 : ℝ) / 2)) fun t ht => Bs_zero r (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht; exact ht.le)

/-- Biến đổi Fourier của `Bs r`. -/
theorem Bs_int (r : ℕ) {v : ℝ} (hv : v ≠ 0) :
    ∫ t : ℝ, (Bs r t : ℂ) * Complex.exp (-(Complex.I * v) * t) = ((S v ^ (r + 2) : ℝ) : ℂ) := by
  induction r with
  | zero => exact H_int hv
  | succ r ih =>
    set a : ℂ := -(Complex.I * v) with ha
    have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv
    have ha0 : a ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hv')
    have hE : Continuous fun t : ℝ => Complex.exp (a * t) := by fun_prop
    have hint : ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
        Integrable fun t : ℝ => (f t : ℂ) * Complex.exp (a * t) := fun {f} hf hs => by
      refine ((Complex.continuous_ofReal.comp hf).mul hE).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.mul_right ?_
      exact hs.comp_left Complex.ofReal_zero
    have hsh : ∀ c : ℝ, ∫ t : ℝ, (Bs r (t + c) : ℂ) * Complex.exp (a * t) =
        Complex.exp (-(a * c)) * ((S v ^ (r + 2) : ℝ) : ℂ) := fun c => by
      rw [← ih, ← integral_const_mul, ← integral_add_right_eq_self
        (fun t : ℝ => Complex.exp (-(a * c)) * ((Bs r t : ℂ) * Complex.exp (a * t))) c]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show _ = Complex.exp (-(a * c)) * ((Bs r (t + c) : ℂ) * Complex.exp (a * ((t + c : ℝ) : ℂ)))
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have cs : ∀ c : ℝ, HasCompactSupport fun t => Bs r (t + c) := fun c =>
      (Bs_cpt r).comp_homeomorph (Homeomorph.addRight c)
    have ct : ∀ c : ℝ, Continuous fun t => Bs r (t + c) := fun c => (Bs_cont r).comp (by fun_prop)
    have hD : ∀ t, HasDerivAt (fun t : ℝ => (Bs (r + 1) t : ℂ))
        ((Bs r (t + 1 / 2) : ℂ) - (Bs r (t + -(1 / 2)) : ℂ)) t := fun t => by
      have := (Bs_deriv r t).ofReal_comp
      rw [Complex.ofReal_sub] at this; exact this
    have hE' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (a * t) / a) (Complex.exp (a * t)) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => a * (t : ℂ)) (a * 1) t := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
      refine (h1.cexp.div_const a).congr_deriv ?_
      field_simp
    have i1 := hint (Bs_cont (r + 1)) (Bs_cpt (r + 1))
    have i2 := hint (ct (1 / 2)) (cs (1 / 2))
    have i3 := hint (ct (-(1 / 2))) (cs (-(1 / 2)))
    have hp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t : ℝ => (Bs (r + 1) t : ℂ))
      (v := fun t : ℝ => Complex.exp (a * t) / a) (fun t _ => hD t) (fun t _ => hE' t) i1 (by
        have := (i2.sub i3).div_const a
        refine this.congr (Filter.Eventually.of_forall fun t => ?_)
        simp only [Pi.sub_apply, Pi.mul_apply]; ring) (by
        refine (i1.div_const a).congr (Filter.Eventually.of_forall fun t => ?_)
        simp only [Pi.mul_apply]; ring)
    have e2 : ∫ t : ℝ, ((Bs r (t + 1 / 2) : ℂ) - (Bs r (t + -(1 / 2)) : ℂ)) * (Complex.exp (a * t) / a) =
        (Complex.exp (-(a * (1 / 2 : ℝ))) - Complex.exp (-(a * (-(1 / 2) : ℝ)))) * ((S v ^ (r + 2) : ℝ) : ℂ) / a := by
      rw [sub_mul, ← hsh, ← hsh, ← integral_sub i2 i3, ← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show _ = _
      ring
    rw [hp, e2]
    have e3 := S_exp hv
    have e4 : Complex.exp (-(a * (1 / 2 : ℝ))) = (Complex.exp (-(Complex.I * v) / 2))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; rw [ha]; push_cast; ring
    have e5 : Complex.exp (-(a * (-(1 / 2) : ℝ))) = Complex.exp (-(Complex.I * v) / 2) := by
      congr 1; rw [ha]; push_cast; ring
    rw [e4, e5]
    have e6 : (Complex.exp (-(Complex.I * v) / 2))⁻¹ - Complex.exp (-(Complex.I * v) / 2) = -(a * (S v : ℂ)) := by
      rw [ha, ← e3]; ring
    rw [e6]; push_cast; field_simp; ring

/-! ### Đa thức bậc thấp -/

/-- Các hàm đa thức bậc `< k`. -/
def PL (k : ℕ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range fun i : Fin k => fun u : ℝ => u ^ (i : ℕ))

theorem PL.pow {i k : ℕ} (h : i < k) : (fun u : ℝ => u ^ i) ∈ PL k := Submodule.subset_span ⟨⟨i, h⟩, rfl⟩

theorem PL.mono {k l : ℕ} (h : k ≤ l) : PL k ≤ PL l :=
  Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact PL.pow (i.2.trans_le h))

theorem PL.coef {k : ℕ} {f : ℝ → ℝ} (h : f ∈ PL k) : ∃ c : Fin k → ℝ, ∀ u, f u = ∑ i, c i * u ^ (i:ℕ) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
  exact ⟨c, fun u => by rw [← hc]; simp⟩

/-- `f(u + c) − f(u)` hạ bậc. -/
theorem PL.shift_pow (c : ℝ) (d : ℕ) : (fun u : ℝ => (u + c) ^ d - u ^ d) ∈ PL d := by
  have h : (fun u : ℝ => (u + c) ^ d - u ^ d) =
      ∑ i ∈ range d, (c ^ (d - i) * (d.choose i : ℝ)) • fun u : ℝ => u ^ i := by
    funext u
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (PL.pow (Finset.mem_range.1 hi))

theorem PL.induct {k : ℕ} (T : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) {W : Submodule ℝ (ℝ → ℝ)}
    (h : ∀ i < k, T (fun u => u ^ i) ∈ W) {f : ℝ → ℝ} (hf : f ∈ PL k) : T f ∈ W := by
  have : PL k ≤ W.comap T := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i i.2)
  exact this hf

/-- Phép tịnh tiến. -/
def tr (c : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f u := f (u + c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Phép co giãn. -/
def dl (c : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f u := f (c * u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem PL.tr {k : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : f ∈ PL k) : Hat.tr c f ∈ PL k := by
  refine PL.induct _ (fun i hi => ?_) hf
  have h1 := Submodule.add_mem _ (PL.mono hi.le (PL.shift_pow c i)) (PL.pow hi)
  convert h1 using 1
  funext u; show (u + c) ^ i = (u + c) ^ i - u ^ i + u ^ i; ring

theorem PL.dl {k : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : f ∈ PL k) : Hat.dl c f ∈ PL k := by
  refine PL.induct _ (fun i hi => ?_) hf
  convert Submodule.smul_mem _ (c ^ i) (PL.pow hi) using 1
  funext u; show (c * u) ^ i = c ^ i * u ^ i; ring

/-- Hiệu tịnh tiến hạ bậc đi một. -/
theorem PL.diff {k : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : f ∈ PL (k + 1)) : (fun u => f (u + c) - f u) ∈ PL k := by
  refine PL.induct (Hat.tr c - LinearMap.id) (fun i hi => ?_) hf
  exact PL.mono (Nat.lt_succ_iff.1 hi) (PL.shift_pow c i)

/-- Nguyên hàm. -/
theorem PL.antideriv {k : ℕ} {g : ℝ → ℝ} (hg : g ∈ PL k) : ∃ G ∈ PL (k + 1), ∀ u, HasDerivAt G (g u) u := by
  obtain ⟨c, hc⟩ := PL.coef hg
  refine ⟨∑ i, (c i / ((i:ℕ) + 1)) • fun u : ℝ => u ^ ((i:ℕ) + 1),
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (PL.pow (by omega)), fun u => ?_⟩
  rw [hc]
  refine HasDerivAt.sum fun i _ => ?_
  refine ((hasDerivAt_pow ((i:ℕ) + 1) u).const_mul (c i / ((i:ℕ) + 1))).congr_deriv ?_
  have : ((i:ℕ):ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp

/-! ### Phép nội suy -/

theorem Bs_out (r : ℕ) {u v : ℝ} (h : |u - v| ≤ 1) {j : ℤ} (hj : j ∉ Icc (⌊v⌋ - (r + 4 : ℤ)) (⌊v⌋ + (r + 4 : ℤ))) :
    Bs r (u - j) = 0 := by
  refine Bs_zero r ?_
  have h1 := Int.floor_le v
  have h2 := Int.lt_floor_add_one v
  have h3 := abs_le.1 h
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg r
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  rcases hj with hj | hj
  · have : (j:ℝ) + 1 ≤ ⌊v⌋ - (r + 4) := by exact_mod_cast hj
    exact le_trans (by linarith) (le_abs_self _)
  · have : ⌊v⌋ + ((r:ℝ) + 4) + 1 ≤ j := by exact_mod_cast hj
    exact le_trans (by linarith) (neg_le_abs _)

/-- `F(u) = Σ_j f(j) Bs r (u − j)`. -/
noncomputable def Ip (r : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ := ∑' j : ℤ, f j * Bs r (u - j)

theorem Ip_fin (r : ℕ) (f : ℝ → ℝ) {u : ℝ} {T : Finset ℤ} (hT : ∀ j ∉ T, Bs r (u - j) = 0) :
    Ip r f u = ∑ j ∈ T, f j * Bs r (u - j) := tsum_eq_sum fun j hj => by rw [hT j hj, mul_zero]

theorem Ip_summable (r : ℕ) (f : ℝ → ℝ) (u : ℝ) : Summable fun j : ℤ => f j * Bs r (u - j) :=
  summable_of_ne_finset_zero (s := Icc (⌊u⌋ - (r + 4 : ℤ)) (⌊u⌋ + (r + 4 : ℤ))) fun j hj => by
    rw [Bs_out r (by simp) hj, mul_zero]

/-- `Ip` theo `f` là tuyến tính. -/
noncomputable def IpL (r : ℕ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := Ip r f
  map_add' f g := by
    funext u
    show ∑' j : ℤ, (f j + g j) * _ = (∑' j : ℤ, _) + ∑' j : ℤ, _
    rw [← (Ip_summable r f u).tsum_add (Ip_summable r g u)]
    exact tsum_congr fun j => add_mul _ _ _
  map_smul' c f := by
    funext u
    show ∑' j : ℤ, (c * f j) * _ = c * ∑' j : ℤ, _
    rw [← tsum_mul_left]
    exact tsum_congr fun j => mul_assoc _ _ _

theorem Ip_deriv (r : ℕ) (f : ℝ → ℝ) (u : ℝ) : HasDerivAt (Ip (r + 1) f)
    (Ip r (fun x => f x - f (x - 1)) (u + 1 / 2)) u := by
  set T := Icc (⌊u⌋ - ((r + 1 : ℕ) + 4 : ℤ)) (⌊u⌋ + ((r + 1 : ℕ) + 4 : ℤ)) with hT
  have h1 : HasDerivAt (fun x => ∑ j ∈ T, f j * Bs (r + 1) (x - j))
      (∑ j ∈ T, f j * (Bs r (u - j + 1 / 2) - Bs r (u - j - 1 / 2))) u := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact ((Bs_deriv r (u - j)).comp_sub_const u (j:ℝ)).const_mul _
  have h2 : Ip (r + 1) f =ᶠ[nhds u] fun x => ∑ j ∈ T, f j * Bs (r + 1) (x - j) := by
    filter_upwards [Metric.ball_mem_nhds u one_pos] with x hx
    refine Ip_fin (r + 1) f fun j hj => Bs_out (r + 1) (v := u) ?_ hj
    rw [Metric.mem_ball, Real.dist_eq] at hx; exact hx.le
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  have hTz : ∀ c : ℝ, |c| ≤ 1 / 2 → ∀ j ∉ T, Bs r (u - j + c) = 0 := fun c hc j hj => by
    have h3 : j ∉ Icc (⌊u⌋ - (r + 4 : ℤ)) (⌊u⌋ + (r + 4 : ℤ)) := fun h => hj (by
      rw [Finset.mem_Icc] at h ⊢; push_cast; omega)
    have := Bs_out r (u := u + c) (v := u) (by rw [add_sub_cancel_left]; linarith) h3
    rwa [show u + c - j = u - j + c by ring] at this
  have e1 : ∑ j ∈ T, f j * Bs r (u - j + 1 / 2) = Ip r f (u + 1 / 2) := by
    rw [Ip_fin r f (T := T) fun j hj => by
      have := hTz (1 / 2) (by norm_num [abs_of_pos]) j hj
      rwa [show u + 1 / 2 - (j:ℝ) = u - j + 1 / 2 by ring]]
    exact Finset.sum_congr rfl fun j _ => by congr 2; ring
  have e2 : ∑ j ∈ T, f j * Bs r (u - j - 1 / 2) = Ip r f (u - 1 / 2) := by
    rw [Ip_fin r f (T := T) fun j hj => by
      have := hTz (-(1 / 2)) (by rw [abs_neg]; norm_num [abs_of_pos]) j hj
      rwa [show u - 1 / 2 - (j:ℝ) = u - j + -(1 / 2) by ring]]
    exact Finset.sum_congr rfl fun j _ => by congr 2; ring
  have e3 : Ip r f (u - 1 / 2) = Ip r (fun x => f (x - 1)) (u + 1 / 2) := by
    unfold Ip
    rw [← (Equiv.subRight (1:ℤ)).tsum_eq]
    refine tsum_congr fun j => ?_
    simp only [Equiv.subRight_apply, Int.cast_sub, Int.cast_one]
    congr 2; ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [e1, e2, e3]
  unfold Ip
  rw [← (Ip_summable r f _).tsum_sub (Ip_summable r (fun x => f (x - 1)) _)]
  exact tsum_congr fun j => by ring

/-- `Σ_j H(u − j) = 1`, `Σ_j j H(u − j) = u`. -/
theorem Ip_H (u : ℝ) : Ip 0 (fun _ => 1) u = 1 ∧ Ip 0 (fun x => x) u = u := by
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  set i := ⌊u⌋
  have hz : ∀ j ∉ ({i, i + 1} : Finset ℤ), Bs 0 (u - j) = 0 := fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    refine Bs_zero 0 ?_
    rcases lt_or_gt_of_ne hj.1 with h | h
    · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
      exact le_trans (by push_cast; linarith) (le_abs_self _)
    · have : (i:ℝ) + 2 ≤ j := by exact_mod_cast (by omega : i + 2 ≤ j)
      exact le_trans (by push_cast; linarith) (neg_le_abs _)
  have hne : i ∉ ({i + 1} : Finset ℤ) := by simp
  have b0 : Bs 0 (u - i) = 1 - (u - i) := by
    show H _ = _
    unfold H; rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  have b1 : Bs 0 (u - ((i + 1 : ℤ) : ℝ)) = u - i := by
    show H _ = _
    unfold H; push_cast; rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  rw [Ip_fin 0 _ hz, Ip_fin 0 _ hz, Finset.sum_insert hne, Finset.sum_insert hne, Finset.sum_singleton,
    Finset.sum_singleton, b0, b1]
  push_cast; constructor <;> ring

theorem Ip_one (r : ℕ) (u : ℝ) : Ip r (fun _ => 1) u = 1 := by
  induction r generalizing u with
  | zero => exact (Ip_H u).1
  | succ r ih =>
    have h2 : Ip (r + 1) (fun _ => 1) u = ∑ j ∈ Icc (⌊u⌋ - ((r + 1 : ℕ) + 4 : ℤ)) (⌊u⌋ + ((r + 1 : ℕ) + 4 : ℤ)),
        (1:ℝ) * Bs (r + 1) (u - j) := Ip_fin _ _ fun j hj => Bs_out (r + 1) (by simp) hj
    rw [h2]
    have h3 : ∀ j : ℤ, (1:ℝ) * Bs (r + 1) (u - j) = ∫ x in (u - 1 / 2)..(u + 1 / 2), Bs r (x - j) := fun j => by
      rw [one_mul, intervalIntegral.integral_comp_sub_right (Bs r)]
      show ∫ x in (u - j - 1 / 2)..(u - j + 1 / 2), Bs r x = _
      congr 1 <;> ring
    simp only [h3]
    rw [← intervalIntegral.integral_finsetSum (f := fun (j : ℤ) x => Bs r (x - j)) fun j _ =>
      ((Bs_cont r).comp (by fun_prop : Continuous fun x : ℝ => x - (j:ℝ))).intervalIntegrable _ _]
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have h4 := Ip_fin r (fun _ => 1) (u := x) (T := Icc (⌊u⌋ - ((r + 1 : ℕ) + 4 : ℤ)) (⌊u⌋ + ((r + 1 : ℕ) + 4 : ℤ)))
      fun j hj => Bs_out r (v := u) (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) fun h => hj (by
        rw [Finset.mem_Icc] at h ⊢; push_cast; omega)
    rw [ih] at h4
    simp only [one_mul] at h4
    exact h4.symm

/-- `Σ_j j^d Bs r (u−j) = u^d +` bậc thấp hơn, khi `d < r + 2`. -/
theorem Ip_pow (r : ℕ) {d : ℕ} (hd : d < r + 2) : (Ip r (fun x => x ^ d) - fun u => u ^ d) ∈ PL d := by
  induction r generalizing d with
  | zero =>
    have h : (Ip 0 (fun x => x ^ d) - fun u => u ^ d) = 0 := by
      funext u
      show Ip 0 (fun x => x ^ d) u - u ^ d = 0
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · simp only [pow_zero, (Ip_H u).1, sub_self]
      · simp only [pow_one, (Ip_H u).2, sub_self]
    rw [h]; exact Submodule.zero_mem _
  | succ r ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · have h : (Ip (r + 1) (fun x => x ^ 0) - fun u => u ^ 0) = 0 := by
        funext u
        show Ip (r + 1) (fun x => x ^ 0) u - u ^ 0 = 0
        simp only [pow_zero, Ip_one, sub_self]
      rw [h]; exact Submodule.zero_mem _
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    -- `Δf` có bậc `≤ e`
    set g : ℝ → ℝ := fun x => x ^ (e + 1) - (x - 1) ^ (e + 1) with hg
    have hg1 : (g - fun x : ℝ => ((e:ℝ) + 1) * x ^ e) ∈ PL e := by
      have h : (g - fun x : ℝ => ((e:ℝ) + 1) * x ^ e) = ∑ i ∈ range e,
          (-((-1) ^ (e + 1 - i) * ((e + 1).choose i : ℝ))) • fun u : ℝ => u ^ i := by
        funext u
        simp only [Pi.sub_apply, hg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [sub_eq_add_neg u 1, add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right,
          Nat.add_sub_cancel_left, pow_one]
        push_cast
        have : ∑ i ∈ range e, -((-1:ℝ) ^ (e + 1 - i) * ((e + 1).choose i : ℝ)) * u ^ i =
            -∑ i ∈ range e, u ^ i * (-1) ^ (e + 1 - i) * ((e + 1).choose i : ℝ) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      rw [h]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (PL.pow (Finset.mem_range.1 hi))
    have hPL : ∀ {k : ℕ}, k ≤ r + 2 → ∀ {f : ℝ → ℝ}, f ∈ PL k → Ip r f ∈ PL k := fun {k} hk {f} hf => by
      refine PL.induct (IpL r) (fun i hi => ?_) hf
      have := Submodule.add_mem _ (PL.mono hi.le (ih (d := i) (by omega))) (PL.pow hi)
      convert this using 1
      show Ip r _ = _
      abel
    have hIg : (Ip r g - fun u : ℝ => ((e:ℝ) + 1) * u ^ e) ∈ PL e := by
      have h1 := hPL (by omega) hg1
      have h2 := Submodule.smul_mem _ ((e:ℝ) + 1) (ih (d := e) (by omega))
      have h3 := Submodule.add_mem _ h1 h2
      convert h3 using 1
      have h4 : Ip r (g - fun x : ℝ => ((e:ℝ) + 1) * x ^ e) = Ip r g - ((e:ℝ) + 1) • Ip r (fun x => x ^ e) := by
        have h5 := (IpL r).map_sub g (((e:ℝ) + 1) • fun x : ℝ => x ^ e)
        rw [(IpL r).map_smul] at h5; exact h5
      rw [h4]; funext u; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hder : (fun u => Ip r g (u + 1 / 2) - ((e:ℝ) + 1) * u ^ e) ∈ PL e := by
      have h1 := PL.tr (1 / 2) hIg
      have h2 := Submodule.smul_mem _ ((e:ℝ) + 1) (PL.shift_pow (1 / 2) e)
      convert Submodule.add_mem _ h1 h2 using 1
      funext u
      show _ = (Ip r g (u + 1 / 2) - ((e:ℝ) + 1) * (u + 1 / 2) ^ e) + ((e:ℝ) + 1) * ((u + 1 / 2) ^ e - u ^ e)
      ring
    obtain ⟨G, hG, hG'⟩ := PL.antideriv hder
    have hF : ∀ u, HasDerivAt (fun u => Ip (r + 1) (fun x => x ^ (e + 1)) u - u ^ (e + 1) - G u) 0 u := fun u => by
      have h1 := ((Ip_deriv r (fun x => x ^ (e + 1)) u).sub (hasDerivAt_pow (e + 1) u)).sub (hG' u)
      refine h1.congr_deriv ?_
      rw [Nat.add_sub_cancel]; push_cast; ring
    have hconst := is_const_of_deriv_eq_zero (fun u => (hF u).differentiableAt) fun u => (hF u).deriv
    set c := Ip (r + 1) (fun x => x ^ (e + 1)) 0 - 0 ^ (e + 1) - G 0
    have h1 := Submodule.add_mem _ hG (Submodule.smul_mem _ c (PL.pow (show 0 < e + 1 by omega)))
    convert h1 using 1
    funext u
    have : Ip (r + 1) (fun x => x ^ (e + 1)) u - u ^ (e + 1) - G u = c := hconst u 0
    show Ip (r + 1) (fun x => x ^ (e + 1)) u - u ^ (e + 1) = G u + c * u ^ 0
    rw [pow_zero, mul_one]; linarith

theorem Ip_parity (r d : ℕ) (u : ℝ) : Ip r (fun x => x ^ d) (-u) = (-1) ^ d * Ip r (fun x => x ^ d) u := by
  unfold Ip
  rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [show -u - -(j:ℝ) = -(u - j) by ring, Bs_even, neg_pow]; ring

theorem Ip_low {r k : ℕ} (hk : k ≤ r + 2) {f : ℝ → ℝ} (hf : f ∈ PL k) : Ip r f ∈ PL k := by
  refine PL.induct (IpL r) (fun i hi => ?_) hf
  have := Submodule.add_mem _ (PL.mono hi.le (Ip_pow r (d := i) (by omega))) (PL.pow hi)
  convert this using 1
  show Ip r _ = _
  abel

/-- Dạng có tính chẵn lẻ. -/
theorem Bs_poly (r : ℕ) {d : ℕ} (hd : d < r + 2) : ∃ b : ℕ → ℝ, ∀ u,
    Ip r (fun x => x ^ d) u = u ^ d + ∑ i ∈ range d, (if i % 2 = d % 2 then b i else 0) * u ^ i := by
  obtain ⟨c, hc⟩ := PL.coef (Ip_pow r hd)
  refine ⟨fun i => if h : i < d then c ⟨i, h⟩ else 0, fun u => ?_⟩
  have h1 := hc u
  have h2 := hc (-u)
  simp only [Pi.sub_apply] at h1 h2
  rw [Ip_parity] at h2
  have s1 : ((-1:ℝ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
  have h3 : Ip r (fun x => x ^ d) u - u ^ d = ∑ i : Fin d, c i * ((u ^ (i:ℕ) + (-1) ^ d * (-u) ^ (i:ℕ)) / 2) := by
    have h4 : (-1:ℝ) ^ d * ∑ i : Fin d, c i * (-u) ^ (i:ℕ) = Ip r (fun x => x ^ d) u - u ^ d := by
      rw [← h2, neg_pow u d]
      linear_combination (Ip r (fun x => x ^ d) u - u ^ d) * s1
    have : ∑ i : Fin d, c i * ((u ^ (i:ℕ) + (-1) ^ d * (-u) ^ (i:ℕ)) / 2) =
        (∑ i : Fin d, c i * u ^ (i:ℕ) + (-1) ^ d * ∑ i : Fin d, c i * (-u) ^ (i:ℕ)) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h4, ← h1]; ring
  rw [← sub_eq_iff_eq_add', h3, Finset.sum_range fun i => (if i % 2 = d % 2 then _ else (0:ℝ)) * u ^ i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left i.2]
  by_cases h : (i:ℕ) % 2 = d % 2
  · rw [ite_eq_left h]
    have : (-1:ℝ) ^ d * (-1) ^ (i:ℕ) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
    rw [neg_pow u]; linear_combination (c i * u ^ (i:ℕ) / 2) * this
  · rw [ite_eq_right h]
    have : (-1:ℝ) ^ d * (-1) ^ (i:ℕ) = -1 := by
      rw [← pow_add]; exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
    rw [neg_pow u]; linear_combination (c i * u ^ (i:ℕ) / 2) * this

/-- Tổng Poisson với `Bs r`. -/
theorem Bs_poisson (r : ℕ) {y : ℝ} (hy : ∀ k : ℤ, y + 2 * π * k ≠ 0) (u : ℝ) :
    HasSum (fun k : ℤ => ((S (y + 2 * π * k) ^ (r + 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((y + 2 * π * k : ℝ) : ℂ) * u))
      (∑' j : ℤ, (Bs r (u - j) : ℂ) * Complex.exp (Complex.I * y * j)) := by
  rw [poisson (Bs_cont r) (R := (r + 2 : ℝ) / 2) (fun t => Bs_zero r) (by omega) (fun v => Bs_int r) hy u]
  refine Summable.hasSum (Summable.of_norm_bounded (S_summable y) fun k => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, ← sq_abs (S _),
    show Complex.I * ((y + 2 * π * k : ℝ) : ℂ) * u = (((y + 2 * π * k) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact pow_le_pow_of_le_one (abs_nonneg _) (S_le _) (by omega)

/-- `Σ_k sinc²(v_k/2) = 1` với mọi `y`. -/
theorem sinc_sq_sum' {y : ℝ} (hy : ∀ k : ℤ, y + 2 * π * k ≠ 0) :
    HasSum (fun k : ℤ => S (y + 2 * π * k) ^ 2) 1 := by
  have h := poisson H_cont (R := 1) (fun t => H_zero) le_rfl (fun v => H_int) hy 0
  rw [tsum_eq_single 0 fun j hj => by
    rw [H_zero (by rw [zero_sub, abs_neg]; exact_mod_cast Int.one_le_abs hj), Complex.ofReal_zero, zero_mul]] at h
  have h2 : ∑' k : ℤ, S (y + 2 * π * k) ^ 2 = 1 := by
    have : ((∑' k : ℤ, S (y + 2 * π * k) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_tsum]
      simpa [H] using h.symm
    exact_mod_cast this
  rw [← h2]; exact (S_summable y).hasSum

end Hat

#print axioms Hat.Bs_poly
#print axioms Hat.Bs_poisson
