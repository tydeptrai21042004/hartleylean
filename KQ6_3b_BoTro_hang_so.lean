import KQ6_3_DinhLy_jet_order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bổ trợ cho Định lý 6.4, 6.5: hạt nhân `K_λ`, tập `rB`, hằng số `β_{s,κ}` và bước làm trơn

* `Kf s κ λ x = λ^{-s} R_{<ν}[P(λ·)](x)`, `ν = ⌈s⌉` (với `m < s < m+1` thì `ν = m+1`, đúng `𝓡_m`);
* `InB s κ r V`: `V ∈ rB` (`B` là bao đóng đều trên `I = [-1/2,1/2]` của các tổng chi phí `≤ 1`);
* `beta s κ` là (jet:scalar);
* `smooth_approx` là (jet:smoothed).
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology MeasureTheory

variable {s : ℝ} [hs : Fact (0 ≤ s)]

/-- `P(u) = cos u` nếu `κ` chẵn, `sin u` nếu `κ` lẻ. -/
noncomputable def Pk (κ : ℕ) (u : ℝ) : ℝ := if Even κ then Real.cos u else Real.sin u

noncomputable def it (κ : ℕ) : ℂ := if Even κ then 1 else Complex.I

theorem it_norm (κ : ℕ) : ‖it κ‖ = 1 := by unfold it; split_ifs <;> simp
theorem it_ne (κ : ℕ) : it κ ≠ 0 := norm_ne_zero_iff.1 (by rw [it_norm]; exact one_ne_zero)

theorem it_Pk (κ : ℕ) (u : ℝ) : it κ * (Pk κ u : ℂ) =
    (Complex.exp (Complex.I * u) + (-1) ^ κ * Complex.exp (-(Complex.I * u))) / 2 := by
  rw [mul_comm Complex.I]
  rcases Nat.even_or_odd κ with h | h
  · rw [h.neg_one_pow]
    simp only [it, Pk, if_pos h, Complex.ofReal_cos]
    rw [Complex.cos, neg_mul]; ring
  · rw [h.neg_one_pow]
    simp only [it, Pk, if_neg (Nat.not_even_iff_odd.2 h), Complex.ofReal_sin]
    rw [Complex.sin, neg_mul]
    linear_combination ((Complex.exp (-(u * Complex.I)) - Complex.exp (u * Complex.I)) / 2) *
      Complex.I_mul_I

theorem Pk_deriv (κ : ℕ) (x : ℝ) : HasDerivAt (Pk κ) (Pk κ (x + Real.pi / 2)) x := by
  unfold Pk
  split_ifs with h
  · rw [Real.cos_add_pi_div_two]; exact Real.hasDerivAt_cos x
  · rw [Real.sin_add_pi_div_two]; exact Real.hasDerivAt_sin x

theorem Pk_iter (κ j : ℕ) (x : ℝ) : iteratedDeriv j (Pk κ) x = Pk κ (x + j * (Real.pi / 2)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    have := (Pk_deriv κ (x + j * (Real.pi / 2))).comp_add_const x (j * (Real.pi / 2))
    rw [this.deriv]; congr 1; push_cast; ring

theorem exp_quarter (j : ℕ) : Complex.exp (Complex.I * ((j * (Real.pi / 2) : ℝ) : ℂ)) =
    Complex.I ^ j := by
  have h : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; simp
  rw [← h, ← Complex.exp_nat_mul, h]; congr 1; push_cast; ring

/-- `g_k(w)` đối xứng hóa. -/
noncomputable def gp (κ k : ℕ) (w : ℝ) : ℂ := (gr k w + (-1) ^ κ * gr k (-w)) / 2

theorem it_rem (κ k : ℕ) (w : ℝ) : it κ * ((Pk κ w - ∑ j ∈ Finset.range k,
    iteratedDeriv j (Pk κ) 0 * w ^ j / (j.factorial : ℝ) : ℝ) : ℂ) = gp κ k w := by
  have h1 : ∀ j : ℕ, it κ * ((iteratedDeriv j (Pk κ) 0 : ℝ) : ℂ) =
      (Complex.I ^ j + (-1) ^ κ * (-Complex.I) ^ j) / 2 := fun j => by
    rw [Pk_iter, zero_add, it_Pk, Complex.exp_neg, exp_quarter, ← inv_pow, Complex.inv_I]
  have h2 : (∑ j ∈ Finset.range k, it κ * (((iteratedDeriv j (Pk κ) 0 * w ^ j /
      (j.factorial : ℝ) : ℝ)) : ℂ)) = ((∑ j ∈ Finset.range k, (Complex.I * w) ^ j / (j.factorial : ℂ)) +
      (-1) ^ κ * ∑ j ∈ Finset.range k, (Complex.I * ((-w : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : it κ * (((iteratedDeriv j (Pk κ) 0 * w ^ j / (j.factorial : ℝ) : ℝ)) : ℂ) =
        it κ * ((iteratedDeriv j (Pk κ) 0 : ℝ) : ℂ) * (w:ℂ) ^ j / (j.factorial : ℂ) := by
      push_cast; ring
    rw [e, h1, show Complex.I * ((-w : ℝ) : ℂ) = -Complex.I * w by push_cast; ring, mul_pow, mul_pow]
    ring
  rw [Complex.ofReal_sub, mul_sub, it_Pk, Complex.ofReal_sum, Finset.mul_sum, h2]
  unfold gp gr
  rw [show Complex.I * ((-w : ℝ) : ℂ) = -(Complex.I * w) by push_cast; ring]
  ring

/-- `K_λ(x) = λ^{-s} (P(λx) - Σ_{j<⌈s⌉} P^{(j)}(0)(λx)^j/j!)`. -/
noncomputable def Kf (s : ℝ) (κ : ℕ) (l x : ℝ) : ℝ :=
  l ^ (-s) * (Pk κ (l * x) - ∑ j ∈ Finset.range ⌈s⌉₊,
    iteratedDeriv j (Pk κ) 0 * (l * x) ^ j / (j.factorial : ℝ))

theorem it_Kf (κ : ℕ) (l x : ℝ) :
    it κ * (Kf s κ l x : ℂ) = ((l ^ (-s) : ℝ) : ℂ) * gp κ ⌈s⌉₊ (l * x) := by
  rw [← it_rem]; unfold Kf; rw [Complex.ofReal_mul]; ring

/-- `V ∈ rB`. -/
def InB (s : ℝ) (κ : ℕ) (r : ℝ) (V : ℝ → ℂ) : Prop :=
  ∀ η > 0, ∃ (N : ℕ) (a : Fin N → ℂ) (l : Fin N → ℝ), (∀ j, 0 < l j) ∧ ∑ j, ‖a j‖ ≤ r ∧
    ∀ x : ℝ, |x| ≤ 1 / 2 → ‖∑ j, a j * (Kf s κ (l j) x : ℂ) - V x‖ ≤ η

/-- `p(x) = x^κ/κ!`. -/
noncomputable def pk (κ : ℕ) (x : ℝ) : ℂ := ((x ^ κ / (κ.factorial : ℝ) : ℝ) : ℂ)

/-- (jet:scalar). -/
noncomputable def beta (s : ℝ) (κ : ℕ) : ℝ := sInf {r | 0 < r ∧ InB s κ r (pk κ)}

theorem InB.gp {κ : ℕ} {r : ℝ} {V : ℝ → ℂ} (h : InB s κ r V) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin N → ℂ) (l : Fin N → ℝ), (∀ j, 0 < l j) ∧ ∑ j, ‖a j‖ ≤ r ∧
    ∀ x : ℝ, |x| ≤ 1 / 2 →
      ‖∑ j, a j * ((l j ^ (-s) : ℝ) : ℂ) * gp κ ⌈s⌉₊ (l j * x) - it κ * V x‖ ≤ η := by
  obtain ⟨N, a, l, h1, h2, h3⟩ := h η hη
  refine ⟨N, a, l, h1, h2, fun x hx => ?_⟩
  have e : ∑ j, a j * ((l j ^ (-s) : ℝ) : ℂ) * AS.gp κ ⌈s⌉₊ (l j * x) - it κ * V x =
      it κ * (∑ j, a j * (Kf s κ (l j) x : ℂ) - V x) := by
    rw [mul_sub, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← it_Kf]; ring
  rw [e, norm_mul, it_norm, one_mul]; exact h3 x hx

/-! ### Đạo hàm -/

theorem smi {D : ℝ → ℂ} (h : ContDiff ℝ (⊤ : ℕ∞) D) (i : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv i D) := by
  induction i with
  | zero => rwa [iteratedDeriv_zero]
  | succ i ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.1 ih).2

theorem smn {D : ℝ → ℂ} (h : ContDiff ℝ (⊤ : ℕ∞) D) (i : ℕ) : ContDiff ℝ i D :=
  h.of_le (by exact_mod_cast le_top)

theorem iter_ofReal {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun t => ((g t : ℝ) : ℂ)) x = ((iteratedDeriv i g x : ℝ) : ℂ) := by
  induction i generalizing g x with
  | zero => simp
  | succ i ih =>
    have h := contDiff_infty_iff_deriv.1 hg
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have : deriv (fun t => ((g t : ℝ) : ℂ)) = fun t => ((deriv g t : ℝ) : ℂ) :=
      funext fun t => (h.1 t).hasDerivAt.ofReal_comp.deriv
    rw [this]; exact ih h.2 x

theorem pk_smooth (κ : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (pk κ) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow κ).div_const _)

theorem pk_zero {κ i : ℕ} (h : i < κ) : iteratedDeriv i (pk κ) 0 = 0 := by
  unfold pk
  rw [iter_ofReal (g := fun x : ℝ => x ^ κ / (κ.factorial : ℝ)) ((contDiff_id.pow κ).div_const _)]
  have e : (fun x : ℝ => x ^ κ / (κ.factorial : ℝ)) = fun x => (κ.factorial : ℝ)⁻¹ * x ^ κ := by
    funext x; rw [div_eq_inv_mul]
  show ((iteratedDeriv i (fun x : ℝ => x ^ κ / (κ.factorial : ℝ)) 0 : ℝ) : ℂ) = 0
  rw [e, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, if_neg h.ne]; simp

theorem gr_smooth (k : ℕ) (l : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => gr k (l * x) :=
  (gr_contDiff k).comp (contDiff_const.mul contDiff_id)

theorem gr_iter_smul (i k : ℕ) (l x : ℝ) : iteratedDeriv i (fun x : ℝ => gr k (l * x)) x =
    (l:ℂ) ^ i * Complex.I ^ i * gr (k - i) (l * x) := by
  rw [iteratedDeriv_comp_const_smul (gr_contDiff k (n := i))]
  show (l ^ i : ℝ) • iteratedDeriv i (gr k) (l * x) = _
  rw [gr_iter, Complex.real_smul]; push_cast; ring

theorem gr_zero_eq (w : ℝ) : gr 0 w = Complex.exp (Complex.I * w) := by unfold gr; simp

theorem gr_at_zero {k : ℕ} (h : 0 < k) : gr k 0 = 0 := by
  have := gr_norm k 0
  rw [abs_zero, zero_pow h.ne', zero_mul] at this
  exact norm_le_zero_iff.1 this

theorem gp_fun (κ k : ℕ) (l : ℝ) : (fun x : ℝ => gp κ k (l * x)) =
    fun x => (1 / 2 : ℂ) * gr k (l * x) + ((-1) ^ κ / 2) * gr k (-l * x) := by
  funext x; unfold gp; rw [neg_mul]; ring

theorem gp_smooth (κ k : ℕ) (l : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => gp κ k (l * x) := by
  rw [gp_fun]
  exact (contDiff_const.mul (gr_smooth k l)).add (contDiff_const.mul (gr_smooth k (-l)))

theorem gp_iter (κ k i : ℕ) (l x : ℝ) : iteratedDeriv i (fun x : ℝ => gp κ k (l * x)) x =
    (1 / 2 : ℂ) * ((l:ℂ) ^ i * Complex.I ^ i * gr (k - i) (l * x)) +
      ((-1) ^ κ / 2) * (((-l : ℝ):ℂ) ^ i * Complex.I ^ i * gr (k - i) (-l * x)) := by
  rw [gp_fun, iteratedDeriv_fun_add
    ((contDiff_const.mul (smn (gr_smooth k l) i)).contDiffAt)
    ((contDiff_const.mul (smn (gr_smooth k (-l)) i)).contDiffAt),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, gr_iter_smul, gr_iter_smul]

/-! ### Tích phân từng phần và làm trơn -/

theorem int_ok {φ G : ℝ → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (hG : Continuous G)
    (x : ℝ) : Integrable fun y => φ y * G (x - y) :=
  (hφ.mul (hG.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (hc.mul_right (f' := fun y => G (x - y)))

theorem byp1 {φ D : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hD : ContDiff ℝ (⊤ : ℕ∞) D) (x : ℝ) :
    ∫ y, deriv φ y * D (x - y) = ∫ y, φ y * deriv D (x - y) := by
  have h1 := contDiff_infty_iff_deriv.1 hφ
  have h2 := contDiff_infty_iff_deriv.1 hD
  have i1 := int_ok h1.2.continuous hc.deriv hD.continuous x
  have i2 := int_ok hφ.continuous hc h2.2.continuous x
  have i3 := int_ok hφ.continuous hc hD.continuous x
  have h : ∫ y, (deriv φ y * D (x - y) - φ y * deriv D (x - y)) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun y => φ y * D (x - y))
      (fun y => ?_) (i1.sub i2) i3
    have k1 := (h1.1 y).hasDerivAt
    have k2 : HasDerivAt (fun y => D (x - y)) (-deriv D (x - y)) y :=
      (h2.1 (x - y)).hasDerivAt.comp_const_sub x y
    convert k1.mul k2 using 1
    ring
  rw [integral_sub i1 i2] at h
  exact sub_eq_zero.1 h

theorem cpt_iter {φ : ℝ → ℂ} (hc : HasCompactSupport φ) (i : ℕ) :
    HasCompactSupport (iteratedDeriv i φ) := by
  induction i with
  | zero => rwa [iteratedDeriv_zero]
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem byp {φ D : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hD : ContDiff ℝ (⊤ : ℕ∞) D) (i : ℕ) (x : ℝ) :
    ∫ y, iteratedDeriv i φ y * D (x - y) = ∫ y, φ y * iteratedDeriv i D (x - y) := by
  induction i generalizing D with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, byp1 (smi hφ i) (cpt_iter hc i) hD, ih (contDiff_infty_iff_deriv.1 hD).2,
      iteratedDeriv_succ']

/-- `φ⋆e^{ilx} = Φ(l)e^{ilx}` và hệ quả cho `g_k^{(i)}`, `i ≥ k`. -/
theorem conv_gp {φ : ℝ → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hev : ∀ y, φ (-y) = φ y) (κ : ℕ) {k i : ℕ} (hik : k ≤ i) (l x : ℝ) :
    ∫ y, φ y * iteratedDeriv i (fun x : ℝ => gp κ k (l * x)) (x - y) =
      (∫ y, φ y * gr 0 (l * y)) * iteratedDeriv i (fun x : ℝ => gp κ k (l * x)) x := by
  have hg : ∀ l : ℝ, Continuous fun x : ℝ => gr 0 (l * x) := fun l => (gr_smooth 0 l).continuous
  have hsub : ∀ l y : ℝ, gr 0 (l * (x - y)) = gr 0 (l * x) * gr 0 (-l * y) := fun l y => by
    rw [gr_zero_eq, gr_zero_eq, gr_zero_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hsym : ∀ l : ℝ, ∫ y, φ y * gr 0 (-l * y) = ∫ y, φ y * gr 0 (l * y) := fun l => by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show φ (-y) * gr 0 (-l * -y) = _
    rw [hev, neg_mul_neg]
  have hc1 : ∀ l : ℝ, Integrable fun y => φ y * gr 0 (l * y) := fun l =>
    (hφ.mul (hg l)).integrable_of_hasCompactSupport (hc.mul_right (f' := fun y => gr 0 (l * y)))
  simp only [gp_iter, Nat.sub_eq_zero_of_le hik]
  have e : (fun y => φ y * ((1 / 2 : ℂ) * ((l:ℂ) ^ i * Complex.I ^ i * gr 0 (l * (x - y))) +
      ((-1) ^ κ / 2) * (((-l : ℝ):ℂ) ^ i * Complex.I ^ i * gr 0 (-l * (x - y))))) =
      fun y => ((1 / 2 : ℂ) * ((l:ℂ) ^ i * Complex.I ^ i * gr 0 (l * x))) * (φ y * gr 0 (-l * y)) +
        (((-1) ^ κ / 2) * (((-l : ℝ):ℂ) ^ i * Complex.I ^ i * gr 0 (-l * x))) *
          (φ y * gr 0 (l * y)) := by
    funext y; rw [hsub, hsub (-l), neg_neg]; ring
  rw [e, integral_add ((hc1 _).const_mul _) ((hc1 _).const_mul _), integral_const_mul,
    integral_const_mul, hsym]
  ring

/-- (jet:smoothed) -/
theorem smooth_approx {κ : ℕ} (hsκ : s < κ) {r ρ b : ℝ} (h : InB s κ r (pk κ))
    (hρ : 1 < ρ) (hb0 : 0 < b) (hb : b < ρ / 2) (hb1 : b ≤ 1) (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (a : Fin N → ℂ) (l : Fin N → ℝ), (∀ j, 0 < l j) ∧
      ∑ j, ‖a j‖ ≤ ρ ^ ((κ:ℝ) - s) * r ∧ ∀ i ≤ L, ∀ x, |x| ≤ b →
      ‖iteratedDeriv i (fun x => ∑ j, a j * ((l j ^ (-s) : ℝ) : ℂ) * gp κ ⌈s⌉₊ (l j * x) -
        it κ * pk κ x) x‖ ≤ δ := by
  have hρ0 : 0 < ρ := by linarith
  set ν := ⌈s⌉₊ with hν
  have hνκ : ν ≤ κ := Nat.ceil_le.2 hsκ.le
  -- có thể giả sử `ν ≤ L`
  suffices H : ∀ L, ν ≤ L → ∃ (N : ℕ) (a : Fin N → ℂ) (l : Fin N → ℝ), (∀ j, 0 < l j) ∧
      ∑ j, ‖a j‖ ≤ ρ ^ ((κ:ℝ) - s) * r ∧ ∀ i ≤ L, ∀ x, |x| ≤ b →
      ‖iteratedDeriv i (fun x => ∑ j, a j * ((l j ^ (-s) : ℝ) : ℂ) * gp κ ν (l j * x) -
        it κ * pk κ x) x‖ ≤ δ by
    obtain ⟨N, a, l, h1, h2, h3⟩ := H (max L ν) (le_max_right _ _)
    exact ⟨N, a, l, h1, h2, fun i hi => h3 i (hi.trans (le_max_left _ _))⟩
  clear L; intro L hL
  set p : ℝ → ℂ := fun x => it κ * pk κ x with hp
  have hps : ContDiff ℝ (⊤ : ℕ∞) p := contDiff_const.mul (pk_smooth κ)
  -- bán kính làm trơn
  have hE : ∀ i ∈ Finset.range (L + 1), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, |x| ≤ b → ∀ y, |y| ≤ t →
      ‖iteratedDeriv i p (x - y) - iteratedDeriv i p x‖ ≤ δ / 2 := by
    intro i _
    have huc := (isCompact_closedBall (0:ℝ) 2).uniformContinuousOn_of_continuous
      (smi hps i).continuous.continuousOn
    obtain ⟨t, ht, H⟩ := Metric.uniformContinuousOn_iff_le.1 huc (δ / 2) (half_pos hδ)
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < min t 1 by positivity)] with u hu x hx y hy
    have hu1 := hu.2.trans (min_le_left _ _)
    have hu2 := hu.2.trans (min_le_right _ _)
    rw [← dist_eq_norm]
    refine H _ ?_ _ ?_ ?_
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have := abs_sub x y; linarith
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; linarith
    · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]; linarith
  obtain ⟨t, htE, ht0, htb⟩ := (((Finset.eventually_all _).2 hE).and
    (Ioc_mem_nhdsGT (show (0:ℝ) < ρ / 2 - b by linarith))).exists
  let ψ : ContDiffBump (0:ℝ) := ⟨t / 2, t, by positivity, by linarith⟩
  set φ : ℝ → ℂ := fun y => ((ψ.normed volume y : ℝ) : ℂ) with hφd
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.ofRealCLM.contDiff.comp ψ.contDiff_normed
  have hφc : HasCompactSupport φ :=
    ψ.hasCompactSupport_normed.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have hφev : ∀ y, φ (-y) = φ y := fun y => by simp only [hφd]; rw [ψ.normed_neg]
  have hφ0 : ∀ y, t < |y| → φ y = 0 := fun y hy => by
    have : ψ.normed volume y = 0 := by
      by_contra hne
      have h1 : y ∈ Function.support (ψ.normed volume) := hne
      rw [ψ.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h1
      exact absurd h1 (not_lt.2 hy.le)
    simp only [hφd, this, Complex.ofReal_zero]
  have hφn : ∫ y, ‖φ y‖ = 1 := by
    rw [← ψ.integral_normed (μ := volume)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show ‖((ψ.normed volume y : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (ψ.nonneg_normed y)]
  have hφ1 : ∫ y, φ y = 1 := by
    have := integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun y => ψ.normed volume y)
    rw [ψ.integral_normed] at this
    exact this.trans Complex.ofReal_one
  have hφin : Integrable φ := hφs.continuous.integrable_of_hasCompactSupport hφc
  have hin : ∀ i, Integrable fun y => ‖iteratedDeriv i φ y‖ := fun i =>
    ((smi hφs i).continuous.integrable_of_hasCompactSupport (cpt_iter hφc i)).norm
  set M := 1 + ∑ i ∈ Finset.range (L + 1), ∫ y, ‖iteratedDeriv i φ y‖
  have hMp : 0 < M := by
    have : 0 ≤ ∑ i ∈ Finset.range (L + 1), ∫ y, ‖iteratedDeriv i φ y‖ :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun y => norm_nonneg _
    linarith
  have hM : ∀ i ≤ L, ∫ y, ‖iteratedDeriv i φ y‖ ≤ M := fun i hi => by
    have := Finset.single_le_sum (f := fun i => ∫ y, ‖iteratedDeriv i φ y‖)
      (fun _ _ => integral_nonneg fun y => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    linarith
  obtain ⟨N, a, l, hl, ha, hcl⟩ := h.gp (η := δ / (2 * M) / ρ ^ κ) (by positivity)
  set a' : Fin N → ℂ := fun j => ((ρ ^ ((κ:ℝ) - s) : ℝ) : ℂ) * a j
  set l' : Fin N → ℝ := fun j => l j / ρ
  have hl' : ∀ j, 0 < l' j := fun j => div_pos (hl j) hρ0
  set D0 : ℝ → ℂ := fun x => ∑ j, a' j * ((l' j ^ (-s) : ℝ) : ℂ) * gp κ ν (l' j * x) - p x with hD0
  have hsum_s : ∀ c : Fin N → ℂ, ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => ∑ j, c j * gp κ ν (l' j * x) :=
    fun c => ContDiff.sum fun j _ => contDiff_const.mul (gp_smooth κ ν _)
  have hiter : ∀ (c : Fin N → ℂ) (i : ℕ) (x : ℝ),
      iteratedDeriv i (fun x : ℝ => ∑ j, c j * gp κ ν (l' j * x) - p x) x =
      ∑ j, c j * iteratedDeriv i (fun x : ℝ => gp κ ν (l' j * x)) x - iteratedDeriv i p x := by
    intro c i x
    rw [iteratedDeriv_fun_sub (smn (hsum_s c) i).contDiffAt (smn hps i).contDiffAt,
      iteratedDeriv_fun_sum fun j _ => (smn (contDiff_const.mul (gp_smooth κ ν _)) i).contDiffAt]
    congr 1
    exact Finset.sum_congr rfl fun j _ => iteratedDeriv_const_mul_field _ _
  have hD0s : ContDiff ℝ (⊤ : ℕ∞) D0 := (hsum_s _).sub hps
  have hD0b : ∀ x, |x| ≤ ρ / 2 → ‖D0 x‖ ≤ δ / (2 * M) := by
    intro x hx
    have e : D0 x = ((ρ ^ κ : ℝ) : ℂ) * (∑ j, a j * ((l j ^ (-s) : ℝ) : ℂ) * gp κ ν (l j * (x / ρ)) -
        it κ * pk κ (x / ρ)) := by
      rw [mul_sub, Finset.mul_sum]
      simp only [hD0, a', l', hp]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have e1 : ρ ^ ((κ:ℝ) - s) * (l j / ρ) ^ (-s) = ρ ^ κ * l j ^ (-s) := by
          rw [Real.div_rpow (hl j).le hρ0.le, Real.rpow_sub hρ0, Real.rpow_neg hρ0.le,
            Real.rpow_natCast]
          have : ρ ^ s ≠ 0 := (Real.rpow_pos_of_pos hρ0 s).ne'
          field_simp
        have e2 : ((ρ ^ ((κ:ℝ) - s) : ℝ) : ℂ) * (((l j / ρ) ^ (-s) : ℝ) : ℂ) =
            ((ρ ^ κ : ℝ) : ℂ) * ((l j ^ (-s) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, e1, Complex.ofReal_mul]
        rw [show l j / ρ * x = l j * (x / ρ) by ring]
        linear_combination (a j * gp κ ν (l j * (x / ρ))) * e2
      · unfold pk
        have : x ^ κ / (κ.factorial : ℝ) = ρ ^ κ * ((x / ρ) ^ κ / (κ.factorial : ℝ)) := by
          rw [div_pow]; field_simp
        rw [this, Complex.ofReal_mul]; ring
    have hx' : |x / ρ| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]; linarith
    have hρk : 0 < ρ ^ κ := by positivity
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρk.le]
    calc _ ≤ ρ ^ κ * (δ / (2 * M) / ρ ^ κ) := mul_le_mul_of_nonneg_left (hcl _ hx') hρk.le
      _ = _ := by field_simp
  set Φ : ℝ → ℂ := fun l => ∫ y, φ y * gr 0 (l * y)
  have hΦ : ∀ l, ‖Φ l‖ ≤ 1 := fun l => by
    rw [← hφn]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show ‖φ y * gr 0 (l * y)‖ = ‖φ y‖
    rw [norm_mul, gr_zero_eq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  set T : ℝ → ℂ := fun x => ∑ j, (a' j * Φ (l' j)) * ((l' j ^ (-s) : ℝ) : ℂ) * gp κ ν (l' j * x) - p x
  have hTs : ContDiff ℝ (⊤ : ℕ∞) T := (hsum_s _).sub hps
  -- cấp `≥ ν`
  have hhigh : ∀ i, ν ≤ i → i ≤ L → ∀ x, |x| ≤ b → ‖iteratedDeriv i T x‖ ≤ δ := by
    intro i hi hiL x hx
    have hgc : ∀ j, Continuous (iteratedDeriv i fun x : ℝ => gp κ ν (l' j * x)) := fun j =>
      (smi (gp_smooth κ ν _) i).continuous
    have hpc := (smi hps i).continuous
    have e1 : ∫ y, φ y * iteratedDeriv i D0 (x - y) = ∑ j, (a' j * Φ (l' j)) *
        ((l' j ^ (-s) : ℝ) : ℂ) * iteratedDeriv i (fun x : ℝ => gp κ ν (l' j * x)) x -
        ∫ y, φ y * iteratedDeriv i p (x - y) := by
      have e : (fun y => φ y * iteratedDeriv i D0 (x - y)) = fun y =>
          ∑ j, a' j * ((l' j ^ (-s) : ℝ) : ℂ) *
            (φ y * iteratedDeriv i (fun x : ℝ => gp κ ν (l' j * x)) (x - y)) -
          φ y * iteratedDeriv i p (x - y) := by
        funext y
        rw [hD0, hiter, mul_sub, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      have i1 : ∀ j ∈ Finset.univ, Integrable fun y => a' j * ((l' j ^ (-s) : ℝ) : ℂ) *
          (φ y * iteratedDeriv i (fun x : ℝ => gp κ ν (l' j * x)) (x - y)) := fun j _ =>
        (int_ok hφs.continuous hφc (hgc j) x).const_mul _
      rw [e, integral_sub (integrable_finset_sum _ i1) (int_ok hφs.continuous hφc hpc x),
        integral_finset_sum _ i1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, conv_gp hφs.continuous hφc hφev κ hi]; ring
    have e2 : iteratedDeriv i T x = (∫ y, iteratedDeriv i φ y * D0 (x - y)) +
        ∫ y, φ y * (iteratedDeriv i p (x - y) - iteratedDeriv i p x) := by
      rw [byp hφs hφc hD0s, e1]
      have e3 : (fun y => φ y * (iteratedDeriv i p (x - y) - iteratedDeriv i p x)) =
          fun y => φ y * iteratedDeriv i p (x - y) - φ y * iteratedDeriv i p x := by
        funext y; ring
      rw [e3, integral_sub (int_ok hφs.continuous hφc hpc x) (hφin.mul_const _),
        integral_mul_const, hφ1, hiter]
      ring
    have b1 : ‖∫ y, iteratedDeriv i φ y * D0 (x - y)‖ ≤ δ / 2 := by
      have : ‖∫ y, iteratedDeriv i φ y * D0 (x - y)‖ ≤
          ∫ y, ‖iteratedDeriv i φ y‖ * (δ / (2 * M)) := by
        refine norm_integral_le_of_norm_le ((hin i).mul_const _) (Eventually.of_forall fun y => ?_)
        rw [norm_mul]
        rcases le_or_gt |y| t with hy | hy
        · refine mul_le_mul_of_nonneg_left (hD0b _ ?_) (norm_nonneg _)
          have := abs_sub x y; linarith
        · rw [iter_zero hφ0 i hy, norm_zero, zero_mul, zero_mul]
      refine this.trans ?_
      rw [integral_mul_const]
      calc _ ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_right (hM i hiL) (by positivity)
        _ = δ / 2 := by field_simp
    have b2 : ‖∫ y, φ y * (iteratedDeriv i p (x - y) - iteratedDeriv i p x)‖ ≤ δ / 2 := by
      have : ‖∫ y, φ y * (iteratedDeriv i p (x - y) - iteratedDeriv i p x)‖ ≤
          ∫ y, ‖φ y‖ * (δ / 2) := by
        refine norm_integral_le_of_norm_le (hφin.norm.mul_const _) (Eventually.of_forall fun y => ?_)
        rw [norm_mul]
        rcases le_or_gt |y| t with hy | hy
        · exact mul_le_mul_of_nonneg_left (htE i (Finset.mem_range.2 (Nat.lt_succ_of_le hiL)) x hx y hy)
            (norm_nonneg _)
        · rw [hφ0 y hy, norm_zero, zero_mul, zero_mul]
      rwa [integral_mul_const, hφn, one_mul] at this
    rw [e2]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add b1 b2
      _ = δ := add_halves δ
  -- cấp `< ν`
  have hzero : ∀ i < ν, iteratedDeriv i T 0 = 0 := by
    intro i hi
    have e : iteratedDeriv i p 0 = 0 := by
      rw [hp, iteratedDeriv_const_mul_field, pk_zero (hi.trans_le hνκ), mul_zero]
    rw [hiter, e, sub_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [gp_iter, mul_zero, mul_zero, gr_at_zero (Nat.sub_pos_of_lt hi)]; ring
  have hlow : ∀ d i, i + d = ν → ∀ x, |x| ≤ b → ‖iteratedDeriv i T x‖ ≤ δ := by
    intro d
    induction d with
    | zero => intro i hi; exact hhigh i (by omega) (by omega)
    | succ d ih =>
      intro i hi x hx
      have hd : ∀ y ∈ Set.Icc (-b) b, DifferentiableAt ℝ (iteratedDeriv i T) y := fun y _ =>
        (contDiff_infty_iff_deriv.1 (smi hTs i)).1 y
      have := (convex_Icc (-b) b).norm_image_sub_le_of_norm_deriv_le (C := δ) hd
        (fun y hy => by
          rw [← iteratedDeriv_succ]; exact ih (i + 1) (by omega) y (abs_le.2 hy))
        (show (0:ℝ) ∈ Set.Icc (-b) b from ⟨by linarith, hb0.le⟩) (abs_le.1 hx)
      rw [hzero i (by omega), sub_zero, sub_zero, Real.norm_eq_abs] at this
      exact this.trans (mul_le_of_le_one_right hδ.le (hx.trans hb1))
  refine ⟨N, fun j => a' j * Φ (l' j), l', hl', ?_, fun i hi x hx => ?_⟩
  · calc ∑ j, ‖a' j * Φ (l' j)‖ ≤ ∑ j, ρ ^ ((κ:ℝ) - s) * ‖a j‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          refine (mul_le_of_le_one_right (norm_nonneg _) (hΦ _)).trans (le_of_eq ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ0.le _)]
      _ = ρ ^ ((κ:ℝ) - s) * ∑ j, ‖a j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hρ0.le _)
  · rcases le_total ν i with h1 | h1
    · exact hhigh i h1 hi x hx
    · exact hlow (ν - i) i (by omega) x hx

end AS

#print axioms AS.smooth_approx
