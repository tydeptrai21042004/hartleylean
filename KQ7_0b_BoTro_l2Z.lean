import KQ5_1_DinhLy_spec
import KQ7_0a_BoTro_mo_hinh
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Mục 7, bổ trợ b: lưới vô hạn, công thức (app:mult) trên `ℓ²(ℤ)`

* `casB`: các hàm `cas(nt)`, `n ∈ ℤ`, là cơ sở trực chuẩn của `L²(𝕋, dt/2π)`.
* `HZ : ℓ²(ℤ) ≃ L²(𝕋)`: phép biến đổi `H`, unita.
* `Tf f`: mở rộng bị chặn duy nhất của `u ↦ f ⋆ u`, với `H T_f H⁻¹ = ` nhân với `m = Hf`,
  `‖T_f‖ = max|m| ≤ ‖Jf‖₁ ≤ √2‖f‖₁`, `T_f* = T_{f̄}`, `T_f` tự liên hợp khi và chỉ khi `f` thực.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Mh

noncomputable instance instTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- `𝕋 = ℝ/2πℤ`. -/
noncomputable abbrev Tor : Type := AddCircle (2 * Real.pi)

/-- Độ đo `dt/(2π)`. -/
noncomputable abbrev mu : Measure Tor := AddCircle.haarAddCircle

noncomputable abbrev L2 : Type := ↥(Lp ℂ 2 mu)

/-! ### Toán tử nhân trên `L²(𝕋)` -/

/-- Nhân với hàm liên tục `g`. -/
noncomputable def Mop (g : C(Tor, ℂ)) : L2 →L[ℂ] L2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL mu ∞ 2 2 (ContinuousMap.toLp (E := ℂ) ∞ mu ℂ g)

theorem Mop_coe (g : C(Tor, ℂ)) (v : L2) : Mop g v =ᵐ[mu] fun t => g t * v t := by
  have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (ContinuousMap.toLp (E := ℂ) ∞ mu ℂ g) v
  filter_upwards [h1, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) mu g] with t h2 h3
  refine h2.trans ?_
  rw [h3]; rfl

theorem nsqL (v : L2) : ‖v‖ ^ 2 = ∫ t, ‖v t‖ ^ 2 ∂mu := by
  have h := congrArg Complex.re (L2.inner_def (𝕜 := ℂ) v v)
  have h1 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1] at h
  rw [h, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner v v)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show RCLike.re ⟪v t, v t⟫_ℂ = _
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

theorem intL (v : L2) : Integrable (fun t => ‖v t‖ ^ 2) mu := (Lp.memLp v).integrable_norm_pow (by norm_num)

noncomputable def circ : SM Tor L2 where
  op :=
    { toFun := Mop
      map_one' := by
        ext1 v; apply Lp.ext
        filter_upwards [Mop_coe 1 v] with t h
        rw [h]; simp
      map_mul' := fun a b => by
        ext1 v; apply Lp.ext
        have e : (Mop a * Mop b) v = Mop a (Mop b v) := rfl
        rw [e]
        filter_upwards [Mop_coe (a * b) v, Mop_coe a (Mop b v), Mop_coe b v] with t h1 h2 h3
        rw [h1, h2, h3, ContinuousMap.mul_apply, mul_assoc]
      map_zero' := by
        ext1 v; apply Lp.ext
        have e : (0 : L2 →L[ℂ] L2) v = 0 := rfl
        rw [e]
        filter_upwards [Mop_coe 0 v, Lp.coeFn_zero ℂ 2 mu] with t h1 h2
        rw [h1, h2]; simp
      map_add' := fun a b => by
        ext1 v; apply Lp.ext
        have e : (Mop a + Mop b) v = Mop a v + Mop b v := rfl
        rw [e]
        filter_upwards [Mop_coe (a + b) v, Mop_coe a v, Mop_coe b v,
          Lp.coeFn_add (Mop a v) (Mop b v)] with t h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3, ContinuousMap.add_apply, add_mul]
      commutes' := fun c => by
        ext1 v; apply Lp.ext
        have e : (algebraMap ℂ (L2 →L[ℂ] L2) c) v = c • v := by
          rw [Algebra.algebraMap_eq_smul_one]; rfl
        rw [e]
        filter_upwards [Mop_coe (algebraMap ℂ C(Tor, ℂ) c) v, Lp.coeFn_smul c v] with t h1 h2
        rw [h1, h2]; simp }
  adj g u v := by
    show ⟪Mop g u, v⟫_ℂ = ⟪u, Mop (star g) v⟫_ℂ
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Mop_coe g u, Mop_coe (star g) v] with t h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, map_mul, ContinuousMap.star_apply, RCLike.star_def]
    ring
  pw g h A B hA hB H v η := by
    show ‖Mop g v + Mop h η‖ ^ 2 ≤ _
    rw [nsqL, nsqL v, nsqL η, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((intL v).const_mul A) ((intL η).const_mul B)]
    refine integral_mono_ae (intL _) (((intL v).const_mul A).add ((intL η).const_mul B)) ?_
    filter_upwards [Mop_coe g v, Mop_coe h η, Lp.coeFn_add (Mop g v) (Mop h η)] with t h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]; exact H t _ _
  loc ω U hU := by
    obtain ⟨V, hVU, hV, hω⟩ := mem_nhds_iff.1 hU
    have hp : 0 < mu.real V := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hV.measure_pos mu ⟨ω, hω⟩).ne' (measure_ne_top _ _)
    set c : ℂ := ((((mu.real V) ^ (1 / (2 : ℝ≥0∞).toReal))⁻¹ : ℝ) : ℂ) with hc
    set e : L2 := indicatorConstLp 2 hV.measurableSet (measure_ne_top mu V) c with he
    have h0 : 0 < (mu.real V) ^ (1 / (2 : ℝ≥0∞).toReal) := Real.rpow_pos_of_pos hp _
    have e1 : ‖e‖ = 1 := by
      rw [he, norm_indicatorConstLp (by norm_num) (by norm_num), hc, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
    refine ⟨e, e1, fun g ε hε h => ?_⟩
    show ‖Mop g e‖ ≤ ε
    have := Lp.norm_le_mul_norm_of_ae_le_mul (f := Mop g e) (g := e) (c := ε) (by
      have k : ⇑e =ᵐ[mu] V.indicator fun _ => c := indicatorConstLp_coeFn
      filter_upwards [Mop_coe g e, k] with t h1 h2
      rw [h1, norm_mul]
      by_cases ht : t ∈ V
      · exact mul_le_mul_of_nonneg_right (h t (hVU ht)) (norm_nonneg _)
      · rw [h2, indicator_of_notMem ht]; simp)
    rwa [e1, mul_one] at this

/-! ### Cơ sở `cas(nt)` -/

open DCP2.S5 (α β ccas)

theorem conj_a : conj α = β := by
  unfold α β; rw [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]; ring
theorem conj_b : conj β = α := by
  unfold α β; rw [map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]; ring

/-- `cas(nt)` như hàm liên tục trên `𝕋`. -/
noncomputable def casC (n : ℤ) : C(Tor, ℂ) := β • fourier n + α • fourier (-n)

theorem casC_apply (n : ℤ) (t : ℝ) : casC n (t : Tor) = ccas (n * t) := by
  have h1 : fourier n (t : Tor) = Complex.exp ((n * t : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]; congr 1
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  have h2 : fourier (-n) (t : Tor) = Complex.exp (-((n * t : ℂ) * Complex.I)) := by
    rw [fourier_coe_apply]; congr 1
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  show β * fourier n (t : Tor) + α * fourier (-n) (t : Tor) = _
  rw [h1, h2, ← DCP2.S5.alpha_beta_cas]; ring

/-- `cas(nt) = cos(nt) + sin(nt)`. -/
theorem casC_real (n : ℤ) (t : ℝ) :
    casC n (t : Tor) = ((Real.cos (n * t) + Real.sin (n * t) : ℝ) : ℂ) := by
  rw [casC_apply]; unfold ccas; push_cast; rfl

noncomputable def casL (n : ℤ) : L2 := ContinuousMap.toLp (E := ℂ) 2 mu ℂ (casC n)

theorem casL_eq (n : ℤ) : casL n = β • fourierLp 2 n + α • fourierLp 2 (-n) := by
  unfold casL casC; rw [map_add, map_smul, map_smul]

theorem casL_on : Orthonormal ℂ casL := by
  rw [orthonormal_iff_ite]
  intro i j
  have hf := (orthonormal_iff_ite.1 (orthonormal_fourier (T := 2 * Real.pi)))
  rw [casL_eq, casL_eq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hf, conj_a, conj_b,
    neg_inj]
  have e1 : (-i = j) = (i = -j) := by rw [neg_eq_iff_eq_neg]
  simp only [e1]
  have h1 := S5Spec.ab_mul
  have h2 := S5Spec.ab_sq
  split_ifs <;> first
    | (exfalso; omega)
    | linear_combination h1 + h2
    | linear_combination h1
    | linear_combination h2
    | ring

theorem casL_perp : (Submodule.span ℂ (range casL))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h1 : ∀ n, ⟪casL n, x⟫_ℂ = 0 := fun n => hx _ (Submodule.subset_span ⟨n, rfl⟩)
  have h2 : ∀ n, ⟪(fourierLp 2 n : L2), x⟫_ℂ = 0 := fun n => by
    have a1 := h1 n; have a2 := h1 (-n)
    rw [casL_eq, inner_add_left, inner_smul_left, inner_smul_left, conj_a, conj_b] at a1 a2
    rw [neg_neg] at a2
    linear_combination β * a1 + α * a2 -
      ⟪(fourierLp 2 n : L2), x⟫_ℂ * S5Spec.ab_mul - ⟪(fourierLp 2 (-n) : L2), x⟫_ℂ * S5Spec.ab_sq
  have h3 : fourierBasis.repr x = 0 := by
    ext n
    rw [HilbertBasis.repr_apply_apply, coe_fourierBasis, h2]; rfl
  exact (map_eq_zero_iff _ (LinearIsometryEquiv.injective _)).1 h3

/-- Cơ sở trực chuẩn `cas(nt)`, `n ∈ ℤ`, của `L²(𝕋, dt/2π)`. -/
noncomputable def casB : HilbertBasis ℤ ℂ L2 := HilbertBasis.mkOfOrthogonalEqBot casL_on casL_perp

theorem casB_coe : ⇑casB = casL := HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### `ℓ²(ℤ)`, phép biến đổi `H`, toán tử `T_f` -/

/-- `ℓ²(ℤ)`. -/
noncomputable abbrev l2Z : Type := ↥(lp (fun _ : ℤ => ℂ) 2)

/-- `H : ℓ²(ℤ) → L²(𝕋)`, unita, `H e_n = cas(n·)`. -/
noncomputable def HZ : l2Z ≃ₗᵢ[ℂ] L2 := casB.repr.symm

theorem HZ_single (n : ℤ) : HZ (lp.single 2 n (1 : ℂ)) = casL n := by
  show casB.repr.symm _ = _
  rw [HilbertBasis.repr_symm_single, casB_coe]

/-- Trọng `w = 1`. -/
def w1 : ℤ → ℝ := fun _ => 1

instance : Fact (L1w.IsW w1) := ⟨⟨fun _ => le_rfl, rfl, fun _ _ => by simp [w1]⟩⟩
instance : Fact (∃ ρ, DCP2.S5.QuasiSym w1 ρ) := ⟨1, fun n => by simp [w1]⟩

/-- `ℓ¹(ℤ)`. -/
noncomputable abbrev l1 : Type := L1w.A w1

theorem l1_summ (u : l1) : Summable fun n => ‖u n‖ := by simpa [w1] using u.summ

/-- Phép nhúng `ℓ¹ ⊂ ℓ²`. -/
noncomputable def io (u : l1) : l2Z :=
  ⟨fun n => u n, by
    refine Memℓp.of_exponent_ge (q := 1) (memℓp_gen ?_) (by norm_num)
    simpa using l1_summ u⟩

theorem io_apply (u : l1) (n : ℤ) : io u n = u n := rfl

theorem io_inj : Function.Injective io := fun u v h => L1w.A.ext fun n => by
  rw [← io_apply, h, io_apply]

theorem casC_norm (n : ℤ) : ‖casC n‖ ≤ 2 := by
  unfold casC
  have ha : ‖α‖ ≤ 1 := by
    unfold DCP2.S5.α; rw [norm_div]
    have := norm_add_le (1 : ℂ) Complex.I
    simp only [norm_one, Complex.norm_I] at this
    simp only [Complex.norm_ofNat]; linarith
  have hb : ‖β‖ ≤ 1 := by rw [← conj_a, RCLike.norm_conj]; exact ha
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, fourier_norm, fourier_norm]; linarith

theorem sym_summ (f : l1) : Summable fun n => f n • casC n := by
  refine Summable.of_norm_bounded ((l1_summ f).mul_right 2) fun n => ?_
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (casC_norm n) (norm_nonneg _)

/-- `m = Hf`, `m(t) = Σ f(n) cas(nt)`, hàm liên tục trên `𝕋`. -/
noncomputable def sym (f : l1) : C(Tor, ℂ) := ∑' n, f n • casC n

theorem sym_hasSum (f : l1) (x : Tor) : HasSum (fun n => f n * casC n x) (sym f x) := by
  have h := (sym_summ f).hasSum
  exact h.map (ContinuousMap.evalCLM ℂ x : C(Tor, ℂ) →L[ℂ] ℂ) (ContinuousLinearMap.continuous _)

theorem sym_apply (f : l1) (t : ℝ) : sym f (t : Tor) = S5Spec.psi t f := by
  rw [← (sym_hasSum f _).tsum_eq]
  exact tsum_congr fun n => by rw [casC_apply]

theorem im0 (t : ℝ) : |((t : ℂ)).im| ≤ DCP2.S5.aw w1 := by
  rw [Complex.ofReal_im, abs_zero]; exact DCP2.S5.aw_nonneg S5Spec.isWeight

/-- `H(f ⋆ u) = Hf · Hu` trên `ℓ¹`. -/
theorem sym_hs (f u : l1) : sym (S5Spec.hs f u) = sym f * sym u := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨ψ, h1, h2⟩ := S5Spec.psi_isChar (w := w1) (im0 t)
  have := h1.mul f u
  rw [h2, h2, h2] at this
  rw [ContinuousMap.mul_apply]
  exact (sym_apply _ t).trans (this.trans (by rw [← sym_apply, ← sym_apply]))

/-- `H` trên `ℓ¹ ⊂ ℓ²` là lớp của hàm liên tục `Σ u(n)cas(nt)`. -/
theorem HZ_io (u : l1) : HZ (io u) = ContinuousMap.toLp (E := ℂ) 2 mu ℂ (sym u) := by
  have h1 : HasSum (fun n => u n • casL n) (HZ (io u)) := by
    have h := (lp.hasSum_single (by norm_num) (io u)).map
      (HZ.toContinuousLinearEquiv : l2Z →L[ℂ] L2) (ContinuousLinearMap.continuous _)
    refine h.congr_fun fun n => ?_
    show u n • casL n = HZ (lp.single 2 n (u n))
    rw [← HZ_single, ← map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
  have h2 : HasSum (fun n => u n • casL n) (ContinuousMap.toLp (E := ℂ) 2 mu ℂ (sym u)) := by
    have h := (sym_summ u).hasSum.map (ContinuousMap.toLp (E := ℂ) 2 mu ℂ)
      (ContinuousLinearMap.continuous _)
    refine h.congr_fun fun n => ?_
    show _ = ContinuousMap.toLp (E := ℂ) 2 mu ℂ (u n • casC n)
    rw [map_smul]; rfl
  exact h1.unique h2

/-- Mô hình phổ trên `ℓ²(ℤ)`. -/
noncomputable def modZ : SM Tor l2Z := circ.pull HZ

/-- `T_f` trên `ℓ²(ℤ)`. -/
noncomputable def Tf (f : l1) : l2Z →L[ℂ] l2Z := modZ.op (sym f)

/-- `H T_f H⁻¹ v = m v`. -/
theorem app_mult (f : l1) (v : L2) : HZ (Tf f (HZ.symm v)) =ᵐ[mu] fun t => sym f t * v t := by
  have : HZ (Tf f (HZ.symm v)) = Mop (sym f) v := by
    unfold Tf modZ; rw [SM.pull_op, HZ.apply_symm_apply, HZ.apply_symm_apply]; rfl
  rw [this]; exact Mop_coe _ _

/-- `T_f u = f ⋆ u` với mọi `u ∈ ℓ¹`, nói riêng với `u` có giá hữu hạn. -/
theorem Tf_io (f u : l1) : Tf f (io u) = io (S5Spec.hs f u) := by
  apply HZ.injective
  have : HZ (Tf f (io u)) = Mop (sym f) (HZ (io u)) := by
    unfold Tf modZ; rw [SM.pull_op, HZ.apply_symm_apply]; rfl
  rw [this, HZ_io, HZ_io, sym_hs]
  apply Lp.ext
  filter_upwards [Mop_coe (sym f) (ContinuousMap.toLp (E := ℂ) 2 mu ℂ (sym u)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) mu (sym u),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) mu (sym f * sym u)] with t h1 h2 h3
  rw [h1, h2, h3, ContinuousMap.mul_apply]

/-- Tính duy nhất: toán tử bị chặn trùng với `f ⋆ ·` trên các dãy có giá hữu hạn là `T_f`. -/
theorem Tf_unique (f : l1) (S : l2Z →L[ℂ] l2Z)
    (h : ∀ u : l1, (Function.support fun n => u n).Finite → S (io u) = io (S5Spec.hs f u)) :
    S = Tf f := by
  ext1 v
  have e : ∀ n, S (lp.single 2 n (v n)) = Tf f (lp.single 2 n (v n)) := fun n => by
    have h1 : (lp.single 2 n (v n) : l2Z) = io (v n • L1w.E n) := by
      ext k
      rw [io_apply, L1w.smul_apply, L1w.E_apply, lp.single_apply]
      by_cases hk : k = n
      · subst hk; simp
      · simp [hk]
    rw [h1, Tf_io, h]
    refine (finite_singleton n).subset fun k hk => ?_
    by_contra hkn
    apply hk
    show (v n • L1w.E n : l1) k = 0
    rw [L1w.smul_apply, L1w.E_apply, if_neg fun h => hkn (by simp [h]), mul_zero]
  have hs := lp.hasSum_single (p := 2) (by norm_num) v
  have a1 := hs.map S S.continuous
  have a2 := hs.map (Tf f) (Tf f).continuous
  exact a1.unique (a2.congr_fun fun n => e n)

/-- `|m(t)| ≤ ‖Jf‖₁`. -/
theorem sym_le_J (f : l1) (x : Tor) : ‖sym f x‖ ≤ ‖S5Spec.J f‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h := S5Spec.psi_eq (im0 t) f
  have h2 := L1w.chi_norm_le (S5Spec.adm_iff.2 (S5Spec.zt_mem.2 (im0 t))) (S5Spec.J f)
  rw [← h] at h2
  exact (le_of_eq (congrArg norm (sym_apply f t))).trans h2

theorem na : ‖α‖ = √2 / 2 := by
  have h : ‖α‖ ^ 2 = 1 / 2 := by
    rw [← Complex.normSq_eq_norm_sq]; unfold DCP2.S5.α
    simp [Complex.normSq_apply]; norm_num
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h.trans h2.symm)

theorem nb : ‖β‖ = √2 / 2 := by rw [← conj_a, RCLike.norm_conj, na]

theorem norm_R (f : l1) : ‖S5Spec.R f‖ = ‖f‖ := by
  rw [L1w.norm_def, L1w.norm_def]
  exact (Equiv.neg ℤ).tsum_eq fun n => ‖f n‖ * w1 n

/-- `‖Jf‖₁ ≤ √2‖f‖₁`. -/
theorem norm_J (f : l1) : ‖S5Spec.J f‖ ≤ √2 * ‖f‖ := by
  rw [S5Spec.J_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_R, na, nb]; linarith

/-- (app:mult): `‖T_f‖ = max|m| ≤ ‖Jf‖₁ ≤ √2‖f‖₁`. -/
theorem Tf_norm (f : l1) : IsGreatest (range fun x => ‖sym f x‖) ‖Tf f‖ ∧
    ‖Tf f‖ ≤ ‖S5Spec.J f‖ ∧ ‖S5Spec.J f‖ ≤ √2 * ‖f‖ := by
  have h := modZ.norm_op (sym f)
  refine ⟨h, ?_, norm_J f⟩
  obtain ⟨x, hx⟩ := h.1
  exact hx.symm.le.trans (sym_le_J f x)

/-- Hai bất đẳng thức cùng là đẳng thức khi `f = e₁`. -/
theorem Tf_e1 : ‖Tf (L1w.E 1)‖ = ‖S5Spec.J (L1w.E 1 : l1)‖ ∧
    ‖S5Spec.J (L1w.E 1 : l1)‖ = √2 * ‖(L1w.E 1 : l1)‖ := by
  obtain ⟨h1, h2, h3⟩ := Tf_norm (L1w.E 1)
  have h4 : ‖(L1w.E 1 : l1)‖ = 1 := L1w.norm_E 1
  have h5 : sym (L1w.E 1) ((Real.pi / 4 : ℝ) : Tor) = (√2 : ℝ) := by
    have h := sym_hasSum (L1w.E 1) ((Real.pi / 4 : ℝ) : Tor)
    have h' := h.unique (hasSum_single 1 fun n hn => by rw [L1w.E_apply, if_neg hn, zero_mul])
    rw [h', L1w.E_apply, if_pos rfl, one_mul, casC_real]
    norm_num
  have h6 : √2 ≤ ‖Tf (L1w.E 1)‖ := by
    have := h1.2 ⟨((Real.pi / 4 : ℝ) : Tor), rfl⟩
    simp only [h5, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)] at this
    exact this
  rw [h4, mul_one] at h3 ⊢
  exact ⟨le_antisymm h2 (h3.trans h6), le_antisymm h3 (h6.trans h2)⟩

/-- Nếu `f` chẵn hoặc lẻ thì `‖Jf‖₁ = ‖f‖₁`. -/
theorem norm_J_parity (f : l1) (h : (∀ n, f (-n) = f n) ∨ ∀ n, f (-n) = -f n) :
    ‖S5Spec.J f‖ = ‖f‖ := by
  rcases h with h | h
  · have : S5Spec.J f = f := L1w.A.ext fun n => by
      show α * f n + β * f (-n) = f n
      rw [h]; linear_combination f n * S5Spec.ab_add
    rw [this]
  · have : S5Spec.J f = Complex.I • f := L1w.A.ext fun n => by
      show α * f n + β * f (-n) = Complex.I * f n
      rw [h]; unfold DCP2.S5.α DCP2.S5.β; ring
    rw [this, norm_smul, Complex.norm_I, one_mul]

/-- `f̄`. -/
noncomputable def cj (f : l1) : l1 := ⟨fun n => conj (f n), by
  show Summable fun n => ‖conj (f n)‖ * w1 n
  simpa using f.summ⟩

theorem cj_apply (f : l1) (n : ℤ) : cj f n = conj (f n) := rfl

theorem casC_conj (n : ℤ) (x : Tor) : conj (casC n x) = casC n x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h := casC_real n t
  exact (congrArg conj h).trans ((Complex.conj_ofReal _).trans h.symm)

theorem sym_cj (f : l1) : sym (cj f) = star (sym f) := by
  ext x
  have h := (sym_hasSum f x).map (starRingEnd ℂ) Complex.continuous_conj
  have h' : HasSum (fun n => cj f n * casC n x) (conj (sym f x)) := h.congr_fun fun n => by
    show conj (f n) * _ = conj (f n * casC n x)
    rw [map_mul, casC_conj]
  exact (sym_hasSum (cj f) x).unique h'

/-- `T_f* = T_{f̄}`. -/
theorem Tf_adj (f : l1) (u v : l2Z) : ⟪Tf f u, v⟫_ℂ = ⟪u, Tf (cj f) v⟫_ℂ := by
  unfold Tf; rw [sym_cj]; exact modZ.adj _ u v

theorem hs_one (f : l1) : S5Spec.hs f (L1w.E 0) = f := by
  apply S5Spec.J.injective
  rw [S5Spec.J_hs, S5Spec.J_one, mul_one]

/-- `T_f` tự liên hợp khi và chỉ khi `f` thực. -/
theorem Tf_selfadj (f : l1) : (∀ u v, ⟪Tf f u, v⟫_ℂ = ⟪u, Tf f v⟫_ℂ) ↔ ∀ n, (f n).im = 0 := by
  have key : cj f = f ↔ ∀ n, (f n).im = 0 := by
    constructor
    · intro h n
      exact Complex.conj_eq_iff_im.1 (by rw [← cj_apply, h])
    · exact fun h => L1w.A.ext fun n => by rw [cj_apply]; exact Complex.conj_eq_iff_im.2 (h n)
  rw [← key]
  constructor
  · intro h
    have h1 : Tf (cj f) (io (L1w.E 0)) = Tf f (io (L1w.E 0)) := by
      refine ext_inner_left ℂ fun u => ?_
      rw [← Tf_adj, h]
    rw [Tf_io, Tf_io, hs_one, hs_one] at h1
    exact io_inj h1
  · intro h u v; rw [Tf_adj, h]

/-- Nhân tử thực `m = Hf` khi `f` thực. -/
noncomputable def symR (f : l1) : C(Tor, ℝ) := ⟨fun x => (sym f x).re, by fun_prop⟩

theorem sym_real {f : l1} (hf : ∀ n, (f n).im = 0) : sym f = cof (symR f) := by
  have h : cj f = f := L1w.A.ext fun n => by rw [cj_apply]; exact Complex.conj_eq_iff_im.2 (hf n)
  ext x
  have h1 : conj (sym f x) = sym f x := by
    have := congrArg (fun g : C(Tor, ℂ) => g x) (sym_cj f)
    rw [h] at this; exact this.symm
  exact (Complex.conj_eq_iff_re.1 h1).symm

theorem Tf_real {f : l1} (hf : ∀ n, (f n).im = 0) : Tf f = modZ.T (symR f) := by
  unfold Tf SM.T; rw [sym_real hf]

end Mh

#print axioms Mh.circ
#print axioms Mh.casB
#print axioms Mh.app_mult
#print axioms Mh.Tf_io
#print axioms Mh.Tf_unique
#print axioms Mh.Tf_norm
#print axioms Mh.Tf_e1
#print axioms Mh.norm_J_parity
#print axioms Mh.Tf_adj
#print axioms Mh.Tf_selfadj
#print axioms Mh.Tf_real
