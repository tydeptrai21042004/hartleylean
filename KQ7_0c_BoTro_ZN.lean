import KQ7_0a_BoTro_mo_hinh
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mục 7, bổ trợ c: lưới hữu hạn `X = ℤ/Nℤ`

* `HN`: ma trận trực giao `N^{-1/2}(cos(2πjn/N) + sin(2πjn/N))`, xem như đẳng cự của `ℓ²(ℤ/N)`.
* `cc f u`: tích chập (def) với chỉ số lấy theo môđun `N`.
* `HN_cc`: `H_N T_f u = m H_N u`, `m = √N H_N f`.
* `modN`: mô hình phổ, `Ω = ℤ/N` với tôpô rời rạc.
-/

open Filter Topology Set Finset
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Mh

variable {N : ℕ} [NeZero N]

/-- Miền tần số `ℤ/N` mang tôpô rời rạc. -/
instance : TopologicalSpace (ZMod N) := ⊥
instance : DiscreteTopology (ZMod N) := ⟨rfl⟩

/-- `ℓ²(ℤ/N)`. -/
abbrev l2N (N : ℕ) := EuclideanSpace ℂ (ZMod N)

noncomputable def aN : ℂ := (1 + Complex.I) / 2
noncomputable def bN : ℂ := (1 - Complex.I) / 2

theorem ab1 : 2 * (aN * bN) = 1 := by unfold aN bN; ring_nf; simp [Complex.I_sq]; norm_num
theorem ab2 : aN ^ 2 + bN ^ 2 = 0 := by unfold aN bN; ring_nf; simp [Complex.I_sq]
theorem ab3 : aN + bN = 1 := by unfold aN bN; ring

/-- `cas(2πx/N)`, `x ∈ ℤ/N`. -/
noncomputable def cz (x : ZMod N) : ℂ := bN * ZMod.stdAddChar x + aN * ZMod.stdAddChar (-x)

theorem cz_int (j : ℤ) : cz (j : ZMod N) =
    ((Real.cos (2 * Real.pi * j / N) + Real.sin (2 * Real.pi * j / N) : ℝ) : ℂ) := by
  have h1 : ZMod.stdAddChar (j : ZMod N) = Complex.exp ((2 * Real.pi * j / N : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_coe]; congr 1; ring
  have h2 : ZMod.stdAddChar (-(j : ZMod N)) = Complex.exp (-(2 * Real.pi * j / N : ℂ) * Complex.I) := by
    rw [← Int.cast_neg, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  unfold cz; rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast; unfold aN bN; ring_nf; simp [Complex.I_sq]; ring

theorem cz_real (x : ZMod N) : conj (cz x) = cz x := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
  rw [cz_int, Complex.conj_ofReal]

/-- Công thức nhân: `cas x cas y = ½[cas(x+y) + cas(x-y) + cas(y-x) - cas(-x-y)]`. -/
theorem cz_mul (x y : ZMod N) :
    cz x * cz y = (1 / 2) * (cz (x + y) + cz (x - y) + cz (y - x) - cz (-x - y)) := by
  have e1 : -(x + y) = -x - y := by ring
  have e2 : -(x - y) = y - x := by ring
  have e3 : -(y - x) = x - y := by ring
  have e4 : -(-x - y) = x + y := by ring
  have m1 : ZMod.stdAddChar (x + y) = ZMod.stdAddChar x * (ZMod.stdAddChar y : ℂ) := AddChar.map_add_eq_mul _ _ _
  have m2 : ZMod.stdAddChar (x - y) = ZMod.stdAddChar x * (ZMod.stdAddChar (-y) : ℂ) := by
    rw [sub_eq_add_neg]; exact AddChar.map_add_eq_mul _ _ _
  have m3 : ZMod.stdAddChar (y - x) = ZMod.stdAddChar (-x) * (ZMod.stdAddChar y : ℂ) := by
    rw [sub_eq_add_neg, add_comm]; exact AddChar.map_add_eq_mul _ _ _
  have m4 : ZMod.stdAddChar (-x - y) = ZMod.stdAddChar (-x) * (ZMod.stdAddChar (-y) : ℂ) := by
    rw [sub_eq_add_neg]; exact AddChar.map_add_eq_mul _ _ _
  unfold cz
  rw [e1, e2, e3, e4, m1, m2, m3, m4]
  unfold aN bN
  have I2 := Complex.I_sq
  generalize (ZMod.stdAddChar x : ℂ) = X
  generalize (ZMod.stdAddChar (-x) : ℂ) = X'
  generalize (ZMod.stdAddChar y : ℂ) = Y
  generalize (ZMod.stdAddChar (-y) : ℂ) = Y'
  linear_combination (X * Y - X * Y' - X' * Y + X' * Y') / 4 * I2

theorem cz_sum (x : ZMod N) : ∑ n : ZMod N, cz (n * x) = if x = 0 then (N : ℂ) else 0 := by
  have h : ∀ y : ZMod N, ∑ n : ZMod N, (ZMod.stdAddChar (n * y) : ℂ) = if y = 0 then (N : ℂ) else 0 := by
    intro y
    have := AddChar.sum_mulShift y (ZMod.isPrimitive_stdAddChar N)
    rw [this, ZMod.card]; split_ifs <;> simp
  unfold cz
  simp only [← mul_neg]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h, h]
  simp only [neg_eq_zero]
  split_ifs
  · linear_combination (N : ℂ) * ab3
  · ring

/-- Ma trận `H_N` tác động lên hàm. -/
noncomputable def hN (u : ZMod N → ℂ) (j : ZMod N) : ℂ := ((√N)⁻¹ : ℝ) * ∑ n, cz (j * n) * u n

theorem hN_orth (j k : ZMod N) : ∑ n, cz (j * n) * cz (n * k) = if j = k then (N : ℂ) else 0 := by
  have h1 : ∀ n : ZMod N, cz (j * n) * cz (n * k) = (1 / 2) * (cz (n * (j + k)) + cz (n * (j - k)) +
      cz (n * (k - j)) - cz (n * (-(j + k)))) := fun n => by
    rw [cz_mul]; congr 3
    · congr 2
      · congr 1; ring
      · congr 1; ring
    · congr 1; ring
    · congr 1; ring
  rw [sum_congr rfl fun n _ => h1 n, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    cz_sum, cz_sum, cz_sum, cz_sum]
  have e1 : (j - k = 0) = (j = k) := by rw [sub_eq_zero]
  have e2 : (k - j = 0) = (j = k) := by rw [sub_eq_zero]; exact propext eq_comm
  simp only [neg_eq_zero, e1, e2]
  split_ifs <;> ring

theorem sN : (((√N)⁻¹ : ℝ) : ℂ) * (((√N)⁻¹ : ℝ) : ℂ) * N = 1 := by
  have h : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have : (√N)⁻¹ * (√N)⁻¹ * (N : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']
  exact_mod_cast this

/-- `H_N² = I`. -/
theorem hN_hN (u : ZMod N → ℂ) : hN (hN u) = u := by
  funext j
  unfold hN
  have h1 : ∀ n : ZMod N, cz (j * n) * ((((√N)⁻¹ : ℝ) : ℂ) * ∑ k, cz (n * k) * u k) =
      ((√N)⁻¹ : ℝ) * ∑ k, cz (j * n) * cz (n * k) * u k := fun n => by
    rw [mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl fun n _ => h1 n, ← mul_sum, sum_comm]
  have h2 : ∀ k : ZMod N, ∑ n, cz (j * n) * cz (n * k) * u k = if j = k then (N : ℂ) * u k else 0 := fun k => by
    rw [← sum_mul, hN_orth]; split_ifs <;> ring
  rw [sum_congr rfl fun k _ => h2 k, sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  linear_combination u j * sN (N := N)

/-- `H_N` đối xứng thực, nên `⟨H_N u, v⟩ = ⟨u, H_N v⟩`. -/
theorem hN_symm (u v : ZMod N → ℂ) : ∑ j, conj (hN u j) * v j = ∑ n, conj (u n) * hN v n := by
  unfold hN
  simp only [map_mul, map_sum, Complex.conj_ofReal, cz_real, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm n j]; ring

/-- `H_N` là phép đẳng cự tuyến tính của `ℓ²(ℤ/N)`. -/
noncomputable def HN : l2N N ≃ₗᵢ[ℂ] l2N N :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofInvolutive
      { toFun := fun u => WithLp.toLp 2 (hN u.ofLp)
        map_add' := fun a b => by
          ext j; simp only [hN, WithLp.ofLp_add, Pi.add_apply, mul_add, sum_add_distrib, PiLp.add_apply]
        map_smul' := fun c a => by
          ext j
          simp only [hN, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply, RingHom.id_apply]
          have h : ∑ n, cz (j * n) * (c * a.ofLp n) = c * ∑ n, cz (j * n) * a.ofLp n := by
            rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
          rw [h]; ring }
      (fun u => by
        show WithLp.toLp 2 (hN (hN u.ofLp)) = u
        rw [hN_hN]))
    (fun u v => by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      have := hN_symm u.ofLp (hN v.ofLp)
      rw [hN_hN] at this
      simp only [RCLike.inner_apply']
      exact this)

theorem HN_apply (u : l2N N) (j : ZMod N) : HN u j = hN u.ofLp j := rfl

/-- `(H_N)_{jn} = N^{-1/2}(cos(2πjn/N) + sin(2πjn/N))`. -/
theorem HN_entry (u : l2N N) (j : ℤ) : HN u (j : ZMod N) =
    ((√N)⁻¹ : ℝ) * ∑ n : ZMod N,
      ((Real.cos (2 * Real.pi * (j * n.val : ℤ) / N) + Real.sin (2 * Real.pi * (j * n.val : ℤ) / N) : ℝ) : ℂ) * u n := by
  rw [HN_apply]; unfold hN; congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [← cz_int]; congr 2; push_cast; rw [ZMod.natCast_zmod_val]

/-- Tích chập thường trên `ℤ/N`. -/
noncomputable def cyc (u v : ZMod N → ℂ) (n : ZMod N) : ℂ := ∑ k, u k * v (n - k)

/-- `f ⋆ u = ½(f*u + Rf*u + f*Ru - Rf*Ru)`, chỉ số theo môđun `N`. -/
noncomputable def cc (f u : ZMod N → ℂ) (n : ZMod N) : ℂ :=
  (1 / 2) * (cyc f u n + cyc (fun k => f (-k)) u n + cyc f (fun k => u (-k)) n -
    cyc (fun k => f (-k)) (fun k => u (-k)) n)

theorem cyc_sum (g u v : ZMod N → ℂ) :
    ∑ n, g n * cyc u v n = ∑ k, ∑ l, u k * v l * g (k + l) := by
  unfold cyc
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft k)]
  refine sum_congr rfl fun l _ => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]; ring

theorem dsum_neg (F : ZMod N → ZMod N → ℂ) (u v : ZMod N → ℂ) :
    (∑ k, ∑ l, u (-k) * v l * F k l = ∑ k, ∑ l, u k * v l * F (-k) l) ∧
    (∑ k, ∑ l, u k * v (-l) * F k l = ∑ k, ∑ l, u k * v l * F k (-l)) := by
  constructor
  · rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
    exact sum_congr rfl fun k _ => by simp only [Equiv.neg_apply, neg_neg]
  · refine sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
    exact sum_congr rfl fun l _ => by simp only [Equiv.neg_apply, neg_neg]

/-- `m = √N H_N f`, tức `m(j) = Σ f(n) cas(2πjn/N)`. -/
noncomputable def mN (f : ZMod N → ℂ) (j : ZMod N) : ℂ := ((√N : ℝ) : ℂ) * hN f j

theorem mN_eq (f : ZMod N → ℂ) (j : ZMod N) : mN f j = ∑ n, cz (j * n) * f n := by
  have h : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  unfold mN hN; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h.ne']; simp

/-- `H_N(f ⋆ u) = m · H_N u`. -/
theorem HN_cc (f u : ZMod N → ℂ) (j : ZMod N) : hN (cc f u) j = mN f j * hN u j := by
  have key : ∑ n, cz (j * n) * cc f u n = (∑ n, cz (j * n) * f n) * ∑ n, cz (j * n) * u n := by
    have h1 : ∑ n, cz (j * n) * cc f u n = (1 / 2) * (∑ n, cz (j * n) * cyc f u n +
        ∑ n, cz (j * n) * cyc (fun k => f (-k)) u n + ∑ n, cz (j * n) * cyc f (fun k => u (-k)) n -
        ∑ n, cz (j * n) * cyc (fun k => f (-k)) (fun k => u (-k)) n) := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun n _ => by unfold cc; ring
    rw [h1, cyc_sum, cyc_sum, cyc_sum, cyc_sum,
      (dsum_neg (fun k l => cz (j * (k + l))) f u).1, (dsum_neg (fun k l => cz (j * (k + l))) f u).2,
      (dsum_neg (fun k l => cz (j * (k + l))) f fun k => u (-k)).1,
      (dsum_neg (fun k l => cz (j * (-k + l))) f u).2, sum_mul_sum,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have h2 := cz_mul (j * k) (j * l)
    have e1 : j * (k + l) = j * k + j * l := by ring
    have e2 : j * (-k + l) = j * l - j * k := by ring
    have e3 : j * (k + -l) = j * k - j * l := by ring
    have e4 : j * (-k + -l) = -(j * k) - j * l := by ring
    rw [e1, e2, e3, e4]
    linear_combination (-(f k * u l)) * h2
  rw [mN_eq]; unfold hN; rw [key]; ring

/-! ### Mô hình phổ -/

/-- Nhân tử trên `ℓ²(Ω)`, `Ω = ℤ/N` rời rạc. -/
noncomputable def dop (g : C(ZMod N, ℂ)) : l2N N →L[ℂ] l2N N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun i => g i * u i
      map_add' := fun a b => by ext i; simp [mul_add]
      map_smul' := fun c a => by ext i; simp [mul_left_comm] }

theorem dop_apply (g : C(ZMod N, ℂ)) (u : l2N N) (i : ZMod N) : dop g u i = g i * u i := rfl

noncomputable def dmod : SM (ZMod N) (l2N N) where
  op :=
    { toFun := dop
      map_one' := by ext u i; simp [dop_apply]
      map_mul' := fun a b => by
        ext u i
        show (a * b) i * u i = a i * (b i * u i)
        rw [ContinuousMap.mul_apply, mul_assoc]
      map_zero' := by ext u i; simp [dop_apply]
      map_add' := fun a b => by ext u i; simp [dop_apply, add_mul]
      commutes' := fun c => by
        ext u i; simp [dop_apply, Algebra.algebraMap_eq_smul_one] }
  adj g u v := by
    show ⟪dop g u, v⟫_ℂ = ⟪u, dop (star g) v⟫_ℂ
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply', dop_apply, map_mul, ContinuousMap.star_apply, RCLike.star_def]
    ring
  pw g h A B hA hB H v η := by
    show ‖dop g v + dop h η‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum,
      mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => H i (v i) (η i)
  loc ω U hU := by
    refine ⟨EuclideanSpace.single ω 1, by simp, fun g ε hε h => ?_⟩
    have : dop g (EuclideanSpace.single ω 1) = EuclideanSpace.single ω (g ω) := by
      ext i; rw [dop_apply, PiLp.single_apply, PiLp.single_apply]
      by_cases hi : i = ω
      · subst hi; simp
      · simp [hi]
    show ‖dop g _‖ ≤ ε
    rw [this]; simpa using h ω (mem_of_mem_nhds hU)

/-- Mô hình phổ trên `ℓ²(ℤ/N)`, chéo hóa bởi `H_N`. -/
noncomputable def modN : SM (ZMod N) (l2N N) := dmod.pull HN

/-- `T_f` trên `ℓ²(ℤ/N)`. -/
noncomputable def TfN (f : ZMod N → ℂ) : l2N N →L[ℂ] l2N N :=
  modN.op ⟨mN f, continuous_of_discreteTopology⟩

/-- `T_f u = f ⋆ u`. -/
theorem TfN_apply (f : ZMod N → ℂ) (u : l2N N) : TfN f u = WithLp.toLp 2 (cc f u.ofLp) := by
  apply HN.injective
  unfold TfN modN
  rw [SM.pull_op, HN.apply_symm_apply]
  ext j
  show mN f j * hN u.ofLp j = hN (cc f u.ofLp) j
  rw [HN_cc]

/-- `m` thực khi `f` thực. -/
noncomputable def mR (f : ZMod N → ℝ) : C(ZMod N, ℝ) :=
  ⟨fun j => (mN (fun n => (f n : ℂ)) j).re, continuous_of_discreteTopology⟩

theorem mR_coe (f : ZMod N → ℝ) (j : ZMod N) : ((mR f j : ℝ) : ℂ) = mN (fun n => (f n : ℂ)) j := by
  refine Complex.conj_eq_iff_re.1 ?_
  rw [mN_eq, map_sum]
  exact sum_congr rfl fun n _ => by rw [map_mul, cz_real, Complex.conj_ofReal]

theorem TfN_real (f : ZMod N → ℝ) : TfN (fun n => (f n : ℂ)) = modN.T (mR f) := by
  unfold TfN SM.T; congr 1; ext j; exact (mR_coe f j).symm

/-- Mọi phổ thực đều thực hiện được: với `m : ℤ/N → ℝ` cho trước có `f` thực mà `√N H_N f = m`. -/
theorem mR_surj (m : ZMod N → ℝ) : ∃ f : ZMod N → ℝ, ∀ j, mR f j = m j := by
  have h : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  set g : ZMod N → ℂ := hN fun j => (((√N)⁻¹ * m j : ℝ) : ℂ) with hg
  have hr : ∀ n, (((g n).re : ℝ) : ℂ) = g n := fun n => by
    refine Complex.conj_eq_iff_re.1 ?_
    rw [hg]; unfold hN
    rw [map_mul, map_sum, Complex.conj_ofReal]; congr 1
    exact sum_congr rfl fun k _ => by rw [map_mul, cz_real, Complex.conj_ofReal]
  refine ⟨fun n => (g n).re, fun j => ?_⟩
  have h1 : ((mR (fun n => (g n).re) j : ℝ) : ℂ) = m j := by
    rw [mR_coe]; simp only [hr]
    unfold mN; rw [hg, hN_hN, ← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  exact_mod_cast h1

end Mh

#print axioms Mh.HN
#print axioms Mh.HN_entry
#print axioms Mh.HN_cc
#print axioms Mh.modN
#print axioms Mh.TfN_apply
#print axioms Mh.TfN_real
#print axioms Mh.mR_surj
