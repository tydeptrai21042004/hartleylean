import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.Basic

/-!
# Bổ trợ cho mục 5: đại số Banach `ℓ¹_w(ℤ)` với tích chập

`A w` là không gian các dãy `v : ℤ → ℂ` (không nhất thiết giá hữu hạn) với `Σ |v(n)| w(n) < ∞`.
Chứng minh: `A w` là đại số Banach giao hoán có đơn vị với tích chập nhóm; mỗi `z ≠ 0` với
`|z|^n ≤ w(n)` cho một đồng cấu `v ↦ Σ v(n) z^n`; biến đổi Fourier là đơn ánh.
-/

open Filter Topology

namespace L1w

/-- Trọng: `w ≥ 1`, `w(0) = 1`, dưới nhân. -/
structure IsW (w : ℤ → ℝ) : Prop where
  one_le : ∀ n, 1 ≤ w n
  zero : w 0 = 1
  submul : ∀ m n, w (m + n) ≤ w m * w n

theorem IsW.nn {w : ℤ → ℝ} (h : IsW w) (n : ℤ) : 0 ≤ w n := zero_le_one.trans (h.one_le n)
theorem IsW.pos {w : ℤ → ℝ} (h : IsW w) (n : ℤ) : 0 < w n := one_pos.trans_le (h.one_le n)

variable (w : ℤ → ℝ) [hw : Fact (IsW w)]

/-- Các dãy khả tổng với trọng `w`. -/
def sub : Submodule ℂ (ℤ → ℂ) where
  carrier := {v | Summable fun n => ‖v n‖ * w n}
  zero_mem' := by simp [summable_zero]
  add_mem' := by
    intro u v hu hv
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (hw.out.nn n))
      (fun n => ?_) (hu.add hv)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw.out.nn n)
  smul_mem' := by
    intro c v hv
    have h := hv.mul_left ‖c‖
    refine h.congr fun n => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]

/-- `ℓ¹_w(ℤ)`. -/
def A : Type := sub w

noncomputable instance : AddCommGroup (A w) := inferInstanceAs (AddCommGroup (sub w))
noncomputable instance : Module ℂ (A w) := inferInstanceAs (Module ℂ (sub w))

variable {w}

instance : CoeFun (A w) fun _ => ℤ → ℂ := ⟨fun v => v.1⟩

theorem A.ext {u v : A w} (h : ∀ n, u n = v n) : u = v := Subtype.ext (funext h)
theorem A.summ (v : A w) : Summable fun n => ‖v n‖ * w n := v.2
@[simp] theorem add_apply (u v : A w) (n : ℤ) : (u + v) n = u n + v n := rfl
@[simp] theorem neg_apply (u : A w) (n : ℤ) : (-u) n = -u n := rfl
@[simp] theorem sub_apply (u v : A w) (n : ℤ) : (u - v) n = u n - v n := rfl
@[simp] theorem zero_apply (n : ℤ) : (0 : A w) n = 0 := rfl
@[simp] theorem smul_apply (c : ℂ) (u : A w) (n : ℤ) : (c • u) n = c * u n := rfl

/-- `‖v‖_{1,w}`. -/
noncomputable def nm (v : A w) : ℝ := ∑' n, ‖v n‖ * w n

theorem term_nonneg (v : A w) (n : ℤ) : 0 ≤ ‖v n‖ * w n :=
  mul_nonneg (norm_nonneg _) (hw.out.nn n)

noncomputable instance : NormedAddCommGroup (A w) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := nm
      map_zero' := by simp [nm]
      add_le' := fun u v => by
        unfold nm
        rw [← u.summ.tsum_add v.summ]
        refine (u + v).summ.tsum_le_tsum (fun n => ?_) (u.summ.add v.summ)
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw.out.nn n)
      neg' := fun u => by simp [nm]
      eq_zero_of_map_eq_zero' := fun u h => by
        have h0 : ∑' n, ‖u n‖ * w n = 0 := h
        have h1 := (hasSum_zero_iff_of_nonneg (term_nonneg u)).1 (h0 ▸ u.summ.hasSum)
        apply A.ext; intro n
        have h2 := congrFun h1 n
        simpa [(hw.out.pos n).ne'] using h2 }

theorem norm_def (v : A w) : ‖v‖ = ∑' n, ‖v n‖ * w n := rfl

theorem le_norm (v : A w) (n : ℤ) : ‖v n‖ * w n ≤ ‖v‖ :=
  v.summ.le_tsum n fun k _ => term_nonneg v k

noncomputable instance : NormedSpace ℂ (A w) where
  norm_smul_le c v := by
    rw [norm_def, norm_def, ← tsum_mul_left]
    refine le_of_eq (tsum_congr fun n => ?_)
    rw [smul_apply, norm_mul, mul_assoc]

/-- `A w ≃ ℓ¹` qua `v ↦ v·w`. -/
noncomputable def toLp : A w ≃ᵢ lp (fun _ : ℤ => ℂ) 1 where
  toFun v := ⟨fun n => v n * (w n : ℂ), (memℓp_gen_iff (by simp)).2 (by
    refine v.summ.congr fun n => ?_
    simp [abs_of_nonneg (hw.out.nn n)])⟩
  invFun u := ⟨fun n => u n / (w n : ℂ), by
    have h := (memℓp_gen_iff (by simp)).1 (lp.memℓp u)
    refine h.congr fun n => ?_
    have := (hw.out.pos n).ne'
    simp only [ENNReal.toReal_one, Real.rpow_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw.out.nn n)]
    field_simp⟩
  left_inv v := by
    apply A.ext; intro n
    have : (w n : ℂ) ≠ 0 := by exact_mod_cast (hw.out.pos n).ne'
    show v n * (w n : ℂ) / (w n : ℂ) = v n
    field_simp
  right_inv u := by
    ext n
    have : (w n : ℂ) ≠ 0 := by exact_mod_cast (hw.out.pos n).ne'
    show u n / (w n : ℂ) * (w n : ℂ) = u n
    field_simp
  isometry_toFun := by
    refine Isometry.of_dist_eq fun u v => ?_
    rw [dist_eq_norm, dist_eq_norm, norm_def, lp.norm_eq_tsum_rpow (by simp)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    refine tsum_congr fun n => ?_
    show ‖u n * (w n : ℂ) - v n * (w n : ℂ)‖ = _
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw.out.nn n)]
    rfl

instance : CompleteSpace (A w) := toLp.completeSpace

/-! ### Tích chập -/

/-- `(n,k) ↦ (k, n-k)`. -/
def shear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

theorem Q_summable (u v : A w) :
    Summable fun p : ℤ × ℤ => (‖u p.2‖ * w p.2) * (‖v (p.1 - p.2)‖ * w (p.1 - p.2)) :=
  shear.summable_iff.2 (u.summ.mul_of_nonneg v.summ (term_nonneg u) (term_nonneg v))

theorem Q_tsum (u v : A w) :
    ∑' p : ℤ × ℤ, (‖u p.2‖ * w p.2) * (‖v (p.1 - p.2)‖ * w (p.1 - p.2)) = ‖u‖ * ‖v‖ := by
  rw [norm_def, norm_def, u.summ.tsum_mul_tsum v.summ
    (u.summ.mul_of_nonneg v.summ (term_nonneg u) (term_nonneg v))]
  exact shear.tsum_eq fun q : ℤ × ℤ => (‖u q.1‖ * w q.1) * (‖v q.2‖ * w q.2)

theorem term_le (u v : A w) (n k : ℤ) : ‖u k * v (n - k)‖ * w n ≤
    (‖u k‖ * w k) * (‖v (n - k)‖ * w (n - k)) := by
  have h := hw.out.submul k (n - k)
  rw [add_sub_cancel] at h
  rw [norm_mul]
  calc _ ≤ ‖u k‖ * ‖v (n - k)‖ * (w k * w (n - k)) := by gcongr
    _ = _ := by ring

theorem term_le' (u v : A w) (n k : ℤ) : ‖u k * v (n - k)‖ ≤
    (‖u k‖ * w k) * (‖v (n - k)‖ * w (n - k)) :=
  (le_mul_of_one_le_right (norm_nonneg _) (hw.out.one_le n)).trans (term_le u v n k)

theorem conv_summable (u v : A w) (n : ℤ) : Summable fun k => ‖u k * v (n - k)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_le' u v n)
    ((Q_summable u v).prod_factor n)

theorem conv_bound (u v : A w) (n : ℤ) : ‖∑' k, u k * v (n - k)‖ * w n ≤
    ∑' k, (‖u k‖ * w k) * (‖v (n - k)‖ * w (n - k)) := by
  calc _ ≤ (∑' k, ‖u k * v (n - k)‖) * w n :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (conv_summable u v n)) (hw.out.nn n)
    _ = ∑' k, ‖u k * v (n - k)‖ * w n := tsum_mul_right.symm
    _ ≤ _ := ((conv_summable u v n).mul_right _).tsum_le_tsum (term_le u v n)
      ((Q_summable u v).prod_factor n)

/-- `(u*v)(n) = Σ_k u(k) v(n-k)`. -/
noncomputable def conv (u v : A w) : A w :=
  ⟨fun n => ∑' k, u k * v (n - k), Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (hw.out.nn n)) (conv_bound u v) (Q_summable u v).prod⟩

theorem conv_apply (u v : A w) (n : ℤ) : conv u v n = ∑' k, u k * v (n - k) := rfl

theorem conv_norm (u v : A w) : ‖conv u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← Q_tsum, (Q_summable u v).tsum_prod, norm_def]
  exact (conv u v).summ.tsum_le_tsum (conv_bound u v) (Q_summable u v).prod

/-- `e_n`. -/
noncomputable def E (n : ℤ) : A w :=
  ⟨Pi.single n 1, summable_of_ne_finset_zero (s := {n}) fun k hk => by
    rw [Pi.single_eq_of_ne (by simpa using hk)]; simp⟩

theorem E_apply (n k : ℤ) : (E n : A w) k = if k = n then 1 else 0 := by
  show (Pi.single n 1 : ℤ → ℂ) k = _
  rw [Pi.single_apply]

theorem norm_E (n : ℤ) : ‖(E n : A w)‖ = w n := by
  rw [norm_def, tsum_eq_single n fun k hk => by rw [E_apply, if_neg hk]; simp]
  rw [E_apply, if_pos rfl]; simp

/-! ### Đồng cấu `v ↦ Σ v(n) z^n` -/

/-- `z` chấp nhận được: `z ≠ 0`, `|z|^n ≤ w(n)` với mọi `n ∈ ℤ`. -/
def Adm (w : ℤ → ℝ) (z : ℂ) : Prop := z ≠ 0 ∧ ∀ n : ℤ, ‖z‖ ^ n ≤ w n

theorem chi_summable {z : ℂ} (hz : Adm w z) (v : A w) : Summable fun n => ‖v n * z ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
    rw [norm_mul, norm_zpow]; exact mul_le_mul_of_nonneg_left (hz.2 n) (norm_nonneg _)) v.summ

/-- `χ_z(v) = Σ v(n) z^n`. -/
noncomputable def chi (z : ℂ) (v : A w) : ℂ := ∑' n, v n * z ^ n

theorem chi_add {z : ℂ} (hz : Adm w z) (u v : A w) : chi z (u + v) = chi z u + chi z v := by
  unfold chi
  rw [← (chi_summable hz u).of_norm.tsum_add (chi_summable hz v).of_norm]
  exact tsum_congr fun n => by rw [add_apply, add_mul]

theorem chi_smul (z c : ℂ) (u : A w) : chi z (c • u) = c * chi z u := by
  unfold chi
  rw [← tsum_mul_left]; exact tsum_congr fun n => by rw [smul_apply, mul_assoc]

theorem chi_E (z : ℂ) (n : ℤ) : chi z (E n : A w) = z ^ n := by
  unfold chi
  rw [tsum_eq_single n fun k hk => by rw [E_apply, if_neg hk, zero_mul], E_apply, if_pos rfl, one_mul]

theorem chi_conv {z : ℂ} (hz : Adm w z) (u v : A w) : chi z (conv u v) = chi z u * chi z v := by
  have hu := chi_summable hz u; have hv := chi_summable hz v
  have hP := summable_mul_of_summable_norm hu hv
  have hP' : Summable fun p : ℤ × ℤ => u p.2 * z ^ p.2 * (v (p.1 - p.2) * z ^ (p.1 - p.2)) :=
    shear.summable_iff.2 hP
  have e : chi z u * chi z v =
      ∑' p : ℤ × ℤ, u p.2 * z ^ p.2 * (v (p.1 - p.2) * z ^ (p.1 - p.2)) := by
    unfold chi
    rw [tsum_mul_tsum_of_summable_norm hu hv]
    exact (shear.tsum_eq fun q : ℤ × ℤ => u q.1 * z ^ q.1 * (v q.2 * z ^ q.2)).symm
  rw [e, hP'.tsum_prod]
  unfold chi
  refine tsum_congr fun n => ?_
  rw [conv_apply, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  show _ = u k * z ^ k * (v (n - k) * z ^ (n - k))
  have : z ^ n = z ^ k * z ^ (n - k) := by rw [← zpow_add₀ hz.1, add_sub_cancel]
  rw [this]; ring

theorem chi_norm_le {z : ℂ} (hz : Adm w z) (v : A w) : ‖chi z v‖ ≤ ‖v‖ :=
  (norm_tsum_le_tsum_norm (chi_summable hz v)).trans
    ((chi_summable hz v).tsum_le_tsum (fun n => by
      rw [norm_mul, norm_zpow]; exact mul_le_mul_of_nonneg_left (hz.2 n) (norm_nonneg _)) v.summ)

theorem adm_circle (t : ℝ) : Adm w (Complex.exp (t * Complex.I)) :=
  ⟨Complex.exp_ne_zero _, fun n => by
    rw [Complex.norm_exp_ofReal_mul_I, one_zpow]; exact hw.out.one_le n⟩

/-- Biến đổi Fourier là đơn ánh trên `ℓ¹_w`. -/
theorem fourier_inj {v : A w} (h : ∀ t : ℝ, chi (Complex.exp (t * Complex.I)) v = 0) : v = 0 := by
  apply A.ext; intro m
  set F : ℤ → C(ℝ, ℂ) := fun n =>
    ⟨fun t => v n * Complex.exp (((n - m : ℤ) : ℂ) * (t * Complex.I)), by fun_prop⟩ with hF
  have hv1 : Summable fun n => ‖v n‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => le_mul_of_one_le_right (norm_nonneg _) (hw.out.one_le n)) v.summ
  have hnorm : ∀ n t, ‖F n t‖ = ‖v n‖ := fun n t => by
    show ‖v n * Complex.exp (((n - m : ℤ) : ℂ) * (t * Complex.I))‖ = _
    rw [norm_mul, show ((n - m : ℤ) : ℂ) * (t * Complex.I) =
      (((n - m : ℤ) : ℝ) * t : ℝ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hs : Summable fun n => ‖(F n).restrict
      (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hv1
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t; exact (hnorm n t).le
  have hint := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hs
  have hz : ∀ t : ℝ, ∑' n, F n t = 0 := fun t => by
    have e1 : ∀ n, F n t = Complex.exp (t * Complex.I) ^ (-m) *
        (v n * Complex.exp (t * Complex.I) ^ n) := fun n => by
      show v n * Complex.exp (((n - m : ℤ) : ℂ) * (t * Complex.I)) = _
      rw [Complex.exp_int_mul, zpow_sub₀ (Complex.exp_ne_zero _), zpow_neg]; ring
    rw [tsum_congr e1, tsum_mul_left]
    have := h t; unfold chi at this; rw [this, mul_zero]
  simp only [hz, intervalIntegral.integral_zero] at hint
  have hI : ∀ n, n ≠ m → ∫ t in (0:ℝ)..(2 * Real.pi), F n t = 0 := fun n hn => by
    show ∫ t in (0:ℝ)..(2 * Real.pi), v n * Complex.exp (((n - m : ℤ) : ℂ) * (t * Complex.I)) = 0
    rw [intervalIntegral.integral_const_mul]
    have hc : (((n - m : ℤ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast sub_ne_zero.2 hn) Complex.I_ne_zero
    have e : ∀ t : ℝ, Complex.exp (((n - m : ℤ) : ℂ) * (t * Complex.I)) =
        Complex.exp (((n - m : ℤ) : ℂ) * Complex.I * t) := fun t => by congr 1; ring
    simp only [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (((n - m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show ((n - m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        ((n - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h1]; simp
  have hIm : ∫ t in (0:ℝ)..(2 * Real.pi), F m t = 2 * Real.pi * v m := by
    have e : ∀ t : ℝ, F m t = v m := fun t => by
      show v m * Complex.exp (((m - m : ℤ) : ℂ) * (t * Complex.I)) = _
      simp
    simp only [e, intervalIntegral.integral_const]
    simp
  have h2 := hint.unique (hasSum_single m hI)
  rw [hIm] at h2
  have : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  exact (mul_eq_zero.1 h2.symm).resolve_left this

theorem ext_fourier {u v : A w} (h : ∀ t : ℝ, chi (Complex.exp (t * Complex.I)) u =
    chi (Complex.exp (t * Complex.I)) v) : u = v := by
  rw [← sub_eq_zero]
  apply fourier_inj; intro t
  rw [show u - v = u + (-1 : ℂ) • v by rw [neg_one_smul, sub_eq_add_neg],
    chi_add (adm_circle t), chi_smul, h t]; ring

/-! ### Cấu trúc đại số Banach -/

noncomputable instance : CommRing (A w) :=
  { (inferInstance : AddCommGroup (A w)) with
    mul := conv
    one := E 0
    left_distrib := fun a b c => ext_fourier fun t => by
      show chi _ (conv a (b + c)) = chi _ (conv a b + conv a c)
      simp only [chi_conv (adm_circle t), chi_add (adm_circle t)]; ring
    right_distrib := fun a b c => ext_fourier fun t => by
      show chi _ (conv (a + b) c) = chi _ (conv a c + conv b c)
      simp only [chi_conv (adm_circle t), chi_add (adm_circle t)]; ring
    zero_mul := fun a => A.ext fun n => by
      show ∑' k, (0 : ℂ) * a (n - k) = 0; simp
    mul_zero := fun a => A.ext fun n => by
      show ∑' k, a k * (0 : ℂ) = 0; simp
    mul_assoc := fun a b c => ext_fourier fun t => by
      show chi _ (conv (conv a b) c) = chi _ (conv a (conv b c))
      simp only [chi_conv (adm_circle t)]; ring
    one_mul := fun a => ext_fourier fun t => by
      show chi _ (conv (E 0) a) = chi _ a
      rw [chi_conv (adm_circle t), chi_E, zpow_zero, one_mul]
    mul_one := fun a => ext_fourier fun t => by
      show chi _ (conv a (E 0)) = chi _ a
      rw [chi_conv (adm_circle t), chi_E, zpow_zero, mul_one]
    mul_comm := fun a b => ext_fourier fun t => by
      show chi _ (conv a b) = chi _ (conv b a)
      simp only [chi_conv (adm_circle t)]; ring }

theorem mul_def (u v : A w) : u * v = conv u v := rfl
theorem one_def : (1 : A w) = E 0 := rfl

noncomputable instance : NormedCommRing (A w) :=
  { (inferInstance : NormedAddCommGroup (A w)), (inferInstance : CommRing (A w)) with
    norm_mul_le := conv_norm }

instance : NormOneClass (A w) := ⟨by rw [one_def, norm_E, hw.out.zero]⟩

theorem smul_mul' (c : ℂ) (u v : A w) : c • u * v = c • (u * v) := A.ext fun n => by
  show ∑' k, c * u k * v (n - k) = c * ∑' k, u k * v (n - k)
  rw [← tsum_mul_left]; exact tsum_congr fun k => mul_assoc _ _ _

noncomputable instance : Algebra ℂ (A w) :=
  Algebra.ofModule smul_mul' fun c u v => by rw [mul_comm, smul_mul', mul_comm]

noncomputable instance : NormedAlgebra ℂ (A w) where
  norm_smul_le := norm_smul_le

instance : Nontrivial (A w) := ⟨1, 0, fun h => by
  have := congrArg (fun v : A w => v 0) h
  simp [one_def, E_apply] at this⟩

theorem E_mul (m n : ℤ) : (E m : A w) * E n = E (m + n) := ext_fourier fun t => by
  rw [mul_def, chi_conv (adm_circle t), chi_E, chi_E, chi_E, zpow_add₀ (Complex.exp_ne_zero _)]

/-- `v = Σ v(n) e_n` trong `ℓ¹_w`. -/
theorem hasSum_E (v : A w) : HasSum (fun n => v n • (E n : A w)) v := by
  have hs : Summable fun n => v n • (E n : A w) := by
    apply Summable.of_norm
    refine v.summ.congr fun n => ?_
    rw [norm_smul, norm_E]
  have he : ∑' n, v n • (E n : A w) = v := by
    apply A.ext; intro k
    set ev : A w →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun u => u k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
      fun u => by
        rw [one_mul]
        exact (le_mul_of_one_le_right (norm_nonneg _) (hw.out.one_le k)).trans (le_norm u k)
    have h := ev.map_tsum hs
    have h2 : ∀ n, ev (v n • (E n : A w)) = if n = k then v k else 0 := fun n => by
      show v n * (E n : A w) k = _
      rw [E_apply]
      by_cases hn : n = k
      · subst hn; simp
      · rw [if_neg hn, if_neg fun h => hn h.symm, mul_zero]
    calc _ = ∑' n, ev (v n • (E n : A w)) := h
      _ = v k := by rw [tsum_congr h2, tsum_ite_eq]
  rw [← he]
  convert hs.hasSum using 2
  rw [he]

/-- `χ_z` như đồng cấu đại số. -/
noncomputable def chiHom {z : ℂ} (hz : Adm w z) : A w →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap
    { toFun := chi z, map_add' := chi_add hz, map_smul' := chi_smul z }
    (by show chi z (E 0) = 1; rw [chi_E, zpow_zero]) (chi_conv hz)

theorem chiHom_apply {z : ℂ} (hz : Adm w z) (v : A w) : chiHom hz v = chi z v := rfl

/-- Mọi đồng cấu phức của `ℓ¹_w` là `χ_z` với `z = χ(e_1)` chấp nhận được. -/
theorem char_eq (φ : A w →ₐ[ℂ] ℂ) : Adm w (φ (E 1)) ∧ ∀ v, φ v = chi (φ (E 1)) v := by
  have hc : ∀ v, ‖φ v‖ ≤ ‖v‖ := fun v => by
    have := AlgHom.norm_apply_le_self φ v; exact this
  have h1 : φ (E 1) * φ (E (-1)) = 1 := by
    rw [← map_mul, E_mul]; show φ (E 0) = 1; rw [← one_def, map_one]
  have hz : φ (E 1) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hpow : ∀ n : ℤ, φ (E n) = φ (E 1) ^ n := fun n => by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, ← one_def, map_one]
    | succ k ih => rw [← E_mul, map_mul, ih, zpow_add_one₀ hz]
    | pred k ih =>
      rw [sub_eq_add_neg, ← E_mul, map_mul, ih, ← sub_eq_add_neg, zpow_sub_one₀ hz,
        eq_inv_of_mul_eq_one_right h1]
  refine ⟨⟨hz, fun n => ?_⟩, fun v => ?_⟩
  · rw [← norm_zpow, ← hpow]; exact (hc _).trans (norm_E n).le
  · set Φ : A w →L[ℂ] ℂ := LinearMap.mkContinuous φ.toLinearMap 1
      fun u => by rw [one_mul]; exact hc u
    have h := Φ.hasSum (hasSum_E v)
    have h2 : ∀ n, Φ (v n • (E n : A w)) = v n * φ (E 1) ^ n := fun n => by
      show φ (v n • E n) = _
      rw [map_smul, hpow, smul_eq_mul]
    rw [show φ v = Φ v from rfl, ← h.tsum_eq]
    exact tsum_congr h2

end L1w

#print axioms L1w.fourier_inj
#print axioms L1w.hasSum_E
#print axioms L1w.char_eq
