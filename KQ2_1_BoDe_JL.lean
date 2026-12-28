import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Module

/-!
# Bổ đề JL (Mục 2): phép đan xen `J = αI + βR`

Phần A: trong một đại số giao hoán bất kỳ trên `ℂ` có tự đẳng cấu đại số đối hợp `R`
(với `ℓ¹(ℤ)` đó là phép phản xạ `n ↦ -n`), ta chứng minh
`J⁻¹ = βI + αR` và `J(u ⋆ v) = Ju * Jv`; từ đó `⋆` giao hoán, kết hợp, có đơn vị.

Phần B: trên các dãy có giá hữu hạn `ℤ →₀ ℂ` (= `AddMonoidAlgebra ℂ ℤ`, tích = tích chập):
* `Hu(t) = Σ u(n) cas(nt) = \widehat{Ju}(t)`;
* `‖Ru‖_{1,w} ≤ ρ ‖u‖_{1,w}`, `‖u*v‖_{1,w} ≤ ‖u‖_{1,w}‖v‖_{1,w}`,
  `‖J^{±1}u‖_{1,w} ≤ (1+ρ)/√2 ‖u‖_{1,w}` (nên `J, J⁻¹` bị chặn khi `ρ_w < ∞`).
-/

open Complex

namespace S2S3a

noncomputable abbrev α : ℂ := (1 + I) / 2
noncomputable abbrev β : ℂ := (1 - I) / 2

section Abstract

variable {A : Type*} [CommRing A] [Algebra ℂ A] (R : A →ₐ[ℂ] A)

noncomputable def J (x : A) : A := α • x + β • R x
noncomputable def Jinv (x : A) : A := β • x + α • R x
/-- `u ⋆ v = ½(u*v + Ru*v + u*Rv − Ru*Rv)` (công thức (def)). -/
noncomputable def hprod (x y : A) : A :=
  (1 / 2 : ℂ) • (x * y + R x * y + x * R y - R x * R y)

/-- [Bổ đề JL] `J⁻¹ J = I`. -/
theorem Jinv_J (hR : ∀ x, R (R x) = x) (x : A) : Jinv R (J R x) = x := by
  simp only [J, Jinv, map_add, map_smul, hR]
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring

/-- [Bổ đề JL] `J J⁻¹ = I`. -/
theorem J_Jinv (hR : ∀ x, R (R x) = x) (x : A) : J R (Jinv R x) = x := by
  simp only [J, Jinv, map_add, map_smul, hR]
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring

/-- [Bổ đề JL] Đẳng thức đan xen `J(u ⋆ v) = Ju * Jv`. -/
theorem J_hprod (hR : ∀ x, R (R x) = x) (x y : A) :
    J R (hprod R x y) = J R x * J R y := by
  simp only [J, hprod, map_add, map_sub, map_smul, map_mul, hR]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf

theorem J_injective (hR : ∀ x, R (R x) = x) : Function.Injective (J R) := by
  intro x y h
  rw [← Jinv_J R hR x, ← Jinv_J R hR y, h]

/-- `⋆` giao hoán. -/
theorem hprod_comm (hR : ∀ x, R (R x) = x) (x y : A) : hprod R x y = hprod R y x :=
  J_injective R hR (by rw [J_hprod R hR, J_hprod R hR, mul_comm])

/-- `⋆` kết hợp. -/
theorem hprod_assoc (hR : ∀ x, R (R x) = x) (x y z : A) :
    hprod R (hprod R x y) z = hprod R x (hprod R y z) :=
  J_injective R hR (by simp only [J_hprod R hR, mul_assoc])

/-- Đơn vị của `⋆` là đơn vị `1` (với `ℓ¹(ℤ)`: `e₀`). -/
theorem one_hprod (x : A) : hprod R 1 x = x := by
  simp only [hprod, map_one, one_mul]
  match_scalars <;> ring

end Abstract

/-! ## Phần B: dãy có giá hữu hạn trên `ℤ` -/

abbrev L := AddMonoidAlgebra ℂ ℤ

/-- `e_n`. -/
noncomputable def e (n : ℤ) : L := AddMonoidAlgebra.single n 1

/-- Phản xạ `Ru(n) = u(-n)`. -/
noncomputable def refl : L →ₐ[ℂ] L :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (negAddMonoidHom : ℤ →+ ℤ)

theorem refl_single (n : ℤ) (c : ℂ) :
    refl (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single (-n) c := by
  simp [refl, AddMonoidAlgebra.mapDomainAlgHom_apply]

theorem refl_refl (x : L) : refl (refl x) = x := by
  induction x using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add a b f _ _ ih => rw [map_add, map_add, refl_single, refl_single, neg_neg, ih]

/-- Chuẩn có trọng `‖u‖_{1,w} = Σ |u(n)| w(n)`. -/
noncomputable def wn (w : ℤ → ℝ) (u : L) : ℝ := ∑ n ∈ u.coeff.support, ‖u.coeff n‖ * w n

theorem wn_eq_of_subset (w : ℤ → ℝ) (u : L) {s : Finset ℤ} (hs : u.coeff.support ⊆ s) :
    wn w u = ∑ n ∈ s, ‖u.coeff n‖ * w n := by
  unfold wn
  apply Finset.sum_subset hs
  intro n _ hn
  rw [Finsupp.notMem_support_iff.1 hn]; simp

theorem wn_nonneg {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (u : L) : 0 ≤ wn w u :=
  Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (hw n)

theorem wn_zero (w : ℤ → ℝ) : wn w 0 = 0 := by simp [wn]

theorem wn_add_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (u v : L) :
    wn w (u + v) ≤ wn w u + wn w v := by
  classical
  have h1 : u.coeff.support ⊆ u.coeff.support ∪ v.coeff.support := Finset.subset_union_left
  have h2 : v.coeff.support ⊆ u.coeff.support ∪ v.coeff.support := Finset.subset_union_right
  have h3 : (u + v).coeff.support ⊆ u.coeff.support ∪ v.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [wn_eq_of_subset w _ h1, wn_eq_of_subset w _ h2, wn_eq_of_subset w _ h3,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw n)

theorem wn_smul (w : ℤ → ℝ) (c : ℂ) (u : L) : wn w (c • u) = ‖c‖ * wn w u := by
  have h : (c • u).coeff.support ⊆ u.coeff.support := by
    rw [AddMonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
  rw [wn_eq_of_subset w _ h, wn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]; ring

theorem wn_single (w : ℤ → ℝ) (n : ℤ) (c : ℂ) :
    wn w (AddMonoidAlgebra.single n c) = ‖c‖ * w n := by
  have h : (AddMonoidAlgebra.single n c).coeff.support ⊆ {n} := by
    rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.support_single_subset
  rw [wn_eq_of_subset w _ h, Finset.sum_singleton, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]

theorem wn_e (w : ℤ → ℝ) (n : ℤ) : wn w (e n) = w n := by
  rw [e, wn_single]; simp

theorem wn_single_add (w : ℤ → ℝ) (m : ℤ) (r : ℂ) (x : L) (hm : m ∉ x.coeff.support) :
    wn w (AddMonoidAlgebra.single m r + x) = ‖r‖ * w m + wn w x := by
  classical
  have h : (AddMonoidAlgebra.single m r + x).coeff.support ⊆ insert m x.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single]
    refine Finsupp.support_add.trans ?_
    exact Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
      (Finset.subset_insert _ _)
  rw [wn_eq_of_subset w _ h, Finset.sum_insert hm]
  have hx : x.coeff m = 0 := Finsupp.notMem_support_iff.1 hm
  congr 1
  · simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, hx]
  · unfold wn
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnm : m ≠ n := fun h => hm (h ▸ hn)
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply, if_neg hnm, zero_add]

theorem single_eq_smul_e (m : ℤ) (r : ℂ) : AddMonoidAlgebra.single m r = r • e m := by
  rw [e, AddMonoidAlgebra.smul_single', mul_one]

/-- Toán tử tuyến tính bị chặn khi và chỉ khi bị chặn trên các nguyên tử:
`‖T e_n‖ ≤ M w(n)` với mọi `n` kéo theo `‖Tu‖ ≤ M ‖u‖`. -/
theorem lin_bound {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (T : L → L)
    (hadd : ∀ u v, T (u + v) = T u + T v) (hsmul : ∀ (c : ℂ) u, T (c • u) = c • T u)
    (M : ℝ) (hT : ∀ n, wn w (T (e n)) ≤ M * w n) (u : L) : wn w (T u) ≤ M * wn w u := by
  induction u using AddMonoidAlgebra.induction with
  | zero =>
    have : T 0 = 0 := by simpa using hsmul 0 0
    rw [this, wn_zero]; simp
  | single_add m r x hm _ ih =>
    rw [hadd, wn_single_add w m r x hm, single_eq_smul_e, hsmul]
    calc wn w (r • T (e m) + T x) ≤ wn w (r • T (e m)) + wn w (T x) := wn_add_le hw _ _
      _ = ‖r‖ * wn w (T (e m)) + wn w (T x) := by rw [wn_smul]
      _ ≤ ‖r‖ * (M * w m) + M * wn w x := by gcongr; exact hT m
      _ = M * (‖r‖ * w m + wn w x) := by ring

/-! ### Bị chặn của `R`, tích chập, `J`, `J⁻¹` -/

/-- [Bổ đề JL] `‖Ru‖_{1,w} ≤ ρ ‖u‖_{1,w}` khi `w(-n) ≤ ρ w(n)`. -/
theorem wn_refl_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) {ρ : ℝ} (hρ : ∀ n, w (-n) ≤ ρ * w n)
    (u : L) : wn w (refl u) ≤ ρ * wn w u :=
  lin_bound hw refl (map_add refl) (fun c u => map_smul refl c u) ρ
    (fun n => by rw [e, refl_single, wn_single]; simpa using hρ n) u

/-- [Bổ đề JL] tính dưới nhân cho `‖u*v‖_{1,w} ≤ ‖u‖_{1,w} ‖v‖_{1,w}`. -/
theorem wn_mul_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (u v : L) : wn w (u * v) ≤ wn w u * wn w v := by
  have hatom : ∀ m, wn w (e m * v) ≤ w m * wn w v := by
    intro m
    refine lin_bound hw (fun v => e m * v) (fun a b => mul_add _ _ _)
      (fun c a => mul_smul_comm c _ _) (w m) (fun n => ?_) v
    simp only [e, AddMonoidAlgebra.single_mul_single, mul_one, wn_single, norm_one, one_mul]
    exact hsub m n
  have := lin_bound hw (fun u => u * v) (fun a b => add_mul _ _ _)
    (fun c a => smul_mul_assoc c _ _) (wn w v) (fun m => by
      rw [mul_comm (wn w v)]; exact hatom m) u
  simpa [mul_comm] using this

theorem norm_alpha : ‖α‖ = 1 / Real.sqrt 2 := by
  have h : ‖α‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm]; simp [normSq_apply]; norm_num
  have h0 : 0 ≤ ‖α‖ := norm_nonneg _
  rw [show (1:ℝ) / Real.sqrt 2 = Real.sqrt (1/2) by
    rw [Real.sqrt_div' 1 (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_one]]
  rw [← h, Real.sqrt_sq h0]

theorem norm_beta : ‖β‖ = 1 / Real.sqrt 2 := by
  have h : ‖β‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm]; simp [normSq_apply]; norm_num
  have h0 : 0 ≤ ‖β‖ := norm_nonneg _
  rw [show (1:ℝ) / Real.sqrt 2 = Real.sqrt (1/2) by
    rw [Real.sqrt_div' 1 (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_one]]
  rw [← h, Real.sqrt_sq h0]

/-- Cận trên chung cho `aI + bR` với `‖a‖ = ‖b‖ = 1/√2`. -/
theorem wn_comb_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) {ρ : ℝ} (hρ : ∀ n, w (-n) ≤ ρ * w n)
    (a b : ℂ) (ha : ‖a‖ = 1 / Real.sqrt 2) (hb : ‖b‖ = 1 / Real.sqrt 2) (u : L) :
    wn w (a • u + b • refl u) ≤ (1 + ρ) / Real.sqrt 2 * wn w u := by
  refine lin_bound hw (fun u => a • u + b • refl u) (fun x y => by
      simp only [map_add, smul_add]; abel)
    (fun c x => by simp only [map_smul, smul_add, smul_comm a c, smul_comm b c]) _ (fun n => ?_) u
  calc wn w (a • e n + b • refl (e n)) ≤ wn w (a • e n) + wn w (b • refl (e n)) :=
        wn_add_le hw _ _
    _ = (1 / Real.sqrt 2) * w n + (1 / Real.sqrt 2) * w (-n) := by
        rw [wn_smul, wn_smul, ha, hb, wn_e, e, refl_single, wn_single, norm_one, one_mul]
    _ ≤ (1 / Real.sqrt 2) * w n + (1 / Real.sqrt 2) * (ρ * w n) := by
        gcongr; exact hρ n
    _ = (1 + ρ) / Real.sqrt 2 * w n := by ring

/-- [Bổ đề JL] `‖Ju‖_{1,w} ≤ (1+ρ)/√2 ‖u‖_{1,w}`: `J` bị chặn khi `ρ_w < ∞`. -/
theorem wn_J_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) {ρ : ℝ} (hρ : ∀ n, w (-n) ≤ ρ * w n) (u : L) :
    wn w (J refl u) ≤ (1 + ρ) / Real.sqrt 2 * wn w u :=
  wn_comb_le hw hρ α β norm_alpha norm_beta u

/-- [Bổ đề JL] `‖J⁻¹u‖_{1,w} ≤ (1+ρ)/√2 ‖u‖_{1,w}`. -/
theorem wn_Jinv_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) {ρ : ℝ} (hρ : ∀ n, w (-n) ≤ ρ * w n)
    (u : L) : wn w (Jinv refl u) ≤ (1 + ρ) / Real.sqrt 2 * wn w u :=
  wn_comb_le hw hρ β α norm_beta norm_alpha u

/-! ### Biến đổi Hartley `Hu(t) = \widehat{Ju}(t)` -/

/-- `α e^{-ix} + β e^{ix} = cas x`. -/
theorem alpha_exp_add_beta_exp (t : ℝ) :
    α * exp (-(t * I)) + β * exp (t * I) = ((Real.cos t + Real.sin t : ℝ) : ℂ) := by
  have h1 : exp (-(↑t * I)) = Complex.cos t - Complex.sin t * I := by
    rw [show -(↑t * I) = (-(t:ℂ)) * I by ring, exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have h2 : exp (↑t * I) = Complex.cos t + Complex.sin t * I := exp_mul_I _
  rw [h1, h2]; push_cast
  ring_nf; rw [I_sq]; ring

/-- `\hat u(t) = Σ u(n) e^{-int}`. -/
noncomputable def hat (u : L) (t : ℝ) : ℂ :=
  u.coeff.sum fun n c => c * exp (-(((n : ℝ) * t : ℝ) * I))

/-- `Hu(t) = Σ u(n) cas(nt)`. -/
noncomputable def Hart (u : L) (t : ℝ) : ℂ :=
  u.coeff.sum fun n c => c * ((Real.cos (n * t) + Real.sin (n * t) : ℝ) : ℂ)

theorem hat_add (u v : L) (t : ℝ) : hat (u + v) t = hat u t + hat v t := by
  unfold hat; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem Hart_add (u v : L) (t : ℝ) : Hart (u + v) t = Hart u t + Hart v t := by
  unfold Hart; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem hat_single (n : ℤ) (c : ℂ) (t : ℝ) :
    hat (AddMonoidAlgebra.single n c) t = c * exp (-(((n : ℝ) * t : ℝ) * I)) := by
  unfold hat; rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_mul _)

theorem Hart_single (n : ℤ) (c : ℂ) (t : ℝ) :
    Hart (AddMonoidAlgebra.single n c) t =
      c * ((Real.cos (n * t) + Real.sin (n * t) : ℝ) : ℂ) := by
  unfold Hart; rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_mul _)

theorem J_add (a b : L) : J refl (a + b) = J refl a + J refl b := by
  simp only [J, map_add, smul_add]; abel

theorem hat_J_single (m : ℤ) (r : ℂ) (t : ℝ) :
    hat (J refl (AddMonoidAlgebra.single m r)) t = Hart (AddMonoidAlgebra.single m r) t := by
  have hJ : J refl (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m (α * r) + AddMonoidAlgebra.single (-m) (β * r) := by
    simp only [J, refl_single, AddMonoidAlgebra.smul_single']
  rw [hJ, hat_add, hat_single, hat_single, Hart_single,
    ← alpha_exp_add_beta_exp ((m : ℝ) * t)]
  push_cast
  ring_nf

/-- [Bổ đề JL] `Hu(t) = Σ u(n) cas(nt) = \widehat{Ju}(t)` với mọi dãy có giá hữu hạn. -/
theorem Hart_eq_hat_J (u : L) (t : ℝ) : Hart u t = hat (J refl u) t := by
  induction u using AddMonoidAlgebra.induction with
  | zero => simp [Hart, hat, J]
  | single_add m r x _ _ ih =>
    rw [Hart_add, ih, J_add, hat_add, hat_J_single]

end S2S3a

#print axioms S2S3a.Jinv_J
#print axioms S2S3a.J_Jinv
#print axioms S2S3a.J_hprod
#print axioms S2S3a.hprod_comm
#print axioms S2S3a.hprod_assoc
#print axioms S2S3a.one_hprod
#print axioms S2S3a.wn_refl_le
#print axioms S2S3a.wn_mul_le
#print axioms S2S3a.wn_J_le
#print axioms S2S3a.wn_Jinv_le
#print axioms S2S3a.Hart_eq_hat_J
