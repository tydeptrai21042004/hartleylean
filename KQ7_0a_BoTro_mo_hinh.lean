import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mục 7, bổ trợ a: sai số minimax và mô hình phổ chung

`risk T ρ δ R` là `𝓔(R)` trong (app:risk), `Estar` là `E_*`, `LipC` là hằng số Lipschitz; cả ba
nhận giá trị trong `[0, ∞]`, và `R` chạy trên mọi ánh xạ (kể cả phi tuyến, không liên tục).

`SM Ω 𝓗` gom các tính chất của phép tính nhân tử `g ↦ op g`, `g ∈ C(Ω)`, trên không gian Hilbert
`𝓗`. File 7_0b dựng mô hình này trên `ℓ²(ℤ)` (`Ω = 𝕋`), file 7_0c trên `ℓ²(ℤ/N)` (`Ω = ℤ/N`),
nên định lý chứng minh cho `SM` áp dụng cho cả hai mô hình của bài.
-/

open Filter Topology Set
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Mh

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- `𝓔(R)` trong (app:risk). -/
noncomputable def risk (T : 𝓗 →L[ℂ] 𝓗) (ρ δ : ℝ) (R : 𝓗 → 𝓗) : ℝ≥0∞ :=
  ⨆ (v : 𝓗) (η : 𝓗) (_ : ‖v‖ ≤ ρ) (_ : ‖η‖ ≤ δ), ENNReal.ofReal ‖R (T (T v) + η) - T v‖

/-- `E_* = inf_R 𝓔(R)`. -/
noncomputable def Estar (T : 𝓗 →L[ℂ] 𝓗) (ρ δ : ℝ) : ℝ≥0∞ := ⨅ R : 𝓗 → 𝓗, risk T ρ δ R

/-- `Lip(R)`, cho phép giá trị vô hạn. -/
noncomputable def LipC (R : 𝓗 → 𝓗) : ℝ≥0∞ :=
  ⨆ (x : 𝓗) (y : 𝓗) (_ : x ≠ y), ENNReal.ofReal (‖R x - R y‖ / ‖x - y‖)

theorem risk_le {T : 𝓗 →L[ℂ] 𝓗} {ρ δ E : ℝ} {R : 𝓗 → 𝓗} (hE : 0 ≤ E) :
    risk T ρ δ R ≤ ENNReal.ofReal E ↔
      ∀ v η, ‖v‖ ≤ ρ → ‖η‖ ≤ δ → ‖R (T (T v) + η) - T v‖ ≤ E := by
  simp only [risk, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hE]

theorem le_risk {T : 𝓗 →L[ℂ] 𝓗} {ρ δ : ℝ} (R : 𝓗 → 𝓗) {v η : 𝓗} (hv : ‖v‖ ≤ ρ) (hη : ‖η‖ ≤ δ) :
    ENNReal.ofReal ‖R (T (T v) + η) - T v‖ ≤ risk T ρ δ R :=
  le_iSup₂_of_le v η (le_iSup₂_of_le hv hη le_rfl)

theorem lipC_le {R : 𝓗 → 𝓗} {l : ℝ} (hl : 0 ≤ l) :
    LipC R ≤ ENNReal.ofReal l ↔ ∀ x y, ‖R x - R y‖ ≤ l * ‖x - y‖ := by
  simp only [LipC, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hl]
  refine forall₂_congr fun x y => ⟨fun h => ?_, fun h hne => ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp
    · exact (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hxy))).1 (h hxy)
  · exact (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))).2 h

/-- Cận dưới hai điểm: nếu `‖v‖ ≤ ρ`, `‖T²v‖ ≤ δ` thì `𝓔(R) ≥ ‖Tv‖` với mọi `R`. -/
theorem lower (T : 𝓗 →L[ℂ] 𝓗) {ρ δ : ℝ} (R : 𝓗 → 𝓗) {v : 𝓗} (hv : ‖v‖ ≤ ρ)
    (hT : ‖T (T v)‖ ≤ δ) : ENNReal.ofReal ‖T v‖ ≤ risk T ρ δ R := by
  have h1 := le_risk (T := T) (ρ := ρ) (δ := δ) R hv (η := -T (T v)) (by rwa [norm_neg])
  have h2 := le_risk (T := T) (ρ := ρ) (δ := δ) R (v := -v) (by rwa [norm_neg]) hT
  rw [add_neg_cancel] at h1
  rw [map_neg, map_neg, neg_add_cancel, sub_neg_eq_add] at h2
  have h3 : ‖T v‖ ≤ max ‖R 0 - T v‖ ‖R 0 + T v‖ := by
    have e : (2 : ℂ) • T v = (R 0 + T v) - (R 0 - T v) := by rw [two_smul]; abel
    have h4 := norm_sub_le (R 0 + T v) (R 0 - T v)
    rw [← e, norm_smul] at h4
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this] at h4
    rcases le_total ‖R 0 - T v‖ ‖R 0 + T v‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rcases le_max_iff.1 h3 with h | h
  · exact (ENNReal.ofReal_le_ofReal h).trans h1
  · exact (ENNReal.ofReal_le_ofReal h).trans h2

/-- Phép tính nhân tử liên tục trên `𝓗` với miền tần số `Ω`. -/
structure SM (Ω : Type*) [TopologicalSpace Ω] [CompactSpace Ω] (𝓗 : Type*)
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] where
  op : C(Ω, ℂ) →ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)
  adj : ∀ g u v, ⟪op g u, v⟫_ℂ = ⟪u, op (star g) v⟫_ℂ
  pw : ∀ (g h : C(Ω, ℂ)) (A B : ℝ), 0 ≤ A → 0 ≤ B →
    (∀ ω (V Y : ℂ), ‖g ω * V + h ω * Y‖ ^ 2 ≤ A * ‖V‖ ^ 2 + B * ‖Y‖ ^ 2) →
    ∀ v η, ‖op g v + op h η‖ ^ 2 ≤ A * ‖v‖ ^ 2 + B * ‖η‖ ^ 2
  loc : ∀ ω, ∀ U ∈ 𝓝 ω, ∃ e : 𝓗, ‖e‖ = 1 ∧
    ∀ (g : C(Ω, ℂ)) (ε : ℝ), 0 ≤ ε → (∀ x ∈ U, ‖g x‖ ≤ ε) → ‖op g e‖ ≤ ε

/-- Hàm thực xem như hàm phức. -/
def cof {Ω : Type*} [TopologicalSpace Ω] (g : C(Ω, ℝ)) : C(Ω, ℂ) :=
  ⟨fun ω => (g ω : ℂ), Complex.continuous_ofReal.comp g.continuous⟩

@[simp] theorem cof_apply {Ω : Type*} [TopologicalSpace Ω] (g : C(Ω, ℝ)) (ω : Ω) :
    cof g ω = (g ω : ℂ) := rfl

/-- `D = {|m(t)|}`. -/
def Ds {Ω : Type*} [TopologicalSpace Ω] (m : C(Ω, ℝ)) : Set ℝ := range fun ω => |m ω|

namespace SM

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] (S : SM Ω 𝓗)

/-- Chuyển mô hình qua phép đẳng cự `U : 𝓗 ≃ 𝓗'`. -/
noncomputable def pull {𝓗' : Type*} [NormedAddCommGroup 𝓗'] [InnerProductSpace ℂ 𝓗']
    (S : SM Ω 𝓗') (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗') : SM Ω 𝓗 where
  op :=
    { toFun := fun g => (U.symm.toContinuousLinearEquiv : 𝓗' →L[ℂ] 𝓗) ∘L S.op g ∘L
        (U.toContinuousLinearEquiv : 𝓗 →L[ℂ] 𝓗')
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun a b => by ext x; simp
      commutes' := fun c => by ext x; simp [Algebra.algebraMap_eq_smul_one] }
  adj g u v := by
    show ⟪U.symm (S.op g (U u)), v⟫_ℂ = ⟪u, U.symm (S.op (star g) (U v))⟫_ℂ
    rw [← U.inner_map_map, U.apply_symm_apply, S.adj, ← U.inner_map_map u, U.apply_symm_apply]
  pw g h A B hA hB H v η := by
    show ‖U.symm (S.op g (U v)) + U.symm (S.op h (U η))‖ ^ 2 ≤ _
    rw [← map_add, U.symm.norm_map]
    simpa using S.pw g h A B hA hB H (U v) (U η)
  loc ω V hV := by
    obtain ⟨e, h1, h2⟩ := S.loc ω V hV
    refine ⟨U.symm e, by rw [U.symm.norm_map, h1], fun g ε hε h3 => ?_⟩
    show ‖U.symm (S.op g (U (U.symm e)))‖ ≤ ε
    rw [U.symm.norm_map, U.apply_symm_apply]; exact h2 g ε hε h3

theorem pull_op {𝓗' : Type*} [NormedAddCommGroup 𝓗'] [InnerProductSpace ℂ 𝓗']
    (S : SM Ω 𝓗') (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗') (g : C(Ω, ℂ)) (u : 𝓗) :
    (S.pull U).op g u = U.symm (S.op g (U u)) := rfl

theorem op_le {g : C(Ω, ℂ)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ ω, ‖g ω‖ ≤ C) (v : 𝓗) :
    ‖S.op g v‖ ≤ C * ‖v‖ := by
  have h1 := S.pw g 0 (C ^ 2) 0 (sq_nonneg _) le_rfl (fun ω V Y => by
    simp only [ContinuousMap.zero_apply, zero_mul, add_zero, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h ω) 2) (sq_nonneg _)) v 0
  rw [map_zero, add_zero, zero_mul, add_zero, ← mul_pow] at h1
  exact le_of_sq_le_sq h1 (mul_nonneg hC (norm_nonneg _))

/-- Vectơ riêng xấp xỉ chung cho hai nhân tử. -/
theorem appr2 (g h : C(Ω, ℂ)) (ω : Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : 𝓗, ‖e‖ = 1 ∧ ‖S.op g e - g ω • e‖ ≤ ε ∧ ‖S.op h e - h ω • e‖ ≤ ε := by
  have key : ∀ k : C(Ω, ℂ), {x | ‖(k - algebraMap ℂ C(Ω, ℂ) (k ω)) x‖ < ε} ∈ 𝓝 ω := fun k => by
    refine IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) ?_
    simpa using hε
  obtain ⟨e, h1, h2⟩ := S.loc ω _ (inter_mem (key g) (key h))
  have h3 : ∀ k : C(Ω, ℂ), S.op (k - algebraMap ℂ C(Ω, ℂ) (k ω)) e = S.op k e - k ω • e := fun k => by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; rfl
  refine ⟨e, h1, ?_, ?_⟩
  · rw [← h3]; exact h2 _ ε hε.le fun x hx => (show _ < ε from hx.1).le
  · rw [← h3]; exact h2 _ ε hε.le fun x hx => (show _ < ε from hx.2).le

theorem le_op (g : C(Ω, ℂ)) (ω : Ω) : ‖g ω‖ ≤ ‖S.op g‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨e, h1, h2, -⟩ := S.appr2 g g ω hε
  have h3 : ‖g ω • e‖ = ‖g ω‖ := by rw [norm_smul, h1, mul_one]
  have h4 : ‖S.op g e‖ ≤ ‖S.op g‖ := by simpa [h1] using (S.op g).le_opNorm e
  have h5 := norm_sub_norm_le (g ω • e) (S.op g e)
  rw [norm_sub_rev] at h5; linarith

/-- `‖op g‖ = max_Ω |g|`. -/
theorem norm_op [Nonempty Ω] (g : C(Ω, ℂ)) : IsGreatest (range fun ω => ‖g ω‖) ‖S.op g‖ := by
  obtain ⟨ω, -, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f := fun ω => ‖g ω‖) (by fun_prop : Continuous fun ω => ‖g ω‖).continuousOn
  refine ⟨⟨ω, le_antisymm (S.le_op g ω) ?_⟩, by rintro _ ⟨x, rfl⟩; exact S.le_op g x⟩
  exact (S.op g).opNorm_le_bound (norm_nonneg _)
    (S.op_le (norm_nonneg _) fun x => h (mem_univ x))

theorem op_mul (g h : C(Ω, ℂ)) (v : 𝓗) : S.op (g * h) v = S.op g (S.op h v) := by
  rw [map_mul]; rfl

variable (m : C(Ω, ℝ))

/-- `T = op m`. -/
noncomputable def T : 𝓗 →L[ℂ] 𝓗 := S.op (cof m)

/-- Bộ lọc với nhân tử thực `g`. -/
noncomputable def fil (g : C(Ω, ℝ)) : 𝓗 →L[ℂ] 𝓗 := S.op (cof g)

theorem TT (v : 𝓗) : S.T m (S.T m v) = S.op (cof m * cof m) v := (S.op_mul _ _ v).symm

/-- Sai số của bộ lọc `g`: `op(g m² - m) v + op(g) η`. -/
theorem fil_err (g : C(Ω, ℝ)) (v η : 𝓗) : S.fil g (S.T m (S.T m v) + η) - S.T m v =
    S.op (cof g * (cof m * cof m) - cof m) v + S.op (cof g) η := by
  rw [map_add, S.TT, map_sub, ContinuousLinearMap.sub_apply, S.op_mul (cof g) (cof m * cof m)]
  show S.op (cof g) _ + S.op (cof g) η - S.op (cof m) v =
    S.op (cof g) (S.op (cof m * cof m) v) - S.op (cof m) v + S.op (cof g) η
  abel

/-- Cận trên theo từng tần số. -/
theorem risk_pw {ρ δ A B E : ℝ} (g : C(Ω, ℝ)) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (h : ∀ ω (V Y : ℂ), ‖(g ω : ℂ) * (((m ω ^ 2 : ℝ) : ℂ) * V + Y) - (m ω : ℂ) * V‖ ^ 2 ≤
      A * ‖V‖ ^ 2 + B * ‖Y‖ ^ 2) (hAB : A * ρ ^ 2 + B * δ ^ 2 ≤ E ^ 2) :
    risk (S.T m) ρ δ (S.fil g) ≤ ENNReal.ofReal E := by
  refine (risk_le hE).2 fun v η hv hη => ?_
  rw [S.fil_err]
  refine le_of_sq_le_sq ((S.pw _ _ A B hA hB (fun ω V Y => ?_) v η).trans ?_) hE
  · refine le_trans (le_of_eq ?_) (h ω V Y)
    congr 2
    show ((g ω : ℂ) * ((m ω : ℂ) * (m ω : ℂ)) - (m ω : ℂ)) * V + (g ω : ℂ) * Y = _
    push_cast; ring
  · exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hA)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hη 2) hB)).trans hAB

theorem lip_fil {g : C(Ω, ℝ)} {l : ℝ} (hl : 0 ≤ l) (h : ∀ ω, |g ω| ≤ l) :
    LipC (S.fil g) ≤ ENNReal.ofReal l := by
  refine (lipC_le hl).2 fun x y => ?_
  rw [← map_sub]
  exact S.op_le hl (fun ω => by rw [cof_apply, Complex.norm_real]; exact h ω) _

/-- `d ∈ D`, `d > 0`: với `ε > 0` có vectơ đơn vị `e` mà `‖Te‖`, `‖T²e‖` gần `d`, `d²`. -/
theorem appr_T {d : ℝ} (hd : d ∈ Ds m) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : 𝓗, ‖e‖ = 1 ∧ d - ε ≤ ‖S.T m e‖ ∧ d ^ 2 - ε ≤ ‖S.T m (S.T m e)‖ ∧
      ‖S.T m (S.T m e)‖ ≤ d ^ 2 + ε := by
  obtain ⟨ω, rfl⟩ := hd
  obtain ⟨e, h1, h2, h3⟩ := S.appr2 (cof m) (cof m * cof m) ω hε
  have e1 : ‖cof m ω • e‖ = |m ω| := by rw [norm_smul, h1, mul_one, cof_apply, Complex.norm_real]; rfl
  have e2 : ‖(cof m * cof m) ω • e‖ = |m ω| ^ 2 := by
    rw [norm_smul, h1, mul_one, ContinuousMap.mul_apply, norm_mul, cof_apply, Complex.norm_real, sq]; rfl
  refine ⟨e, h1, ?_, ?_, ?_⟩
  · have := norm_sub_norm_le (cof m ω • e) (S.T m e)
    rw [norm_sub_rev, e1] at this
    have h2' : ‖S.T m e - cof m ω • e‖ ≤ ε := h2
    linarith
  · have := norm_sub_norm_le ((cof m * cof m) ω • e) (S.op (cof m * cof m) e)
    rw [norm_sub_rev, e2] at this; rw [TT]; linarith
  · have := norm_sub_norm_le (S.op (cof m * cof m) e) ((cof m * cof m) ω • e)
    rw [e2] at this; rw [TT]; linarith

/-- `E_* ≥ min(ρd, δ/d)` với mọi `d ∈ D`, `d > 0`. -/
theorem lower_d {d ρ δ : ℝ} (hd : d ∈ Ds m) (hd0 : 0 < d) (hρ : 0 < ρ) (hδ : 0 < δ) (R : 𝓗 → 𝓗) :
    ENNReal.ofReal (min (ρ * d) (δ / d)) ≤ risk (S.T m) ρ δ R := by
  set c := min ρ (δ / d ^ 2) with hc
  have hc0 : 0 < c := lt_min hρ (by positivity)
  have e1 : min (ρ * d) (δ / d) = c * d := by
    rw [hc, min_mul_of_nonneg _ _ hd0.le]; congr 1; field_simp
  have h2 : c * d ^ 2 ≤ δ := by
    have := mul_le_mul_of_nonneg_right (min_le_right ρ (δ / d ^ 2)) (sq_nonneg d)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have h3 : ContinuousAt (fun ε : ℝ => ENNReal.ofReal (c * d ^ 2 / (d ^ 2 + ε) * (d - ε))) 0 := by
    refine ENNReal.continuous_ofReal.continuousAt.comp ?_
    refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
    rw [add_zero]; positivity
  have h4 : Tendsto (fun ε : ℝ => ENNReal.ofReal (c * d ^ 2 / (d ^ 2 + ε) * (d - ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (c * d))) := by
    have := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [add_zero, sub_zero, mul_div_cancel_right₀ _ (by positivity : d ^ 2 ≠ 0)] at this
  rw [e1]
  refine le_of_tendsto h4 (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  have hε : 0 < ε := hε
  obtain ⟨e, k1, k2, -, k3⟩ := S.appr_T m hd hε
  set s := c * d ^ 2 / (d ^ 2 + ε) with hs
  have hs0 : 0 < s := by positivity
  have hsc : s ≤ c := by
    rw [hs, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have ns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have k4 := lower (S.T m) (ρ := ρ) (δ := δ) R (v := (s : ℂ) • e)
    (by rw [norm_smul, k1, mul_one, ns]; exact hsc.trans (min_le_left _ _))
    (by
      rw [map_smul, map_smul, norm_smul, ns]
      refine (mul_le_mul_of_nonneg_left k3 hs0.le).trans ?_
      rw [hs, div_mul_cancel₀ _ (by positivity)]; exact h2)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) k4
  rw [map_smul, norm_smul, ns]
  exact mul_le_mul_of_nonneg_left k2 hs0.le

/-- Cận dưới cho hằng số Lipschitz: `ρc ≤ E + ℓ(ρc² - δ)` với mọi `c ∈ D`, `c² ρ > δ`. -/
theorem lower_lip {c ρ δ E l : ℝ} (hc : c ∈ Ds m) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hcr : δ < ρ * c ^ 2) (hE : 0 ≤ E) (hl : 0 ≤ l) {R : 𝓗 → 𝓗}
    (h1 : risk (S.T m) ρ δ R ≤ ENNReal.ofReal E) (h2 : LipC R ≤ ENNReal.ofReal l) :
    ρ * c ≤ E + l * (ρ * c ^ 2 - δ) := by
  rw [risk_le hE] at h1
  rw [lipC_le hl] at h2
  have key : ∀ ε > 0, ρ * ε < ρ * c ^ 2 - δ →
      ρ * (c - ε) ≤ E + l * (ρ * (c ^ 2 + ε) - δ) := by
    intro ε hε hε2
    obtain ⟨e, k1, k2, k3, k4⟩ := S.appr_T m hc hε
    have nr : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    set v : 𝓗 := (ρ : ℂ) • e with hv
    have v1 : ‖v‖ ≤ ρ := by rw [hv, norm_smul, k1, nr, mul_one]
    have v2 : ρ * (c - ε) ≤ ‖S.T m v‖ := by
      rw [hv, map_smul, norm_smul, nr]; exact mul_le_mul_of_nonneg_left k2 hρ.le
    set w := S.T m (S.T m v) with hw
    have w0 : ‖w‖ = ρ * ‖S.T m (S.T m e)‖ := by rw [hw, hv, map_smul, map_smul, norm_smul, nr]
    have w1 : δ < ‖w‖ := by
      rw [w0]; have := mul_le_mul_of_nonneg_left k3 hρ.le; linarith [mul_sub ρ (c ^ 2) ε]
    have w2 : ‖w‖ ≤ ρ * (c ^ 2 + ε) := by rw [w0]; exact mul_le_mul_of_nonneg_left k4 hρ.le
    have wp : 0 < ‖w‖ := hδ.trans w1
    set t : ℝ := δ / ‖w‖ with ht
    have t0 : 0 < t := by positivity
    have t1 : t < 1 := (div_lt_one wp).2 w1
    have nt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos t0]
    have n1 : ‖-((t : ℂ) • w)‖ ≤ δ := by
      rw [norm_neg, norm_smul, nt, ht, div_mul_cancel₀ _ wp.ne']
    have a1 := h1 v (-((t : ℂ) • w)) v1 n1
    have a2 := h1 (-v) ((t : ℂ) • w) (by rwa [norm_neg]) (by rwa [norm_neg] at n1)
    rw [map_neg, map_neg, sub_neg_eq_add] at a2
    set y := w + -((t : ℂ) • w) with hy
    have ey : -w + (t : ℂ) • w = -y := by rw [hy]; abel
    rw [ey] at a2
    have ny : ‖y‖ = ‖w‖ - δ := by
      have : y = ((1 - t : ℝ) : ℂ) • w := by rw [hy]; push_cast; rw [sub_smul, one_smul]; abel
      rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), sub_mul,
        one_mul, ht, div_mul_cancel₀ _ wp.ne']
    have a3 := h2 y (-y)
    have e3 : ‖y - -y‖ = 2 * ‖y‖ := by
      rw [sub_neg_eq_add, ← two_smul ℂ y, norm_smul]; simp
    rw [e3] at a3
    have e4 : (2 : ℂ) • S.T m v = (R y - R (-y)) - (R y - S.T m v) + (R (-y) + S.T m v) := by
      rw [two_smul]; abel
    have a4 : 2 * ‖S.T m v‖ ≤ ‖R y - R (-y)‖ + ‖R y - S.T m v‖ + ‖R (-y) + S.T m v‖ := by
      have n2 : ‖(2 : ℂ) • S.T m v‖ = 2 * ‖S.T m v‖ := by rw [norm_smul]; simp
      rw [← n2, e4]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    have a5 : l * ‖y‖ ≤ l * (ρ * (c ^ 2 + ε) - δ) :=
      mul_le_mul_of_nonneg_left (by rw [ny]; linarith) hl
    linarith [mul_left_comm l 2 ‖y‖]
  have f1 : Tendsto (fun ε : ℝ => ρ * (c - ε)) (𝓝[>] 0) (𝓝 (ρ * (c - 0))) :=
    ((by fun_prop : Continuous fun ε : ℝ => ρ * (c - ε)).tendsto 0).mono_left nhdsWithin_le_nhds
  have f2 : Tendsto (fun ε : ℝ => E + l * (ρ * (c ^ 2 + ε) - δ)) (𝓝[>] 0)
      (𝓝 (E + l * (ρ * (c ^ 2 + 0) - δ))) :=
    ((by fun_prop : Continuous fun ε : ℝ => E + l * (ρ * (c ^ 2 + ε) - δ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [sub_zero] at f1; rw [add_zero] at f2
  refine le_of_tendsto_of_tendsto f1 f2 ?_
  have : Iio ((ρ * c ^ 2 - δ) / ρ) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos (by linarith) hρ))
  filter_upwards [this, self_mem_nhdsWithin] with ε q1 q2
  exact key ε q2 (by have := (lt_div_iff₀ hρ).1 (show ε < _ from q1); linarith)

/-! ### Nén về hai tần số (miền tần số rời rạc) -/

/-- Trong miền rời rạc, mỗi tần số có vectơ riêng đúng, và hai tần số khác nhau cho hai vectơ
trực giao. -/
theorem eig [DiscreteTopology Ω] (ω : Ω) :
    ∃ e : 𝓗, ‖e‖ = 1 ∧ ∀ g : C(Ω, ℂ), S.op g e = g ω • e := by
  obtain ⟨e, h1, h2⟩ := S.loc ω {ω} (by simp)
  refine ⟨e, h1, fun g => ?_⟩
  have h3 := h2 (g - algebraMap ℂ C(Ω, ℂ) (g ω)) 0 le_rfl (by simp)
  have h4 : S.op (g - algebraMap ℂ C(Ω, ℂ) (g ω)) e = S.op g e - g ω • e := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; rfl
  rw [h4] at h3
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h3 (norm_nonneg _)))

theorem eig2 [DiscreteTopology Ω] {ia ib : Ω} (hne : ia ≠ ib) :
    ∃ e : Bool → 𝓗, Orthonormal ℂ e ∧
      ∀ (g : C(Ω, ℂ)) i, S.op g (e i) = g (if i then ib else ia) • e i := by
  classical
  obtain ⟨a, a1, a2⟩ := S.eig ia
  obtain ⟨b, b1, b2⟩ := S.eig ib
  have h0 : ⟪a, b⟫_ℂ = 0 := by
    let χ : C(Ω, ℂ) := ⟨fun x => if x = ia then 1 else 0, continuous_of_discreteTopology⟩
    have h := S.adj χ a b
    have hs : star χ = χ := by ext x; show star (if x = ia then (1 : ℂ) else 0) = _; split_ifs <;> simp [χ, *]
    rw [hs, a2, b2] at h
    simpa [χ, hne.symm] using h
  refine ⟨fun i => if i then b else a, ⟨fun i => by cases i <;> simp [a1, b1], ?_⟩, fun g i => ?_⟩
  · intro i j hij
    cases i <;> cases j <;> simp at hij ⊢
    · exact h0
    · rw [← inner_conj_symm, h0, map_zero]
  · cases i
    · simpa using a2 g
    · simpa using b2 g

end SM

/-! ### Nhân tử cực tiểu Tikhonov và công thức sai số trừu tượng -/

/-- Hoàn thành bình phương: nếu `T` tự liên hợp và `T(Tu₀ - g) + λu₀ = 0` thì
`‖Tu-g‖² + λ‖u‖² = ‖Tu₀-g‖² + λ‖u₀‖² + ‖T(u-u₀)‖² + λ‖u-u₀‖²`. -/
theorem tik_sq (T : 𝓗 →L[ℂ] 𝓗) (hT : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ) (l : ℝ) (g u₀ : 𝓗)
    (h : T (T u₀ - g) + (l : ℂ) • u₀ = 0) (u : 𝓗) :
    ‖T u - g‖ ^ 2 + l * ‖u‖ ^ 2 =
      ‖T u₀ - g‖ ^ 2 + l * ‖u₀‖ ^ 2 + (‖T (u - u₀)‖ ^ 2 + l * ‖u - u₀‖ ^ 2) := by
  set w := u - u₀ with hw
  have e1 : T u - g = (T u₀ - g) + T w := by rw [hw, map_sub]; abel
  have e2 : u = u₀ + w := by rw [hw]; abel
  rw [e1, @norm_add_sq ℂ, show ‖u‖ ^ 2 = ‖u₀ + w‖ ^ 2 by rw [← e2], @norm_add_sq ℂ]
  have e3 : ⟪T u₀ - g, T w⟫_ℂ + (l : ℂ) * ⟪u₀, w⟫_ℂ = 0 := by
    have := congrArg (fun x => ⟪x, w⟫_ℂ) h
    simp only [inner_add_left, inner_smul_left, inner_zero_left, Complex.conj_ofReal, hT] at this
    exact this
  have e4 := congrArg Complex.re e3
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at e4
  show ‖T u₀ - g‖ ^ 2 + 2 * (⟪T u₀ - g, T w⟫_ℂ).re + ‖T w‖ ^ 2 +
    l * (‖u₀‖ ^ 2 + 2 * (⟪u₀, w⟫_ℂ).re + ‖w‖ ^ 2) = _
  linear_combination 2 * e4

/-- Nếu `R T² - T = -λR` thì `𝓔(R) = (δ + λρ)‖R‖`. -/
theorem risk_lin [Nontrivial 𝓗] (T R : 𝓗 →L[ℂ] 𝓗) {l ρ δ : ℝ} (hl : 0 ≤ l) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (h : ∀ v, R (T (T v)) - T v = -((l : ℂ) • R v)) :
    risk T ρ δ R = ENNReal.ofReal ((δ + l * ρ) * ‖R‖) := by
  have hc : 0 ≤ δ + l * ρ := by positivity
  have e1 : ∀ v η, R (T (T v) + η) - T v = R (η - (l : ℂ) • v) := fun v η => by
    rw [map_add, map_sub, map_smul, ← sub_eq_zero]
    have := h v; rw [sub_eq_iff_eq_add] at this; rw [this]; abel
  refine le_antisymm ((risk_le (by positivity)).2 fun v η hv hη => ?_) ?_
  · rw [e1]
    refine (R.le_opNorm _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hη ?_)) (norm_nonneg _)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hv hl
  · by_contra hcon
    push Not at hcon
    set M := (risk T ρ δ R).toReal with hM
    have hfin : risk T ρ δ R ≠ ⊤ := hcon.ne_top
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have h2 : risk T ρ δ R ≤ ENNReal.ofReal M := by rw [hM, ENNReal.ofReal_toReal hfin]
    have h3 : M < (δ + l * ρ) * ‖R‖ := by
      rw [← ENNReal.ofReal_toReal hfin] at hcon
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM0).1 hcon
    rw [risk_le hM0] at h2
    have hc0 : 0 < δ + l * ρ := by
      rcases hc.eq_or_lt with h | h
      · rw [← h, zero_mul] at h3; linarith
      · exact h
    have h4 : ‖R‖ ≤ M / (δ + l * ρ) := by
      refine R.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
      have nr : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      have h5 := h2 (-((ρ : ℂ) • e)) ((δ : ℂ) • e) (by rw [norm_neg, norm_smul, he, nr ρ hρ, mul_one])
        (by rw [norm_smul, he, nr δ hδ, mul_one])
      rw [e1] at h5
      have e2 : (δ : ℂ) • e - (l : ℂ) • -((ρ : ℂ) • e) = ((δ + l * ρ : ℝ) : ℂ) • e := by
        push_cast; module
      rw [e2, map_smul, norm_smul, nr _ hc] at h5
      rw [le_div_iff₀ hc0]; linarith
    rw [le_div_iff₀ hc0] at h4; linarith

end Mh

#print axioms Mh.lower
#print axioms Mh.SM.norm_op
#print axioms Mh.SM.lower_d
#print axioms Mh.SM.lower_lip
#print axioms Mh.SM.eig2
#print axioms Mh.tik_sq
#print axioms Mh.risk_lin
