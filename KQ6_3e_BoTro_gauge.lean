import KQ6_3d_BoTro_can_tren_chung
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bổ trợ cho Định lý 6.4, 6.5: chuẩn `γ_E`, phiếm hàm đối ngẫu, chuỗi phần dư, `β_{s,κ}`
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology ComplexConjugate

variable {s : ℝ} [hs : Fact (0 ≤ s)]

/-- `cas θ` theo `z = e^{iθ}`. -/
noncomputable def casz (z : ℂ) : ℂ := ((z.re + z.im : ℝ) : ℂ)

theorem it_bt_even {κ : ℕ} (h : Even κ) (z : ℂ) : it κ * bt κ z = casz z := by
  unfold it bt casz α β
  rw [if_pos h, h.neg_one_pow]
  apply Complex.ext <;> simp <;> ring

theorem it_bt_odd {κ : ℕ} (h : ¬ Even κ) (z : ℂ) : it κ * bt κ z = casz (conj z) := by
  unfold it bt casz α β
  rw [if_neg h, (Nat.not_even_iff_odd.1 h).neg_one_pow]
  apply Complex.ext <;> simp <;> ring

theorem conj_KE {E : Finset ℝ} {z : E → ℂ} (hz : z ∈ KE E) : (fun ξ => conj (z ξ)) ∈ KE E := by
  have hc : Continuous fun z : E → ℂ => fun ξ => conj (z ξ) :=
    continuous_pi fun ξ => Complex.continuous_conj.comp (continuous_apply ξ)
  refine map_mem_closure hc hz ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨-n, funext fun ξ => ze_neg_zpow ξ n⟩

/-- Tập chi phí trong (jet:gauge). -/
def gset {E : Finset ℝ} (v : E → ℂ) : Set ℝ :=
  {t | ∃ (R : ℕ) (c : Fin R → ℂ) (z : Fin R → E → ℂ), (∀ l, z l ∈ KE E) ∧
    (∀ ξ, v ξ = ∑ l, c l * casz (z l ξ)) ∧ t = ∑ l, ‖c l‖}

/-- `γ_E(v)`. -/
noncomputable def gam {E : Finset ℝ} (v : E → ℂ) : ℝ := sInf (gset v)

theorem gset_of {E : Finset ℝ} {v : E → ℂ} {ι : Type*} [Fintype ι] (c : ι → ℂ) (z : ι → E → ℂ)
    (hz : ∀ l, z l ∈ KE E) (h : ∀ ξ, v ξ = ∑ l, c l * casz (z l ξ)) : ∑ l, ‖c l‖ ∈ gset v := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, c ∘ e, z ∘ e, fun l => hz _, fun ξ => by
    rw [h ξ]; exact (e.sum_comp fun l => c l * casz (z l ξ)).symm, (e.sum_comp fun l => ‖c l‖).symm⟩

theorem gset_bdd {E : Finset ℝ} (v : E → ℂ) : BddBelow (gset v) :=
  ⟨0, by rintro _ ⟨R, c, z, -, -, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _⟩

theorem gset_add {E : Finset ℝ} {v w : E → ℂ} {t u : ℝ} (ht : t ∈ gset v) (hu : u ∈ gset w) :
    t + u ∈ gset (v + w) := by
  obtain ⟨R, c, z, hz, h, rfl⟩ := ht
  obtain ⟨R', c', z', hz', h', rfl⟩ := hu
  have := gset_of (v := v + w) (Sum.elim c c') (Sum.elim z z') (by rintro (l | l); exacts [hz l, hz' l])
    (fun ξ => by rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply]; rw [h, h'])
  rwa [Fintype.sum_sum_type] at this

theorem gset_smul {E : Finset ℝ} {v : E → ℂ} {t : ℝ} (a : ℂ) (ht : t ∈ gset v) :
    ‖a‖ * t ∈ gset (a • v) := by
  obtain ⟨R, c, z, hz, h, rfl⟩ := ht
  refine ⟨R, fun l => a * c l, z, hz, fun ξ => ?_, ?_⟩
  · rw [Pi.smul_apply, h, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => (norm_mul _ _).symm

theorem ccas_eq (n : ℤ) (ξ : ℝ) : ccas (n * ξ) = casz (ze ξ ^ n) := by
  have h : ze ξ ^ n = Complex.exp (((n * ξ : ℝ) : ℂ) * Complex.I) := by
    rw [ze_zpow]; congr 1; push_cast; ring
  unfold ccas casz
  rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_add,
    Complex.ofReal_cos, Complex.ofReal_sin]; push_cast; rfl

theorem casz_le (ξ : ℝ) (n : ℤ) : ‖casz (ze ξ ^ n)‖ ≤ 2 := by
  unfold casz
  rw [Complex.norm_real]
  have h := ze_norm ξ n
  have h1 := Complex.abs_re_le_norm (ze ξ ^ n)
  have h2 := Complex.abs_im_le_norm (ze ξ ^ n)
  exact (norm_add_le _ _).trans (by rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith)

/-- Mọi `v` có biểu diễn: các vectơ `b_0(nΞ)` sinh `ℂ^E`. -/
theorem gset_ne {E : Finset ℝ} (hE : Set.InjOn ze E) (v : E → ℂ) : (gset v).Nonempty := by
  classical
  let vec : ℤ → E → ℂ := fun n ξ => casz (ze ξ ^ n)
  let S := Submodule.span ℂ (Set.range vec)
  have hS : v ∈ S := by
    obtain ⟨δ, hδ, hδ2, hfar⟩ := uniform_far E hE
    haveI : Fact ((0:ℝ) ≤ 0) := ⟨le_rfl⟩
    let w : ℝ → ℕ → ℂ := fun ξ _ => if h : ξ ∈ E then v ⟨ξ, h⟩ else 0
    let X : As 0 := ∑ ξ ∈ E, ∑ j ∈ Finset.range 1, w ξ j • ej 0 δ ξ j
    have hX : ∀ ξ : E, fs ξ X = v ξ := fun ξ => by
      have := corr_fs (s := 0) hδ hδ2 hfar 1 w ξ.2 (y := 0) (by rw [abs_zero]; positivity)
      rw [add_zero] at this
      rw [show fs (ξ:ℝ) X = _ from this]
      simp [w]
    have hu : HasSum (fun n => (J X) n • vec n) v := by
      rw [Pi.hasSum]
      intro ξ
      have h1 : Summable fun n : ℤ => (J X) n * casz (ze ξ ^ n) :=
        Summable.of_norm_bounded ((summ_abs (J X)).mul_right 2) fun n => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (casz_le _ _) (norm_nonneg _)
      have h2 := cas_fs (J X) (ξ:ℝ)
      rw [LinearEquiv.symm_apply_apply, hX] at h2
      rw [h2]
      simp only [ccas_eq]
      exact h1.hasSum
    have hcl : IsClosed (S : Set (E → ℂ)) := Submodule.closed_of_finiteDimensional S
    exact hcl.mem_of_tendsto hu (Eventually.of_forall fun T =>
      S.sum_mem fun n _ => S.smul_mem _ (Submodule.subset_span ⟨n, rfl⟩))
  refine Submodule.span_induction (p := fun v _ => (gset v).Nonempty) ?_ ?_ ?_ ?_ hS
  · rintro _ ⟨n, rfl⟩
    exact ⟨_, gset_of (ι := Unit) (fun _ => 1) (fun _ ξ => ze ξ ^ n) (fun _ => subset_closure ⟨n, rfl⟩)
      fun ξ => by simp [vec]⟩
  · exact ⟨_, gset_of (ι := Empty) (fun _ => 0) (fun x => x.elim) (fun x => x.elim) fun ξ => by simp⟩
  · rintro x y - - ⟨t, ht⟩ ⟨u, hu⟩; exact ⟨_, gset_add ht hu⟩
  · rintro a x - ⟨t, ht⟩; exact ⟨_, gset_smul a ht⟩

theorem gam_nonneg {E : Finset ℝ} (v : E → ℂ) : 0 ≤ gam v :=
  Real.sInf_nonneg (by rintro _ ⟨R, c, z, -, -, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem gam_le {E : Finset ℝ} {v : E → ℂ} {t : ℝ} (h : t ∈ gset v) : gam v ≤ t :=
  csInf_le (gset_bdd v) h

theorem gam_add {E : Finset ℝ} (hE : Set.InjOn ze E) (v w : E → ℂ) : gam (v + w) ≤ gam v + gam w := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt (gset_ne hE v) (lt_add_of_pos_right (gam v) (half_pos hη))
  obtain ⟨u, hu, h2⟩ := exists_lt_of_csInf_lt (gset_ne hE w) (lt_add_of_pos_right (gam w) (half_pos hη))
  have := gam_le (gset_add ht hu); linarith

theorem gam_smul_le {E : Finset ℝ} (hE : Set.InjOn ze E) (a : ℂ) (v : E → ℂ) :
    gam (a • v) ≤ ‖a‖ * gam v := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt (gset_ne hE v)
    (lt_add_of_pos_right (gam v) (show 0 < η / (1 + ‖a‖) by positivity))
  have h2 := gam_le (gset_smul a ht)
  have h3 : ‖a‖ * (η / (1 + ‖a‖)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg a]
  have h4 := mul_le_mul_of_nonneg_left h1.le (norm_nonneg a)
  rw [mul_add] at h4
  linarith

/-- `γ_E` là nửa chuẩn (thật ra là chuẩn, xem `norm_le_gam`). -/
noncomputable def gamS {E : Finset ℝ} (hE : Set.InjOn ze E) : Seminorm ℂ (E → ℂ) :=
  Seminorm.ofSMulLE gam (by
    refine le_antisymm (gam_le ?_) (gam_nonneg _)
    simpa using gset_of (E := E) (v := 0) (ι := Empty) (fun _ => 0) (fun x => x.elim) (fun x => x.elim)
      fun ξ => by simp) (gam_add hE) (gam_smul_le hE)

theorem gamS_apply {E : Finset ℝ} (hE : Set.InjOn ze E) (v : E → ℂ) : gamS hE v = gam v := rfl

theorem casz_KE {E : Finset ℝ} {z : E → ℂ} (hz : z ∈ KE E) (ξ : E) : ‖casz (z ξ)‖ ≤ Real.sqrt 2 := by
  have h1 : ‖z ξ‖ ≤ 1 := by
    have hcl : IsClosed {z : E → ℂ | ‖z ξ‖ ≤ 1} :=
      isClosed_le (continuous_apply ξ).norm continuous_const
    refine closure_minimal ?_ hcl hz
    rintro _ ⟨n, rfl⟩; exact (ze_norm _ _).le
  unfold casz
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have h2 : (z ξ).re ^ 2 + (z ξ).im ^ 2 ≤ 1 := by
    have := Complex.sq_norm (z ξ)
    rw [Complex.normSq_apply] at this
    have h3 : ‖z ξ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    nlinarith
  nlinarith [sq_nonneg ((z ξ).re - (z ξ).im)]

/-- `‖v‖_∞ ≤ √2 γ_E(v)`. -/
theorem norm_le_gam {E : Finset ℝ} (hE : Set.InjOn ze E) (v : E → ℂ) (ξ : E) :
    ‖v ξ‖ ≤ Real.sqrt 2 * gam v := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [← div_le_iff₀' h2]
  refine le_csInf (gset_ne hE v) ?_
  rintro _ ⟨R, c, z, hz, h, rfl⟩
  rw [div_le_iff₀' h2, h ξ, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (casz_KE (hz l) ξ) (norm_nonneg _)

theorem gam_bt {E : Finset ℝ} {κ : ℕ} {z : E → ℂ} (hz : z ∈ KE E) :
    gam (fun ξ => it κ * bt κ (z ξ)) ≤ 1 := by
  by_cases h : Even κ
  · have := gset_of (v := fun ξ => it κ * bt κ (z ξ)) (ι := Unit) (fun _ => 1) (fun _ => z) (fun _ => hz)
      fun ξ => by simp [it_bt_even h]
    simpa using gam_le this
  · have := gset_of (v := fun ξ => it κ * bt κ (z ξ)) (ι := Unit) (fun _ => 1)
      (fun _ ξ => conj (z ξ)) (fun _ => conj_KE hz) fun ξ => by simp [it_bt_odd h]
    simpa using gam_le this

/-- Biểu diễn gần tối ưu theo `b_τ`. -/
theorem gam_rep {E : Finset ℝ} (hE : Set.InjOn ze E) (κ : ℕ) (v : E → ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ (R : ℕ) (c : Fin R → ℂ) (z : Fin R → E → ℂ), (∀ l, z l ∈ KE E) ∧
      (∀ ξ, v ξ = ∑ l, c l * (it κ * bt κ (z l ξ))) ∧ ∑ l, ‖c l‖ ≤ gam v + η := by
  obtain ⟨_, ⟨R, c, z, hz, h, rfl⟩, h1⟩ :=
    exists_lt_of_csInf_lt (gset_ne hE v) (lt_add_of_pos_right (gam v) hη)
  by_cases hκ : Even κ
  · exact ⟨R, c, z, hz, fun ξ => by simp only [it_bt_even hκ]; exact h ξ, h1.le⟩
  · exact ⟨R, c, fun l ξ => conj (z l ξ), fun l => conj_KE (hz l), fun ξ => by
      simp only [it_bt_odd hκ, Complex.conj_conj]; exact h ξ, h1.le⟩

/-- Phiếm hàm đối ngẫu (Hahn–Banach). -/
theorem gam_dual {E : Finset ℝ} (hE : Set.InjOn ze E) (v : E → ℂ) :
    ∃ l : (E → ℂ) →L[ℂ] ℂ, (∀ y, ‖l y‖ ≤ gam y) ∧ l v = (gam v : ℂ) := by
  by_cases hv : v = 0
  · refine ⟨0, fun y => by simpa using gam_nonneg y, ?_⟩
    have : gam v = 0 := by rw [hv]; exact map_zero (gamS hE)
    rw [this]; simp
  let f : Module.Dual ℂ (Submodule.span ℂ {v}) :=
    (gam v : ℂ) • (LinearEquiv.toSpanNonzeroSingleton ℂ (E → ℂ) v hv).symm.toLinearMap
  have hf : ∀ a : ℂ, ∀ h : a • v ∈ Submodule.span ℂ {v}, f ⟨a • v, h⟩ = gam v * a := by
    intro a h
    have : (LinearEquiv.toSpanNonzeroSingleton ℂ (E → ℂ) v hv).symm ⟨a • v, h⟩ = a := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    show (gam v : ℂ) • (LinearEquiv.toSpanNonzeroSingleton ℂ (E → ℂ) v hv).symm ⟨a • v, h⟩ = _
    rw [this, smul_eq_mul]
  obtain ⟨g, hg1, hg2⟩ := Module.Dual.exists_extension_of_le_seminorm (Submodule.span ℂ {v}) f
    (p := gamS hE) (by
      rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gam_nonneg _)]
      show _ ≤ gamS hE (a • v)
      rw [map_smul_eq_mul, gamS_apply, mul_comm])
  refine ⟨LinearMap.toContinuousLinearMap g, hg2, ?_⟩
  have h1 := hg1 ⟨(1:ℂ) • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩
  rw [hf, mul_one] at h1
  simpa using h1

theorem gam_sup {E : Finset ℝ} (hE : Set.InjOn ze E) :
    ∃ K, 0 < K ∧ ∀ (y : E → ℂ) (η : ℝ), 0 ≤ η → (∀ ξ, ‖y ξ‖ ≤ η) → gam y ≤ K * η := by
  classical
  refine ⟨1 + ∑ ξ : E, gam (Pi.single ξ (1:ℂ)), by
    have : 0 ≤ ∑ ξ : E, gam (Pi.single ξ (1:ℂ)) := Finset.sum_nonneg fun _ _ => gam_nonneg _
    linarith, fun y η hη hy => ?_⟩
  have e : y = ∑ ξ : E, y ξ • (Pi.single ξ (1:ℂ) : E → ℂ) := by
    funext ζ
    rw [Finset.sum_apply, Finset.sum_eq_single ζ (fun ξ _ h => by simp [Pi.single_eq_of_ne (Ne.symm h)])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have h1 : gam y ≤ ∑ ξ : E, ‖y ξ‖ * gam (Pi.single ξ (1:ℂ)) := by
    conv_lhs => rw [e]
    have : ∀ T : Finset E, gam (∑ ξ ∈ T, y ξ • (Pi.single ξ (1:ℂ) : E → ℂ)) ≤
        ∑ ξ ∈ T, ‖y ξ‖ * gam (Pi.single ξ (1:ℂ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact (map_zero (gamS hE)).le
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (gam_add hE _ _).trans (add_le_add (gam_smul_le hE _ _) ih)
    exact this _
  refine h1.trans ?_
  calc _ ≤ ∑ ξ : E, η * gam (Pi.single ξ (1:ℂ)) :=
        Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right (hy ξ) (gam_nonneg _)
    _ = η * ∑ ξ : E, gam (Pi.single ξ (1:ℂ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hη

/-! ### Chuỗi phần dư -/

theorem hs_congr {f g : ℤ → ℂ} {a : ℂ} (h : ∀ n, f n = g n) : HasSum f a ↔ HasSum g a := by
  rw [funext h]

theorem gr_le_ws {k : ℕ} (hk : ∀ j < k, (j:ℝ) ≤ s) (n : ℤ) {y : ℝ} (hy : |y| ≤ 1) :
    ‖gr k (n * y)‖ ≤ (1 + k) * ws s n := by
  have h1 : 1 ≤ ws s n := (ws_isW hs.out).one_le n
  unfold gr
  refine (norm_sub_le _ _).trans ?_
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, add_mul, one_mul]
  refine add_le_add h1 ((norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ws s n) fun j hj => ?_).trans
    (le_of_eq (by rw [Finset.card_range, nsmul_eq_mul]))))
  rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_natCast,
    Real.norm_eq_abs, abs_mul]
  have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
  refine (div_le_self (by positivity) hf).trans ?_
  refine le_trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg _) hy) j) ?_
  exact pow_le_ws (hk j (Finset.mem_range.1 hj)) n

theorem rem_series (U : As s) {k : ℕ} (hk : ∀ j < k, (j:ℝ) ≤ s) (ξ y : ℝ) :
    HasSum (fun n : ℤ => U n * ze ξ ^ n * gr k (n * y))
      (fs (ξ + y) U - ∑ j ∈ Finset.range k, Dj j U ξ * ((y:ℂ) ^ j / (j.factorial : ℂ))) := by
  have h1 : HasSum (fun n : ℤ => U n * ze (ξ + y) ^ n) (fs (ξ + y) U) :=
    (Summable.of_norm_bounded (summ_abs U) fun n => by rw [norm_mul, ze_norm, mul_one]).hasSum
  have h2 : HasSum (fun n : ℤ => ∑ j ∈ Finset.range k,
      U n * ((n : ℂ) * Complex.I) ^ j * ze ξ ^ n * ((y:ℂ) ^ j / (j.factorial : ℂ)))
      (∑ j ∈ Finset.range k, Dj j U ξ * ((y:ℂ) ^ j / (j.factorial : ℂ))) :=
    hasSum_sum fun j hj => ((Dj_summ (hk j (Finset.mem_range.1 hj)) U ξ).hasSum).mul_right _
  refine (h1.sub h2).congr_fun ?_ |> fun h => h
  intro n
  unfold gr
  rw [ze_add, mul_zpow, ze_zpow y, mul_sub, Finset.mul_sum]
  congr 1
  · rw [show Complex.I * ((n * y : ℝ) : ℂ) = (n:ℂ) * Complex.I * y by push_cast; ring]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Complex.I * ((n * y : ℝ) : ℂ) = ((n:ℂ) * Complex.I) * y by push_cast; ring, mul_pow _ (y:ℂ)]
    ring

/-- Dạng theo `u`, `U = Hu`. -/
theorem rem_series_u (u : As s) {k : ℕ} (hk : ∀ j < k, (j:ℝ) ≤ s) (ξ : ℝ) {y : ℝ} (hy : |y| ≤ 1)
    (hj : ∀ j < k, Dj j (J.symm u) ξ = 0) :
    HasSum (fun n : ℤ => u n * (β * ze ξ ^ n * gr k (n * y) + α * conj (ze ξ ^ n) * gr k (-(n * y))))
      (fs (ξ + y) (J.symm u)) := by
  have h := rem_series (J.symm u) hk ξ y
  rw [Finset.sum_eq_zero fun j hj' => by rw [hj j (Finset.mem_range.1 hj'), zero_mul], sub_zero] at h
  have hsm : Summable fun n : ℤ => u n * ze ξ ^ n * gr k (n * y) :=
    Summable.of_norm_bounded (u.summ.mul_left (1 + (k:ℝ))) fun n => by
      rw [norm_mul, norm_mul, ze_norm, mul_one]
      calc _ ≤ ‖u n‖ * ((1 + k) * ws s n) := mul_le_mul_of_nonneg_left (gr_le_ws hk n hy) (norm_nonneg _)
        _ = _ := by ring
  have hsm2 : Summable fun n : ℤ => u (-n) * ze ξ ^ n * gr k (n * y) :=
    Summable.of_norm_bounded ((R u).summ.mul_left (1 + (k:ℝ))) fun n => by
      rw [norm_mul, norm_mul, ze_norm, mul_one]
      calc _ ≤ ‖u (-n)‖ * ((1 + k) * ws s n) := mul_le_mul_of_nonneg_left (gr_le_ws hk n hy) (norm_nonneg _)
        _ = (1 + k) * (‖(R u) n‖ * ws s n) := by rw [S5Spec.R_apply]; ring
  have e1 : (fun n : ℤ => (J.symm u) n * ze ξ ^ n * gr k (n * y)) = fun n =>
      β * (u n * ze ξ ^ n * gr k (n * y)) + α * (u (-n) * ze ξ ^ n * gr k (n * y)) := by
    funext n
    show (β * u n + α * u (-n)) * _ * _ = _
    ring
  rw [e1] at h
  have h3 := h.unique ((hsm.hasSum.mul_left β).add (hsm2.hasSum.mul_left α))
  rw [h3]
  have h4 : HasSum (fun n : ℤ => u n * conj (ze ξ ^ n) * gr k (-(n * y)))
      (∑' n : ℤ, u (-n) * ze ξ ^ n * gr k (n * y)) := by
    have := (Equiv.neg ℤ).hasSum_iff.2 hsm2.hasSum
    refine (hs_congr fun n => ?_).1 this
    show u (- -n) * ze ξ ^ (-n) * gr k ((-n : ℤ) * y) = _
    rw [neg_neg, ze_neg_zpow]; congr 2; push_cast; ring
  refine (hs_congr fun n => ?_).1 ((hsm.hasSum.mul_left β).add (h4.mul_left α))
  ring

/-- Nửa tổng/nửa hiệu. -/
theorem half_series (κ : ℕ) (u : As s) {k : ℕ} (hk : ∀ j < k, (j:ℝ) ≤ s) (ξ : ℝ) {y : ℝ} (hy : |y| ≤ 1)
    (hj : ∀ j < k, Dj j (J.symm u) ξ = 0) :
    HasSum (fun n : ℤ => u n * bt κ (ze ξ ^ n) * gp κ k (n * y))
      ((fs (ξ + y) (J.symm u) + (-1) ^ κ * fs (ξ - y) (J.symm u)) / 2) := by
  have h1 := rem_series_u u hk ξ hy hj
  have h2 := rem_series_u u hk ξ (y := -y) (by rwa [abs_neg]) hj
  rw [← sub_eq_add_neg] at h2
  refine (hs_congr fun n => ?_).1 ((h1.add (h2.mul_left ((-1) ^ κ))).div_const 2)
  rw [show (n:ℝ) * -y = -(n * y) by ring, neg_neg]
  linear_combination (u n / 2) * bt_gp κ k (ze ξ ^ n) (n * y)

theorem gp_neg (κ k : ℕ) (w : ℝ) : gp κ k (-w) = (-1) ^ κ * gp κ k w := by
  have h : ((-1:ℂ) ^ κ) * (-1) ^ κ = 1 := by rw [← mul_pow]; simp
  unfold gp; rw [neg_neg]; linear_combination -(gr k (-w) / 2) * h

theorem gp_le_ws (κ : ℕ) {k : ℕ} (hk : ∀ j < k, (j:ℝ) ≤ s) (n : ℤ) {y : ℝ} (hy : |y| ≤ 1) :
    ‖gp κ k (n * y)‖ ≤ (1 + k) * ws s n := by
  have h1 := gr_le_ws hk n hy
  have h2 := gr_le_ws hk n (y := -y) (by rwa [abs_neg])
  rw [mul_neg] at h2
  unfold gp
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; linarith

theorem lt_nu {j : ℕ} (h : j < ⌈s⌉₊) : (j:ℝ) ≤ s := (Nat.lt_ceil.1 h).le

/-- Cắt chuỗi thành tổng hữu hạn các `K_λ`. -/
theorem series_fin {κ : ℕ} (hν : 0 < ⌈s⌉₊) (u : As s) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (a : ℤ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (D : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (a' : Fin N → ℂ) (l : Fin N → ℝ), (∀ j, 0 < l j) ∧
      ∑ j, ‖a' j‖ ≤ ‖D‖ * ε ^ s * ‖u‖ ∧ ∀ x, |x| ≤ 1 / 2 →
      ‖∑ j, a' j * (Kf s κ (l j) x : ℂ) -
        D * ∑' n : ℤ, u n * a n * (it κ)⁻¹ * gp κ ⌈s⌉₊ (n * (ε * x))‖ ≤ η := by
  classical
  set ν := ⌈s⌉₊
  have hs0 := hs.out
  set C := ‖D‖ * (1 + ν) + 1
  have hC : 0 < C := by positivity
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 u.summ.hasSum (η / C) (by positivity))
  have hT1 := hT (insert 0 T) (Finset.subset_insert _ _)
  set T0 := insert (0:ℤ) T
  have hw0 : ∀ n : ℤ, 0 ≤ ‖u n‖ * ws s n := fun n => mul_nonneg (norm_nonneg _) ((ws_isW hs0).nn n)
  have htail : ∑' n : ℤ, ‖u n‖ * ws s n - ∑ n ∈ T0, ‖u n‖ * ws s n ≤ η / C := by
    rw [Real.dist_eq, abs_sub_comm] at hT1
    exact (le_abs_self _).trans hT1.le
  let g : ℤ → ℂ := fun n => if n < 0 then (-1) ^ κ else 1
  have hg : ∀ n, ‖g n‖ = 1 := fun n => by simp only [g]; split_ifs <;> simp
  let l : {n // n ∈ T.erase 0} → ℝ := fun n => ε * |(n.1:ℝ)|
  let a' : {n // n ∈ T.erase 0} → ℂ := fun n => D * (u n.1 * a n.1) * g n.1 * ((l n ^ s : ℝ) : ℂ)
  have hl : ∀ n, 0 < l n := fun n => by
    have : (n.1:ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_erase.1 n.2).1
    have := abs_pos.2 this
    positivity
  let e := (Fintype.equivFin {n // n ∈ T.erase 0}).symm
  refine ⟨_, a' ∘ e, l ∘ e, fun j => hl _, ?_, fun x hx => ?_⟩
  · rw [show ∑ j, ‖(a' ∘ e) j‖ = ∑ n, ‖a' n‖ from e.sum_comp fun n => ‖a' n‖]
    have h1 : ∀ n, ‖a' n‖ ≤ ‖D‖ * ε ^ s * (‖u n.1‖ * ws s n.1) := fun n => by
      simp only [a']
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hg, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hl n).le _)]
      have h2 : l n ^ s ≤ ε ^ s * ws s n.1 := by
        simp only [l]; rw [Real.mul_rpow hε.le (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hs0)
          (Real.rpow_nonneg hε.le _)
      calc _ ≤ ‖D‖ * (‖u n.1‖ * 1) * (ε ^ s * ws s n.1) := by gcongr; exact ha _
        _ = _ := by ring
    refine (Finset.sum_le_sum fun n _ => h1 n).trans ?_
    rw [← Finset.mul_sum, Finset.sum_coe_sort (T.erase 0) fun n => ‖u n‖ * ws s n]
    exact mul_le_mul_of_nonneg_left (u.summ.sum_le_tsum _ fun n _ => hw0 n)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hε.le _))
  · rw [show ∑ j, (a' ∘ e) j * (Kf s κ ((l ∘ e) j) x : ℂ) = ∑ n, a' n * (Kf s κ (l n) x : ℂ) from
      e.sum_comp fun n => a' n * (Kf s κ (l n) x : ℂ)]
    have hy : |ε * x| ≤ 1 := by rw [abs_mul, abs_of_pos hε]; nlinarith [abs_nonneg x]
    have hterm : ∀ n : ℤ, ‖u n * a n * (it κ)⁻¹ * gp κ ν (n * (ε * x))‖ ≤
        (1 + ν) * (‖u n‖ * ws s n) := fun n => by
      rw [norm_mul, norm_mul, norm_mul, norm_inv, it_norm, inv_one, mul_one]
      calc _ ≤ ‖u n‖ * 1 * ((1 + ν) * ws s n) := by
            gcongr
            · exact ha n
            · exact gp_le_ws κ (fun j hj => lt_nu hj) n hy
        _ = _ := by ring
    have hsm : Summable fun n : ℤ => u n * a n * (it κ)⁻¹ * gp κ ν (n * (ε * x)) :=
      Summable.of_norm_bounded (u.summ.mul_left _) hterm
    have e1 : ∑ n, a' n * (Kf s κ (l n) x : ℂ) =
        D * ∑ n ∈ T0, u n * a n * (it κ)⁻¹ * gp κ ν (n * (ε * x)) := by
      have h0 : T0 = insert 0 (T.erase 0) := by
        ext n; simp only [T0, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [h0, Finset.sum_insert (Finset.notMem_erase _ _)]
      have hz : gp κ ν (((0:ℤ):ℝ) * (ε * x)) = 0 := by
        rw [Int.cast_zero, zero_mul]; unfold gp; rw [neg_zero, gr_at_zero hν]; simp
      rw [hz, mul_zero, zero_add, Finset.mul_sum, ← Finset.sum_coe_sort (T.erase 0)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have h3 : (Kf s κ (l n) x : ℂ) = (it κ)⁻¹ * (((l n ^ (-s) : ℝ) : ℂ) * gp κ ν (l n * x)) := by
        rw [← it_Kf, inv_mul_cancel_left₀ (it_ne κ)]
      have h4 : ((l n ^ s : ℝ) : ℂ) * ((l n ^ (-s) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (hl n), add_neg_cancel, Real.rpow_zero,
          Complex.ofReal_one]
      have h5 : g n.1 * gp κ ν (l n * x) = gp κ ν (n.1 * (ε * x)) := by
        simp only [g, l]
        split_ifs with hn
        · have : (n.1:ℝ) < 0 := by exact_mod_cast hn
          rw [abs_of_neg this, ← gp_neg]; congr 1; ring
        · have : (0:ℝ) ≤ n.1 := by exact_mod_cast not_lt.1 hn
          rw [abs_of_nonneg this, one_mul]; congr 1; ring
      simp only [a']
      rw [h3, ← h5]
      linear_combination (D * (u n.1 * a n.1) * g n.1 * (it κ)⁻¹ * gp κ ν (l n * x)) * h4
    rw [e1, ← mul_sub, norm_mul]
    have h6 : ‖∑ n ∈ T0, u n * a n * (it κ)⁻¹ * gp κ ν (n * (ε * x)) -
        ∑' n : ℤ, u n * a n * (it κ)⁻¹ * gp κ ν (n * (ε * x))‖ ≤ (1 + ν) * (η / C) := by
      rw [norm_sub_rev, ← hsm.sum_add_tsum_compl (s := T0), add_sub_cancel_left]
      have hb : Summable fun n : ((T0 : Set ℤ)ᶜ : Set ℤ) => (1 + (ν:ℝ)) * (‖u n‖ * ws s n) :=
        (u.summ.mul_left _).subtype _
      refine (tsum_of_norm_bounded hb.hasSum fun n => hterm n).trans ?_
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := u.summ.sum_add_tsum_compl (s := T0)
      linarith
    calc _ ≤ ‖D‖ * ((1 + ν) * (η / C)) := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = (C - 1) * (η / C) := by simp only [C]; ring
      _ ≤ C * (η / C) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = η := by field_simp

/-- Tập trong (jet:scalar) khác rỗng: `β_{s,κ} < ∞`. -/
theorem beta_ne {κ : ℕ} (hν : 0 < ⌈s⌉₊) (hsκ : s < κ) : {r | 0 < r ∧ InB s κ r (pk κ)}.Nonempty := by
  set X : As s := ej s 1 0 κ
  set D : ℂ := ((κ.factorial : ℝ) : ℂ)⁻¹
  refine ⟨‖D‖ * ‖X‖ + 1, by positivity, fun η hη => ?_⟩
  obtain ⟨N, a', l, h1, h2, h3⟩ := series_fin (κ := κ) hν X one_pos le_rfl (fun _ => it κ)
    (fun _ => (it_norm κ).le) D hη
  refine ⟨N, a', l, h1, ?_, fun x hx => ?_⟩
  · rw [Real.one_rpow, mul_one] at h2; linarith
  · have hjet : ∀ j < ⌈s⌉₊, Dj j X 0 = 0 := fun j hj => by
      have hjs := lt_nu hj
      rw [← iter_fs hjs, ej_iter one_pos le_rfl, if_neg]
      rintro rfl; exact absurd hsκ (not_lt.2 hjs)
    have hr : ∀ y : ℝ, |y| ≤ 1 / 2 → HasSum (fun n : ℤ => X n * gr ⌈s⌉₊ (n * y)) ((y:ℂ) ^ κ) := by
      intro y hy
      have h := rem_series X (fun j hj => lt_nu hj) 0 y
      rw [Finset.sum_eq_zero fun j hj => by rw [hjet j (Finset.mem_range.1 hj), zero_mul], sub_zero,
        ej_near one_pos le_rfl 0 κ (by rw [zero_add, sub_zero]; exact hy)] at h
      have h0 : ze 0 = 1 := by simp [ze]
      simpa [h0] using h
    have h4 := ((hr x hx).add ((hr (-x) (by rwa [abs_neg])).mul_left ((-1) ^ κ))).div_const 2
    have h5 : ∑' n : ℤ, X n * it κ * (it κ)⁻¹ * gp κ ⌈s⌉₊ (n * (1 * x)) = (x:ℂ) ^ κ := by
      have e : (fun n : ℤ => X n * it κ * (it κ)⁻¹ * gp κ ⌈s⌉₊ (n * (1 * x))) = fun n : ℤ =>
          (X n * gr ⌈s⌉₊ (n * x) + (-1) ^ κ * (X n * gr ⌈s⌉₊ (n * -x))) / 2 := by
        funext n
        rw [mul_inv_cancel_right₀ (it_ne κ), one_mul]; unfold gp; rw [mul_neg]; ring
      rw [e, h4.tsum_eq]
      have h : ((-1:ℂ) ^ κ) * (-1) ^ κ = 1 := by rw [← mul_pow]; simp
      rw [Complex.ofReal_neg, neg_pow (x:ℂ)]
      linear_combination ((x:ℂ) ^ κ / 2) * h
    have h6 := h3 x hx
    rw [h5] at h6
    have h7 : pk κ x = D * (x:ℂ) ^ κ := by
      unfold pk; simp only [D]; push_cast; rw [div_eq_inv_mul]
    rwa [h7]

theorem beta_nonneg (κ : ℕ) : 0 ≤ beta s κ := Real.sInf_nonneg fun r hr => hr.1.le

theorem beta_le {κ : ℕ} {r : ℝ} (hr : 0 < r) (h : InB s κ r (pk κ)) : beta s κ ≤ r :=
  csInf_le ⟨0, fun r hr => hr.1.le⟩ ⟨hr, h⟩

theorem gr_pow (k : ℕ) (w : ℝ) : ‖gr k w‖ ≤ (3 + k) * |w| ^ k := by
  have h0 := abs_nonneg w
  rcases le_total |w| 1 with h | h
  · refine (gr_norm k w).trans ?_
    have h2 : Real.exp |w| ≤ 3 := (Real.exp_le_exp.2 h).trans
      (by have := Real.exp_one_lt_d9; linarith)
    calc _ ≤ |w| ^ k * 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  · have h1 : 1 ≤ |w| ^ k := one_le_pow₀ h
    unfold gr
    refine (norm_sub_le _ _).trans ?_
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖∑ j ∈ Finset.range k, ((w:ℂ) * Complex.I) ^ j / (j.factorial : ℂ)‖ ≤ k * |w| ^ k := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (|w| ^ k) fun j hj => ?_).trans
        (le_of_eq (by rw [Finset.card_range, nsmul_eq_mul])))
      rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_natCast, Real.norm_eq_abs]
      have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
      exact (div_le_self (by positivity) hf).trans
        (pow_le_pow_right₀ h (Finset.mem_range.1 hj).le)
    nlinarith

/-- Vì `G` liên tục, `G = 0` cả ở hai đầu mút. -/
theorem OnZ.closed {E : Finset ℝ} {ε : ℝ} (hε : 0 < ε) {G : As s} (h : OnZ E ε G) {ξ : ℝ} (hξ : ξ ∈ E)
    {y : ℝ} (hy : |y| ≤ ε / 2) : fs (ξ + y) G = 0 := by
  have hc : Continuous fun t : ℝ => fs t G := by
    have := Dj_cont (s := s) (j := 0) (by simpa using hs.out) G
    rwa [funext (Dj_zero G)] at this
  have hcl : IsClosed {y : ℝ | fs (ξ + y) G = 0} :=
    isClosed_eq (hc.comp (continuous_const.add continuous_id)) continuous_const
  have h1 : closure (Set.Ioo (-(ε / 2)) (ε / 2)) ⊆ {y : ℝ | fs (ξ + y) G = 0} :=
    closure_minimal (fun y hy => h ξ hξ y (abs_lt.2 hy)) hcl
  rw [closure_Ioo (by linarith)] at h1
  exact h1 (abs_le.1 hy)

theorem half_ev {κ : ℕ} (x : ℝ) : pk κ (-x) = (-1) ^ κ * pk κ x := by
  unfold pk; rw [neg_pow]; push_cast; ring

/-- Các hạt nhân bị chặn đều. -/
theorem Kf_le (κ : ℕ) (hν : 0 < ⌈s⌉₊) {l x : ℝ} (hl : 0 < l) (hx : |x| ≤ 1 / 2) :
    |Kf s κ l x| ≤ 3 + ⌈s⌉₊ := by
  set ν := ⌈s⌉₊ with hνd
  have hs0 := hs.out
  have hxl : |l * x| ≤ l := by rw [abs_mul, abs_of_pos hl]; nlinarith
  have key : ∀ w : ℝ, |w| ≤ l → ‖gr ν w‖ ≤ (3 + ν) * l ^ s := by
    intro w hw
    rcases le_total l 1 with h | h
    · refine (gr_norm ν w).trans ?_
      have h1 : |w| ^ ν ≤ l ^ s := by
        calc |w| ^ ν ≤ l ^ ν := pow_le_pow_left₀ (abs_nonneg _) hw _
          _ = l ^ (ν:ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ l ^ s := Real.rpow_le_rpow_of_exponent_ge hl h (Nat.le_ceil _)
      have h2 : Real.exp |w| ≤ 3 := (Real.exp_le_exp.2 (hw.trans h)).trans
        (by have := Real.exp_one_lt_d9; linarith)
      calc _ ≤ l ^ s * 3 := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) ν]) (by positivity)
    · have h1 : 1 ≤ l ^ s := Real.one_le_rpow h hs0
      unfold gr
      refine (norm_sub_le _ _).trans ?_
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖∑ j ∈ Finset.range ν, ((w:ℂ) * Complex.I) ^ j / (j.factorial : ℂ)‖ ≤ ν * l ^ s := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (l ^ s) fun j hj => ?_).trans
          (le_of_eq (by rw [Finset.card_range, nsmul_eq_mul])))
        rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_natCast, Real.norm_eq_abs]
        have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
        refine (div_le_self (by positivity) hf).trans ?_
        calc |w| ^ j ≤ l ^ j := pow_le_pow_left₀ (abs_nonneg _) hw _
          _ = l ^ (j:ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ l ^ s := Real.rpow_le_rpow_of_exponent_le h (lt_nu (Finset.mem_range.1 hj))
      nlinarith
  have h1 : ‖gp κ ν (l * x)‖ ≤ (3 + ν) * l ^ s := by
    unfold gp
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have := key _ hxl
    have := key (-(l * x)) (by rwa [abs_neg])
    linarith
  have h2 : ‖it κ * (Kf s κ l x : ℂ)‖ = |Kf s κ l x| := by
    rw [norm_mul, it_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← h2, it_Kf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hl.le _)]
  calc _ ≤ l ^ (-s) * ((3 + ν) * l ^ s) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hl.le _)
    _ = (3 + ν) * (l ^ (-s) * l ^ s) := by ring
    _ = _ := by rw [← Real.rpow_add hl, neg_add_cancel, Real.rpow_zero, mul_one]

/-- `β_{s,κ} > 0`. -/
theorem beta_pos {κ : ℕ} (hν : 0 < ⌈s⌉₊) (hsκ : s < κ) : 0 < beta s κ := by
  have hp : 0 < (1 / 2 : ℝ) ^ κ / (κ.factorial : ℝ) := by positivity
  refine lt_of_lt_of_le (show 0 < (1 / 2 : ℝ) ^ κ / (κ.factorial : ℝ) / (2 * (3 + ⌈s⌉₊)) by positivity)
    (le_csInf (beta_ne hν hsκ) ?_)
  rintro r ⟨hr, h⟩
  obtain ⟨N, a, l, h1, h2, h3⟩ := h _ (half_pos hp)
  have hx : |(1 / 2 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos (by norm_num)]
  have h4 := h3 (1 / 2) hx
  have h5 : ‖∑ j, a j * (Kf s κ (l j) (1 / 2) : ℂ)‖ ≤ r * (3 + ⌈s⌉₊) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j, ‖a j‖ * (3 + ⌈s⌉₊) := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (Kf_le κ hν (h1 j) hx) (norm_nonneg _)
      _ = (∑ j, ‖a j‖) * (3 + ⌈s⌉₊) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  have h6 : ‖pk κ (1 / 2)‖ = (1 / 2 : ℝ) ^ κ / (κ.factorial : ℝ) := by
    unfold pk; rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  have h7 := norm_sub_norm_le (pk κ (1 / 2)) (∑ j, a j * (Kf s κ (l j) (1 / 2) : ℂ))
  rw [norm_sub_rev, h6] at h7
  rw [div_le_iff₀ (by positivity)]
  linarith

end AS

#print axioms AS.gam_dual
#print axioms AS.beta_ne
#print axioms AS.beta_pos
