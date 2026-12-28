import KQ6_3b_BoTro_hang_so

/-!
# Bổ trợ cho Định lý 6.4, 6.5: chọn tần số (jet:phase) và cận trên chung

`upper_core`: nếu `p ∈ rB` và `v = Σ c_l b_τ(θ_l)`, `θ_l ∈ K_E`, `Σ|c_l| ≤ g` thì
`limsup ε^{s-κ} d_ε ≤ r g`.
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology MeasureTheory

variable {s : ℝ} [hs : Fact (0 ≤ s)]

/-! ### (jet:phase) -/

/-- `K_E`, viết theo `(e^{iθ_ξ})_ξ`. -/
def KE (E : Finset ℝ) : Set (E → ℂ) := closure (Set.range fun n : ℤ => fun ξ : E => ze ξ ^ n)

theorem KE_compact (E : Finset ℝ) : IsCompact (KE E) := by
  refine (isCompact_closedBall (0 : E → ℂ) 1).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ Metric.isClosed_closedBall)
  rintro _ ⟨n, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun ξ => (ze_norm _ _).le

theorem phase {E : Finset ℝ} {z : E → ℂ} (hz : z ∈ KE E) (l : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ n : ℤ, |ε * n - l| < η ∧ ‖(fun ξ : E => ze ξ ^ n) - z‖ < η := by
  let u : ℤ → E → ℂ := fun n ξ => ze ξ ^ n
  let U : ℤ → Set (E → ℂ) := fun k => {g | ‖u k * g - z‖ < η}
  have hU : ∀ k, IsOpen (U k) := fun k =>
    isOpen_lt ((continuous_const.mul continuous_id).sub continuous_const).norm continuous_const
  have hcov : KE E ⊆ ⋃ k, U k := by
    intro g hg
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.1 hg (η / 2) (half_pos hη)
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 hz (η / 2) (half_pos hη)
    refine Set.mem_iUnion.2 ⟨i - j, ?_⟩
    show ‖u (i - j) * g - z‖ < η
    rw [dist_eq_norm] at hi hj
    rw [pi_norm_lt_iff hη]
    intro ξ
    have h1 := (pi_norm_lt_iff (half_pos hη)).1 hj ξ
    have h2 := (pi_norm_lt_iff (half_pos hη)).1 hi ξ
    simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2 ⊢
    have e : u (i - j) ξ * g ξ - z ξ = u (i - j) ξ * (g ξ - ze ξ ^ j) - (z ξ - ze ξ ^ i) := by
      have : ze (ξ:ℝ) ^ (i - j) * ze (ξ:ℝ) ^ j = ze (ξ:ℝ) ^ i := by
        rw [← zpow_add₀ (ze_ne _)]; congr 1; ring
      simp only [u]; linear_combination this
    rw [e]
    calc _ ≤ ‖u (i - j) ξ * (g ξ - ze ξ ^ j)‖ + ‖z ξ - ze ξ ^ i‖ := norm_sub_le _ _
      _ = ‖g ξ - ze ξ ^ j‖ + ‖z ξ - ze ξ ^ i‖ := by
          rw [norm_mul]; simp only [u]; rw [ze_norm, one_mul]
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  obtain ⟨T, hT⟩ := (KE_compact E).elim_finite_subcover U hU hcov
  set M : ℝ := ∑ k ∈ T, |(k:ℝ)|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  filter_upwards [Ioo_mem_nhdsGT (show 0 < η / (1 + M) by positivity)] with ε hε
  have hε0 := hε.1
  have hε1 : ε * (1 + M) < η := (lt_div_iff₀ (by positivity)).1 hε.2
  set N := ⌊l / ε⌋
  have hN1 : ε * N ≤ l := by
    have := Int.floor_le (l / ε); rw [le_div_iff₀ hε0] at this; linarith
  have hN2 : l < ε * N + ε := by
    have := Int.lt_floor_add_one (l / ε); rw [div_lt_iff₀ hε0] at this; linarith
  obtain ⟨k, hk, hkU⟩ := Set.mem_iUnion₂.1 (hT (subset_closure ⟨N, rfl⟩))
  have hkM : |(k:ℝ)| ≤ M := Finset.single_le_sum (f := fun k : ℤ => |(k:ℝ)|)
    (fun _ _ => abs_nonneg _) hk
  refine ⟨k + N, ?_, ?_⟩
  · have h1 := abs_le.1 (hkM)
    have h2 : ε * k ≤ ε * M := mul_le_mul_of_nonneg_left h1.2 hε0.le
    have h3 : ε * (-M) ≤ ε * k := mul_le_mul_of_nonneg_left h1.1 hε0.le
    push_cast
    rw [abs_lt]; constructor <;> nlinarith
  · have e : (fun ξ : E => ze ξ ^ (k + N)) = u k * fun ξ : E => ze ξ ^ N := by
      funext ξ; exact zpow_add₀ (ze_ne _) _ _
    rw [e]; exact hkU

theorem phase_fun {E : Finset ℝ} {z : E → ℂ} (hz : z ∈ KE E) (l : ℝ) :
    ∃ n : ℝ → ℤ, Tendsto (fun ε => ε * n ε) (𝓝[>] 0) (𝓝 l) ∧
      ∀ ξ : E, Tendsto (fun ε => ze ξ ^ n ε) (𝓝[>] 0) (𝓝 (z ξ)) := by
  let Φ : ℝ → ℤ → ℝ := fun ε n => max |ε * n - l| ‖(fun ξ : E => ze ξ ^ n) - z‖
  have hΦ : ∀ ε, BddBelow (Set.range (Φ ε)) := fun ε =>
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (abs_nonneg _).trans (le_max_left _ _)⟩
  have h : ∀ ε : ℝ, ∃ n : ℤ, 0 < ε → Φ ε n < (⨅ n, Φ ε n) + ε := fun ε => by
    by_cases hε : 0 < ε
    · obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ n, Φ ε n) hε)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hε⟩
  choose n hn using h
  have key : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), Φ ε (n ε) < η := fun η hη => by
    filter_upwards [phase hz l (half_pos hη), Ioo_mem_nhdsGT (half_pos hη)] with ε h1 h2
    obtain ⟨k, hk1, hk2⟩ := h1
    have := ciInf_le (hΦ ε) k
    have h3 : Φ ε k < η / 2 := max_lt hk1 hk2
    have h4 := hn ε h2.1
    linarith [h2.2]
  refine ⟨n, Metric.tendsto_nhds.2 fun η hη => ?_, fun ξ => Metric.tendsto_nhds.2 fun η hη => ?_⟩
  · filter_upwards [key η hη] with ε h
    rw [Real.dist_eq]; exact (le_max_left _ _).trans_lt h
  · filter_upwards [key η hη] with ε h
    rw [dist_eq_norm]
    exact (norm_le_pi_norm ((fun ξ : E => ze ξ ^ n ε) - z) ξ).trans_lt ((le_max_right _ _).trans_lt h)

/-! ### Hội tụ đều cùng mọi đạo hàm trên `[-1,1]` -/

structure UC (V : ℝ → ℝ → ℂ) (V0 : ℝ → ℂ) : Prop where
  sm : ∀ ε, ContDiff ℝ (⊤ : ℕ∞) (V ε)
  sm0 : ContDiff ℝ (⊤ : ℕ∞) V0
  tu : ∀ i, TendstoUniformlyOn (fun ε => iteratedDeriv i (V ε)) (iteratedDeriv i V0) (𝓝[>] 0)
    (Set.Icc (-1) 1)

theorem UC.add {V W : ℝ → ℝ → ℂ} {V0 W0 : ℝ → ℂ} (h : UC V V0) (k : UC W W0) :
    UC (fun ε x => V ε x + W ε x) (fun x => V0 x + W0 x) where
  sm ε := (h.sm ε).add (k.sm ε)
  sm0 := h.sm0.add k.sm0
  tu i := by
    have := (h.tu i).add (k.tu i)
    refine (this.congr_right (g := iteratedDeriv i fun x => V0 x + W0 x) fun x _ => ?_).congr
      (Eventually.of_forall fun ε x _ => ?_)
    · exact (iteratedDeriv_fun_add (smn h.sm0 i).contDiffAt (smn k.sm0 i).contDiffAt).symm
    · exact (iteratedDeriv_fun_add (smn (h.sm ε) i).contDiffAt (smn (k.sm ε) i).contDiffAt).symm

theorem UC.sub {V W : ℝ → ℝ → ℂ} {V0 W0 : ℝ → ℂ} (h : UC V V0) (k : UC W W0) :
    UC (fun ε x => V ε x - W ε x) (fun x => V0 x - W0 x) where
  sm ε := (h.sm ε).sub (k.sm ε)
  sm0 := h.sm0.sub k.sm0
  tu i := by
    have := (h.tu i).sub (k.tu i)
    refine (this.congr_right (g := iteratedDeriv i fun x => V0 x - W0 x) fun x _ => ?_).congr
      (Eventually.of_forall fun ε x _ => ?_)
    · exact (iteratedDeriv_fun_sub (smn h.sm0 i).contDiffAt (smn k.sm0 i).contDiffAt).symm
    · exact (iteratedDeriv_fun_sub (smn (h.sm ε) i).contDiffAt (smn (k.sm ε) i).contDiffAt).symm

theorem UC.zero : UC (fun _ _ => 0) (fun _ => 0) where
  sm _ := contDiff_const
  sm0 := contDiff_const
  tu i := Metric.tendstoUniformlyOn_iff.2 fun η hη => Eventually.of_forall fun ε x _ => by
    rwa [dist_self]

theorem UC.sum {ι : Type*} (T : Finset ι) {V : ι → ℝ → ℝ → ℂ} {V0 : ι → ℝ → ℂ}
    (h : ∀ i ∈ T, UC (V i) (V0 i)) : UC (fun ε x => ∑ i ∈ T, V i ε x) (fun x => ∑ i ∈ T, V0 i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using UC.zero
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem UC.blk {c : ℝ → ℂ} {c0 : ℂ} {m : ℝ → ℝ} {m0 : ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 c0))
    (hm : Tendsto m (𝓝[>] 0) (𝓝 m0)) (k : ℕ) :
    UC (fun ε x => c ε * gr k (m ε * x)) (fun x => c0 * gr k (m0 * x)) where
  sm ε := contDiff_const.mul (gr_smooth k _)
  sm0 := contDiff_const.mul (gr_smooth k _)
  tu i := by
    let Ψ : ℂ × ℝ → ℝ → ℂ := fun q x => q.1 * ((q.2:ℂ) ^ i * Complex.I ^ i * gr (k - i) (q.2 * x))
    have hgc : Continuous (gr (k - i)) := (gr_contDiff (k - i) (n := 0)).continuous
    have hΨ : Continuous (Function.uncurry Ψ) := by
      show Continuous fun p : (ℂ × ℝ) × ℝ =>
        p.1.1 * ((p.1.2:ℂ) ^ i * Complex.I ^ i * gr (k - i) (p.1.2 * p.2))
      have h1 : Continuous fun p : (ℂ × ℝ) × ℝ => gr (k - i) (p.1.2 * p.2) :=
        hgc.comp (by fun_prop)
      have h2 : Continuous fun p : (ℂ × ℝ) × ℝ => ((p.1.2 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (by fun_prop)
      exact (continuous_fst.fst).mul (((h2.pow i).mul continuous_const).mul h1)
    have e : ∀ (c : ℂ) (m x : ℝ), iteratedDeriv i (fun x => c * gr k (m * x)) x = Ψ (c, m) x :=
      fun c m x => by rw [iteratedDeriv_const_mul_field, gr_iter_smul]
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨v, hv, H⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).mem_uniformity_of_prod
      (s := Set.univ) (q := (c0, m0)) hΨ.continuousOn (Set.mem_univ _) (Metric.dist_mem_uniformity hη)
    rw [nhdsWithin_univ] at hv
    filter_upwards [(hc.prodMk_nhds hm).eventually hv] with ε hε x hx
    rw [e, e, dist_comm]; exact H _ hε x hx

theorem gr_succ (k : ℕ) (w : ℝ) : gr k w = gr (k + 1) w + (Complex.I * w) ^ k / (k.factorial : ℂ) := by
  unfold gr; rw [Finset.sum_range_succ]; ring

theorem UC.top (κ : ℕ) (c : ℂ) (n : ℤ) :
    UC (fun ε x => (((ε⁻¹ : ℝ) : ℂ) ^ κ * c) * gr κ (n * ε * x))
      (fun x => (c * (Complex.I * n) ^ κ) * pk κ x) where
  sm ε := contDiff_const.mul (gr_smooth κ _)
  sm0 := contDiff_const.mul (pk_smooth κ)
  tu i := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    set K := ‖c‖ * |(n:ℝ)| ^ (κ + 1) * Real.exp 1
    have hK : 0 ≤ K := by positivity
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min (1 / (1 + |(n:ℝ)|)) (η / (1 + K)) by positivity)]
      with ε hε x hx
    have hε0 := hε.1
    have hε1 : ε * (1 + |(n:ℝ)|) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (hε.2.le.trans (min_le_left _ _))
    have hε2 : ε * (1 + K) < η := (lt_div_iff₀ (by positivity)).1 (hε.2.trans_le (min_le_right _ _))
    have hn1 : |(n:ℝ) * ε| ≤ 1 := by
      rw [abs_mul, abs_of_pos hε0]; nlinarith [abs_nonneg (n:ℝ)]
    have e : (fun x : ℝ => (((ε⁻¹ : ℝ) : ℂ) ^ κ * c) * gr κ (n * ε * x)) = fun x =>
        (((ε⁻¹ : ℝ) : ℂ) ^ κ * c) * gr (κ + 1) (n * ε * x) + (c * (Complex.I * n) ^ κ) * pk κ x := by
      funext x
      rw [gr_succ]
      have h1 : (((ε⁻¹ : ℝ) : ℂ) ^ κ) * (ε:ℂ) ^ κ = 1 := by
        rw [← mul_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ hε0.ne', Complex.ofReal_one, one_pow]
      unfold pk
      push_cast at h1 ⊢
      linear_combination (c * Complex.I ^ κ * n ^ κ * x ^ κ / (κ.factorial : ℂ)) * h1
    rw [e, iteratedDeriv_fun_add
      (smn (contDiff_const.mul (gr_smooth (κ + 1) (n * ε))) i).contDiffAt
      (smn (contDiff_const.mul (pk_smooth κ)) i).contDiffAt, dist_comm, dist_eq_norm,
      add_sub_cancel_right, iteratedDeriv_const_mul_field, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hε0).le]
    have h2 := gr_scaled (κ := κ + 1) (L := 0) (R := 1) le_rfl hn1 (j := i) (abs_le.2 hx)
    rw [one_pow, one_mul] at h2
    calc _ ≤ ε⁻¹ ^ κ * ‖c‖ * (|(n:ℝ) * ε| ^ (κ + 1) * Real.exp 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = K * ε := by
          rw [abs_mul, abs_of_pos hε0, mul_pow, pow_succ ε, inv_pow]
          simp only [K]; field_simp
      _ < η := by nlinarith

/-! ### Hàm hiệu chỉnh -/

theorem corr_fs {E : Finset ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hfar : ∀ ξ ∈ E, ∀ η ∈ E, ξ ≠ η → Far (2 * δ) ξ η) (k : ℕ) (w : ℝ → ℕ → ℂ) {ξ : ℝ} (hξ : ξ ∈ E)
    {y : ℝ} (hy : |y| ≤ δ / 2) :
    fs (ξ + y) (∑ ξ ∈ E, ∑ j ∈ Finset.range k, w ξ j • ej s δ ξ j) =
      ∑ j ∈ Finset.range k, w ξ j * ((y / δ : ℝ) : ℂ) ^ j := by
  have hδ1 : δ ≤ 1 := by linarith
  rw [map_sum, Finset.sum_eq_single ξ]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ej_near hδ hδ1 ξ j (by rwa [add_sub_cancel_left]), add_sub_cancel_left, smul_eq_mul]
  · intro ζ hζ hne
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, ej_far hδ hδ1 ζ j ((hfar ζ hζ ξ hξ hne).near (by
      rw [add_sub_cancel_left]; linarith)), smul_zero]
  · exact fun h => absurd hξ h

/-- Quy về hàm có khai triển hữu hạn gần `E`. -/
theorem nice {E : Finset ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hfar : ∀ ξ ∈ E, ∀ η ∈ E, ξ ≠ η → Far (2 * δ) ξ η) {κ : ℕ} (F : As (κ:ℝ))
    (hF : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t F) ξ = 0) {δ0 : ℝ} (hδ0 : 0 < δ0) :
    ∃ (P : As (κ:ℝ)) (T : Finset ℤ),
      (∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t P) ξ = 0) ∧ ‖F - P‖ ≤ δ0 ∧
      (∀ ξ ∈ E, ‖iteratedDeriv κ (fun t => fs t F) ξ -
        ∑ n ∈ T, F n * ze ξ ^ n * (Complex.I * n) ^ κ‖ ≤ δ0) ∧
      ∀ ξ ∈ E, ∀ y, |y| ≤ δ / 2 → fs (ξ + y) P = ∑ n ∈ T, (F n * ze ξ ^ n) * gr κ (n * y) := by
  let P' : Finset ℤ → As (κ:ℝ) := fun T => ∑ n ∈ T, F n • (L1w.E n : As (κ:ℝ))
  have hP' : Tendsto P' atTop (𝓝 F) := hasSum_E F
  have hD : ∀ (T : Finset ℤ) (j : ℕ) (t : ℝ), Dj j (P' T) t =
      ∑ n ∈ T, F n * ze t ^ n * (Complex.I * n) ^ j := by
    intro T j t
    have h0 : ∀ m, (P' T) m = if m ∈ T then F m else 0 := by
      intro m
      have : ∀ T : Finset ℤ, (∑ n ∈ T, F n • (L1w.E n : As (κ:ℝ))) m = ∑ n ∈ T, F n * (if m = n then 1 else 0) := by
        intro T
        classical
        induction T using Finset.induction_on with
        | empty => rfl
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          show F a * (L1w.E a : As (κ:ℝ)) m + _ = _
          rw [E_apply]
      rw [show P' T = ∑ n ∈ T, F n • (L1w.E n : As (κ:ℝ)) from rfl, this]
      simp
    unfold Dj
    rw [tsum_eq_sum (s := T) fun n hn => by rw [h0, if_neg hn]; ring]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [h0, if_pos hn]; ring
  let q : Finset ℤ → ℝ → ℕ → ℂ := fun T ξ j => Dj j (P' T) ξ / (j.factorial : ℂ) * (δ:ℂ) ^ j
  let P : Finset ℤ → As (κ:ℝ) := fun T => P' T - ∑ ξ ∈ E, ∑ j ∈ Finset.range κ, q T ξ j • ej (κ:ℝ) δ ξ j
  have hP : Tendsto P atTop (𝓝 F) := by
    have : Tendsto P atTop (𝓝 (F - ∑ ξ ∈ E, ∑ j ∈ Finset.range κ, (0:ℂ) • ej (κ:ℝ) δ ξ j)) := by
      refine hP'.sub (tendsto_finset_sum _ fun ξ hξ => tendsto_finset_sum _ fun j hj => ?_)
      refine Tendsto.smul_const ?_ _
      have hjκ := Finset.mem_range.1 hj
      have hj' : (j:ℝ) ≤ κ := by exact_mod_cast hjκ.le
      have h1 := ((Dj_contF hj' ξ).tendsto F).comp hP'
      have h2 : Dj j F ξ = 0 := by rw [← iter_fs hj']; exact hF ξ hξ j hjκ
      rw [h2] at h1
      have h3 := (h1.div_const (j.factorial : ℂ)).mul_const ((δ:ℂ) ^ j)
      rw [zero_div, zero_mul] at h3; exact h3
    simpa using this
  have ev1 : ∀ᶠ T in atTop, ‖F - P T‖ ≤ δ0 := by
    filter_upwards [hP.eventually (Metric.ball_mem_nhds F hδ0)] with T hT
    rw [dist_comm, dist_eq_norm] at hT; exact hT.le
  have ev2 : ∀ᶠ T in atTop, ‖F - P' T‖ ≤ δ0 := by
    filter_upwards [hP'.eventually (Metric.ball_mem_nhds F hδ0)] with T hT
    rw [dist_comm, dist_eq_norm] at hT; exact hT.le
  obtain ⟨T, h1, h2⟩ := (ev1.and ev2).exists
  have hloc : ∀ ξ ∈ E, ∀ y, |y| ≤ δ / 2 →
      fs (ξ + y) (P T) = ∑ n ∈ T, (F n * ze ξ ^ n) * gr κ (n * y) := by
    intro ξ hξ y hy
    show fs (ξ + y) (P' T - _) = _
    rw [map_sub, corr_fs hδ hδ2 hfar κ (q T) hξ hy]
    have e1 : fs (ξ + y) (P' T) = ∑ n ∈ T, (F n * ze ξ ^ n) * Complex.exp (Complex.I * ((n * y : ℝ) : ℂ)) := by
      rw [← Dj_zero, hD]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [pow_zero, mul_one, ze_add, mul_zpow, ze_zpow y,
        show Complex.I * ((n * y : ℝ) : ℂ) = (n:ℂ) * Complex.I * y by push_cast; ring]; ring
    have e2 : ∑ j ∈ Finset.range κ, q T ξ j * ((y / δ : ℝ) : ℂ) ^ j =
        ∑ n ∈ T, (F n * ze ξ ^ n) * ∑ j ∈ Finset.range κ,
          (Complex.I * ((n * y : ℝ) : ℂ)) ^ j / (j.factorial : ℂ) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hδc : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
      have h3 : (δ:ℂ) ^ j * ((y / δ : ℝ) : ℂ) ^ j = (y:ℂ) ^ j := by
        rw [← mul_pow]; congr 1; push_cast; field_simp
      show Dj j (P' T) ξ / (j.factorial : ℂ) * (δ:ℂ) ^ j * ((y / δ : ℝ) : ℂ) ^ j = _
      rw [mul_assoc, h3, hD, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show Complex.I * ((n * y : ℝ) : ℂ) = (Complex.I * n) * y by push_cast; ring, mul_pow _ (y:ℂ)]
      ring
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold gr; ring
  refine ⟨P T, T, fun ξ hξ j hj => ?_, h1, fun ξ hξ => ?_, hloc⟩
  · have h3 : (fun t => fs t (P T)) =ᶠ[𝓝 ξ]
        fun t => (fun y : ℝ => ∑ n ∈ T, (F n * ze ξ ^ n) * gr κ (n * y)) (t - ξ) := by
      filter_upwards [Metric.ball_mem_nhds ξ (half_pos hδ)] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := hloc ξ hξ (t - ξ) ht.le
      rwa [add_sub_cancel] at this
    rw [h3.iteratedDeriv_eq, iteratedDeriv_comp_sub_const
      (f := fun y : ℝ => ∑ n ∈ T, (F n * ze ξ ^ n) * gr κ (n * y))]
    show iteratedDeriv j _ (ξ - ξ) = 0
    rw [sub_self, iteratedDeriv_fun_sum (f := fun (n : ℤ) (y : ℝ) => (F n * ze ξ ^ n) * gr κ (n * y))
      fun n _ => (smn (contDiff_const.mul (gr_smooth κ n)) j).contDiffAt]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [iteratedDeriv_const_mul_field, gr_iter_smul, mul_zero, gr_at_zero (Nat.sub_pos_of_lt hj)]
    ring
  · rw [iter_fs le_rfl, ← hD, ← Dj_sub le_rfl]
    exact (Dj_le le_rfl _ _).trans h2

end AS

#print axioms AS.phase_fun
#print axioms AS.UC.top
#print axioms AS.corr_fs
#print axioms AS.nice
