import KQ5_4_DinhLy_vis_threshold

/-!
# Bổ sung cho 5.3: hai cận (vis) của Nikolski, chứng minh trực tiếp

`V` là hàm định nghĩa ở `KQ5_4`. File này hình thức hóa chứng minh trực tiếp trong bài, không trích dẫn:

* `vis_upper`: `V(δ) ≤ (2δ² − 1)⁻¹` khi `1/√2 < δ` (Parseval);
* `vis_lower`: `V(δ) ≥ (2δ − 1)⁻¹` khi `1/2 < δ ≤ 1` (tích các nhân `g_n`);
* `V_one`: `V(1) = 1`.
-/

namespace S5Vis

open L1w S5Spec S5Resol DCP2.S5 Filter Topology
open scoped ENNReal

/-! ### Cận trên -/

theorem l2_ge {v : A1} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ t, δ ≤ ‖ft t v‖) : δ ^ 2 ≤ ∑' n, ‖v n‖ ^ 2 := by
  have hc : Continuous fun t => ‖ft t v‖ ^ 2 := (ft_cont v).norm.pow 2
  have h2 : ∫ _t in (0:ℝ)..(2 * Real.pi), δ ^ 2 ≤ ∫ t in (0:ℝ)..(2 * Real.pi), ‖ft t v‖ ^ 2 :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le intervalIntegrable_const
      (hc.intervalIntegrable 0 (2 * Real.pi)) fun t _ => pow_le_pow_left₀ hδ (h t) 2
  rw [parseval, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  exact le_of_mul_le_mul_left h2 Real.two_pi_pos

theorem st_norm (v : A1) : ‖st v‖ = ‖v‖ := by
  rw [norm1, norm1, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  show ‖(starRingEnd ℂ) (v (- -n))‖ = _
  rw [RCLike.norm_conj, neg_neg]

theorem st_coef (v : A1) : (v * st v : A1) 0 = ((∑' n, ‖v n‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  show ∑' k, v k * (starRingEnd ℂ) (v (-(0 - k))) = _
  refine tsum_congr fun k => ?_
  rw [zero_sub, neg_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `‖a − a(0)e₀‖ = ‖a‖ − |a(0)|`. -/
theorem norm_sub_zero_coef (a : A1) : ‖a - a 0 • (1 : A1)‖ = ‖a‖ - ‖a 0‖ := by
  have hs := summ1 a
  rw [norm1, norm1 a, hs.tsum_eq_add_tsum_ite 0, add_sub_cancel_left]
  refine tsum_congr fun n => ?_
  rw [L1w.sub_apply, L1w.smul_apply, one_def, E_apply]
  by_cases h : n = 0
  · subst h; simp
  · simp [h]

theorem inv_upper {δ : ℝ} (hδ0 : 0 < δ) (hδ : 1 < 2 * δ ^ 2) {v y : A1} (hv : ‖v‖ ≤ 1) (h : ∀ t, δ ≤ ‖ft t v‖)
    (hy : v * y = 1) : ‖y‖ ≤ 1 / (2 * δ ^ 2 - 1) := by
  set s := ∑' n, ‖v n‖ ^ 2 with hs
  have hsδ : δ ^ 2 ≤ s := l2_ge hδ0.le h
  set a : A1 := v * st v
  have ha0 : a 0 = (s : ℂ) := st_coef v
  have hs0 : 0 ≤ s := (sq_nonneg δ).trans hsδ
  have ha : ‖a‖ ≤ 1 := (norm_mul_le _ _).trans (by
    rw [st_norm]; nlinarith [norm_nonneg v])
  have hr : ‖a - a 0 • (1 : A1)‖ ≤ 1 - s := by
    rw [norm_sub_zero_coef, ha0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]; linarith
  have e : (s : ℂ) • y = st v - (a - a 0 • (1 : A1)) * y := by
    rw [sub_mul, smul_mul_assoc, one_mul, ha0]
    have : a * y = st v := by
      show v * st v * y = st v
      linear_combination st v * hy
    rw [this]; abel
  have hn : s * ‖y‖ ≤ 1 + (1 - s) * ‖y‖ := by
    have h1 : ‖(s : ℂ) • y‖ = s * ‖y‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    rw [← h1, e]
    refine (norm_sub_le _ _).trans (add_le_add (by rw [st_norm]; exact hv) ((norm_mul_le _ _).trans ?_))
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg y]

/-- [Mệnh đề 5.3, (vis)] `V(δ) ≤ (2δ² − 1)⁻¹` khi `δ > 1/√2`. -/
theorem vis_upper {δ : ℝ} (hδ : 1 / √2 < δ) : V δ ≤ ENNReal.ofReal (1 / (2 * δ ^ 2 - 1)) := by
  have h0 : 0 < 1 / √2 := by positivity
  have hδ0 : 0 < δ := h0.trans hδ
  have h2 : 1 < 2 * δ ^ 2 := by
    have h3 : (1 / √2) ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hδ h0.le two_ne_zero
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h3; linarith
  refine sSup_le ?_
  rintro _ ⟨u, v, hu, ht, huv, rfl⟩
  refine ENNReal.ofReal_le_ofReal (inv_upper hδ0 h2 hu (fun t => ?_) ((hs_iff u v).1 huv))
  have := ht (-t)
  rwa [psi_ft, neg_neg] at this

/-! ### Cận dưới -/

/-- `alt_norm` có trọng `q^i`, `0 ≤ q ≤ 1`. -/
theorem alt_norm_q {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (N m : ℕ) :
    ∑ i ∈ Finset.range N, q ^ i - 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, rho N i j ^ m ≤
      ‖∑ i ∈ Finset.range N, ((q : ℂ) • -ff N m) ^ i‖ := by
  classical
  set PP := Fintype.piFinset fun _ : Fin m => Finset.Icc (-(N:ℤ)) N
  set D : (Fin m → ℤ) → ℝ := fun x => ∑ i ∈ Finset.range N, (-1) ^ i * (q ^ i * ∏ k, wk i (x k))
  set M : (Fin m → ℤ) → ℤ := fun x => ∑ k, x k * (2 * N + 1 : ℤ) ^ (k : ℕ)
  have hinj : Set.InjOn M PP := by
    intro x hx y hy hxy
    have hx' := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hx)
    have hy' := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hy)
    have := digits_zero (B := 2 * N + 1) (by positivity) m (fun k => x k - y k) (fun k => by
      have h1 := Finset.mem_Icc.1 (hx' k); have h2 := Finset.mem_Icc.1 (hy' k)
      rw [abs_lt]; constructor <;> omega) (by
      have : ∑ k, x k * (2 * N + 1 : ℤ) ^ (k : ℕ) = ∑ k, y k * (2 * N + 1 : ℤ) ^ (k : ℕ) := hxy
      simp only [sub_mul, Finset.sum_sub_distrib]; rw [this, sub_self])
    funext k; exact sub_eq_zero.1 (this k)
  have e : ∑ i ∈ Finset.range N, ((q : ℂ) • -ff N m) ^ i = ∑ x ∈ PP, (D x : ℂ) • (E (M x) : A1) := by
    have h1 : ∀ i ∈ Finset.range N, ((q : ℂ) • -ff N m) ^ i =
        ∑ x ∈ PP, (((-1) ^ i * (q ^ i * ∏ k, wk i (x k)) : ℝ) : ℂ) • (E (M x) : A1) := fun i hi => by
      have h2 : (q : ℂ) • -ff N m = (((-1) * q : ℝ) : ℂ) • ff N m := by
        rw [smul_neg, ← neg_smul]; congr 1; push_cast; ring
      rw [h2, smul_pow, ff_pow N m (Finset.mem_range.1 hi).le, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_smul]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_smul, ← Complex.ofReal_sum]
  have hD : ∑ x ∈ PP, |D x| ≤ ‖∑ i ∈ Finset.range N, ((q : ℂ) • -ff N m) ^ i‖ := by
    rw [e]
    set p : A1 := ∑ x ∈ PP, (D x : ℂ) • (E (M x) : A1)
    have hp : ∀ x ∈ PP, p (M x) = D x := fun x hx => by
      rw [sum_apply', Finset.sum_eq_single x]
      · rw [L1w.smul_apply, E_apply, ite_eq_left rfl, mul_one]
      · intro y hy hyx
        rw [L1w.smul_apply, E_apply, ite_eq_right fun h => hyx (hinj hx hy h).symm, mul_zero]
      · exact fun h => absurd hx h
    calc ∑ x ∈ PP, |D x| = ∑ x ∈ PP, ‖p (M x)‖ := Finset.sum_congr rfl fun x hx => by
          rw [hp x hx, Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ n ∈ PP.image M, ‖p n‖ := (Finset.sum_image (f := fun n => ‖p n‖) hinj).symm
      _ ≤ ‖p‖ := by rw [norm1]; exact (summ1 p).sum_le_tsum _ fun _ _ => norm_nonneg _
  refine le_trans ?_ hD
  have hprod : ∀ i (x : Fin m → ℤ), 0 ≤ ∏ k, wk i (x k) := fun i x => Finset.prod_nonneg fun k _ => wk_nonneg _ _
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ PP) =>
    alt_low (fun i => q ^ i * ∏ k, wk i (x k)) (fun i => mul_nonneg (pow_nonneg hq i) (hprod i x)) N
  refine le_trans ?_ h1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have a1 : ∑ i ∈ Finset.range N, ∑ x ∈ PP, q ^ i * ∏ k, wk i (x k) = ∑ i ∈ Finset.range N, q ^ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum, ← Finset.prod_univ_sum (fun _ => Finset.Icc (-(N:ℤ)) N) (fun _ s => wk i s),
      Finset.prod_eq_one fun k _ => wk_sum (Finset.mem_range.1 hi).le, mul_one]
  have a2 : ∑ x ∈ PP, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i,
      √((q ^ i * ∏ k, wk i (x k)) * (q ^ j * ∏ k, wk j (x k))) ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, rho N i j ^ m := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : ∀ x : Fin m → ℤ, √((q ^ i * ∏ k, wk i (x k)) * (q ^ j * ∏ k, wk j (x k))) ≤
        ∏ k, √(wk i (x k) * wk j (x k)) := fun x => by
      have h3 : √((∏ k, wk i (x k)) * ∏ k, wk j (x k)) = ∏ k, √(wk i (x k) * wk j (x k)) := by
        rw [← Finset.prod_mul_distrib, ← Real.sqrt_sq (Finset.prod_nonneg (fun k _ => Real.sqrt_nonneg _) :
          0 ≤ ∏ k, √(wk i (x k) * wk j (x k))), ← Finset.prod_pow]
        congr 1
        exact Finset.prod_congr rfl fun k _ =>
          (Real.sq_sqrt (mul_nonneg (wk_nonneg _ _) (wk_nonneg _ _))).symm
      rw [← h3]
      refine Real.sqrt_le_sqrt (mul_le_mul ?_ ?_ (mul_nonneg (pow_nonneg hq j) (hprod j x)) (hprod i x))
      · exact mul_le_of_le_one_left (hprod i x) (pow_le_one₀ hq hq1)
      · exact mul_le_of_le_one_left (hprod j x) (pow_le_one₀ hq hq1)
    refine (Finset.sum_le_sum fun x _ => h2 x).trans (le_of_eq ?_)
    rw [← Finset.prod_univ_sum (fun _ => Finset.Icc (-(N:ℤ)) N) (fun _ s => √(wk i s * wk j s))]
    simp [rho]
  rw [a1]; linarith

theorem lower_aux {δ : ℝ} (h1 : 1 / 2 < δ) (h2 : δ ≤ 1) {M : ℝ} (hM : M < 1 / (2 * δ - 1)) :
    ∃ v y : A1, ‖v‖ ≤ 1 ∧ (∀ t, δ ≤ ‖ft t v‖) ∧ v * y = 1 ∧ M < ‖y‖ := by
  have hδ0 : 0 < δ := by linarith
  set q := (1 - δ) / δ with hqd
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hδ0.le
  have hq1 : q < 1 := by rw [hqd, div_lt_one hδ0]; linarith
  have hδq : δ * (1 + q) = 1 := by rw [hqd]; field_simp; ring
  have hlim : 1 / (2 * δ - 1) = 1 / (1 - q) / (δ * (1 + 0)) := by
    have : δ * (1 - q) = 2 * δ - 1 := by rw [hqd]; field_simp; ring
    rw [div_div, ← this]; ring
  have hT : Tendsto (fun N : ℕ => (1 - q ^ N) / (1 - q) / (δ * (1 + q ^ N))) atTop (𝓝 (1 / (2 * δ - 1))) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    rw [hlim]
    have a := ((tendsto_const_nhds (x := (1:ℝ))).sub hp).div_const (1 - q)
    have b := ((tendsto_const_nhds (x := (1:ℝ))).add hp).const_mul δ
    rw [sub_zero] at a
    exact a.div b (by simp; exact hδ0.ne')
  obtain ⟨N, hN⟩ := (hT.eventually (lt_mem_nhds hM)).exists
  have hden : 0 < δ * (1 + q ^ N) := by positivity
  have hgeo : ∑ i ∈ Finset.range N, q ^ i = (1 - q ^ N) / (1 - q) := by
    rw [geom_sum_eq hq1.ne, ← neg_sub, ← neg_sub (1:ℝ) q, neg_div_neg_eq]
  have hgap : M * (δ * (1 + q ^ N)) < ∑ i ∈ Finset.range N, q ^ i := by
    rw [hgeo]; exact (lt_div_iff₀ hden).1 hN
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, rho N i j ^ m <
      ∑ i ∈ Finset.range N, q ^ i - M * (δ * (1 + q ^ N)) := by
    have hT : Tendsto (fun m : ℕ => 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, rho N i j ^ m)
        atTop (𝓝 (2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, (0:ℝ))) :=
      (tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj =>
        tendsto_pow_atTop_nhds_zero_of_lt_one (rho_nonneg _ _ _)
          (rho_lt (Finset.mem_range.1 hi).le (Finset.mem_range.1 hj))).const_mul 2
    simp only [Finset.sum_const_zero, mul_zero] at hT
    exact (hT.eventually (gt_mem_nhds (by linarith))).exists
  set f := ff N m
  set g : A1 := (q : ℂ) • -f with hg
  set v : A1 := (δ : ℂ) • (1 - g) with hv
  have hgn : ‖g‖ ≤ q := by
    rw [hg, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact mul_le_of_le_one_right hq0 (norm_ff N m)
  have hft : ∀ t, δ ≤ ‖ft t v‖ := fun t => by
    obtain ⟨r, hr, hr'⟩ := ft_ff t N m
    have : ft t v = ((δ * (1 + q * r) : ℝ) : ℂ) := by
      rw [hv, hg, map_smul, map_sub, map_one, map_smul, map_neg, hr', smul_eq_mul, smul_eq_mul]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hδ0.le (mul_nonneg hq0 hr)]
  obtain ⟨y, hy⟩ := inv_of_ft v fun t h => by
    have := hft t; rw [h, norm_zero] at this; linarith
  refine ⟨v, y, ?_, hft, hy, ?_⟩
  · rw [hv, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0, ← hδq]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hδ0.le
    rw [norm_one]; linarith
  · set p := ∑ i ∈ Finset.range N, g ^ i
    have hp : (1 - g) * p = 1 - g ^ N := mul_neg_geom_sum g N
    have hpy : p = (δ : ℂ) • ((1 - g ^ N) * y) := by
      rw [← hp]
      have h3 : (δ : ℂ) • ((1 - g) * p * y) = v * y * p := by
        rw [hv, smul_mul_assoc, smul_mul_assoc]; congr 1; ring
      rw [h3, hy, one_mul]
    have h3 : ‖(1 : A1) - g ^ N‖ ≤ 1 + q ^ N := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      exact add_le_add le_rfl ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hgn N))
    have h5 : ‖p‖ ≤ δ * (1 + q ^ N) * ‖y‖ := by
      rw [hpy, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) hδ0.le
    have h6 : _ ≤ ‖p‖ := alt_norm_q hq0 hq1.le N m
    have h7 : (δ * (1 + q ^ N)) * M < (δ * (1 + q ^ N)) * ‖y‖ := by linarith
    exact lt_of_mul_lt_mul_left h7 hden.le

/-- [Mệnh đề 5.3, (vis)] `V(δ) ≥ (2δ − 1)⁻¹` khi `1/2 < δ ≤ 1`. -/
theorem vis_lower {δ : ℝ} (h1 : 1 / 2 < δ) (h2 : δ ≤ 1) : ENNReal.ofReal (1 / (2 * δ - 1)) ≤ V δ := by
  refine le_of_forall_lt fun c hc => ?_
  have hc' : c ≠ ⊤ := (hc.trans_le le_top).ne
  have hM : c.toReal < 1 / (2 * δ - 1) := by
    rwa [← ENNReal.ofReal_toReal hc', ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 (by linarith))] at hc
  obtain ⟨v, y, hv, hvt, hvy, hy⟩ := lower_aux h1 h2 hM
  have hy0 : 0 < ‖y‖ := ENNReal.toReal_nonneg.trans_lt hy
  have e1 : ENNReal.ofReal c.toReal < ENNReal.ofReal ‖y‖ := (ENNReal.ofReal_lt_ofReal_iff hy0).2 hy
  rw [ENNReal.ofReal_toReal hc'] at e1
  refine e1.trans_le (le_sSup ⟨J.symm v, J.symm y, ?_, fun t => ?_, ?_, ?_⟩)
  · rw [LinearEquiv.apply_symm_apply]; exact hv
  · rw [psi_ft, LinearEquiv.apply_symm_apply]; exact hvt _
  · rw [hs_iff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; exact hvy
  · rw [LinearEquiv.apply_symm_apply]

/-- `V(1) = 1`: hai cận trùng nhau. -/
theorem V_one : V 1 = 1 := by
  refine le_antisymm ((vis_upper ?_).trans ?_) (le_trans ?_ (vis_lower (by norm_num) le_rfl))
  · rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · norm_num
  · norm_num

/-- [Mệnh đề 5.3, đầy đủ] (vis) và `V(δ) = +∞` khi `δ ≤ 1/2`. -/
theorem nik_full (δ : ℝ) : (1 / √2 < δ → V δ ≤ ENNReal.ofReal (1 / (2 * δ ^ 2 - 1))) ∧
    (1 / 2 < δ → δ ≤ 1 → ENNReal.ofReal (1 / (2 * δ - 1)) ≤ V δ) ∧ (δ ≤ 1 / 2 → V δ = ⊤) :=
  ⟨vis_upper, vis_lower, V_infinite⟩

end S5Vis

#print axioms S5Vis.nik_full
#print axioms S5Vis.V_one
