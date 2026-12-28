import KQ6_3c_BoTro_can_tren

/-!
# Bổ trợ cho Định lý 6.4, 6.5: cận trên chung `upper_core`
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology ComplexConjugate

variable {s : ℝ} [hs : Fact (0 ≤ s)]

theorem ze_neg_zpow (ξ : ℝ) (n : ℤ) : ze ξ ^ (-n) = conj (ze ξ ^ n) := by
  rw [ze_zpow, ze_zpow, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]; push_cast; ring

/-- `cas(n(ξ+y))` theo `e^{iny}`. -/
theorem fs_cas (n : ℤ) (ξ y : ℝ) : fs (ξ + y) (J.symm (L1w.E n : As s)) =
    β * ze ξ ^ n * gr 0 (n * y) + α * conj (ze ξ ^ n) * gr 0 (-n * y) := by
  have e : J.symm (L1w.E n : As s) = β • (L1w.E n : As s) + α • R (L1w.E n : As s) := rfl
  have e2 : R (L1w.E n : As s) = L1w.E (-n) := L1w.A.ext fun k => by
    rw [S5Spec.R_apply, E_apply, E_apply]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [e, map_add, map_smul, map_smul, e2, fs_E, fs_E, ze_add, mul_zpow, mul_zpow, ze_neg_zpow,
    ze_zpow y, ze_zpow y, gr_zero_eq, gr_zero_eq, smul_eq_mul, smul_eq_mul]
  rw [show Complex.I * ((n * y : ℝ) : ℂ) = (n:ℂ) * Complex.I * y by push_cast; ring,
    show Complex.I * ((-n * y : ℝ) : ℂ) = ((-n : ℤ):ℂ) * Complex.I * y by push_cast; ring]
  ring

theorem dE_add (E : Finset ℝ) (ε : ℝ) (X Y : As s) : dE E ε (X + Y) ≤ dE E ε X + dE E ε Y := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 := exists_lt_of_csInf_lt (s := (fun G : As s => ‖J (X - G)‖) '' {G | OnZ E ε G})
    ⟨_, 0, OnZ.zero E ε, rfl⟩ (lt_add_of_pos_right _ (half_pos hη))
  have h2 := exists_lt_of_csInf_lt (s := (fun G : As s => ‖J (Y - G)‖) '' {G | OnZ E ε G})
    ⟨_, 0, OnZ.zero E ε, rfl⟩ (lt_add_of_pos_right _ (half_pos hη))
  obtain ⟨_, ⟨G, hG, rfl⟩, h1⟩ := h1
  obtain ⟨_, ⟨K, hK, rfl⟩, h2⟩ := h2
  have h3 : OnZ E ε (G + K) := fun ξ hξ x hx => by
    rw [map_add, hG ξ hξ x hx, hK ξ hξ x hx, add_zero]
  refine (dE_le h3).trans ?_
  rw [show X + Y - (G + K) = (X - G) + (Y - K) by abel, map_add]
  have := norm_add_le (J (X - G)) (J (Y - K))
  have h1' : ‖J (X - G)‖ < dE E ε X + η / 2 := h1
  have h2' : ‖J (Y - K)‖ < dE E ε Y + η / 2 := h2
  linarith

theorem ab_norm : ‖α‖ + ‖β‖ = Real.sqrt 2 := norm_ab

theorem scale_ws {ε : ℝ} (hε : 0 < ε) (n : ℤ) : ε ^ s * ws s n = (ε + |ε * n|) ^ s := by
  unfold ws
  rw [← Real.mul_rpow hε.le (by positivity), abs_mul, abs_of_pos hε]; congr 1; ring

/-- Giới hạn của khối `W_ε`. -/
theorem assemble {E : Finset ℝ} {κ : ℕ} (hsκ : s < κ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hfar : ∀ ξ ∈ E, ∀ η ∈ E, ξ ≠ η → Far (2 * δ) ξ η) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) {L : ℕ}
    {χ : ℝ → ℂ} (hsupp : tsupport χ ⊆ Set.Ioo (-b) b) (hχ1 : ∀ x, |x| ≤ 1 / 2 → χ x = 1)
    {C ε₀ : ℝ} (hC : 0 < C) (hε₀ : 0 < ε₀)
    (hloc : ∀ ξ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ V : ℝ → ℂ, ContDiffOn ℝ L V (Set.Icc (-b) b) →
      ∀ M : ℝ, (∀ j ≤ L, ∀ x ∈ Set.Icc (-b) b, ‖iteratedDerivWithin j V (Set.Icc (-b) b) x‖ ≤ M) →
      ∃ G : As s, (∀ x, |x| ≤ Real.pi → fs (ξ + x) G = χ (x / ε) * V (x / ε)) ∧
        ‖G‖ ≤ C * ε ^ (-s) * M)
    (P : As (κ:ℝ)) (T : Finset ℤ) (cf : ℝ → ℤ → ℂ)
    (hP : ∀ ξ ∈ E, ∀ y, |y| ≤ δ / 2 → fs (ξ + y) P = ∑ n ∈ T, cf ξ n * gr κ (n * y))
    {ι : Type} [Fintype ι] (Cc : ι → ℂ) (m : ι → ℝ) (ζ : ι → ℝ → ℂ) (n : ι → ℝ → ℤ)
    (hn : ∀ i, Tendsto (fun ε => ε * n i ε) (𝓝[>] 0) (𝓝 (m i)))
    (hζ : ∀ i, ∀ ξ ∈ E, Tendsto (fun ε => ze ξ ^ n i ε) (𝓝[>] 0) (𝓝 (ζ i ξ)))
    {M : ℝ} (hV : ∀ ξ ∈ E, ∀ i ≤ L, ∀ x, |x| ≤ b → ‖iteratedDeriv i (fun x =>
      (∑ n ∈ T, (cf ξ n * (Complex.I * n) ^ κ) * pk κ x) -
      ∑ i, (Cc i * β * ζ i ξ * gr ⌈s⌉₊ (m i * x) +
        Cc i * α * conj (ζ i ξ) * gr ⌈s⌉₊ (-m i * x))) x‖ ≤ M)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), dE E ε (incl hsκ.le P) ≤
      (∑ i, ‖Cc i‖ * |m i| ^ s + Real.sqrt 2 * (E.card * (C * (M + τ))) + τ) * ε ^ ((κ:ℝ) - s) := by
  classical
  set ν := ⌈s⌉₊ with hν
  have hs0 := hs.out
  have hδ1 : δ ≤ 1 := by linarith
  let V : ℝ → ℝ → ℝ → ℂ := fun ξ ε x =>
    (∑ k ∈ T, (((ε⁻¹ : ℝ) : ℂ) ^ κ * cf ξ k) * gr κ (k * ε * x)) -
      ∑ i, ((Cc i * β * ze ξ ^ n i ε) * gr ν (ε * n i ε * x) +
        (Cc i * α * conj (ze ξ ^ n i ε)) * gr ν (-(ε * n i ε) * x))
  let V0 : ℝ → ℝ → ℂ := fun ξ x => (∑ n ∈ T, (cf ξ n * (Complex.I * n) ^ κ) * pk κ x) -
      ∑ i, (Cc i * β * ζ i ξ * gr ν (m i * x) + Cc i * α * conj (ζ i ξ) * gr ν (-m i * x))
  have hUC : ∀ ξ ∈ E, UC (V ξ) (V0 ξ) := fun ξ hξ =>
    (UC.sum T fun k _ => UC.top κ (cf ξ k) k).sub (UC.sum Finset.univ fun i _ =>
      (UC.blk (tendsto_const_nhds.mul (hζ i ξ hξ)) (hn i) ν).add
        (UC.blk (tendsto_const_nhds.mul ((Complex.continuous_conj.tendsto _).comp (hζ i ξ hξ)))
          (hn i).neg ν))
  have ev1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ξ ∈ E, ∀ i ∈ Finset.range (L + 1), ∀ x ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv i (V ξ ε) x - iteratedDeriv i (V0 ξ) x‖ < τ := by
    refine (Finset.eventually_all _).2 fun ξ hξ => (Finset.eventually_all _).2 fun i _ => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 ((hUC ξ hξ).tu i) τ hτ] with ε h x hx
    have := h x hx
    rwa [dist_comm, dist_eq_norm] at this
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ev2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∑ i, ‖Cc i‖ * (ε + |ε * n i ε|) ^ s <
      ∑ i, ‖Cc i‖ * |m i| ^ s + τ / 2 := by
    have h1 : Tendsto (fun ε : ℝ => ∑ i, ‖Cc i‖ * (ε + |ε * n i ε|) ^ s) (𝓝[>] 0)
        (𝓝 (∑ i, ‖Cc i‖ * (0 + |m i|) ^ s)) :=
      tendsto_finset_sum _ fun i _ => ((hid.add (hn i).abs).rpow_const (Or.inr hs0)).const_mul _
    simp only [zero_add] at h1
    exact h1.eventually (gt_mem_nhds (by linarith))
  have ev3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), Real.sqrt 2 * ∑ ξ ∈ E, ∑ j ∈ Finset.range ν,
      (Real.sqrt 2 * (ε ^ (s - j) * ∑ i, ‖Cc i‖ * |ε * n i ε| ^ j)) * ‖ej s δ ξ j‖ < τ / 2 := by
    have h1 : Tendsto (fun ε : ℝ => Real.sqrt 2 * ∑ ξ ∈ E, ∑ j ∈ Finset.range ν,
        (Real.sqrt 2 * (ε ^ (s - j) * ∑ i, ‖Cc i‖ * |ε * n i ε| ^ j)) * ‖ej s δ ξ j‖) (𝓝[>] 0)
        (𝓝 (Real.sqrt 2 * ∑ ξ ∈ E, ∑ j ∈ Finset.range ν,
          (Real.sqrt 2 * (0 * ∑ i, ‖Cc i‖ * |m i| ^ j)) * ‖ej s δ ξ j‖)) := by
      refine (tendsto_finset_sum _ fun ξ _ => tendsto_finset_sum _ fun j hj => ?_).const_mul _
      refine ((Tendsto.mul ?_ (tendsto_finset_sum _ fun i _ =>
        ((hn i).abs.pow j).const_mul _)).const_mul _).mul_const _
      have hjs : (j:ℝ) < s := Nat.lt_ceil.1 (Finset.mem_range.1 hj)
      have := hid.rpow_const (p := s - j) (Or.inr (by linarith))
      rwa [Real.zero_rpow (by linarith)] at this
    simp only [zero_mul, mul_zero, Finset.sum_const_zero] at h1
    exact h1.eventually (gt_mem_nhds (half_pos hτ))
  filter_upwards [ev1, ev2, ev3, Ioc_mem_nhdsGT (show (0:ℝ) < min ε₀ (δ / 2) by positivity)]
    with ε e1 e2 e3 e4
  have hε : 0 < ε := e4.1
  have hεε : ε ≤ ε₀ := e4.2.trans (min_le_left _ _)
  have hεδ : ε ≤ δ / 2 := e4.2.trans (min_le_right _ _)
  have hκs : ε ^ κ = ε ^ ((κ:ℝ) - s) * ε ^ s := by
    rw [← Real.rpow_add hε, sub_add_cancel, Real.rpow_natCast]
  have hA : 0 < ε ^ ((κ:ℝ) - s) := Real.rpow_pos_of_pos hε _
  let W : As s := ((ε ^ κ : ℝ) : ℂ) • ∑ i, Cc i • J.symm (L1w.E (n i ε) : As s)
  let w : ℝ → ℕ → ℂ := fun ξ j => ((ε ^ κ : ℝ) : ℂ) * (∑ i, Cc i *
    (β * ze ξ ^ n i ε * (Complex.I * n i ε) ^ j + α * conj (ze ξ ^ n i ε) * (-(Complex.I * n i ε)) ^ j)) /
    (j.factorial : ℂ) * (δ:ℂ) ^ j
  let Q : As s := ∑ ξ ∈ E, ∑ j ∈ Finset.range ν, w ξ j • ej s δ ξ j
  let Y : As s := incl hsκ.le P - W + Q
  have hY : ∀ ξ ∈ E, ∀ x, |x| ≤ 1 → fs (ξ + ε * x) Y = ((ε ^ κ : ℝ) : ℂ) * V ξ ε x := by
    intro ξ hξ x hx
    have hy : |ε * x| ≤ δ / 2 := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_of_le_one_right hε.le hx).trans hεδ
    show fs (ξ + ε * x) (incl hsκ.le P - W + Q) = _
    rw [map_add, map_sub, incl_fs, hP ξ hξ _ hy, corr_fs hδ hδ2 hfar ν w hξ hy]
    have w1 : fs (ξ + ε * x) W = ((ε ^ κ : ℝ) : ℂ) * ∑ i, Cc i *
        (β * ze ξ ^ n i ε * gr 0 (n i ε * (ε * x)) + α * conj (ze ξ ^ n i ε) * gr 0 (-n i ε * (ε * x))) := by
      show fs (ξ + ε * x) (((ε ^ κ : ℝ) : ℂ) • ∑ i, Cc i • J.symm (L1w.E (n i ε) : As s)) = _
      rw [map_smul, map_sum, smul_eq_mul]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, fs_cas, smul_eq_mul]
    have w2 : ∑ j ∈ Finset.range ν, w ξ j * ((ε * x / δ : ℝ) : ℂ) ^ j =
        ((ε ^ κ : ℝ) : ℂ) * ∑ i, Cc i * (β * ze ξ ^ n i ε * (∑ j ∈ Finset.range ν,
            (Complex.I * ((n i ε * (ε * x) : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) +
          α * conj (ze ξ ^ n i ε) * ∑ j ∈ Finset.range ν,
            (Complex.I * ((-n i ε * (ε * x) : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) := by
      have hδc : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
      have h3 : ∀ j : ℕ, (δ:ℂ) ^ j * ((ε * x / δ : ℝ) : ℂ) ^ j = (((ε * x : ℝ)) : ℂ) ^ j := fun j => by
        rw [← mul_pow]; congr 1; push_cast; field_simp
      have h4 : ∀ j ∈ Finset.range ν, w ξ j * ((ε * x / δ : ℝ) : ℂ) ^ j = ((ε ^ κ : ℝ) : ℂ) *
          ∑ i, Cc i * (β * ze ξ ^ n i ε * ((Complex.I * ((n i ε * (ε * x) : ℝ) : ℂ)) ^ j /
            (j.factorial : ℂ)) + α * conj (ze ξ ^ n i ε) *
            ((Complex.I * ((-n i ε * (ε * x) : ℝ) : ℂ)) ^ j / (j.factorial : ℂ))) := by
        intro j _
        simp only [w]
        rw [mul_assoc, h3, mul_div_assoc, mul_assoc, Finset.sum_div, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show Complex.I * ((n i ε * (ε * x) : ℝ) : ℂ) = (Complex.I * n i ε) * ((ε * x : ℝ) : ℂ) by
          push_cast; ring, show Complex.I * ((-n i ε * (ε * x) : ℝ) : ℂ) =
          (-(Complex.I * n i ε)) * ((ε * x : ℝ) : ℂ) by push_cast; ring, mul_pow _ (((ε * x : ℝ)) : ℂ),
          mul_pow _ (((ε * x : ℝ)) : ℂ)]
        ring
      rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [w1, w2]
    simp only [V]
    rw [mul_sub]
    have w3 : ∑ k ∈ T, cf ξ k * gr κ (k * (ε * x)) =
        ((ε ^ κ : ℝ) : ℂ) * ∑ k ∈ T, (((ε⁻¹ : ℝ) : ℂ) ^ κ * cf ξ k) * gr κ (k * ε * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ((ε ^ κ : ℝ) : ℂ) * ((ε⁻¹ : ℝ) : ℂ) ^ κ = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow,
          Complex.ofReal_one]
      rw [show (k:ℝ) * (ε * x) = k * ε * x by ring]
      linear_combination -(cf ξ k * gr κ (k * ε * x)) * h1
    rw [w3, sub_add, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ε * (n i ε : ℝ) * x = n i ε * (ε * x) by ring,
      show -(ε * (n i ε : ℝ)) * x = -n i ε * (ε * x) by ring, gr_zero_eq, gr_zero_eq]
    unfold gr; ring
  -- cắt
  have hUD : UniqueDiffOn ℝ (Set.Icc (-b) b) := uniqueDiffOn_Icc (by linarith)
  have hG' : ∀ ξ ∈ E, ∃ G : As s, (∀ x, |x| ≤ Real.pi → fs (ξ + x) G = χ (x / ε) * V ξ ε (x / ε)) ∧
      ‖G‖ ≤ C * ε ^ (-s) * (M + τ) := by
    intro ξ hξ
    have hsm := (hUC ξ hξ).sm ε
    refine hloc ξ ε hε hεε (V ξ ε) (smn hsm L).contDiffOn (M + τ) fun j hj x hx => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hUD (smn hsm j).contDiffAt hx]
    have h1 := e1 ξ hξ j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) x
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 := hV ξ hξ j hj x (abs_le.2 hx)
    calc _ = ‖(iteratedDeriv j (V ξ ε) x - iteratedDeriv j (V0 ξ) x) + iteratedDeriv j (V0 ξ) x‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ τ + M := add_le_add h1.le h2
      _ = _ := add_comm _ _
  choose! G' hG1 hG2 using hG'
  let G : ℝ → As s := fun ξ => ((ε ^ κ : ℝ) : ℂ) • G' ξ
  have hχ0 : ∀ x, b ≤ |x| → χ x = 0 := fun x hx => by
    by_contra h
    have := hsupp (subset_tsupport _ h)
    exact absurd (abs_lt.2 this) (not_lt.2 hx)
  have hZ := onZ_cut hfar hε (show ε ≤ δ by linarith) (by linarith) hχ1
    (fun x hx => hχ0 x (hb1.trans hx)) Y G (fun ξ hξ x hx => by
      show fs (ξ + x) (((ε ^ κ : ℝ) : ℂ) • G' ξ) = _
      rw [map_smul, hG1 ξ hξ x hx, smul_eq_mul]
      rcases le_total |x / ε| b with h | h
      · have := hY ξ hξ (x / ε) (h.trans hb1)
        rw [mul_div_cancel₀ _ hε.ne'] at this
        rw [this]; ring
      · rw [hχ0 _ h]; ring)
  refine (dE_le hZ).trans ?_
  have eq1 : incl hsκ.le P - (Y - ∑ ξ ∈ E, G ξ) = W - Q + ∑ ξ ∈ E, G ξ := by
    simp only [Y]; abel
  rw [eq1, map_add, map_sub]
  have n1 : ‖J W‖ ≤ (∑ i, ‖Cc i‖ * |m i| ^ s + τ / 2) * ε ^ ((κ:ℝ) - s) := by
    have : J W = ((ε ^ κ : ℝ) : ℂ) • ∑ i, Cc i • (L1w.E (n i ε) : As s) := by
      show J (((ε ^ κ : ℝ) : ℂ) • ∑ i, Cc i • J.symm (L1w.E (n i ε) : As s)) = _
      rw [map_smul, map_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearEquiv.apply_symm_apply]
    rw [this, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hκs]
    calc _ ≤ ε ^ ((κ:ℝ) - s) * ε ^ s * ∑ i, ‖Cc i‖ * ws s (n i ε) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
            (by positivity)
          rw [norm_smul, norm_E]
      _ = ε ^ ((κ:ℝ) - s) * ∑ i, ‖Cc i‖ * (ε + |ε * n i ε|) ^ s := by
          rw [mul_assoc, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← scale_ws hε]; ring
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right e2.le hA.le
  have n2 : ‖J Q‖ ≤ (τ / 2) * ε ^ ((κ:ℝ) - s) := by
    have hw : ∀ ξ, ∀ j ∈ Finset.range ν, ‖w ξ j‖ ≤ ε ^ ((κ:ℝ) - s) *
        (Real.sqrt 2 * (ε ^ (s - j) * ∑ i, ‖Cc i‖ * |ε * n i ε| ^ j)) := by
      intro ξ j _
      simp only [w]
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ε ^ κ),
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le, Complex.norm_natCast]
      have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
      have h1 : ‖∑ i, Cc i * (β * ze ξ ^ n i ε * (Complex.I * n i ε) ^ j +
          α * conj (ze ξ ^ n i ε) * (-(Complex.I * n i ε)) ^ j)‖ ≤
          Real.sqrt 2 * ∑ i, ‖Cc i‖ * |(n i ε : ℝ)| ^ j := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        have h2 : ‖β * ze ξ ^ n i ε * (Complex.I * n i ε) ^ j +
            α * conj (ze ξ ^ n i ε) * (-(Complex.I * n i ε)) ^ j‖ ≤
            Real.sqrt 2 * |(n i ε : ℝ)| ^ j := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, ze_norm, norm_pow, norm_pow,
            norm_neg, norm_mul, Complex.norm_I, Complex.norm_intCast, ← ab_norm]; ring
        calc _ ≤ ‖Cc i‖ * (Real.sqrt 2 * |(n i ε : ℝ)| ^ j) :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = _ := by ring
      set Sg := ∑ i, ‖Cc i‖ * |(n i ε : ℝ)| ^ j
      have hS0 : 0 ≤ Sg := Finset.sum_nonneg fun i _ => by positivity
      have hδj : δ ^ j ≤ 1 := pow_le_one₀ hδ.le hδ1
      have e5 : ε ^ κ * Sg = ε ^ ((κ:ℝ) - s) * (ε ^ (s - j) * ∑ i, ‖Cc i‖ * |ε * n i ε| ^ j) := by
        have h6 : ∑ i, ‖Cc i‖ * |ε * n i ε| ^ j = ε ^ j * Sg := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_pos hε, mul_pow]; ring
        have h7 : ε ^ s = ε ^ (s - j) * ε ^ j := by
          rw [← Real.rpow_natCast ε j, ← Real.rpow_add hε, sub_add_cancel]
        rw [h6, hκs, h7]; ring
      calc _ ≤ ε ^ κ * (Real.sqrt 2 * Sg) / 1 * 1 := by gcongr
        _ = Real.sqrt 2 * (ε ^ κ * Sg) := by ring
        _ = _ := by rw [e5]; ring
    refine (norm_J_le Q).trans ?_
    have h8 : ‖Q‖ ≤ ε ^ ((κ:ℝ) - s) * ∑ ξ ∈ E, ∑ j ∈ Finset.range ν,
        (Real.sqrt 2 * (ε ^ (s - j) * ∑ i, ‖Cc i‖ * |ε * n i ε| ^ j)) * ‖ej s δ ξ j‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_smul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw ξ j hj) (norm_nonneg _)
    calc _ ≤ Real.sqrt 2 * _ := mul_le_mul_of_nonneg_left h8 (Real.sqrt_nonneg _)
      _ = ε ^ ((κ:ℝ) - s) * (Real.sqrt 2 * ∑ ξ ∈ E, ∑ j ∈ Finset.range ν,
        (Real.sqrt 2 * (ε ^ (s - j) * ∑ i, ‖Cc i‖ * |ε * n i ε| ^ j)) * ‖ej s δ ξ j‖) := by ring
      _ ≤ ε ^ ((κ:ℝ) - s) * (τ / 2) := mul_le_mul_of_nonneg_left e3.le hA.le
      _ = _ := mul_comm _ _
  have n3 : ‖J (∑ ξ ∈ E, G ξ)‖ ≤ Real.sqrt 2 * (E.card * (C * (M + τ))) * ε ^ ((κ:ℝ) - s) := by
    refine (norm_J_le _).trans ?_
    have h9 : ‖∑ ξ ∈ E, G ξ‖ ≤ E.card * (C * (M + τ) * ε ^ ((κ:ℝ) - s)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun ξ hξ => ?_).trans
        (le_of_eq (nsmul_eq_mul _ _)))
      show ‖((ε ^ κ : ℝ) : ℂ) • G' ξ‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ ε ^ κ * (C * ε ^ (-s) * (M + τ)) := mul_le_mul_of_nonneg_left (hG2 ξ hξ) (by positivity)
        _ = C * (M + τ) * (ε ^ ((κ:ℝ) - s)) * (ε ^ s * ε ^ (-s)) := by rw [hκs]; ring
        _ = _ := by rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, mul_one]
    calc _ ≤ Real.sqrt 2 * _ := mul_le_mul_of_nonneg_left h9 (Real.sqrt_nonneg _)
      _ = _ := by ring
  calc _ ≤ ‖J W - J Q‖ + ‖J (∑ ξ ∈ E, G ξ)‖ := norm_add_le _ _
    _ ≤ ‖J W‖ + ‖J Q‖ + ‖J (∑ ξ ∈ E, G ξ)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := add_le_add (add_le_add n1 n2) n3
    _ = _ := by ring

/-- `b_τ` (nhân với `i^{-τ}`), viết theo `z = e^{iθ}`. -/
noncomputable def bt (κ : ℕ) (z : ℂ) : ℂ := β * z + (-1) ^ κ * α * conj z

theorem bt_gp (κ k : ℕ) (z : ℂ) (w : ℝ) :
    (β * z * gr k w + α * conj z * gr k (-w)) + (-1) ^ κ * (β * z * gr k (-w) + α * conj z * gr k w) =
      2 * (bt κ z * gp κ k w) := by
  have h : ((-1:ℂ) ^ κ) * (-1) ^ κ = 1 := by rw [← mul_pow]; simp
  unfold bt gp
  linear_combination -(α * conj z * gr k (-w)) * h

/-- Cận trên chung. -/
theorem upper_core {E : Finset ℝ} (hE : Set.InjOn ze E) {κ : ℕ} (hsκ : s < κ) (F : As (κ:ℝ))
    (hF : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t F) ξ = 0) {r g : ℝ} (hr : 0 ≤ r)
    (hB : InB s κ r (pk κ)) {Rn : ℕ} (c : Fin Rn → ℂ) (z : Fin Rn → E → ℂ) (hz : ∀ l, z l ∈ KE E)
    (hrep : ∀ ξ : E, iteratedDeriv κ (fun t => fs t F) ξ = ∑ l, c l * (it κ * bt κ (z l ξ)))
    (hg : ∑ l, ‖c l‖ ≤ g) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), dE E ε (incl hsκ.le F) ≤ (r * g + τ) * ε ^ ((κ:ℝ) - s) := by
  classical
  have hg0 : 0 ≤ g := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hg
  have hs0 := hs.out
  obtain ⟨δ, hδ, hδ2, hfar⟩ := uniform_far E hE
  -- ρ
  obtain ⟨ρ, hρ1, hρ2, hρ⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ρ ≤ 2 ∧ ρ ^ ((κ:ℝ) - s) * r * g ≤ r * g + τ / 4 := by
    have h1 : Tendsto (fun ρ : ℝ => ρ ^ ((κ:ℝ) - s) * r * g) (𝓝[>] 1) (𝓝 (1 ^ ((κ:ℝ) - s) * r * g)) :=
      (((Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.mono_left
        nhdsWithin_le_nhds).mul_const _).mul_const _
    rw [Real.one_rpow, one_mul] at h1
    obtain ⟨ρ, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (show r * g < r * g + τ / 4 by linarith))).and
      (Ioc_mem_nhdsGT (show (1:ℝ) < 2 by norm_num))).exists
    exact ⟨ρ, h3.1, h3.2, h2.le⟩
  set b := (1 + ρ) / 4 with hb
  have hb0 : 0 < b := by linarith
  have hb2 : 1 / 2 < b := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hbρ : b < ρ / 2 := by linarith
  -- χ
  let ψ : ContDiffBump (0:ℝ) := ⟨1 / 2, (1 / 2 + b) / 2, by norm_num, by linarith⟩
  set χ : ℝ → ℂ := fun x => (ψ x : ℂ)
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := Complex.ofRealCLM.contDiff.comp ψ.contDiff
  have hχ1 : ∀ x, |x| ≤ 1 / 2 → χ x = 1 := fun x hx => by
    have : ψ x = 1 := ψ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])
    simp [χ, this]
  have hsupp : tsupport χ ⊆ Set.Ioo (-b) b := by
    have h1 : tsupport χ ⊆ Metric.closedBall 0 ((1 / 2 + b) / 2) := by
      refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
      by_contra h
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at h
      apply hx
      have : ψ x = 0 := ψ.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact h.le)
      simp [χ, this]
    intro x hx
    have := h1 hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    exact abs_lt.1 (by linarith)
  obtain ⟨L, hL⟩ := exists_nat_gt (s + 1)
  obtain ⟨C, hC, ε₀, hε₀, hloc⟩ := jet_local (show -b < b by linarith) hL (smn hχs L) hsupp
  obtain ⟨C2, hC2, ε₁, hε₁, hup⟩ := dE_upper hE hsκ
  -- cận của pk và v
  have hpkb : ∀ i ∈ Finset.range (L + 1), ∃ p, ∀ x ∈ Set.Icc (-1:ℝ) 1, ‖iteratedDeriv i (pk κ) x‖ ≤ p :=
    fun i _ => isCompact_Icc.exists_bound_of_continuousOn (smi (pk_smooth κ) i).continuous.continuousOn
  choose! p hp using hpkb
  set P0 := 1 + ∑ i ∈ Finset.range (L + 1), |p i|
  have hP00 : 0 < P0 := by positivity
  have hP0 : ∀ i ≤ L, ∀ x, |x| ≤ b → ‖iteratedDeriv i (pk κ) x‖ ≤ P0 := fun i hi x hx => by
    have h1 := hp i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) x (abs_le.1 (hx.trans hb1))
    have h2 := Finset.single_le_sum (f := fun i => |p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have h3 := le_abs_self (p i)
    linarith
  set v : ℝ → ℂ := fun ξ => iteratedDeriv κ (fun t => fs t F) ξ
  set B0 := 1 + ∑ ξ ∈ E, ‖v ξ‖
  have hB00 : 0 < B0 := by positivity
  have hB0 : ∀ ξ ∈ E, ‖v ξ‖ ≤ B0 := fun ξ hξ => by
    have := Finset.single_le_sum (f := fun ξ => ‖v ξ‖) (fun _ _ => norm_nonneg _) hξ
    linarith
  set Kc := Real.sqrt 2 * (E.card * C) + 1
  have hKc : 0 < Kc := by positivity
  set τ1 := τ / (8 * Kc)
  have hτ1 : 0 < τ1 := by positivity
  set δ0 := min (τ1 / (2 * P0)) (τ / (4 * C2))
  have hδ0 : 0 < δ0 := by positivity
  set δ1 := τ1 / (2 * B0)
  have hδ1 : 0 < δ1 := by positivity
  obtain ⟨N, a, l, hl, ha, hcl⟩ := smooth_approx hsκ hB hρ1 hb0 hbρ hb1 L hδ1
  obtain ⟨P, T, hPj, hPn, hPv, hPl⟩ := nice hδ hδ2 hfar F hF hδ0
  -- tần số
  let ι := Fin Rn × Fin N × Bool
  let sg : Bool → ℝ := fun x => if x then 1 else -1
  let m : ι → ℝ := fun i => sg i.2.2 * l i.2.1
  have hph : ∀ i : ι, ∃ n : ℝ → ℤ, Tendsto (fun ε => ε * n ε) (𝓝[>] 0) (𝓝 (m i)) ∧
      ∀ ξ : E, Tendsto (fun ε => ze ξ ^ n ε) (𝓝[>] 0) (𝓝 (z i.1 ξ)) := fun i => phase_fun (hz i.1) (m i)
  choose n hn hζ using hph
  let Cc : ι → ℂ := fun i => c i.1 * a i.2.1 * ((l i.2.1 ^ (-s) : ℝ) : ℂ) / 2 *
    (if i.2.2 then 1 else (-1) ^ κ)
  let ζ : ι → ℝ → ℂ := fun i ξ => if h : ξ ∈ E then z i.1 ⟨ξ, h⟩ else 0
  have hcost : ∑ i, ‖Cc i‖ * |m i| ^ s ≤ r * g + τ / 4 := by
    have e : ∑ i, ‖Cc i‖ * |m i| ^ s = (∑ i, ‖c i‖) * ∑ j, ‖a j‖ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : l j ^ (-s) * l j ^ s = 1 := by
        rw [← Real.rpow_add (hl j), neg_add_cancel, Real.rpow_zero]
      have h2 : ∀ x : Bool, ‖Cc (i, j, x)‖ * |m (i, j, x)| ^ s = ‖c i‖ * ‖a j‖ / 2 := by
        intro x
        have h3 : |m (i, j, x)| = l j := by
          cases x <;> simp [m, sg, abs_of_pos (hl j)]
        have h4 : ‖Cc (i, j, x)‖ = ‖c i‖ * ‖a j‖ * l j ^ (-s) / 2 := by
          have h5 : ‖(if x then 1 else (-1) ^ κ : ℂ)‖ = 1 := by cases x <;> simp
          show ‖c i * a j * ((l j ^ (-s) : ℝ) : ℂ) / 2 * (if x then 1 else (-1) ^ κ)‖ = _
          rw [norm_mul, h5, mul_one, norm_div, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (hl j).le _)]; simp
        rw [h3, h4]; linear_combination (‖c i‖ * ‖a j‖ / 2) * h1
      rw [Fintype.sum_bool, h2, h2]; ring
    rw [e]
    have h0 : 0 ≤ ∑ j, ‖a j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc _ ≤ g * (ρ ^ ((κ:ℝ) - s) * r) := mul_le_mul hg ha h0 hg0
      _ = ρ ^ ((κ:ℝ) - s) * r * g := by ring
      _ ≤ _ := hρ
  -- hàm giới hạn
  let TT : ℝ → ℂ := fun x => ∑ j, a j * ((l j ^ (-s) : ℝ) : ℂ) * gp κ ⌈s⌉₊ (l j * x) - it κ * pk κ x
  have hTT : ContDiff ℝ (⊤ : ℕ∞) TT :=
    (ContDiff.sum fun j _ => contDiff_const.mul (gp_smooth κ _ _)).sub (contDiff_const.mul (pk_smooth κ))
  have hV : ∀ ξ ∈ E, ∀ i ≤ L, ∀ x, |x| ≤ b → ‖iteratedDeriv i (fun x =>
      (∑ n ∈ T, ((F n * ze ξ ^ n) * (Complex.I * n) ^ κ) * pk κ x) -
      ∑ i, (Cc i * β * ζ i ξ * gr ⌈s⌉₊ (m i * x) +
        Cc i * α * conj (ζ i ξ) * gr ⌈s⌉₊ (-m i * x))) x‖ ≤ τ1 := by
    intro ξ hξ i hi x hx
    set S := ∑ q, c q * bt κ (z q ⟨ξ, hξ⟩)
    have hvS : v ξ = it κ * S := by
      rw [show v ξ = _ from hrep ⟨ξ, hξ⟩, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hSn : ‖S‖ ≤ B0 := by
      have := hB0 ξ hξ; rwa [hvS, norm_mul, it_norm, one_mul] at this
    set vT := ∑ n ∈ T, F n * ze ξ ^ n * (Complex.I * n) ^ κ
    have e : (fun x : ℝ => (∑ n ∈ T, ((F n * ze ξ ^ n) * (Complex.I * n) ^ κ) * pk κ x) -
        ∑ i, (Cc i * β * ζ i ξ * gr ⌈s⌉₊ (m i * x) +
          Cc i * α * conj (ζ i ξ) * gr ⌈s⌉₊ (-m i * x))) =
        fun x => -(v ξ - vT) * pk κ x + (-S) * TT x := by
      funext x
      have e1 : ∑ i, (Cc i * β * ζ i ξ * gr ⌈s⌉₊ (m i * x) +
          Cc i * α * conj (ζ i ξ) * gr ⌈s⌉₊ (-m i * x)) =
          S * ∑ j, a j * ((l j ^ (-s) : ℝ) : ℂ) * gp κ ⌈s⌉₊ (l j * x) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]
        have hz1 : ∀ y : Bool, ζ (q, j, y) ξ = z q ⟨ξ, hξ⟩ := fun y => dif_pos hξ
        have hm1 : m (q, j, true) = l j := by simp [m, sg]
        have hm2 : m (q, j, false) = -l j := by simp [m, sg]
        have hc1 : Cc (q, j, true) = c q * a j * ((l j ^ (-s) : ℝ) : ℂ) / 2 := by simp [Cc]
        have hc2 : Cc (q, j, false) = c q * a j * ((l j ^ (-s) : ℝ) : ℂ) / 2 * (-1) ^ κ := by simp [Cc]
        rw [hz1, hm1, hm2, hc1, hc2, neg_neg, neg_mul]
        linear_combination (c q * a j * ((l j ^ (-s) : ℝ) : ℂ) / 2) *
          bt_gp κ ⌈s⌉₊ (z q ⟨ξ, hξ⟩) (l j * x)
      rw [e1, ← Finset.sum_mul, hvS]
      simp only [TT, vT]; ring
    rw [e, iteratedDeriv_fun_add (smn (contDiff_const.mul (pk_smooth κ)) i).contDiffAt
      (smn (contDiff_const.mul hTT) i).contDiffAt, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
    have h1 : ‖v ξ - vT‖ ≤ τ1 / (2 * P0) := (hPv ξ hξ).trans (min_le_left _ _)
    calc _ ≤ ‖-(v ξ - vT) * iteratedDeriv i (pk κ) x‖ + ‖(-S) * iteratedDeriv i TT x‖ :=
          norm_add_le _ _
      _ ≤ τ1 / (2 * P0) * P0 + B0 * δ1 := by
          rw [norm_mul, norm_mul, norm_neg, norm_neg]
          exact add_le_add (mul_le_mul h1 (hP0 i hi x hx) (norm_nonneg _) (by positivity))
            (mul_le_mul hSn (hcl i hi x hx) (norm_nonneg _) hB00.le)
      _ = τ1 := by simp only [δ1]; field_simp; ring
  have main := assemble hsκ hδ hδ2 hfar hb0 hb1 hsupp hχ1 hC hε₀ hloc P T (fun ξ n => F n * ze ξ ^ n)
    hPl Cc m ζ n hn (fun i ξ hξ => by
      show Tendsto _ _ (𝓝 (if h : ξ ∈ E then z i.1 ⟨ξ, h⟩ else 0))
      rw [dif_pos hξ]; exact hζ i ⟨ξ, hξ⟩) hV hτ1
  have hFP : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t (F - P)) ξ = 0 := by
    intro ξ hξ j hj
    have hj' : (j:ℝ) ≤ κ := by exact_mod_cast hj.le
    have h1 := hF ξ hξ j hj
    have h2 := hPj ξ hξ j hj
    rw [iter_fs hj'] at h1 h2 ⊢
    rw [Dj_sub hj', h1, h2, sub_zero]
  filter_upwards [main, Ioc_mem_nhdsGT hε₁] with ε h1 h2
  have hA : 0 ≤ ε ^ ((κ:ℝ) - s) := Real.rpow_nonneg h2.1.le _
  have h3 := hup (F - P) hFP ε h2.1 h2.2
  have h4 : dE E ε (incl hsκ.le F) ≤ dE E ε (incl hsκ.le P) + dE E ε (incl hsκ.le (F - P)) := by
    have : incl hsκ.le F = incl hsκ.le P + incl hsκ.le (F - P) := L1w.A.ext fun n => by
      show F n = P n + (F n - P n); ring
    rw [this]; exact dE_add _ _ _ _
  have h5 : C2 * ‖F - P‖ ≤ τ / 4 := by
    calc _ ≤ C2 * (τ / (4 * C2)) := mul_le_mul_of_nonneg_left (hPn.trans (min_le_right _ _)) hC2.le
      _ = _ := by field_simp
  have h6 : Real.sqrt 2 * (E.card * (C * (τ1 + τ1))) ≤ τ / 4 := by
    have : Real.sqrt 2 * (E.card * (C * (τ1 + τ1))) = (Kc - 1) * (2 * τ1) := by
      simp only [Kc]; ring
    rw [this]
    calc _ ≤ Kc * (2 * τ1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = τ / 4 := by simp only [τ1]; field_simp; ring
  have h7 : τ1 ≤ τ / 8 := by
    refine div_le_div_of_nonneg_left hτ.le (by norm_num) ?_
    have : 1 ≤ Kc := by
      have : 0 ≤ Real.sqrt 2 * (E.card * C) := by positivity
      linarith
    linarith
  calc _ ≤ _ := h4
    _ ≤ (∑ i, ‖Cc i‖ * |m i| ^ s + Real.sqrt 2 * (E.card * (C * (τ1 + τ1))) + τ1) * ε ^ ((κ:ℝ) - s) +
        C2 * ‖F - P‖ * ε ^ ((κ:ℝ) - s) := add_le_add h1 h3
    _ = (∑ i, ‖Cc i‖ * |m i| ^ s + Real.sqrt 2 * (E.card * (C * (τ1 + τ1))) + τ1 + C2 * ‖F - P‖) *
        ε ^ ((κ:ℝ) - s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hA

end AS

#print axioms AS.upper_core
