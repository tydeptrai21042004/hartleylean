import KQ6_0_BoTro_As
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bổ đề 6.1 (jet:cut): các bước sơ cấp

Kiểm chứng ba bước tính: so sánh trọng `1+|n| ≤ ε⁻¹(1+ε|n|)`, phép dịch chỉ số, cận phần dư Taylor
của `e^{-izx}`. Hai bất đẳng thức (jet:local), (jet:tail) ở dạng đầy đủ là `jet_local`,
`jet_tail` ở cuối tệp.
-/

open Complex Real Finset

namespace S6Order

/-- [Bổ đề jet:cut] `1+|n| ≤ ε⁻¹(1+ε|n|)` khi `0<ε≤1`. -/
theorem cut_weight {ε x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 0 ≤ x) :
    1 + x ≤ ε⁻¹ * (1 + ε * x) := by
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  have : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε1
  linarith

/-- [Bổ đề jet:cut] phép dịch chỉ số Fourier:
`1+|ℓ+n| ≤ ε⁻¹(1+|nε|)(1+ε|ℓ|)` khi `0<ε≤1`. -/
theorem cut_shift {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (l n : ℝ) :
    1 + |l + n| ≤ ε⁻¹ * (1 + |n * ε|) * (1 + ε * |l|) := by
  have h1 : |l + n| ≤ |l| + |n| := abs_add_le l n
  rw [abs_mul, abs_of_pos hε]
  have hl := abs_nonneg l; have hn := abs_nonneg n
  have key : ε * (1 + |l| + |n|) ≤ (1 + |n| * ε) * (1 + ε * |l|) := by
    nlinarith [mul_nonneg (mul_nonneg hn hε.le) (mul_nonneg hε.le hl)]
  have : 1 + |l| + |n| ≤ ε⁻¹ * ((1 + |n| * ε) * (1 + ε * |l|)) := by
    rw [le_inv_mul_iff₀ hε]; linarith
  calc 1 + |l + n| ≤ 1 + |l| + |n| := by linarith
    _ ≤ _ := by rw [mul_assoc]; exact this

/-- [Bổ đề jet:cut] cận Taylor của `R_z(x)=e^{-izx}-Σ_{j<κ}(-izx)^j/j!` khi `|zx| ≤ 1`:
`|R_z(x)| ≤ |zx|^κ (κ+1)/(κ!·κ)`. -/
theorem cut_remainder (z x : ℝ) (h : |z * x| ≤ 1) {κ : ℕ} (hκ : 0 < κ) :
    ‖Complex.exp (-(I * (z * x))) -
        ∑ j ∈ range κ, (-(I * (z * x))) ^ j / (j.factorial : ℂ)‖ ≤
      |z * x| ^ κ * ((κ.succ : ℝ) * (κ.factorial * κ : ℝ)⁻¹) := by
  have hn : ‖(-(I * ((z * x : ℝ) : ℂ)))‖ = |z * x| := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have := Complex.exp_bound (x := -(I * ((z * x : ℝ) : ℂ))) (by rw [hn]; exact h) hκ
  rw [hn] at this
  simpa using this

end S6Order

#print axioms S6Order.cut_weight
#print axioms S6Order.cut_shift
#print axioms S6Order.cut_remainder

/-!
# Bổ đề 6.1 đầy đủ

`jet_local` là (jet:local), `jet_tail` là (jet:tail). Hàm "mở rộng bằng không ngoài cung" là phần tử
`G ∈ A_s` có `G(ξ+x) = χ(x/ε)V(x/ε)` khi `|x| ≤ π`.
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology

variable {s : ℝ} [hs : Fact (0 ≤ s)]

theorem exists_bound {R : ℝ} {φ : ℝ → ℂ} {L : ℕ} (h : ContDiff ℝ L φ) (h0 : ∀ x, R < |x| → φ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ L, ∀ x, ‖iteratedDeriv j φ x‖ ≤ C := by
  have h1 : ∀ j, j ≤ L → ∃ C, ∀ x, ‖iteratedDeriv j φ x‖ ≤ C := fun j hj =>
    (h.continuous_iteratedDeriv j (by exact_mod_cast hj)).bounded_above_of_compact_support
      (supp_cpt fun x hx => iter_zero h0 j hx)
  choose! C hC using h1
  refine ⟨1 + ∑ j ∈ Finset.range (L + 1), |C j|, by positivity, fun j hj x => ?_⟩
  have h2 := Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have := (hC j hj x).trans (le_abs_self _)
  linarith

theorem cut_of_bound {R M : ℝ} {φ : ℝ → ℂ} {L : ℕ} (h : ContDiff ℝ L φ)
    (h0 : ∀ x, R < |x| → φ x = 0) (hM : ∀ j ≤ L, ∀ x, ‖iteratedDeriv j φ x‖ ≤ M) : Cut L R M φ :=
  ⟨h, h0, fun x => by simpa using hM 0 (Nat.zero_le _) x, hM L le_rfl⟩

/-- Tích `χV` với `V ∈ C^L(I)`. -/
theorem cut_mul {p q R : ℝ} (hpq : p < q) (hR : ∀ x ∈ Set.Icc p q, |x| ≤ R) {χ : ℝ → ℂ} {L : ℕ}
    (hχ : ContDiff ℝ L χ) (hsupp : tsupport χ ⊆ Set.Ioo p q) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ j ≤ L, ∀ x, ‖iteratedDeriv j χ x‖ ≤ C) {V : ℝ → ℂ} (hV : ContDiffOn ℝ L V (Set.Icc p q))
    {M : ℝ} (hM : ∀ j ≤ L, ∀ x ∈ Set.Icc p q, ‖iteratedDerivWithin j V (Set.Icc p q) x‖ ≤ M) :
    Cut L R (2 ^ L * C * M) (fun x => χ x * V x) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) p ⟨le_rfl, hpq.le⟩)
  have hout : ∀ x, x ∉ Set.Ioo p q → (fun x => χ x * V x) =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    have := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)
    filter_upwards [this] with y hy
    rw [hy]; simp
  have hVo : ContDiffOn ℝ L V (Set.Ioo p q) := hV.mono Set.Ioo_subset_Icc_self
  have hsm : ContDiff ℝ L (fun x => χ x * V x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Set.Ioo p q
    · exact hχ.contDiffAt.mul (hVo.contDiffAt (isOpen_Ioo.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x hx)
  refine cut_of_bound hsm (fun x hx => ?_) fun j hj x => ?_
  · have : x ∉ Set.Ioo p q := fun h => absurd (hR x (Set.Ioo_subset_Icc_self h)) (not_le.2 hx)
    exact (hout x this).eq_of_nhds
  · by_cases hx : x ∈ Set.Ioo p q
    · have h1 := norm_iteratedFDerivWithin_mul_le (n := j) hχ.contDiffOn hVo
        isOpen_Ioo.uniqueDiffOn hx (by exact_mod_cast hj)
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioo hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        at h1
      refine h1.trans ?_
      have h2 : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i χ (Set.Ioo p q) x‖ *
          ‖iteratedFDerivWithin ℝ (j - i) V (Set.Ioo p q) x‖ ≤ (j.choose i : ℝ) * (C * M) := by
        intro i hi
        have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioo hx,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_assoc]
        have e : (Set.Ioo p q : Set ℝ) =ᶠ[𝓝 x] Set.Icc p q := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
          exact propext ⟨fun _ => Set.Ioo_subset_Icc_self hy, fun _ => hy⟩
        rw [iteratedFDerivWithin_congr_set e, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hC i (hi'.trans hj) x)
          (hM (j - i) ((Nat.sub_le _ _).trans hj) x (Set.Ioo_subset_Icc_self hx))
          (norm_nonneg _) hC0) (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC0 hM0)
      push_cast; exact pow_le_pow_right₀ (by norm_num) hj
    · rw [(hout x hx).iteratedDeriv_eq j]
      simp only [iteratedDeriv_const]
      split_ifs <;> (rw [norm_zero]; positivity)

theorem CL_pos {L : ℕ} (hL : s + 1 < L) : 0 < CL L s := by
  have : 0 < (L:ℝ) - s - 1 := by linarith
  unfold CL; positivity

/-- [Bổ đề 6.1, (jet:local)] -/
theorem jet_local {p q : ℝ} (hpq : p < q) {χ : ℝ → ℂ} {L : ℕ} (hL : s + 1 < L)
    (hχ : ContDiff ℝ L χ) (hsupp : tsupport χ ⊆ Set.Ioo p q) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ξ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ V : ℝ → ℂ, ContDiffOn ℝ L V (Set.Icc p q) →
      ∀ M : ℝ, (∀ j ≤ L, ∀ x ∈ Set.Icc p q, ‖iteratedDerivWithin j V (Set.Icc p q) x‖ ≤ M) →
      ∃ G : As s, (∀ x, |x| ≤ Real.pi → fs (ξ + x) G = χ (x / ε) * V (x / ε)) ∧
        ‖G‖ ≤ C * ε ^ (-s) * M := by
  set R := max |p| |q| + 1
  have hR0 : 0 < R := by positivity
  have hR : ∀ x ∈ Set.Icc p q, |x| ≤ R := fun x hx =>
    (abs_le_max_abs_abs hx.1 hx.2).trans (by simp [R])
  have hz : ∀ x, R < |x| → χ x = 0 := fun x hx => by
    by_contra h
    exact absurd (hR x (Set.Ioo_subset_Icc_self (hsupp (subset_tsupport _ h)))) (not_le.2 hx)
  obtain ⟨C, hC0, hC⟩ := exists_bound hχ hz
  have hp := Real.pi_pos
  have hCL := CL_pos (s := s) hL
  refine ⟨2 ^ (L + 2) * R * (2 ^ L * C) * CL L s, by positivity, min 1 (1 / R),
    by positivity, fun ξ ε hε hε0 V hV M hM => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) p ⟨le_rfl, hpq.le⟩)
  have hc := cut_mul hpq hR hχ hsupp hC0.le hC hV hM
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have hRε : R * ε < Real.pi := by
    have := hε0.trans (min_le_right _ _)
    rw [le_div_iff₀ hR0, mul_comm] at this
    linarith [Real.pi_gt_three]
  refine ⟨cut s (fun x => χ x * V x) ε ξ, fun x hx => cut_fs hL hR0.le (by positivity) hc hε hε1 hRε
    ξ hx, (cut_norm hL hR0.le (by positivity) hc hε hε1 ξ).trans (le_of_eq (by ring))⟩

/-! ### (jet:tail) -/

/-- `g_k(w) = e^{iw} - Σ_{j<k} (iw)^j/j!`. -/
noncomputable def gr (k : ℕ) (w : ℝ) : ℂ :=
  Complex.exp (Complex.I * w) - ∑ j ∈ Finset.range k, (Complex.I * w) ^ j / (j.factorial : ℂ)

theorem gr_norm (k : ℕ) (w : ℝ) : ‖gr k w‖ ≤ |w| ^ k * Real.exp |w| := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I * w) k
  rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this

theorem gr_contDiff (k : ℕ) {n : ℕ∞} : ContDiff ℝ n (gr k) := by
  have h : ContDiff ℝ n fun w : ℝ => Complex.I * (w : ℂ) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact h.cexp.sub (ContDiff.sum fun j _ => (h.pow j).div_const _)

theorem gr_deriv (k : ℕ) (w : ℝ) : HasDerivAt (gr k) (Complex.I * gr (k - 1) w) w := by
  have h : HasDerivAt (fun w : ℝ => Complex.I * (w : ℂ)) Complex.I w := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul Complex.I
  have h1 : HasDerivAt (fun w : ℝ => ∑ j ∈ Finset.range k, (Complex.I * (w:ℂ)) ^ j / (j.factorial : ℂ))
      (∑ j ∈ Finset.range k, ((j : ℂ) * (Complex.I * w) ^ (j - 1) * Complex.I) / (j.factorial : ℂ)) w :=
    HasDerivAt.fun_sum fun j _ => (h.pow j).div_const _
  have h2 : HasDerivAt (gr k) (Complex.exp (Complex.I * w) * Complex.I -
      ∑ j ∈ Finset.range k, ((j : ℂ) * (Complex.I * w) ^ (j - 1) * Complex.I) / (j.factorial : ℂ)) w :=
    h.cexp.sub h1
  refine h2.congr_deriv (Eq.symm ?_)
  unfold gr
  cases k with
  | zero => simp [mul_comm]
  | succ k =>
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, mul_sub, Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast
      have h1 : ((j:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have h2 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      field_simp

theorem gr_iter (j k : ℕ) (w : ℝ) : iteratedDeriv j (gr k) w = Complex.I ^ j * gr (k - j) w := by
  induction j generalizing k w with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ']
    have : deriv (gr k) = fun w => Complex.I * gr (k - 1) w := funext fun w => (gr_deriv k w).deriv
    rw [this, iteratedDeriv_const_mul_field, ih, Nat.sub_sub, Nat.add_comm 1 j, pow_succ]; ring

theorem gr_scaled {κ L : ℕ} {R z : ℝ} (hR : 1 ≤ R) (hz : |z| ≤ 1) {j : ℕ} {x : ℝ} (hx : |x| ≤ R) :
    ‖iteratedDeriv j (fun x : ℝ => gr κ (z * x)) x‖ ≤ |z| ^ κ * (R ^ κ * Real.exp R) := by
  rw [iteratedDeriv_comp_const_smul ((gr_contDiff κ (n := j)))]
  show ‖z ^ j • iteratedDeriv j (gr κ) (z * x)‖ ≤ _
  rw [norm_smul, gr_iter, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, one_mul,
    Real.norm_eq_abs]
  have hz0 := abs_nonneg z
  have h1 : |z * x| ≤ |z| * R := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx hz0
  have h2 : |z * x| ≤ R := h1.trans (mul_le_of_le_one_left (by linarith) hz)
  calc |z| ^ j * ‖gr (κ - j) (z * x)‖ ≤ |z| ^ j * ((|z| * R) ^ (κ - j) * Real.exp R) := by
        refine mul_le_mul_of_nonneg_left ((gr_norm _ _).trans ?_) (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 _) (Real.exp_le_exp.2 h2)
          (Real.exp_pos _).le (by positivity)
    _ = |z| ^ (j + (κ - j)) * (R ^ (κ - j) * Real.exp R) := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact pow_le_pow_of_le_one hz0 hz (by omega)
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (Nat.sub_le _ _)) (Real.exp_pos _).le

theorem norm_E_mul (n : ℤ) (G : As s) : ‖(E n : As s) * G‖ = ∑' l : ℤ, ‖G l‖ * ws s (l + n) := by
  refine (norm_def (w := ws s) _).trans ?_
  rw [← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun l => ?_
  show ‖(E n * G : As s) (l + n)‖ * ws s (l + n) = _
  congr 2
  show ∑' k, (E n : As s) k * G (l + n - k) = _
  rw [tsum_eq_single n fun k hk => by rw [E_apply, if_neg hk, zero_mul], E_apply, if_pos rfl, one_mul,
    add_sub_cancel_right]

/-- `fs t` như ánh xạ tuyến tính liên tục. -/
noncomputable def fsL (t : ℝ) : As s →L[ℂ] ℂ :=
  LinearMap.mkContinuous (fs t).toLinearMap 1 fun F => by rw [one_mul]; exact fs_le t F

theorem fsL_apply (t : ℝ) (F : As s) : fsL t F = fs t F := rfl

/-- [Bổ đề 6.1, (jet:tail)] -/
theorem jet_tail {κ : ℕ} [hκ : Fact (0 ≤ (κ:ℝ))] (hsκ : s < κ) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcs : HasCompactSupport χ) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ξ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ F : As (κ:ℝ),
      (∀ j < κ, iteratedDeriv j (fun t => fs t F) ξ = 0) →
      ∃ G : As s, (∀ x, |x| ≤ Real.pi → fs (ξ + x) G = χ (x / ε) * fs (ξ + x) F) ∧
        ‖G‖ ≤ C * ε ^ ((κ:ℝ) - s) * ‖F‖ := by
  obtain ⟨R0, hR0⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  set R := max R0 1 + 1 with hRdef
  have hR0' : R0 < R := (le_max_left R0 1).trans_lt (lt_add_one _)
  have hR1 : 1 ≤ R := (le_max_right R0 1).trans (lt_add_one _).le
  have hR : 0 < R := by linarith
  have hz : ∀ x, R < |x| → χ x = 0 := fun x hx => by
    by_contra h
    have := hR0 (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    exact absurd (this.trans hR0'.le) (not_le.2 hx)
  obtain ⟨L, hL⟩ := exists_nat_gt (s + 1)
  have hχL : ∀ n : ℕ, ContDiff ℝ n χ := fun n => hχ.of_le (by exact_mod_cast le_top)
  -- các hàm `χ(x)x^j`
  have hmon : ∀ j : ℕ, ContDiff ℝ L fun x : ℝ => χ x * (x:ℂ) ^ j := fun j =>
    (hχL L).mul (Complex.ofRealCLM.contDiff.pow j)
  have hmon0 : ∀ j : ℕ, ∀ x, R < |x| → χ x * (x:ℂ) ^ j = 0 := fun j x hx => by rw [hz x hx, zero_mul]
  choose C hC0 hC using fun j => exists_bound (hmon j) (hmon0 j)
  have hcutj : ∀ j, Cut L R (C j) fun x => χ x * (x:ℂ) ^ j := fun j =>
    cut_of_bound (hmon j) (hmon0 j) (hC j)
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound (hχL L) hz
  have hcutχ : Cut L R Cχ χ := cut_of_bound (hχL L) hz hCχ
  set B := 2 ^ (L + 2) * R * CL L s
  have hB : 0 < B := by have := CL_pos (s := s) hL; positivity
  set S := ∑ j ∈ Finset.range κ, C j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => (hC0 j).le
  set C1 := B * (2 ^ L * Cχ * (R ^ κ * Real.exp R))
  set C2 := B * (Cχ * 2 ^ s + S)
  have hC1 : 0 < C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨C1 + C2, by positivity, min 1 (1 / R), by positivity, fun ξ ε hε hε0 F hF => ?_⟩
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have hRε : R * ε < Real.pi := by
    have := hε0.trans (min_le_right _ _)
    rw [le_div_iff₀ hR, mul_comm] at this
    linarith [Real.pi_gt_three]
  have hεs : 0 < ε ^ (-s) := Real.rpow_pos_of_pos hε _
  set H : ℤ → As s := fun n => E n * cut s χ ε ξ - ze ξ ^ n • ∑ j ∈ Finset.range κ,
    ((Complex.I * ((n * ε : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) • cut s (fun x => χ x * (x:ℂ) ^ j) ε ξ
  have hHfs : ∀ n x, |x| ≤ Real.pi → fs (ξ + x) (H n) = ze ξ ^ n * (χ (x / ε) *
      gr κ (n * ε * (x / ε))) := by
    intro n x hx
    simp only [H]
    rw [map_sub, map_mul, fs_E, map_smul, map_sum, cut_fs hL hR.le hCχ0.le hcutχ hε hε1 hRε ξ hx,
      ze_add, mul_zpow, smul_eq_mul]
    have e1 : ze x ^ n = Complex.exp (Complex.I * ((n * ε * (x / ε) : ℝ) : ℂ)) := by
      rw [ze_zpow, show (n * ε * (x / ε) : ℝ) = n * x by field_simp]; congr 1; push_cast; ring
    have e2 : ∀ j ∈ Finset.range κ, fs (ξ + x) (((Complex.I * ((n * ε : ℝ) : ℂ)) ^ j /
        (j.factorial : ℂ)) • cut s (fun x => χ x * (x:ℂ) ^ j) ε ξ) =
        χ (x / ε) * ((Complex.I * ((n * ε * (x / ε) : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) := by
      intro j _
      rw [map_smul, cut_fs hL hR.le (hC0 j).le (hcutj j) hε hε1 hRε ξ hx, smul_eq_mul]
      push_cast; rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, e1]
    unfold gr; ring
  have hHn : ∀ n, ‖H n‖ ≤ (C1 + C2) * ε ^ (-s) * |n * ε| ^ κ := by
    intro n
    set z : ℝ := n * ε
    rcases le_total |z| 1 with hz1 | hz1
    · have hcut : Cut L R (2 ^ L * Cχ * (|z| ^ κ * (R ^ κ * Real.exp R)))
          (fun x => χ x * gr κ (z * x)) := by
        have hgc : ContDiff ℝ L fun x : ℝ => gr κ (z * x) :=
          (gr_contDiff κ (n := L)).comp (contDiff_const.mul contDiff_id)
        refine cut_mul (p := -R) (q := R) (by linarith) (fun x hx => abs_le.2 hx)
          (hχL L) (fun x hx => ?_) hCχ0.le hCχ hgc.contDiffOn fun j hj x hx => ?_
        · have := hR0 hx
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
          exact abs_lt.1 (this.trans_lt hR0')
        · rw [iteratedDerivWithin_eq_iteratedDeriv
            (uniqueDiffOn_Icc (by linarith)) ((hgc.of_le (by exact_mod_cast hj)).contDiffAt) hx]
          exact gr_scaled (L := L) hR1 hz1 (abs_le.2 hx)
      have e : H n = ze ξ ^ n • cut s (fun x => χ x * gr κ (z * x)) ε ξ := ext_loc ξ fun x hx => by
        rw [hHfs n x hx, map_smul, cut_fs hL hR.le (by positivity) hcut hε hε1 hRε ξ hx, smul_eq_mul]
      rw [e, norm_smul, ze_norm, one_mul]
      refine (cut_norm hL hR.le (by positivity) hcut hε hε1 ξ).trans ?_
      calc _ = C1 * ε ^ (-s) * |z| ^ κ := by simp only [C1, B]; ring
        _ ≤ _ := by gcongr; linarith
    · have hzκ : (1 + |z|) ^ s ≤ 2 ^ s * |z| ^ κ := by
        calc (1 + |z|) ^ s ≤ (2 * |z|) ^ s :=
              Real.rpow_le_rpow (by positivity) (by linarith) hs.out
          _ = 2 ^ s * |z| ^ s := Real.mul_rpow (by norm_num) (abs_nonneg _)
          _ ≤ 2 ^ s * |z| ^ (κ:ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hz1 hsκ.le) (by positivity)
          _ = _ := by rw [Real.rpow_natCast]
      have h1 : ‖(E n : As s) * cut s χ ε ξ‖ ≤ B * (Cχ * 2 ^ s) * ε ^ (-s) * |z| ^ κ := by
        rw [norm_E_mul]
        simp only [cut_apply hL hR.le hCχ0.le hcutχ hε hε1]
        refine (cut_weighted hL hR.le hCχ0.le hcutχ hε hε1 ξ n).2.trans ?_
        rw [show ε * |(n:ℝ)| = |z| by simp only [z]; rw [abs_mul, abs_of_pos hε]; ring]
        calc _ ≤ 2 ^ (L + 2) * R * Cχ * CL L s * (ε ^ (-s) * (2 ^ s * |z| ^ κ)) := by
              have := CL_pos (s := s) hL
              gcongr
          _ = _ := by simp only [B]; ring
      have h2 : ‖ze ξ ^ n • ∑ j ∈ Finset.range κ, ((Complex.I * (z : ℂ)) ^ j / (j.factorial : ℂ)) •
          cut s (fun x => χ x * (x:ℂ) ^ j) ε ξ‖ ≤ B * S * ε ^ (-s) * |z| ^ κ := by
        rw [norm_smul, ze_norm, one_mul]
        refine (norm_sum_le _ _).trans ?_
        have h3 : ∀ j ∈ Finset.range κ, ‖((Complex.I * (z : ℂ)) ^ j / (j.factorial : ℂ)) •
            cut s (fun x => χ x * (x:ℂ) ^ j) ε ξ‖ ≤ C j * (B * ε ^ (-s) * |z| ^ κ) := by
          intro j hj
          have hj' := Finset.mem_range.1 hj
          rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_natCast]
          have h4 : |z| ^ j / (j.factorial : ℝ) ≤ |z| ^ κ :=
            (div_le_self (by positivity) (by exact_mod_cast j.factorial_pos)).trans
              (pow_le_pow_right₀ hz1 hj'.le)
          calc _ ≤ |z| ^ κ * (2 ^ (L + 2) * R * C j * CL L s * ε ^ (-s)) :=
                mul_le_mul h4 (cut_norm hL hR.le (hC0 j).le (hcutj j) hε hε1 ξ) (norm_nonneg _)
                  (by positivity)
            _ = _ := by simp only [B]; ring
        refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
        rw [← Finset.sum_mul]; simp only [S]; ring
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
      calc _ = C2 * ε ^ (-s) * |z| ^ κ := by simp only [C2]; ring
        _ ≤ _ := by gcongr; linarith
  -- cộng theo `n`
  have hpow : ∀ n : ℤ, ε ^ (-s) * |(n:ℝ) * ε| ^ κ = ε ^ ((κ:ℝ) - s) * |(n:ℝ)| ^ κ := fun n => by
    rw [abs_mul, abs_of_pos hε, mul_pow, sub_eq_neg_add, Real.rpow_add hε, Real.rpow_natCast]; ring
  have hterm : ∀ n, ‖F n • H n‖ ≤ (C1 + C2) * ε ^ ((κ:ℝ) - s) * (‖F n‖ * ws (κ:ℝ) n) := fun n => by
    rw [norm_smul]
    have h1 : |(n:ℝ)| ^ κ ≤ ws (κ:ℝ) n := pow_le_ws le_rfl n
    have h2 : 0 ≤ ε ^ ((κ:ℝ) - s) := (Real.rpow_pos_of_pos hε _).le
    calc ‖F n‖ * ‖H n‖ ≤ ‖F n‖ * ((C1 + C2) * ε ^ (-s) * |n * ε| ^ κ) :=
          mul_le_mul_of_nonneg_left (hHn n) (norm_nonneg _)
      _ = ‖F n‖ * ((C1 + C2) * (ε ^ ((κ:ℝ) - s) * |(n:ℝ)| ^ κ)) := by rw [mul_assoc, hpow]
      _ ≤ ‖F n‖ * ((C1 + C2) * (ε ^ ((κ:ℝ) - s) * ws (κ:ℝ) n)) := by gcongr
      _ = _ := by ring
  have hsum0 := F.summ.mul_left ((C1 + C2) * ε ^ ((κ:ℝ) - s))
  have hsum : Summable fun n => F n • H n := Summable.of_norm_bounded hsum0 hterm
  refine ⟨∑' n, F n • H n, fun x hx => ?_, ?_⟩
  · rw [← fsL_apply, (fsL (ξ + x)).map_tsum hsum]
    have hD : ∀ j ∈ Finset.range κ, Dj j F ξ = 0 := fun j hj => by
      have hj' := Finset.mem_range.1 hj
      rw [← iter_fs (by exact_mod_cast hj'.le)]; exact hF j hj'
    have hterm2 : ∀ n, fsL (ξ + x) (F n • H n) = χ (x / ε) * (F n * ze (ξ + x) ^ n -
        ∑ j ∈ Finset.range κ, ((x:ℂ) ^ j / (j.factorial : ℂ)) *
          (F n * ((n : ℂ) * Complex.I) ^ j * ze ξ ^ n)) := fun n => by
      rw [fsL_apply, map_smul, hHfs n x hx, smul_eq_mul, ze_add, mul_zpow]
      have e1 : (n * ε * (x / ε) : ℝ) = n * x := by field_simp
      unfold gr
      rw [e1]
      have e2 : ze x ^ n = Complex.exp (Complex.I * ((n * x : ℝ) : ℂ)) := by
        rw [ze_zpow]; congr 1; push_cast; ring
      have e3 : ∑ j ∈ Finset.range κ, ((x:ℂ) ^ j / (j.factorial : ℂ)) *
          (F n * ((n : ℂ) * Complex.I) ^ j * ze ξ ^ n) = F n * ze ξ ^ n *
          ∑ j ∈ Finset.range κ, (Complex.I * ((n * x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; rw [mul_pow, mul_pow, mul_pow]; ring
      rw [e2, e3]; ring
    rw [tsum_congr hterm2, tsum_mul_left]
    congr 1
    have hs1 : Summable fun n => F n * ze (ξ + x) ^ n :=
      (chi_summable (adm_circle (w := ws (κ:ℝ)) (ξ + x)) F).of_norm
    have hs2 : ∀ j ∈ Finset.range κ, Summable fun n : ℤ => ((x:ℂ) ^ j / (j.factorial : ℂ)) *
          (F n * ((n : ℂ) * Complex.I) ^ j * ze ξ ^ n) := fun j hj =>
      (Dj_summ (by exact_mod_cast (Finset.mem_range.1 hj).le) F ξ).mul_left _
    rw [hs1.tsum_sub (summable_sum hs2), Summable.tsum_finsetSum hs2]
    have h0 : ∑ j ∈ Finset.range κ, ∑' n : ℤ, ((x:ℂ) ^ j / (j.factorial : ℂ)) *
          (F n * ((n : ℂ) * Complex.I) ^ j * ze ξ ^ n) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [tsum_mul_left]
        have := hD j hj
        unfold Dj at this
        rw [this, mul_zero]
    rw [h0, sub_zero]; rfl
  · refine (tsum_of_norm_bounded hsum0.hasSum hterm).trans (le_of_eq ?_)
    rw [tsum_mul_left]; rfl

end AS

#print axioms AS.jet_local
#print axioms AS.jet_tail
