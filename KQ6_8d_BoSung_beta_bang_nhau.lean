import KQ6_7e_BoSung_beta

/-!
# `β_{3/2,3} = β_{1/2,2}`

* `≤`: lấy tích phân từ `0` các tổng xấp xỉ `x²/2` (đạo hàm của `K^{3/2,3}_λ` là `K^{1/2,2}_λ`);
* `≥`: lấy sai phân đối xứng bước `h` của các tổng xấp xỉ `x³/6`, co biến theo `1 - 2h` rồi cho `h → 0`.
-/

open Real Finset Filter Topology

namespace AS

theorem Kf_half_two (l x : ℝ) : Kf (1 / 2) 2 l x = l ^ (-(1 / 2) : ℝ) * (cos (l * x) - 1) := by
  have h : ∀ u, Pk 2 u = cos u := fun u => ite_eq_left (by decide)
  have hc : ⌈(1 / 2 : ℝ)⌉₊ = 1 := by rw [Nat.ceil_eq_iff one_ne_zero]; norm_num
  unfold Kf
  rw [hc, Finset.sum_range_one, iteratedDeriv_zero, h, h]; simp

theorem Kf_three_half (l x : ℝ) : Kf (3 / 2) 3 l x = l ^ (-(3 / 2) : ℝ) * (sin (l * x) - l * x) := by
  have h : ∀ u, Pk 3 u = sin u := fun u => ite_eq_right (by decide)
  have hc : ⌈(3 / 2 : ℝ)⌉₊ = 2 := by rw [Nat.ceil_eq_iff two_ne_zero]; norm_num
  unfold Kf
  rw [hc, Finset.sum_range_succ, Finset.sum_range_one, Pk_iter, Pk_iter, h, h, h]; simp

theorem Kf_deriv {l : ℝ} (hl : 0 < l) (x : ℝ) : HasDerivAt (Kf (3 / 2) 3 l) (Kf (1 / 2) 2 l x) x := by
  have e : Kf (3 / 2) 3 l = fun x => l ^ (-(3 / 2) : ℝ) * (sin (l * x) - l * x) := funext fun x => Kf_three_half l x
  have hx : HasDerivAt (fun x : ℝ => l * x) l x := by simpa using (hasDerivAt_id x).const_mul l
  rw [e, Kf_half_two]
  refine ((((Real.hasDerivAt_sin (l * x)).comp x hx).sub hx).const_mul (l ^ (-(3 / 2) : ℝ))).congr_deriv ?_
  have : l ^ (-(1 / 2) : ℝ) = l ^ (-(3 / 2) : ℝ) * l := by
    rw [← rpow_add_one hl.ne']; congr 1; norm_num
  rw [this]; ring

theorem InB_int {r : ℝ} (h : InB (1 / 2) 2 r (pk 2)) : InB (3 / 2) 3 r (pk 3) := by
  intro η hη
  obtain ⟨N, a, l, h1, h2, h3⟩ := h η hη
  refine ⟨N, a, l, h1, h2, fun x hx => ?_⟩
  let F : ℝ → ℂ := fun x => ∑ j, a j * (Kf (3 / 2) 3 (l j) x : ℂ) - pk 3 x
  have hF : ∀ y : ℝ, HasDerivAt F (∑ j, a j * (Kf (1 / 2) 2 (l j) y : ℂ) - pk 2 y) y := fun y => by
    refine HasDerivAt.sub (HasDerivAt.fun_sum fun j _ => ((Kf_deriv (h1 j) y).ofReal_comp).const_mul (a j)) ?_
    have : HasDerivAt (fun y : ℝ => y ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ)) (y ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ)) y := by
      refine ((hasDerivAt_pow 3 y).div_const _).congr_deriv ?_
      norm_num [Nat.factorial]; ring
    exact this.ofReal_comp
  have h0 : F 0 = 0 := by simp [F, Kf_three_half, pk]
  have hx' := abs_le.1 hx
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (C := η) (s := Set.Icc (-(1 / 2) : ℝ) (1 / 2))
    (fun y _ => (hF y).hasDerivWithinAt) (fun y hy => h3 y (abs_le.2 hy)) (convex_Icc _ _)
    (show (0:ℝ) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) by constructor <;> norm_num) (show x ∈ _ from ⟨hx'.1, hx'.2⟩)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this.trans (by nlinarith)

theorem beta_int_le : beta (3 / 2) 3 ≤ beta (1 / 2) 2 := by
  have : Fact ((0:ℝ) ≤ 1 / 2) := ⟨by norm_num⟩
  have : Fact ((0:ℝ) ≤ 3 / 2) := ⟨by norm_num⟩
  exact le_csInf (beta_ne (Nat.ceil_pos.2 (by norm_num)) (by norm_num)) fun r hr => beta_le hr.1 (InB_int hr.2)

theorem InB_diff {r : ℝ} (hB : InB (3 / 2) 3 r (pk 3)) {h : ℝ} (hh : 0 < h) (hh' : h < 1 / 2) :
    InB (1 / 2) 2 (r * (1 - 2 * h) ^ (-(3 / 2) : ℝ)) (pk 2) := by
  set c := 1 - 2 * h with hcd
  have hc : 0 < c := by linarith
  intro η hη
  obtain ⟨N, a, l, h1, h2, h3⟩ := hB (η * h * c ^ 2 / 2) (by positivity)
  have hcp : 0 < c ^ (-(3 / 2) : ℝ) := rpow_pos_of_pos hc _
  let S : Fin N → ℝ := fun j => sin (l j * h) / (l j * h)
  have hS : ∀ j, |S j| ≤ 1 := fun j => by
    simp only [S]; rw [abs_div]; exact div_le_one_of_le₀ abs_sin_le_abs (abs_nonneg _)
  refine ⟨N, fun j => a j * ((S j * c ^ (-(3 / 2) : ℝ) : ℝ) : ℂ), fun j => l j * c, fun j => mul_pos (h1 j) hc, ?_,
    fun x hx => ?_⟩
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((Finset.sum_mul _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right h2 hcp.le))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hcp]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hcp.le (hS j)) (norm_nonneg _)
  · let E : ℝ → ℂ := fun x => ∑ j, a j * (Kf (3 / 2) 3 (l j) x : ℂ) - pk 3 x
    set y := c * x with hy
    have hya : |y| ≤ 1 / 2 - h := by
      rw [hy, abs_mul, abs_of_pos hc]; nlinarith
    have hy2 := abs_le.1 hya
    have e1 := h3 (y + h) (abs_le.2 ⟨by linarith, by linarith⟩)
    have e2 := h3 (y - h) (abs_le.2 ⟨by linarith, by linarith⟩)
    have e3 := h3 h (abs_le.2 ⟨by linarith, by linarith⟩)
    have e4 := h3 (-h) (abs_le.2 ⟨by linarith, by linarith⟩)
    have key : ∑ j, a j * ((S j * c ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * (Kf (1 / 2) 2 (l j * c) x : ℂ) - pk 2 x =
        ((1 / (2 * h * c ^ 2) : ℝ) : ℂ) * (E (y + h) - E (y - h) - (E h - E (-h))) := by
      have k1 : ∀ j, (S j * c ^ (-(3 / 2) : ℝ)) * Kf (1 / 2) 2 (l j * c) x = 1 / (2 * h * c ^ 2) *
          (Kf (3 / 2) 3 (l j) (y + h) - Kf (3 / 2) 3 (l j) (y - h) -
            (Kf (3 / 2) 3 (l j) h - Kf (3 / 2) 3 (l j) (-h))) := fun j => by
        have hl := h1 j
        rw [Kf_half_two, Kf_three_half, Kf_three_half, Kf_three_half, Kf_three_half]
        have r1 : (l j * c) ^ (-(1 / 2) : ℝ) = l j ^ (-(3 / 2) : ℝ) * l j * c ^ (-(1 / 2) : ℝ) := by
          rw [mul_rpow hl.le hc.le, ← rpow_add_one hl.ne']; norm_num
        have r2 : c ^ (-(3 / 2) : ℝ) * c ^ (-(1 / 2) : ℝ) * c ^ 2 = 1 := by
          rw [← rpow_add hc, ← rpow_natCast, ← rpow_add hc]; norm_num
        have r3 : c ^ (-(3 / 2) : ℝ) * c ^ (-(1 / 2) : ℝ) = 1 / c ^ 2 := by
          rw [eq_div_iff (by positivity)]; exact r2
        have t1 : sin (l j * (y + h)) = sin (l j * y) * cos (l j * h) + cos (l j * y) * sin (l j * h) := by
          rw [mul_add, sin_add]
        have t2 : sin (l j * (y - h)) = sin (l j * y) * cos (l j * h) - cos (l j * y) * sin (l j * h) := by
          rw [mul_sub, sin_sub]
        have t3 : sin (l j * -h) = -sin (l j * h) := by rw [mul_neg, sin_neg]
        have t4 : l j * c * x = l j * y := by rw [hy]; ring
        rw [r1, t1, t2, t3, t4]
        simp only [S]
        have : sin (l j * h) / (l j * h) * c ^ (-(3 / 2) : ℝ) * (l j ^ (-(3 / 2) : ℝ) * l j * c ^ (-(1 / 2) : ℝ) *
            (cos (l j * y) - 1)) = c ^ (-(3 / 2) : ℝ) * c ^ (-(1 / 2) : ℝ) *
            (sin (l j * h) / h * l j ^ (-(3 / 2) : ℝ) * (cos (l j * y) - 1)) := by
          field_simp
        rw [this, r3]; field_simp; ring
      have k2 : pk 2 x = ((1 / (2 * h * c ^ 2) : ℝ) : ℂ) * (pk 3 (y + h) - pk 3 (y - h) - (pk 3 h - pk 3 (-h))) := by
        unfold pk
        simp only [← Complex.ofReal_sub, ← Complex.ofReal_mul]
        congr 1
        rw [hy]; norm_num [Nat.factorial]; field_simp; ring
      rw [k2]
      simp only [E]
      have k3 : ∀ j, a j * ((S j * c ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * (Kf (1 / 2) 2 (l j * c) x : ℂ) =
          ((1 / (2 * h * c ^ 2) : ℝ) : ℂ) * (a j * (Kf (3 / 2) 3 (l j) (y + h) : ℂ) - a j * (Kf (3 / 2) 3 (l j) (y - h) : ℂ) -
            (a j * (Kf (3 / 2) 3 (l j) h : ℂ) - a j * (Kf (3 / 2) 3 (l j) (-h) : ℂ))) := fun j => by
        rw [mul_assoc, ← Complex.ofReal_mul, k1 j]; push_cast; ring
      simp only [k3]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    show ‖∑ j, a j * ((S j * c ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * (Kf (1 / 2) 2 (l j * c) x : ℂ) - pk 2 x‖ ≤ η
    rw [key, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have t : ‖E (y + h) - E (y - h) - (E h - E (-h))‖ ≤ 4 * (η * h * c ^ 2 / 2) := by
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
      linarith
    refine (mul_le_mul_of_nonneg_left t (by positivity)).trans (le_of_eq ?_)
    field_simp; ring

/-- `β_{3/2,3} = β_{1/2,2}`. -/
theorem beta_eq : beta (3 / 2) 3 = beta (1 / 2) 2 := by
  have : Fact ((0:ℝ) ≤ 1 / 2) := ⟨by norm_num⟩
  have : Fact ((0:ℝ) ≤ 3 / 2) := ⟨by norm_num⟩
  refine le_antisymm beta_int_le ?_
  refine le_csInf (beta_ne (Nat.ceil_pos.2 (by norm_num)) (by norm_num)) ?_
  rintro r ⟨hr, hB⟩
  have hlim : Tendsto (fun h : ℝ => r * (1 - 2 * h) ^ (-(3 / 2) : ℝ)) (𝓝[>] 0) (𝓝 r) := by
    have hc : ContinuousAt (fun h : ℝ => r * (1 - 2 * h) ^ (-(3 / 2) : ℝ)) 0 :=
      continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num)))
    have := hc.tendsto
    simp only [mul_zero, sub_zero, one_rpow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num)] with h hh
  exact beta_le (mul_pos hr (rpow_pos_of_pos (by linarith [hh.2]) _)) (InB_diff hB hh.1 hh.2)

end AS

#print axioms AS.beta_eq
