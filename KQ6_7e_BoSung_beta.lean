import KQ6_7_DinhLy_jet_hat
import KQ6_7c_BoSung_enclosures

/-!
# Bổ sung cho 6.7: các bao số phát biểu cho chính `β_{s,κ}`

File `KQ6_7c` chỉ kiểm bước số học cuối; ở đây các bao được phát biểu cho hằng số `beta s κ`.

* `beta_lower_dual`: mọi chứng chỉ đối ngẫu hữu hạn `z` cho cận dưới của `β_{s,κ}` (mọi `s > 0`, `κ > s`);
* `Ln_lower_dual`, `Ln_upper_primal`: cận dưới/trên của `L_n` từ chứng chỉ hữu hạn;
* `beta_half_one`: `0.917777 < β_{1/2,1} < 0.918230`;
* `beta_half_two_lower`: `0.214848 < β_{1/2,2}`; `beta_three_halves_three_lower`: `0.215069 < β_{3/2,3}`.

Ở file này các bất đẳng thức số của chứng chỉ vẫn là GIẢ THIẾT. Các bao không còn giả thiết nào nằm ở
`KQ6_8_BoSung_bao_so_beta`; file này được giữ lại vì `KQ6_8` dùng `beta_lower_dual` và `Ln_upper_primal`.
-/

open Real Finset

namespace AS

/-! ### Cận dưới đối ngẫu tổng quát -/

/-- Nếu `|Σ z_i K_λ(x_i)| ≤ Q` với mọi `λ > 0`, `|x_i| ≤ 1/2`, thì `|Σ z_i x_i^κ/κ!| ≤ β_{s,κ} Q`. -/
theorem beta_lower_dual {s : ℝ} [Fact (0 ≤ s)] {κ : ℕ} (hν : 0 < ⌈s⌉₊) (hsκ : s < κ)
    {ι : Type*} [Fintype ι] (z x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1 / 2) {Q : ℝ} (hQ : 0 < Q)
    (hker : ∀ l > 0, |∑ i, z i * Kf s κ l (x i)| ≤ Q) :
    |∑ i, z i * (x i ^ κ / (κ.factorial : ℝ))| / Q ≤ beta s κ := by
  refine le_csInf (beta_ne hν hsκ) ?_
  rintro r ⟨hr, hB⟩
  rw [div_le_iff₀ hQ]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hZ0 : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Z := ∑ i, |z i| + 1 with hZdef
  have hZ : 0 < Z := by linarith
  obtain ⟨n, a, l, k1, k2, k3⟩ := hB (η / Z) (by positivity)
  have e1 : ((∑ i, z i * (x i ^ κ / (κ.factorial : ℝ)) : ℝ) : ℂ) =
      ∑ j, a j * ((∑ i, z i * Kf s κ (l j) (x i) : ℝ) : ℂ) -
      ∑ i, (z i : ℂ) * (∑ j, a j * (Kf s κ (l j) (x i) : ℂ) - pk κ (x i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    have : ∑ j, ∑ i, a j * ((z i : ℂ) * (Kf s κ (l j) (x i) : ℂ)) =
        ∑ j, ∑ i, (z i : ℂ) * (a j * (Kf s κ (l j) (x i) : ℂ)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [this, sub_sub_cancel]; rfl
  have e2 : |∑ i, z i * (x i ^ κ / (κ.factorial : ℝ))| =
      ‖((∑ i, z i * (x i ^ κ / (κ.factorial : ℝ)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [e2, e1]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j, ‖a j‖ * Q := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hker _ (k1 j)) (norm_nonneg _)
      _ = (∑ j, ‖a j‖) * Q := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right k2 hQ.le
  · refine (norm_sum_le _ _).trans ?_
    have h1 : 0 ≤ η / Z := by positivity
    calc _ ≤ ∑ i, |z i| * (η / Z) := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (k3 _ (hx i)) (abs_nonneg _)
      _ = (∑ i, |z i|) * (η / Z) := (Finset.sum_mul _ _ _).symm
      _ ≤ Z * (η / Z) := mul_le_mul_of_nonneg_right (by linarith) h1
      _ = η := by field_simp

/-- `0.214848 < β_{1/2,2}` từ một chứng chỉ đối ngẫu `z` trên các nút `x_i`. -/
theorem beta_half_two_lower {ι : Type*} [Fintype ι] (z x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1 / 2)
    {Q : ℝ} (hQ : 0 < Q) (hker : ∀ l > 0, |∑ i, z i * Kf (1 / 2) 2 l (x i)| ≤ Q)
    (hnum : 0.214848 * Q < ∑ i, z i * (x i ^ 2 / 2)) : 0.214848 < beta (1 / 2) 2 := by
  have : Fact ((0:ℝ) ≤ 1 / 2) := ⟨by norm_num⟩
  have hν : 0 < ⌈(1 / 2 : ℝ)⌉₊ := Nat.ceil_pos.2 (by norm_num)
  have h := beta_lower_dual (s := 1 / 2) (κ := 2) hν (by norm_num) z x hx hQ hker
  rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at h
  exact ((lt_div_iff₀ hQ).2 (hnum.trans_le (le_abs_self _))).trans_le h

/-- `0.215069 < β_{3/2,3}` từ một chứng chỉ đối ngẫu `z` trên các nút `x_i`. -/
theorem beta_three_halves_three_lower {ι : Type*} [Fintype ι] (z x : ι → ℝ)
    (hx : ∀ i, |x i| ≤ 1 / 2) {Q : ℝ} (hQ : 0 < Q)
    (hker : ∀ l > 0, |∑ i, z i * Kf (3 / 2) 3 l (x i)| ≤ Q)
    (hnum : 0.215069 * Q < ∑ i, z i * (x i ^ 3 / 6)) : 0.215069 < beta (3 / 2) 3 := by
  have : Fact ((0:ℝ) ≤ 3 / 2) := ⟨by norm_num⟩
  have hν : 0 < ⌈(3 / 2 : ℝ)⌉₊ := Nat.ceil_pos.2 (by norm_num)
  have h := beta_lower_dual (s := 3 / 2) (κ := 3) hν (by norm_num) z x hx hQ hker
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at h
  exact ((lt_div_iff₀ hQ).2 (hnum.trans_le (le_abs_self _))).trans_le h

/-! ### Chứng chỉ hữu hạn cho `L_n` (`κ = 1`, `0 < s < 1`) -/

/-- Đối ngẫu yếu: chỉ cần kiểm `|z·A(d)| ≤ P` tại các nút `d` của một lưới hữu hạn `D`. -/
theorem Ln_lower_dual {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {n : ℕ} (h : 1 ≤ n) {D : Finset ℝ}
    (h0 : (0:ℝ) ∈ D) (hT : π / hn n ∈ D) (hD : ∀ d ∈ D, 0 ≤ d) (z : Fin n → ℝ) {P : ℝ}
    (hP : ∀ d ∈ D, |∑ j, z j * Av s n d j| ≤ P)
    (hQ : 0 < P + gapD D ^ 2 / 16 * ∑ j, |z j|) :
    (∑ j, z j * xn n j) / (P + gapD D ^ 2 / 16 * ∑ j, |z j|) ≤ Ln s n (Set.Icc 0 (π / hn n)) := by
  set g := gapD D ^ 2 / 16
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0 h0)
  have hall : ∀ l ∈ Set.Icc 0 (π / hn n), |∑ j, z j * Av s n l j| ≤ P + g * ∑ j, |z j| := by
    intro l hl
    obtain ⟨a, ha, b, hb, p, q, hpq, herr⟩ := node_interp hs0 hs1 h h0 hT hD hl
    have e : ∑ j, z j * Av s n l j = p * ∑ j, z j * Av s n a j + q * ∑ j, z j * Av s n b j +
        ∑ j, z j * (Av s n l j - (p * Av s n a j + q * Av s n b j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e1 : |p * ∑ j, z j * Av s n a j| ≤ |p| * P := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hP a ha) (abs_nonneg _)
    have e2 : |q * ∑ j, z j * Av s n b j| ≤ |q| * P := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hP b hb) (abs_nonneg _)
    have e3 : |∑ j, z j * (Av s n l j - (p * Av s n a j + q * Av s n b j))| ≤ g * ∑ j, |z j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (herr j) (abs_nonneg _)
    have e4 : |p| * P + |q| * P ≤ P := by
      rw [← add_mul]; exact mul_le_of_le_one_left hP0 hpq
    rw [e]
    have t1 := abs_add_le (p * ∑ j, z j * Av s n a j + q * ∑ j, z j * Av s n b j)
      (∑ j, z j * (Av s n l j - (p * Av s n a j + q * Av s n b j)))
    have t2 := abs_add_le (p * ∑ j, z j * Av s n a j) (q * ∑ j, z j * Av s n b j)
    linarith
  refine le_csInf (Reps.ne hs0.le h fun l => ⟨(zt_pos h l).le, zt_le h l⟩) ?_
  rintro _ ⟨r, c, l, h1, h2, rfl⟩
  rw [div_le_iff₀ hQ]
  have e : ∑ j, z j * xn n j = ∑ i, c i * ∑ j, z j * Av s n (l i) j := by
    simp only [h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hall _ (h1 i)) (abs_nonneg _)

/-- Cận trên từ một biểu diễn gần đúng, phần dư `≤ E` tại mỗi nút. -/
theorem Ln_upper_primal {s : ℝ} (hs0 : 0 < s) {n : ℕ} (h : 1 ≤ n) {ι : Type} [Fintype ι]
    (c l : ι → ℝ) (hl : ∀ i, l i ∈ Set.Icc 0 (π / hn n)) {E : ℝ}
    (he : ∀ j, |xn n j - ∑ i, c i * Av s n (l i) j| ≤ E) :
    Ln s n (Set.Icc 0 (π / hn n)) ≤ ∑ i, |c i| + (π / hn n) ^ s * √(2 * n) * E := by
  obtain ⟨c', m1, m2⟩ := dst hs0.le h (fun j => xn n j - ∑ i, c i * Av s n (l i) j) he
  have hm := Reps.of (s := s) (n := n) (D := Set.Icc 0 (π / hn n)) (Sum.elim c c') (Sum.elim l (zt n))
    (by rintro (i | i)
        · exact hl i
        · exact ⟨(zt_pos h i).le, zt_le h i⟩)
    (fun j => by
      have := m2 j
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      linarith)
  refine (csInf_le (Reps.bdd _ _ _) hm).trans ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith

/-- (beq:cert) `0.917777 < β_{1/2,1} < 0.918230`, `n = 512`, từ một chứng chỉ đối ngẫu `z` trên lưới `D` bước
`≤ π/5130` và một biểu diễn gần đúng `(c, l)`. Mọi giả thiết là hữu hạn. -/
theorem beta_half_one {D : Finset ℝ} (h0 : (0:ℝ) ∈ D) (hT : π / hn 512 ∈ D) (hD : ∀ d ∈ D, 0 ≤ d)
    (hgap : gapD D ≤ π / 5130) (z : Fin 512 → ℝ) {P : ℝ}
    (hP : ∀ d ∈ D, |∑ j, z j * Av (1 / 2) 512 d j| ≤ P) (hP1 : P ≤ 1.0000013909)
    (hz : ∑ j, |z j| ≤ 67.60891) (hnum : 0.91777986 ≤ ∑ j, z j * xn 512 j)
    {ι : Type} [Fintype ι] (c l : ι → ℝ) (hl : ∀ i, l i ∈ Set.Icc 0 (π / hn 512))
    (hc : ∑ i, |c i| ≤ 0.917781086166278)
    (he : ∀ j, |xn 512 j - ∑ i, c i * Av (1 / 2) 512 (l i) j| ≤ 2.0880e-12) :
    0.917777 < beta (1 / 2) 1 ∧ beta (1 / 2) 1 < 0.918230 := by
  have : Fact ((0:ℝ) ≤ 1 / 2) := ⟨by norm_num⟩
  have hs0 : (0:ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h : 1 ≤ 512 := by norm_num
  have hh : hn 512 = 1 / 1024 := by unfold hn; norm_num
  have hz0 : 0 ≤ ∑ j, |z j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · have hP2 : ∀ d ∈ D, |∑ j, z j * Av (1 / 2) 512 d j| ≤ 1.0000013909 := fun d hd => (hP d hd).trans hP1
    have hg : gapD D ^ 2 / 16 * ∑ j, |z j| ≤ (π / 5130) ^ 2 * (∑ j, |z j|) / 16 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gap_nonneg D) hgap 2) hz0
      linarith
    have hpos : 0 < (1.0000013909 : ℝ) + gapD D ^ 2 / 16 * ∑ j, |z j| := by positivity
    have h1 := Ln_lower_dual hs0 hs1 h h0 hT hD z hP2 hpos
    have h2 := S6Encl.beta121_lower _ _ _ hnum (by norm_num) (le_refl (1.0000013909 : ℝ)) hz0 hz
    have h3 := div_le_div_of_nonneg_left (by linarith : 0 ≤ ∑ j, z j * xn 512 j) hpos
      (add_le_add_right hg (1.0000013909 : ℝ))
    exact h2.trans_le (h3.trans (h1.trans (lower_grid hs0 hs1 h)))
  · have h1 := Ln_upper_primal hs0 h c l hl he
    have h2 := upper_grid hs0 hs1 h (s := 1 / 2)
    have h3 := S6Encl.beta121_upper _ _ hc (by norm_num) (le_refl (2.0880e-12 : ℝ))
    refine lt_of_le_of_lt ?_ h3
    have e1 : (π / hn 512) ^ (1 / 2 : ℝ) * √(2 * (512 : ℕ)) = √(2 * 512 * π / (1 / 1024)) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by rw [hh]; positivity), hh]
      congr 1; push_cast; ring
    have e2 : (1 - hn 512) ^ ((1 / 2 : ℝ) - 1) = (√(1 - 1 / 1024))⁻¹ := by
      rw [hh, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow]
    rw [e1] at h1
    rw [e2] at h2
    rw [div_eq_inv_mul (∑ i, |c i| + _)]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

end AS

#print axioms AS.beta_lower_dual
#print axioms AS.beta_half_two_lower
#print axioms AS.beta_three_halves_three_lower
#print axioms AS.Ln_lower_dual
#print axioms AS.Ln_upper_primal
#print axioms AS.beta_half_one
