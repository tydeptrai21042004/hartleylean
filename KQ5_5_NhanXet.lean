import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Polyrith

/-!
# S5 — Nhận xét sau Định lý `vis:threshold`

* hàm thử `f(t) = 1/2 + (343/832) i sin t + (11/130) cos 2t − (1/320) cos 4t`:
  khai triển Fourier, `‖f‖_A = 1`, hệ số lớn nhất `1/2`, đồng nhất thức theo `x = cos 2t`
  và `|f| > 0,5814` trên `𝕋`;
* các đồng nhất thức chính xác cho `f_c(𝕋) < 2 − √2`:
  `δ*² = 1/4 + 2b² + c²`, `ω(δ*) = 1/2`, `2b < 1/2 ≤ 3b`.

Kết luận về ngưỡng `f_c(𝕋)` nằm ở `KQ5_5c_BoSung_fc_nguong` (`S5Vis.fc_threshold`).
-/

open Complex

namespace DCP2.S5

/-- Hàm thử của Nhận xét. -/
noncomputable def fTest (t : ℝ) : ℂ :=
  1 / 2 + (343 / 832 : ℂ) * I * Complex.sin t + (11 / 130 : ℂ) * Complex.cos (2 * t)
    - (1 / 320 : ℂ) * Complex.cos (4 * t)

/-- Hệ số Fourier của `fTest`. -/
noncomputable def cTest : ℤ → ℂ
  | 0 => 1 / 2
  | 1 => 343 / 1664
  | -1 => -(343 / 1664)
  | 2 => 11 / 260
  | -2 => 11 / 260
  | 4 => -(1 / 640)
  | -4 => -(1 / 640)
  | _ => 0

/-- Tập chỉ số chứa giá của `cTest`. -/
def suppTest : Finset ℤ := {-4, -2, -1, 0, 1, 2, 4}

theorem cTest_eq_zero {n : ℤ} (hn : n ∉ suppTest) : cTest n = 0 := by
  simp only [suppTest, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  unfold cTest
  split <;> simp_all

/-- [Nhận xét sau Định lý vis:threshold] Khai triển Fourier hữu hạn của `f`:
`f(t) = Σ_{n} c_n e^{int}` với các hệ số `cTest`. -/
theorem fTest_fourier (t : ℝ) :
    fTest t = ∑ n ∈ suppTest, cTest n * Complex.exp (n * t * I) := by
  simp only [suppTest, fTest]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [cTest, Complex.cos, Complex.sin]
  push_cast
  have e2 : Complex.exp (2 * t * I) = Complex.exp (t * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have e4 : Complex.exp (4 * t * I) = Complex.exp (t * I) ^ 4 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have em : Complex.exp (-(t * I)) = (Complex.exp (t * I))⁻¹ := by rw [Complex.exp_neg]
  have hne : Complex.exp (t * I) ≠ 0 := Complex.exp_ne_zero _
  have e2' : Complex.exp (-(2 * t) * I) = (Complex.exp (t * I))⁻¹ ^ 2 := by
    rw [← em, ← Complex.exp_nat_mul]; ring_nf
  have e4' : Complex.exp (-(4 * t) * I) = (Complex.exp (t * I))⁻¹ ^ 4 := by
    rw [← em, ← Complex.exp_nat_mul]; ring_nf
  have m1 : Complex.exp (-1 * t * I) = (Complex.exp (t * I))⁻¹ := by rw [← em]; ring_nf
  have m2 : Complex.exp (-2 * t * I) = (Complex.exp (t * I))⁻¹ ^ 2 := by
    rw [← e2']; ring_nf
  have m4 : Complex.exp (-4 * t * I) = (Complex.exp (t * I))⁻¹ ^ 4 := by
    rw [← e4']; ring_nf
  have o1 : Complex.exp (1 * t * I) = Complex.exp (t * I) := by ring_nf
  have z0 : Complex.exp (0 * t * I) = 1 := by simp
  have n1 : Complex.exp (-t * I) = (Complex.exp (t * I))⁻¹ := by rw [← em]; ring_nf
  have n2 : Complex.exp (2 * t * I) = Complex.exp (t * I) ^ 2 := e2
  rw [e2, e4, e2', e4', m1, m2, m4, o1, z0, n1]
  field_simp
  have hc : Complex.exp (I * t) = Complex.exp (t * I) := by rw [mul_comm]
  try rw [hc]
  simp only [Complex.I_sq]
  ring


/-- [Nhận xét sau Định lý vis:threshold] Hệ số triệt tiêu ngoài `suppTest`, tổng môđun các
hệ số bằng `1` (tức `‖f‖_{A(𝕋)} = 1`, với hệ số Fourier đọc từ khai triển `fTest_fourier`). -/
theorem cTest_norm_sum : ∑ n ∈ suppTest, ‖cTest n‖ = 1 := by
  simp only [suppTest]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [cTest, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  norm_num

/-- [Nhận xét sau Định lý vis:threshold] Hệ số lớn nhất của `f` có môđun `1/2`. -/
theorem cTest_max : ‖cTest 0‖ = 1 / 2 ∧ ∀ n : ℤ, ‖cTest n‖ ≤ 1 / 2 := by
  refine ⟨by simp [cTest], fun n => ?_⟩
  by_cases hn : n ∈ suppTest
  · simp only [suppTest, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [cTest, norm_neg, norm_div, norm_one, Complex.norm_ofNat] <;> norm_num
  · rw [cTest_eq_zero hn]; simp

/-- Phần thực và phần ảo của `f`. -/
theorem fTest_re_im (t : ℝ) :
    fTest t = ((1 / 2 + 11 / 130 * Real.cos (2 * t) - 1 / 320 * Real.cos (4 * t) : ℝ) : ℂ)
      + ((343 / 832 * Real.sin t : ℝ) : ℂ) * I := by
  simp only [fTest]
  push_cast
  ring

/-- [Nhận xét sau Định lý vis:threshold] Với `x = cos 2t`:
`2·4160²|f(t)|² = 2(2093 + 352x − 26x²)² + 1715²(1 − x)`. -/
theorem fTest_identity (t : ℝ) :
    2 * 4160 ^ 2 * ‖fTest t‖ ^ 2 =
      2 * (2093 + 352 * Real.cos (2 * t) - 26 * Real.cos (2 * t) ^ 2) ^ 2
        + 1715 ^ 2 * (1 - Real.cos (2 * t)) := by
  rw [fTest_re_im, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
    rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
  have h2 : Real.sin t ^ 2 = (1 - Real.cos (2 * t)) / 2 := by
    rw [Real.cos_two_mul]; linear_combination Real.sin_sq_add_cos_sq t
  rw [h4]
  linear_combination (2 * 4160 ^ 2 * (343 / 832) ^ 2) * h2

/-- Đa thức bậc bốn dương trên `[0,1]` (khai triển Bernstein). -/
theorem poly_pos_right {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    34611200 * (2907 / 5000) ^ 2 < 2 * (2093 + 352 * x - 26 * x ^ 2) ^ 2 + 1715 ^ 2 * (1 - x) := by
  have a : 0 ≤ 1 - x := by linarith
  nlinarith [pow_nonneg a 4, mul_nonneg h0 (pow_nonneg a 3),
    mul_nonneg (pow_nonneg h0 2) (pow_nonneg a 2), mul_nonneg (pow_nonneg h0 3) a, pow_nonneg h0 4]

/-- Đa thức bậc bốn dương trên `[-1,0]` (khai triển Bernstein). -/
theorem poly_pos_left {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 0) :
    34611200 * (2907 / 5000) ^ 2 < 2 * (2093 + 352 * x - 26 * x ^ 2) ^ 2 + 1715 ^ 2 * (1 - x) := by
  have a : 0 ≤ -x := by linarith
  have b : 0 ≤ x + 1 := by linarith
  nlinarith [pow_nonneg a 4, mul_nonneg b (pow_nonneg a 3),
    mul_nonneg (pow_nonneg b 2) (pow_nonneg a 2), mul_nonneg (pow_nonneg b 3) a, pow_nonneg b 4]

/-- [Nhận xét sau Định lý vis:threshold] `|f(t)| > 0,5814` với mọi `t ∈ ℝ` (tức trên `𝕋`). -/
theorem fTest_lower (t : ℝ) : (2907 / 5000 : ℝ) < ‖fTest t‖ := by
  have hx1 := Real.neg_one_le_cos (2 * t)
  have hx2 := Real.cos_le_one (2 * t)
  have hP : 34611200 * (2907 / 5000 : ℝ) ^ 2 < 2 * 4160 ^ 2 * ‖fTest t‖ ^ 2 := by
    rw [fTest_identity]
    rcases le_total (Real.cos (2 * t)) 0 with h | h
    · exact poly_pos_left hx1 h
    · exact poly_pos_right h hx2
  have hsq : (2907 / 5000 : ℝ) ^ 2 < ‖fTest t‖ ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- `0,5814 > 1/√3` (so sánh với cận dưới `1/√3 ≤ f_c(𝕋)` của [ohr]). -/
theorem r_gt_inv_sqrt3 : 1 / Real.sqrt 3 < (2907 / 5000 : ℝ) := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  rw [div_lt_iff₀ h3]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

/-! ### Các đồng nhất thức chính xác cho `f_c(𝕋) < 2 − √2` -/

/-- `δ* = 2 − √2`. -/
noncomputable def δstar : ℝ := 2 - Real.sqrt 2
/-- `b = (√2 − 1)/2`. -/
noncomputable def bstar : ℝ := (Real.sqrt 2 - 1) / 2
/-- `c = 1/2 − 2b`. -/
noncomputable def cstar : ℝ := 1 / 2 - 2 * bstar
/-- `ω(δ) = (δ + √(2δ − 1))/2`: hệ số lớn nhất bị chặn dưới trong [ohr, Định lý 2.4, 2.7]
(cận `V(δ) ≤ (δ + √(2δ−1) − 1)⁻¹ = (2ω(δ) − 1)⁻¹`). -/
noncomputable def omegaO (δ : ℝ) : ℝ := (δ + Real.sqrt (2 * δ - 1)) / 2

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sqrt2_gt : (1.414 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt2_lt : Real.sqrt 2 < (1.415 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- [Nhận xét sau Định lý vis:threshold] `δ*² = 1/4 + 2b² + c²`. -/
theorem fc_identity : δstar ^ 2 = 1 / 4 + 2 * bstar ^ 2 + cstar ^ 2 := by
  simp only [δstar, bstar, cstar]
  linear_combination (-1 / 2 : ℝ) * sqrt2_sq

/-- [Nhận xét sau Định lý vis:threshold] `ω(δ*) = 1/2`. -/
theorem fc_omega : omegaO δstar = 1 / 2 := by
  simp only [omegaO, δstar]
  have h : 2 * (2 - Real.sqrt 2) - 1 = (Real.sqrt 2 - 1) ^ 2 := by
    linear_combination (-1 : ℝ) * sqrt2_sq
  rw [h, Real.sqrt_sq (by linarith [sqrt2_gt])]
  ring

/-- [Nhận xét sau Định lý vis:threshold] `2b < 1/2 ≤ 3b`, `0 < c ≤ b`, và `0,5814 < δ*`. -/
theorem fc_bounds : 2 * bstar < 1 / 2 ∧ 1 / 2 ≤ 3 * bstar ∧ 0 < cstar ∧ cstar ≤ bstar ∧
    (2907 / 5000 : ℝ) < δstar := by
  have h1 := sqrt2_gt; have h2 := sqrt2_lt
  simp only [bstar, cstar, δstar]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end DCP2.S5

#print axioms DCP2.S5.fTest_fourier
#print axioms DCP2.S5.cTest_norm_sum
#print axioms DCP2.S5.cTest_max
#print axioms DCP2.S5.fTest_identity
#print axioms DCP2.S5.fTest_lower
#print axioms DCP2.S5.r_gt_inv_sqrt3
#print axioms DCP2.S5.fc_identity
#print axioms DCP2.S5.fc_omega
#print axioms DCP2.S5.fc_bounds


