import KQ4_1_MenhDe_mix
import KQ4_2_MenhDe_expnu
import KQ4_2b_BoTro_ak
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Định lý 4.3 (poly:thm)

* `prefix_major`, `major_sub`: bổ đề so sánh (poly:prefix) và dạng không cần xếp thứ tự.
* Bước 1 (`core1`, `step1`), Bước 2 (`dl_combo`, `step2`), quy nạp (`reduce`).
* `S4Poly.poly_thm`: `M_k(m) ≤ a_k` và điều kiện dấu bằng.
* `S4Poly.poly_nu`: công thức (poly:nu) cho `ν_k` (tích `⋆` trên dãy có giá hữu hạn).
-/

open Finset Real

namespace S4.Prefix

/-- Tổng từng phần Abel: nếu `c` không tăng và mọi tổng tiền tố `B_r = Σ_{i<r} L_i ≥ 0`
thì `Σ_{i≤n} c_i L_i ≥ c_n B_{n+1}`. -/
theorem abel_lower (c L : ℕ → ℝ) (n : ℕ)
    (hc : ∀ i, i < n → c (i + 1) ≤ c i) (hB : ∀ r, r ≤ n + 1 → 0 ≤ ∑ i ∈ range r, L i) :
    c n * ∑ i ∈ range (n + 1), L i ≤ ∑ i ∈ range (n + 1), c i * L i := by
  induction n with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun i hi => hc i (by omega)) (fun r hr => hB r (by omega))
    rw [Finset.sum_range_succ L (k + 1), Finset.sum_range_succ (fun i => c i * L i) (k + 1)]
    have h1 := hc k (by omega)
    have h2 := hB (k + 1) (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-- [Định lý poly:thm, bổ đề (poly:prefix)]  Cho hai dãy dương `x, y` độ dài `N`, `y` không
tăng.  Nếu mọi tích tiền tố của `x` không nhỏ hơn của `y` và tích toàn phần lớn hơn ngặt,
thì `Σ x_i^s > Σ y_i^s` với mọi `s > 0`. -/
theorem prefix_major {N : ℕ} {s : ℝ} (hs : 0 < s) (x y : ℕ → ℝ) (hN : 0 < N)
    (hx : ∀ i < N, 0 < x i) (hy : ∀ i < N, 0 < y i)
    (hanti : ∀ i, i + 1 < N → y (i + 1) ≤ y i)
    (hpre : ∀ r, r ≤ N → ∏ i ∈ range r, y i ≤ ∏ i ∈ range r, x i)
    (hlast : ∏ i ∈ range N, y i < ∏ i ∈ range N, x i) :
    ∑ i ∈ range N, y i ^ s < ∑ i ∈ range N, x i ^ s := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set L : ℕ → ℝ := fun i => Real.log (x i) - Real.log (y i) with hL
  set c : ℕ → ℝ := fun i => y i ^ s with hcdef
  have hBeq : ∀ r, r ≤ n + 1 → ∑ i ∈ range r, L i =
      Real.log (∏ i ∈ range r, x i) - Real.log (∏ i ∈ range r, y i) := by
    intro r hr
    rw [Real.log_prod (fun i hi => (hx i (by simp at hi; omega)).ne'),
      Real.log_prod (fun i hi => (hy i (by simp at hi; omega)).ne'), ← Finset.sum_sub_distrib]
  have hyp : ∀ r, r ≤ n + 1 → 0 < ∏ i ∈ range r, y i := fun r hr =>
    Finset.prod_pos (fun i hi => hy i (by simp at hi; omega))
  have hB : ∀ r, r ≤ n + 1 → 0 ≤ ∑ i ∈ range r, L i := by
    intro r hr
    rw [hBeq r hr]
    have := Real.log_le_log (hyp r hr) (hpre r hr)
    linarith
  have hBN : 0 < ∑ i ∈ range (n + 1), L i := by
    rw [hBeq _ le_rfl]
    have := Real.log_lt_log (hyp _ le_rfl) hlast
    linarith
  have hc : ∀ i, i < n → c (i + 1) ≤ c i := fun i hi =>
    Real.rpow_le_rpow (hy (i + 1) (by omega)).le (hanti i (by omega)) hs.le
  have hab := abel_lower c L n hc hB
  have hcn : 0 < c n := Real.rpow_pos_of_pos (hy n (by omega)) _
  have hpt : ∀ i ∈ range (n + 1), y i ^ s + s * (c i * L i) ≤ x i ^ s := by
    intro i hi
    have hi' : i < n + 1 := by simpa using hi
    have hxi := hx i hi'; have hyi := hy i hi'
    rw [Real.rpow_def_of_pos hxi, Real.rpow_def_of_pos hyi]
    simp only [hcdef, hL]
    rw [Real.rpow_def_of_pos hyi]
    have h1 := Real.add_one_le_exp (Real.log (x i) * s - Real.log (y i) * s)
    have h2 : Real.exp (Real.log (x i) * s) =
        Real.exp (Real.log (y i) * s) * Real.exp (Real.log (x i) * s - Real.log (y i) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    have h3 := Real.exp_pos (Real.log (y i) * s)
    nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have : 0 < s * ∑ i ∈ range (n + 1), c i * L i :=
    mul_pos hs (lt_of_lt_of_le (mul_pos hcn hBN) hab)
  linarith

/-! ## Bước 1: thay hai tọa độ `p ≥ q ≥ 2` bởi `1, 1` -/

lemma sign_cases {σ : ℝ} (h : σ = 1 ∨ σ = -1) {p : ℝ} (hp : 0 ≤ p) : σ * p ≤ p ∧ -p ≤ σ * p := by
  rcases h with rfl | rfl <;> constructor <;> linarith

/-- [Định lý poly:thm, Bước 1]  `y_1 ≤ 4(t+5)/9`: mọi phần tử của bộ `y` đều
`4(1+|t±p±q|)/((1+p)(1+q)) ≤ 4(t+5)/9` khi `p, q ≥ 2`, `t ≥ 0`. -/
theorem step1_y1 {t p q σ τ : ℝ} (ht : 0 ≤ t) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    4 * (1 + |t + σ * p + τ * q|) / ((1 + p) * (1 + q)) ≤ 4 * (t + 5) / 9 := by
  have h1 := sign_cases hσ (by linarith : (0:ℝ) ≤ p)
  have h2 := sign_cases hτ (by linarith : (0:ℝ) ≤ q)
  have habs : |t + σ * p + τ * q| ≤ t + p + q := by
    rw [abs_le]; constructor <;> linarith
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ p - 2 by linarith) (show (0:ℝ) ≤ q - 2 by linarith),
    mul_nonneg ht (mul_nonneg (show (0:ℝ) ≤ p - 2 by linarith) (show (0:ℝ) ≤ q - 2 by linarith)),
    mul_nonneg ht (show (0:ℝ) ≤ p - 2 by linarith), mul_nonneg ht (show (0:ℝ) ≤ q - 2 by linarith)]

/-- [Định lý poly:thm, Bước 1]  Tổng bốn giá trị: `Σ_{±,±}(1+|t±p±q|) ≤ 4(1+t+p)` khi
`0 ≤ q ≤ p`, `t ≥ 0` (dùng `½(|u+q|+|u-q|) = max(|u|,q)` và `max(|t-p|,q) ≤ t+p`). -/
theorem step1_sum {t p q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) (hqp : q ≤ p) :
    (1 + |t + p + q|) + (1 + |t + p - q|) + (1 + |t - p + q|) + (1 + |t - p - q|) ≤
      4 * (1 + t + p) := by
  rcases abs_cases (t + p + q) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (t + p - q) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (t - p + q) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (t - p - q) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  linarith

/-- [Định lý poly:thm, Bước 1]  `ȳ ≤ 4(1+t+p)/((1+p)(1+q)) ≤ 4(t+3)/9` khi `p ≥ q ≥ 2`. -/
theorem step1_mean {t p q : ℝ} (ht : 0 ≤ t) (hq : 2 ≤ q) (hqp : q ≤ p) :
    (1 / 4) * (4 * (1 + |t + p + q|) / ((1 + p) * (1 + q)) +
      4 * (1 + |t + p - q|) / ((1 + p) * (1 + q)) +
      4 * (1 + |t - p + q|) / ((1 + p) * (1 + q)) +
      4 * (1 + |t - p - q|) / ((1 + p) * (1 + q))) ≤ 4 * (t + 3) / 9 := by
  have hs := step1_sum ht (by linarith) hqp
  have hpq : 0 < (1 + p) * (1 + q) := by nlinarith
  have e : (1 / 4) * (4 * (1 + |t + p + q|) / ((1 + p) * (1 + q)) +
      4 * (1 + |t + p - q|) / ((1 + p) * (1 + q)) +
      4 * (1 + |t - p + q|) / ((1 + p) * (1 + q)) +
      4 * (1 + |t - p - q|) / ((1 + p) * (1 + q))) =
      ((1 + |t + p + q|) + (1 + |t + p - q|) + (1 + |t - p + q|) + (1 + |t - p - q|)) /
        ((1 + p) * (1 + q)) := by
    field_simp
  rw [e, div_le_div_iff₀ hpq (by norm_num)]
  have : 9 * (4 * (1 + t + p)) ≤ 4 * (t + 3) * ((1 + p) * (1 + q)) := by
    nlinarith [mul_nonneg ht (show (0:ℝ) ≤ p - 2 by linarith),
      mul_nonneg (show (0:ℝ) ≤ q - 2 by linarith) (show (0:ℝ) ≤ 1 + p by linarith),
      mul_nonneg ht (mul_nonneg (show (0:ℝ) ≤ q - 2 by linarith) (show (0:ℝ) ≤ 1 + p by linarith))]
  nlinarith

/-- [Định lý poly:thm, Bước 1, `t = 0, 1`]  Các bộ `x` và các bất đẳng thức số. -/
theorem step1_small :
    -- t = 0 : x = (3,3,1,1)
    ((1:ℝ) + |0 + 1 + 1| = 3 ∧ (1:ℝ) + |0 + 1 - 1| = 1 ∧ (1:ℝ) + |0 - 1 + 1| = 1 ∧
      (1:ℝ) + |0 - 1 - 1| = 3) ∧
    -- t = 1 : x = (4,2,2,2)
    ((1:ℝ) + |1 + 1 + 1| = 4 ∧ (1:ℝ) + |1 + 1 - 1| = 2 ∧ (1:ℝ) + |1 - 1 + 1| = 2 ∧
      (1:ℝ) + |1 - 1 - 1| = 2) ∧
    -- cận y_1 tại t = 0, 1 và r = 1, 2
    (4 * ((0:ℝ) + 5) / 9 = 20 / 9 ∧ (20 / 9 : ℝ) ≤ 3 ∧ (20 / 9 : ℝ) ^ 2 < 9) ∧
    (4 * ((1:ℝ) + 5) / 9 = 8 / 3 ∧ (8 / 3 : ℝ) ≤ 4 ∧ (8 / 3 : ℝ) ^ 2 < 8) ∧
    -- r = 3, 4 bằng AM–GM với ȳ ≤ 4(t+3)/9
    (4 * (4 * ((0:ℝ) + 3) / 9) / 3 = 16 / 9 ∧ (16 / 9 : ℝ) ^ 3 < 9 ∧
      4 * (4 * ((0:ℝ) + 3) / 9) / 4 = 4 / 3 ∧ (4 / 3 : ℝ) ^ 4 < 9) ∧
    (4 * (4 * ((1:ℝ) + 3) / 9) / 3 = 64 / 27 ∧ (64 / 27 : ℝ) ^ 3 < 16 ∧
      4 * (4 * ((1:ℝ) + 3) / 9) / 4 = 16 / 9 ∧ (16 / 9 : ℝ) ^ 4 < 32) := by
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-- [Định lý poly:thm, Bước 1, `t ≥ 2`]  Bộ `x = (t+3, t+1, t+1, t-1)`. -/
theorem step1_x_large {t : ℝ} (ht : 2 ≤ t) :
    1 + |t + 1 + 1| = t + 3 ∧ 1 + |t + 1 - 1| = t + 1 ∧ 1 + |t - 1 + 1| = t + 1 ∧
      1 + |t - 1 - 1| = t - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_of_nonneg (by linarith)] <;> ring

/-- [Định lý poly:thm, Bước 1, `t ≥ 3`]  `y_1 ≤ 4(t+5)/9 ≤ t+1`. -/
theorem step1_t3 {t : ℝ} (ht : 3 ≤ t) : 4 * (t + 5) / 9 ≤ t + 1 := by
  rw [div_le_iff₀ (by norm_num)]; linarith

/-- [Định lý poly:thm, Bước 1, `t = 2`]  `(28/9)^r < 5·3^{r-1}`, `1 ≤ r ≤ 3`. -/
theorem step1_t2 : 4 * ((2:ℝ) + 5) / 9 = 28 / 9 ∧ (28 / 9 : ℝ) < 5 ∧ (28 / 9 : ℝ) ^ 2 < 5 * 3 ∧
    (28 / 9 : ℝ) ^ 3 < 5 * 3 ^ 2 := by norm_num

/-- [Định lý poly:thm, Bước 1, tích toàn phần, `t ≥ 2`]
`ȳ^4 ≤ (20/27)^4 (t+1)^4 < (5/9)(t+1)^4 ≤ (t+1)^2((t+1)^2-4) = Π x_i`. -/
theorem step1_total {t : ℝ} (ht : 2 ≤ t) :
    4 * (t + 3) / 9 ≤ 20 / 27 * (t + 1) ∧ (20 / 27 : ℝ) ^ 4 < 5 / 9 ∧
    5 / 9 * (t + 1) ^ 4 ≤ (t + 1) ^ 2 * ((t + 1) ^ 2 - 4) ∧
    (t + 3) * (t + 1) * (t + 1) * (t - 1) = (t + 1) ^ 2 * ((t + 1) ^ 2 - 4) := by
  refine ⟨?_, by norm_num, ?_, by ring⟩
  · rw [div_le_iff₀ (by norm_num)]; nlinarith
  · have h9 : 9 ≤ (t + 1) ^ 2 := by nlinarith
    have h0 : 0 ≤ (t + 1) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h9 h0]

/-- Hệ quả của Bước 1 (`t ≥ 2`): `(20/27)^4 (t+1)^4 < (t+1)^2((t+1)^2-4)`. -/
theorem step1_total' {t : ℝ} (ht : 2 ≤ t) :
    (20 / 27 * (t + 1)) ^ 4 < (t + 3) * (t + 1) * (t + 1) * (t - 1) := by
  obtain ⟨_, h2, h3, h4⟩ := step1_total ht
  rw [h4, mul_pow]
  have : 0 < (t + 1) ^ 4 := by positivity
  nlinarith [mul_lt_mul_of_pos_right h2 this]

/-! ## Bước 2: chỉ còn một tọa độ `p ≥ 2` -/

/-- [Định lý poly:thm, Bước 2, `t ≥ 2`]  `y_1 = 2 + 2t/(1+p) < t + 2`, và
`y_1 y_2 < t(t+2) = x_1 x_2` (từ `(y_1+y_2)/2 ≤ max{2, 2(t+1)/3} < √(t(t+2))`). -/
theorem step2_large {t p : ℝ} (ht : 2 ≤ t) (hp : 2 ≤ p) :
    2 * (1 + |t + p|) / (1 + p) < t + 2 ∧
    (2 * (1 + |t + p|) / (1 + p)) * (2 * (1 + |t - p|) / (1 + p)) < t * (t + 2) ∧
    (1 + |t + 1|) * (1 + |t - 1|) = (t + 2) * t := by
  have hp1 : 0 < 1 + p := by linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ t + p)]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hp1]; nlinarith
  · -- AM–GM: y1*y2 ≤ ((y1+y2)/2)^2
    have hm : (2 * (1 + (t + p)) / (1 + p) + 2 * (1 + |t - p|) / (1 + p)) / 2 ≤
        max 2 (2 * (t + 1) / 3) := by
      rcases le_total t p with h | h
      · rw [abs_of_nonpos (by linarith)]
        apply le_max_of_le_left
        rw [div_le_iff₀ (by norm_num), ← add_div, div_le_iff₀ hp1]; linarith
      · rw [abs_of_nonneg (by linarith)]
        apply le_max_of_le_right
        rw [div_le_iff₀ (by norm_num), ← add_div, div_le_iff₀ hp1]
        nlinarith
    have hM : (max 2 (2 * (t + 1) / 3)) ^ 2 < t * (t + 2) := by
      rcases le_total 2 (2 * (t + 1) / 3) with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have hy2 : 0 ≤ 2 * (1 + |t - p|) / (1 + p) := by positivity
    have hy1 : 0 ≤ 2 * (1 + (t + p)) / (1 + p) := div_nonneg (by linarith) hp1.le
    have hmean0 : 0 ≤ (2 * (1 + (t + p)) / (1 + p) + 2 * (1 + |t - p|) / (1 + p)) / 2 := by
      positivity
    nlinarith [sq_nonneg (2 * (1 + (t + p)) / (1 + p) - 2 * (1 + |t - p|) / (1 + p)),
      mul_le_mul hm hm hmean0 (le_trans hmean0 hm)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ t + 1), abs_of_nonneg (by linarith : 0 ≤ t - 1)]; ring

/-- [Định lý poly:thm, Bước 2, `k` chẵn]  `P(t=1)/P(t=3) = (k+2)/(k-2)`:
với `k = 2m+2`, `C(2m+1, m)·m = C(2m+1, m-1)·(m+2)`; và `(k+2) ≤ 3(k-2)` khi `k ≥ 4`. -/
theorem step2_ratio (m : ℕ) (hm : 1 ≤ m) :
    (2 * m + 1).choose m * m = (2 * m + 1).choose (m - 1) * (m + 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have := Nat.choose_succ_right_eq (2 * (j + 1) + 1) j
  rw [show j + 1 - 1 = j by omega]
  rw [show 2 * (j + 1) + 1 - j = j + 1 + 2 by omega] at this
  exact this

theorem step2_ratio_le (k : ℕ) (hk : 4 ≤ k) : k + 2 ≤ 3 * (k - 2) := by omega

/-- [Định lý poly:thm, Bước 2]  Cặp `y` tại `t = 1`: `(2+2/(1+p), 2-2/(1+p))`, mỗi phần tử
thuộc `(1, 8/3]`, tích `≤ 4`. -/
theorem step2_t1 {p : ℝ} (hp : 2 ≤ p) :
    2 * (1 + |1 + p|) / (1 + p) = 2 + 2 / (1 + p) ∧
    2 * (1 + |1 - p|) / (1 + p) = 2 - 2 / (1 + p) ∧
    1 < 2 - 2 / (1 + p) ∧ 2 + 2 / (1 + p) ≤ 8 / 3 ∧ 2 - 2 / (1 + p) ≤ 2 ∧
    (2 + 2 / (1 + p)) * (2 - 2 / (1 + p)) ≤ 4 := by
  have hp1 : 0 < 1 + p := by linarith
  have hd : 2 / (1 + p) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hd0 : 0 < 2 / (1 + p) := by positivity
  refine ⟨?_, ?_, by linarith, by linarith, by linarith, by nlinarith⟩
  · rw [abs_of_nonneg (by linarith)]; field_simp; ring
  · rw [abs_of_nonpos (by linarith)]; field_simp; ring

/-- [Định lý poly:thm, Bước 2]  Cặp `y` tại `t = 3`: hai phần tử `≤ 4` và `≤ 2`; tích bằng
`16/3` nếu `p = 2`, bằng `4 - 36/(1+p)^2` nếu `p ≥ 3`; luôn `≤ 16/3`. -/
theorem step2_t3 {p : ℝ} (hp : 2 ≤ p) :
    2 * (1 + |3 + p|) / (1 + p) ≤ 4 ∧ 2 * (1 + |3 - p|) / (1 + p) ≤ 2 ∧
    (2 * (1 + |3 + 2|) / (1 + 2)) * (2 * (1 + |3 - 2|) / (1 + 2)) = (16 / 3 : ℝ) ∧
    (3 ≤ p → (2 * (1 + |3 + p|) / (1 + p)) * (2 * (1 + |3 - p|) / (1 + p)) =
      4 - 36 / (1 + p) ^ 2) ∧
    (2 * (1 + |3 + p|) / (1 + p)) * (2 * (1 + |3 - p|) / (1 + p)) ≤ 16 / 3 := by
  have hp1 : 0 < 1 + p := by linarith
  have hA : 2 * (1 + |3 + p|) / (1 + p) ≤ 4 := by
    rw [abs_of_nonneg (by linarith), div_le_iff₀ hp1]; linarith
  have hB : 2 * (1 + |3 - p|) / (1 + p) ≤ 2 := by
    rw [div_le_iff₀ hp1]
    rcases abs_cases (3 - p) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hB0 : 0 ≤ 2 * (1 + |3 - p|) / (1 + p) := by positivity
  have h4 : 3 ≤ p → (2 * (1 + |3 + p|) / (1 + p)) * (2 * (1 + |3 - p|) / (1 + p)) =
      4 - 36 / (1 + p) ^ 2 := by
    intro h3
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    field_simp <;> ring
  refine ⟨hA, hB, by norm_num [abs_of_nonneg], h4, ?_⟩
  rcases le_total p 3 with h | h
  · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 3 + p), abs_of_nonneg (by linarith : (0:ℝ) ≤ 3 - p),
      div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [h4 h]
    have : 0 ≤ 36 / (1 + p) ^ 2 := by positivity
    linarith

/-- [Định lý poly:thm, Bước 2]  Bộ `x = (5,3,3,3,3,1,1,1)` (ba bản sao của `(3,1)` tại
`t = 1` và `(5,3)` tại `t = 3`), so sánh tích tiền tố:
`4·(8/3)^{r-1} ≤ 5·3^{r-1}` (`r ≤ 5`) và `4^3·16/3 < 405 = 5·3^4`. -/
theorem step2_prefix :
    ((1:ℝ) + |1 + 1| = 3 ∧ (1:ℝ) + |1 - 1| = 1 ∧ (1:ℝ) + |3 + 1| = 5 ∧ (1:ℝ) + |3 - 1| = 3) ∧
    ((4:ℝ) ≤ 5 ∧ 4 * (8 / 3) ≤ (5 * 3 : ℝ) ∧ 4 * (8 / 3) ^ 2 ≤ (5 * 3 ^ 2 : ℝ) ∧
      4 * (8 / 3) ^ 3 ≤ (5 * 3 ^ 3 : ℝ) ∧ 4 * (8 / 3) ^ 4 ≤ (5 * 3 ^ 4 : ℝ)) ∧
    ((4:ℝ) ^ 3 * (16 / 3) < 405 ∧ (405:ℝ) = 5 * 3 ^ 4 * 1 * 1 * 1) := by
  norm_num [abs_of_nonneg]

/-- [Định lý poly:thm, Bước 2]  Bước gộp cuối: nếu `0 < P₁ ≤ 3P₃`, `3δ₁ + δ₃ > 0`, `δ₃ > 0`
thì `P₁δ₁ + P₃δ₃ > 0`. -/
theorem step2_combine {P1 P3 d1 d3 : ℝ} (hP1 : 0 < P1) (hP : P1 ≤ 3 * P3)
    (h1 : 0 < 3 * d1 + d3) (h3 : 0 < d3) : 0 < P1 * d1 + P3 * d3 := by
  have e : P1 * d1 + P3 * d3 = P1 / 3 * (3 * d1 + d3) + (P3 - P1 / 3) * d3 := by ring
  rw [e]
  have : 0 ≤ P3 - P1 / 3 := by linarith
  have : 0 < P1 / 3 * (3 * d1 + d3) := mul_pos (by linarith) h1
  nlinarith [mul_nonneg ‹0 ≤ P3 - P1 / 3› h3.le]

/-! ## Bước 3 -/

/-- [Định lý poly:thm, Bước 3]  `w_s(n±1) ≤ 2^s w_s(n)`, nghiêm khi `n ≠ 0`. -/
theorem step3_shift {s : ℝ} (hs : 0 < s) (n : ℤ) (e : ℤ) (he : e = 1 ∨ e = -1) :
    (1 + |((n + e : ℤ) : ℝ)|) ^ s ≤ 2 ^ s * (1 + |(n : ℝ)|) ^ s ∧
    (n ≠ 0 → (1 + |((n + e : ℤ) : ℝ)|) ^ s < 2 ^ s * (1 + |(n : ℝ)|) ^ s) := by
  have hle : 1 + |((n + e : ℤ) : ℝ)| ≤ 1 + 1 + |(n : ℝ)| := by
    push_cast
    have : |(e:ℝ)| = 1 := by rcases he with rfl | rfl <;> simp
    linarith [abs_add_le (n:ℝ) (e:ℝ)]
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  refine ⟨Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg (n:ℝ)]) hs.le, fun hn => ?_⟩
  have h1 : (1:ℝ) ≤ |(n:ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  exact Real.rpow_lt_rpow (by positivity) (by linarith) hs

end S4.Prefix

/-! ## Ghép các bước: `M_k(m) ≤ a_k`, điều kiện dấu bằng và công thức `ν_k` -/

namespace S4Poly

open S4.Prefix S4.Walk Finset

/-- Trung bình cộng – trung bình nhân cho một tập con. -/
theorem prod_le_pow_mean {ι : Type*} (A : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ A, 0 ≤ y i) {m : ℝ}
    (hm : 0 < m) (h : ∑ i ∈ A, y i ≤ A.card * m) : ∏ i ∈ A, y i ≤ m ^ A.card := by
  have h1 : ∏ i ∈ A, (y i / m) ≤ Real.exp (∑ i ∈ A, (y i / m - 1)) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i hi => div_nonneg (hy i hi) hm.le)
      fun i _ => by linarith [Real.add_one_le_exp (y i / m - 1)]
  have h2 : ∑ i ∈ A, (y i / m - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one,
      sub_nonpos, div_le_iff₀ hm]
    exact h
  rw [Finset.prod_div_distrib, Finset.prod_const] at h1
  have h3 := h1.trans (Real.exp_le_one_iff.2 h2)
  rwa [div_le_one (pow_pos hm _)] at h3

theorem prod_le_pow_max {ι : Type*} (A : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ A, 0 ≤ y i) {m : ℝ}
    (h : ∀ i ∈ A, y i ≤ m) : ∏ i ∈ A, y i ≤ m ^ A.card := by
  rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ hy h

theorem map_val_filter {N r : ℕ} (hr : r ≤ N) :
    (univ.filter fun i : Fin N => i.val < r).map Fin.valEmbedding = range r := by
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun h => ⟨⟨a, h.trans_le hr⟩, h, rfl⟩⟩

/-- Bổ đề so sánh (poly:prefix) không cần xếp thứ tự `y`: chỉ cần mọi tích con của `y` gồm `r`
phần tử không vượt quá tích `r` phần tử đầu của `x`. -/
theorem major_sub {N : ℕ} {s : ℝ} (hs : 0 < s) (x : ℕ → ℝ) (y : Fin N → ℝ) (hN : 0 < N)
    (hx : ∀ i < N, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : ∀ A : Finset (Fin N), ∏ i ∈ A, y i ≤ ∏ i ∈ range A.card, x i)
    (hu : ∏ i, y i < ∏ i ∈ range N, x i) :
    ∑ i, y i ^ s < ∑ i ∈ range N, x i ^ s := by
  set σ := Tuple.sort (fun i => -y i)
  have hσ : Monotone ((fun i => -y i) ∘ σ) := Tuple.monotone_sort _
  set y' : ℕ → ℝ := fun i => if h : i < N then y (σ ⟨i, h⟩) else 1
  have hy' : ∀ i : Fin N, y' i = y (σ i) := fun i => by simp [y', i.isLt]
  have hfull : ∏ i ∈ range N, y' i = ∏ i, y i := by
    rw [Finset.prod_range]
    exact (Finset.prod_congr rfl fun i _ => hy' i).trans (Equiv.prod_comp σ y)
  have key := prefix_major hs x y' hN hx
    (fun i hi => by simp only [y', hi, dif_pos]; exact hy _)
    (fun i hi => by
      have h1 : i < N := by omega
      simp only [y', hi, h1, dif_pos]
      have := hσ (show (⟨i, h1⟩ : Fin N) ≤ ⟨i + 1, hi⟩ from Fin.mk_le_mk.2 (Nat.le_succ i))
      simp only [Function.comp] at this
      linarith)
    (fun r hr => by
      have h1 := h ((univ.filter fun i : Fin N => i.val < r).map σ.toEmbedding)
      have hcard : (univ.filter fun i : Fin N => i.val < r).card = r := by
        have := congrArg Finset.card (map_val_filter hr)
        rwa [Finset.card_map, Finset.card_range] at this
      rw [Finset.card_map, hcard, Finset.prod_map] at h1
      refine (le_of_eq ?_).trans h1
      rw [← map_val_filter hr, Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ => hy' i)
    (by rw [hfull]; exact hu)
  refine (le_of_eq ?_).trans_lt key
  rw [Finset.sum_range]
  exact (Equiv.sum_comp σ fun i => y i ^ s).symm.trans
    (Finset.sum_congr rfl fun i _ => by rw [hy' i])

/-- Trường hợp bốn phần tử. -/
theorem major4 {s : ℝ} (hs : 0 < s) (x : ℕ → ℝ) (y : Fin 4 → ℝ) {Y Z : ℝ} (hZ : 0 < Z)
    (hx : ∀ i < 4, 0 < x i) (hy : ∀ i, 0 < y i) (hY : ∀ i, y i ≤ Y) (hS : ∑ i, y i ≤ Z)
    (h1 : Y ≤ x 0) (h2 : Y ^ 2 ≤ x 0 * x 1)
    (h3 : Y ^ 3 ≤ x 0 * x 1 * x 2 ∨ (Z / 3) ^ 3 ≤ x 0 * x 1 * x 2)
    (h4 : (Z / 4) ^ 4 < x 0 * x 1 * x 2 * x 3) :
    ∑ i, y i ^ s < x 0 ^ s + x 1 ^ s + x 2 ^ s + x 3 ^ s := by
  have hu : ∏ i, y i ≤ (Z / 4) ^ 4 := by
    have := prod_le_pow_mean univ y (fun i _ => (hy i).le) (m := Z / 4) (by positivity)
      (by rw [Finset.card_univ, Fintype.card_fin]; push_cast; linarith)
    simpa using this
  have e4 : ∏ i ∈ range 4, x i = x 0 * x 1 * x 2 * x 3 := by simp [Finset.prod_range_succ]
  have key := major_sub hs x y (by norm_num) hx hy (fun A => by
    have hle : A.card ≤ 4 := by simpa using Finset.card_le_univ A
    have hm := prod_le_pow_max A y (fun i _ => (hy i).le) (m := Y) fun i _ => hY i
    have hAS : ∑ i ∈ A, y i ≤ Z :=
      (Finset.sum_le_univ_sum_of_nonneg fun i => (hy i).le).trans hS
    obtain h | h | h | h | h : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by
      omega
    · rw [h] at hm ⊢; simpa using hm
    · rw [h] at hm ⊢; simpa using hm.trans (by simpa using h1)
    · rw [h] at hm ⊢; simpa [Finset.prod_range_succ] using hm.trans h2
    · have e3 : ∏ i ∈ range 3, x i = x 0 * x 1 * x 2 := by simp [Finset.prod_range_succ]
      rw [h, e3]
      rcases h3 with h3 | h3
      · rw [h] at hm; exact hm.trans h3
      · have := prod_le_pow_mean A y (fun i _ => (hy i).le) (m := Z / 3) (by positivity)
          (by rw [h]; push_cast; linarith)
        rw [h] at this; exact this.trans h3
    · have : A = univ := Finset.eq_univ_of_card A (by simpa using h)
      rw [h, this, e4]; exact hu.trans h4.le) (by rw [e4]; exact hu.trans_lt h4)
  simpa [Finset.sum_range_succ] using key

/-! ### Bước 1 -/

theorem core1 {s : ℝ} (hs : 0 < s) {t p q : ℝ} (ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t)
    (hq : 2 ≤ q) (hqp : q ≤ p) :
    (4 * (1 + |t + p + q|) / ((1 + p) * (1 + q))) ^ s +
      (4 * (1 + |t + p - q|) / ((1 + p) * (1 + q))) ^ s +
      (4 * (1 + |t - p + q|) / ((1 + p) * (1 + q))) ^ s +
      (4 * (1 + |t - p - q|) / ((1 + p) * (1 + q))) ^ s <
    (1 + |t + 1 + 1|) ^ s + (1 + |t + 1 - 1|) ^ s + (1 + |t - 1 + 1|) ^ s +
      (1 + |t - 1 - 1|) ^ s := by
  have ht0 : 0 ≤ t := by rcases ht with h | h | h | h <;> linarith
  have hp : 2 ≤ p := hq.trans hqp
  have hd : 0 < (1 + p) * (1 + q) := by positivity
  set y : Fin 4 → ℝ := ![4 * (1 + |t + p + q|) / ((1 + p) * (1 + q)),
    4 * (1 + |t + p - q|) / ((1 + p) * (1 + q)), 4 * (1 + |t - p + q|) / ((1 + p) * (1 + q)),
    4 * (1 + |t - p - q|) / ((1 + p) * (1 + q))] with hydef
  have hy : ∀ i, 0 < y i := by
    intro i; fin_cases i <;> simp only [y] <;> simp <;> positivity
  have hY : ∀ i, y i ≤ 4 * (t + 5) / 9 := by
    have a1 := step1_y1 ht0 hp hq (Or.inl rfl) (Or.inl rfl)
    have a2 := step1_y1 ht0 hp hq (Or.inl rfl) (Or.inr rfl)
    have a3 := step1_y1 ht0 hp hq (Or.inr rfl) (Or.inl rfl)
    have a4 := step1_y1 ht0 hp hq (Or.inr rfl) (Or.inr rfl)
    rw [show t + 1 * p + 1 * q = t + p + q by ring] at a1
    rw [show t + 1 * p + -1 * q = t + p - q by ring] at a2
    rw [show t + -1 * p + 1 * q = t - p + q by ring] at a3
    rw [show t + -1 * p + -1 * q = t - p - q by ring] at a4
    intro i; fin_cases i
    exacts [a1, a2, a3, a4]
  have hS : ∑ i, y i ≤ 16 * (t + 3) / 9 := by
    have := step1_mean ht0 hq hqp
    simp only [y, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hsum : ∑ i, y i ^ s = (4 * (1 + |t + p + q|) / ((1 + p) * (1 + q))) ^ s +
      (4 * (1 + |t + p - q|) / ((1 + p) * (1 + q))) ^ s +
      (4 * (1 + |t - p + q|) / ((1 + p) * (1 + q))) ^ s +
      (4 * (1 + |t - p - q|) / ((1 + p) * (1 + q))) ^ s := by
    simp only [y, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hsum]
  have hZ : 0 < 16 * (t + 3) / 9 := by positivity
  rcases ht with rfl | rfl | rfl | h3
  · have := major4 hs (fun i => if i < 2 then (3:ℝ) else 1) y hZ
      (fun i _ => by split_ifs <;> norm_num) hy hY hS (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) (by norm_num)
    norm_num at this ⊢
    linarith
  · have := major4 hs (fun i => if i < 1 then (4:ℝ) else 2) y hZ
      (fun i _ => by split_ifs <;> norm_num) hy hY hS (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) (by norm_num)
    norm_num at this ⊢
    linarith
  · have := major4 hs (fun i => if i < 1 then (5:ℝ) else if i < 3 then 3 else 1) y hZ
      (fun i _ => by split_ifs <;> norm_num) hy hY hS (by norm_num) (by norm_num)
      (Or.inl (by norm_num)) (by norm_num)
    norm_num at this ⊢
    linarith
  · obtain ⟨e1, e2, e3, e4⟩ := step1_x_large (t := t) (by linarith)
    have hb := step1_t3 h3
    have hb0 : 0 ≤ 4 * (t + 5) / 9 := by positivity
    have := major4 hs (fun i => if i < 1 then t + 3 else if i < 3 then t + 1 else t - 1) y hZ
      (fun i _ => by split_ifs <;> linarith) hy hY hS (by norm_num; linarith)
      (by norm_num
          calc _ ≤ (t + 1) ^ 2 := pow_le_pow_left₀ hb0 hb 2
            _ ≤ _ := by nlinarith)
      (Or.inl (by
          norm_num
          calc _ ≤ (t + 1) ^ 3 := pow_le_pow_left₀ hb0 hb 3
            _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ t + 1 by linarith) (show 0 ≤ t + 1 by linarith)]))
      (by
          norm_num
          refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ 4) (step1_total' (t := t) (by linarith))
          have := (step1_total (t := t) (by linarith)).1
          linarith)
    rw [e1, e2, e3, e4]
    norm_num at this ⊢
    linarith

/-! ### Bước 2 -/

/-- Hiệu hai cặp tại `t`. -/
noncomputable def dl (s p t : ℝ) : ℝ := (1 + |t + 1|) ^ s + (1 + |t - 1|) ^ s -
  ((2 * (1 + |t + p|) / (1 + p)) ^ s + (2 * (1 + |t - p|) / (1 + p)) ^ s)

theorem dl_neg (s p t : ℝ) : dl s p (-t) = dl s p t := by
  unfold dl
  rw [show -t + 1 = -(t - 1) by ring, show -t - 1 = -(t + 1) by ring,
    show -t + p = -(t - p) by ring, show -t - p = -(t + p) by ring]
  simp only [abs_neg]; ring

theorem dl_zero {s p : ℝ} (hp : 2 ≤ p) : dl s p 0 = 0 := by
  unfold dl
  have h : 2 * (1 + p) / (1 + p) = 2 := by field_simp
  rw [zero_add, zero_add, zero_sub, zero_sub, abs_neg, abs_neg, abs_one,
    abs_of_nonneg (by linarith : 0 ≤ p), h]
  norm_num

theorem dl_pos {s p t : ℝ} (hs : 0 < s) (hp : 2 ≤ p) (ht : 2 ≤ t) : 0 < dl s p t := by
  obtain ⟨h1, h2, h3⟩ := step2_large ht hp
  have hp1 : 0 < 1 + p := by linarith
  have hy2 : 2 * (1 + |t - p|) / (1 + p) ≤ 2 * (1 + |t + p|) / (1 + p) := by
    apply div_le_div_of_nonneg_right _ hp1.le
    have : |t - p| ≤ |t + p| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ t + p), abs_le]; constructor <;> linarith
    linarith
  set y : Fin 2 → ℝ := ![2 * (1 + |t + p|) / (1 + p), 2 * (1 + |t - p|) / (1 + p)]
  have hy : ∀ i, 0 < y i := by intro i; fin_cases i <;> simp only [y] <;> simp <;> positivity
  have hY : ∀ i, y i ≤ t + 2 := by
    intro i; fin_cases i
    exacts [h1.le, hy2.trans h1.le]
  have hu : ∏ i, y i < t * (t + 2) := by rw [Fin.prod_univ_two]; exact h2
  have hu2 : y 0 * y 1 < t * (t + 2) := by rwa [Fin.prod_univ_two] at hu
  have key := major_sub hs (fun i => if i = 0 then t + 2 else t) y (by norm_num)
    (fun i _ => by split_ifs <;> linarith) hy (fun A => by
      have hle : A.card ≤ 2 := by simpa using Finset.card_le_univ A
      have hm := prod_le_pow_max A y (fun i _ => (hy i).le) (m := t + 2) fun i _ => hY i
      obtain h | h | h : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
      · rw [h] at hm ⊢; simpa using hm
      · rw [h] at hm ⊢; simpa using hm
      · have : A = univ := Finset.eq_univ_of_card A (by simpa using h)
        rw [h, this]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]
        norm_num; linarith)
    (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num; linarith)
  rw [Fin.sum_univ_two] at key
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at key
  norm_num at key
  unfold dl
  rw [abs_of_nonneg (by linarith : 0 ≤ t + 1), abs_of_nonneg (by linarith : 0 ≤ t - 1),
    show 1 + (t + 1) = t + 2 by ring, show 1 + (t - 1) = t by ring]
  have e0 : y 0 = 2 * (1 + |t + p|) / (1 + p) := rfl
  have e1 : y 1 = 2 * (1 + |t - p|) / (1 + p) := rfl
  rw [e0, e1] at key
  linarith

/-- Tích con của một cặp `(a,b)`. -/
theorem pair_ite {a b B : ℝ} (P Q : Prop) [Decidable P] [Decidable Q] (h1 : 1 ≤ B) (ha : a ≤ B)
    (hb : b ≤ B) (hab : a * b ≤ B) : (if P then a else 1) * (if Q then b else 1) ≤ B := by
  split_ifs <;> (try simp only [mul_one, one_mul]) <;> assumption

theorem dl_13 {s p : ℝ} (hs : 0 < s) (hp : 2 ≤ p) : 0 < 3 * dl s p 1 + dl s p 3 := by
  obtain ⟨a1, b1, c1, d1, f1, g1⟩ := step2_t1 hp
  obtain ⟨a3, b3, -, -, c3⟩ := step2_t3 hp
  set α := 2 + 2 / (1 + p); set β := 2 - 2 / (1 + p)
  set γ := 2 * (1 + |3 + p|) / (1 + p) with hγ; set δ := 2 * (1 + |3 - p|) / (1 + p) with hδ
  have hp1 : 0 < 1 + p := by linarith
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hα0 : 0 < α := by simp only [α]; positivity
  have hβ0 : 0 < β := by linarith
  set y : Fin 8 → ℝ := ![α, β, α, β, α, β, γ, δ]
  have hy : ∀ i, 0 < y i := by intro i; fin_cases i <;> assumption
  set x : ℕ → ℝ := fun i => if i = 0 then 5 else if i < 5 then 3 else 1
  have hY : ∀ i, i ≠ 6 → y i ≤ 8 / 3 := by
    intro i hi; fin_cases i
    · exact d1
    · exact f1.trans (by norm_num)
    · exact d1
    · exact f1.trans (by norm_num)
    · exact d1
    · exact f1.trans (by norm_num)
    · exact absurd rfl hi
    · exact b3.trans (by norm_num)
  have hall : ∀ A : Finset (Fin 8), ∏ i ∈ A, y i ≤ 4 ^ 3 * (16 / 3) := by
    intro A
    have e : ∏ i ∈ A, y i = ∏ i, if i ∈ A then y i else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [e, Fin.prod_univ_eight]
    have hh : ∀ i, 0 < if i ∈ A then y i else 1 := fun i => by
      split_ifs; exacts [hy i, one_pos]
    have k1 := pair_ite (a := α) (b := β) (B := 4) (0 ∈ A) (1 ∈ A) (by norm_num) (by linarith)
      (by linarith) g1
    have k2 := pair_ite (a := α) (b := β) (B := 4) (2 ∈ A) (3 ∈ A) (by norm_num) (by linarith)
      (by linarith) g1
    have k3 := pair_ite (a := α) (b := β) (B := 4) (4 ∈ A) (5 ∈ A) (by norm_num) (by linarith)
      (by linarith) g1
    have k4 := pair_ite (a := γ) (b := δ) (B := 16 / 3) (6 ∈ A) (7 ∈ A) (by norm_num)
      (by linarith) (by linarith) c3
    have m1 := mul_nonneg (hh 0).le (hh 1).le
    have m2 := mul_nonneg (hh 2).le (hh 3).le
    have m3 := mul_nonneg (hh 4).le (hh 5).le
    have m4 := mul_nonneg (hh 6).le (hh 7).le
    have r1 := mul_le_mul k1 k2 m2 (by norm_num)
    have r2 := mul_le_mul r1 k3 m3 (by norm_num)
    have r3 := mul_le_mul r2 k4 m4 (by norm_num)
    refine (le_of_eq ?_).trans (r3.trans (by norm_num))
    simp only [y]; simp [mul_assoc]
  have hsmall : ∀ A : Finset (Fin 8), 1 ≤ A.card → ∏ i ∈ A, y i ≤ 4 * (8 / 3) ^ (A.card - 1) := by
    intro A hA
    by_cases h6 : (6 : Fin 8) ∈ A
    · rw [← Finset.mul_prod_erase A y h6]
      have := prod_le_pow_max (A.erase 6) y (fun i _ => (hy i).le) (m := 8 / 3)
        fun i hi => hY i (Finset.ne_of_mem_erase hi)
      rw [Finset.card_erase_of_mem h6] at this
      exact mul_le_mul a3 this (Finset.prod_nonneg fun i _ => (hy i).le) (by norm_num)
    · have := prod_le_pow_max A y (fun i _ => (hy i).le) (m := 8 / 3)
        fun i hi => hY i fun h => h6 (h ▸ hi)
      refine this.trans ?_
      obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := ⟨A.card - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have key := major_sub hs x y (by norm_num)
    (fun i _ => by simp only [x]; split_ifs <;> norm_num) hy (fun A => by
      have hle : A.card ≤ 8 := by simpa using Finset.card_le_univ A
      rcases Nat.eq_zero_or_pos A.card with h0 | h0
      · rw [h0, Finset.card_eq_zero.1 h0]; simp
      have hs1 := hsmall A h0
      have hs2 := hall A
      generalize A.card = n at *
      interval_cases n <;> norm_num [x, Finset.prod_range_succ] at hs1 ⊢ <;> linarith)
    (by
      have := hall univ
      norm_num [x, Finset.prod_range_succ]
      linarith)
  have es : ∑ i, y i ^ s = 3 * (α ^ s + β ^ s) + (γ ^ s + δ ^ s) := by
    rw [Fin.sum_univ_eight]
    show α ^ s + β ^ s + α ^ s + β ^ s + α ^ s + β ^ s + γ ^ s + δ ^ s = _
    ring
  have ex : ∑ i ∈ range 8, x i ^ s = 5 ^ s + 4 * 3 ^ s + 3 := by
    norm_num [x, Finset.sum_range_succ]; ring
  rw [es, ex] at key
  unfold dl
  rw [a1, b1]
  norm_num
  linarith

theorem dl_combo {s p : ℝ} (hs : 0 < s) (hp : 2 ≤ p) (n : ℕ) (hn : 2 ≤ n) :
    0 < avg n (fun z : ℤ => dl s p z) 0 := by
  have hpos : ∀ z : ℤ, 2 ≤ |z| → 0 < dl s p z := by
    intro z hz
    rcases abs_cases z with ⟨h, -⟩ | ⟨h, -⟩
    · exact dl_pos hs hp (by rw [h] at hz; exact_mod_cast hz)
    · rw [← dl_neg]; exact dl_pos hs hp (by rw [h] at hz; exact_mod_cast hz)
  rw [avg_binom]
  apply mul_pos (by positivity)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · apply Finset.sum_pos'
    · intro i hi
      apply mul_nonneg (Nat.cast_nonneg _)
      by_cases h : i = m
      · subst h
        have : ((0 + 2 * (i:ℤ) - ((2 * i : ℕ) : ℤ) : ℤ) : ℝ) = 0 := by push_cast; ring
        rw [this, dl_zero hp]
      · refine (hpos _ ?_).le
        rcases abs_cases (0 + 2 * (i:ℤ) - ((2 * m : ℕ) : ℤ)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
          push_cast at * <;> omega
    · refine ⟨2 * m, by simp, mul_pos (by simp) (hpos _ ?_)⟩
      rw [abs_of_nonneg (by push_cast; omega)]; push_cast; omega
  · have hm : 1 ≤ m := by omega
    set F : ℕ → ℝ := fun i => ((2 * m + 1).choose i : ℝ) *
      dl s p ((0 + 2 * (i:ℤ) - ((2 * m + 1 : ℕ) : ℤ) : ℤ) : ℝ) with hF
    set U : Finset ℕ := {m - 1, m, m + 1, m + 2}
    have hU : U ⊆ range (2 * m + 1 + 1) := by
      intro i hi; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]; omega
    show 0 < ∑ i ∈ range (2 * m + 1 + 1), F i
    rw [← Finset.sum_sdiff hU]
    have hrest : 0 ≤ ∑ i ∈ range (2 * m + 1 + 1) \ U, F i := by
      apply Finset.sum_nonneg; intro i hi
      simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      refine mul_nonneg (Nat.cast_nonneg _) (hpos _ ?_).le
      rcases abs_cases (0 + 2 * (i:ℤ) - ((2 * m + 1 : ℕ) : ℤ)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1] <;> push_cast at * <;> omega
    have hsumU : ∑ i ∈ U, F i = F (m - 1) + F m + F (m + 1) + F (m + 2) := by
      simp only [U]
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    have v1 : F m = ((2 * m + 1).choose m : ℝ) * dl s p 1 := by
      simp only [hF]; congr 1; rw [← dl_neg]; congr 1; push_cast; ring
    have v2 : F (m + 1) = ((2 * m + 1).choose m : ℝ) * dl s p 1 := by
      simp only [hF]; rw [Nat.choose_symm_half]; congr 2; push_cast; ring
    have v3 : F (m - 1) = ((2 * m + 1).choose (m - 1) : ℝ) * dl s p 3 := by
      simp only [hF]; congr 1; rw [← dl_neg]; congr 1; push_cast [Nat.cast_sub hm]; ring
    have v4 : F (m + 2) = ((2 * m + 1).choose (m - 1) : ℝ) * dl s p 3 := by
      simp only [hF]
      rw [Nat.choose_symm_of_eq_add (show 2 * m + 1 = (m + 2) + (m - 1) by omega)]
      congr 2; push_cast; ring
    have hc : ((2 * m + 1).choose m : ℝ) ≤ 3 * ((2 * m + 1).choose (m - 1) : ℝ) := by
      have h := step2_ratio m hm
      have h' : (2 * m + 1).choose m * m ≤ (3 * (2 * m + 1).choose (m - 1)) * m := by
        rw [h]; nlinarith [Nat.zero_le ((2 * m + 1).choose (m - 1))]
      exact_mod_cast Nat.le_of_mul_le_mul_right h' hm
    have hc0 : (0:ℝ) < ((2 * m + 1).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have := step2_combine hc0 hc (dl_13 hs hp) (dl_pos hs hp (by norm_num : (2:ℝ) ≤ 3))
    rw [hsumU, v1, v2, v3, v4]
    linarith

/-! ### Trung bình dấu với chỉ số tùy ý -/

/-- `T_m f(n) = (f(n+m)+f(n-m))/2`. -/
noncomputable def T (m : ℤ) (f : ℤ → ℝ) (n : ℤ) : ℝ := (f (n + m) + f (n - m)) / 2

/-- `avL ms f c = 𝔼 f(c + Σ ε_i m_i)` (xem `avL_eq_sum`). -/
noncomputable def avL : List ℤ → (ℤ → ℝ) → ℤ → ℝ
  | [], f => f
  | m :: ms, f => avL ms (T m f)

theorem T_comm (p q : ℤ) (f : ℤ → ℝ) : T p (T q f) = T q (T p f) := by
  funext n; unfold T
  rw [show n + p + q = n + q + p by ring, show n + p - q = n - q + p by ring,
    show n - p + q = n + q - p by ring, show n - p - q = n - q - p by ring]; ring

theorem avL_perm {l l' : List ℤ} (h : l.Perm l') : ∀ f, avL l f = avL l' f := by
  induction h with
  | nil => intro f; rfl
  | cons x _ ih => intro f; exact ih _
  | swap x y l => intro f; show avL l (T x (T y f)) = avL l (T y (T x f)); rw [T_comm]
  | trans _ _ h1 h2 => intro f; rw [h1, h2]

theorem avL_ones (k : ℕ) : ∀ f, avL (List.replicate k 1) f = avg k f := by
  induction k with
  | zero => intro f; rfl
  | succ k ih =>
    intro f; funext c
    rw [List.replicate_succ, avg_last]
    show avL (List.replicate k 1) (T 1 f) c = _
    rw [ih]; rfl

theorem avL_lt (ms : List ℤ) : ∀ {f g : ℤ → ℝ}, (∀ n, f n < g n) → ∀ n, avL ms f n < avL ms g n := by
  induction ms with
  | nil => intro f g h; exact h
  | cons m ms ih =>
    intro f g h; exact ih fun n => by unfold T; linarith [h (n + m), h (n - m)]

theorem avL_smul (r : ℝ) (ms : List ℤ) :
    ∀ f : ℤ → ℝ, avL ms (fun n => r * f n) = fun n => r * avL ms f n := by
  induction ms with
  | nil => intro f; rfl
  | cons m ms ih =>
    intro f
    show avL ms (T m fun n => r * f n) = fun n => r * avL ms (T m f) n
    rw [← ih]; congr 1; funext n; unfold T; ring

theorem avL_abs (ms : List ℤ) : ∀ f, avL (ms.map fun m => |m|) f = avL ms f := by
  induction ms with
  | nil => intro f; rfl
  | cons m ms ih =>
    intro f
    show avL (ms.map fun m => |m|) (T |m| f) = avL ms (T m f)
    rw [ih]; congr 1; funext n; unfold T
    rcases abs_cases m with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    rw [show n + -m = n - m by ring, show n - -m = n + m by ring]; ring

theorem ws_neg (s : ℝ) (n : ℤ) : ws s (-n) = ws s n := by unfold ws; push_cast; rw [abs_neg]
theorem ws_pos (s : ℝ) (n : ℤ) : 0 < ws s n := Real.rpow_pos_of_pos (by positivity) _
theorem ws_one (s : ℝ) : ws s 1 = 2 ^ s := by unfold ws; norm_num
theorem ws_abs (s : ℝ) (n : ℤ) : ws s |n| = ws s n := by unfold ws; push_cast; rw [abs_abs]

/-- Bước 1 trên `ℤ`. -/
theorem step1 {s : ℝ} (hs : 0 < s) {p q : ℤ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℤ) :
    T q (T p (ws s)) n < ws s p * ws s q / (ws s 1 * ws s 1) * T 1 (T 1 (ws s)) n := by
  wlog hqp : q ≤ p generalizing p q with H
  · have := H hq hp (by omega)
    rwa [T_comm, mul_comm (ws s q)] at this
  wlog hn : 0 ≤ n generalizing n with H
  · have := H (-n) (by omega)
    have e : ∀ a b : ℤ, T a (T b (ws s)) (-n) = T a (T b (ws s)) n := fun a b => by
      unfold T
      rw [← ws_neg s (-n + a + b), ← ws_neg s (-n + a - b), ← ws_neg s (-n - a + b),
        ← ws_neg s (-n - a - b), show -(-n + a + b) = n - a - b by ring,
        show -(-n + a - b) = n - a + b by ring, show -(-n - a + b) = n + a - b by ring,
        show -(-n - a - b) = n + a + b by ring]; ring
    rwa [e, e] at this
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have key := core1 hs (t := n) (p := p) (q := q) (by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h | h | h | h
    · left; exact_mod_cast h
    · right; left; exact_mod_cast h
    · right; right; left; exact_mod_cast h
    · right; right; right; exact_mod_cast h) hq' (by exact_mod_cast hqp)
  have hP := ws_pos s p; have hQ := ws_pos s q
  have e4 : (4:ℝ) ^ s = ws s 1 * ws s 1 := by
    rw [ws_one, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h4 : (0:ℝ) < 4 ^ s := by positivity
  have hv : ∀ u : ℝ, (4 * (1 + |u|) / ((1 + p) * (1 + q))) ^ s =
      4 ^ s / (ws s p * ws s q) * (1 + |u|) ^ s := fun u => by
    unfold ws
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ p), abs_of_nonneg (by linarith : (0:ℝ) ≤ q),
      ← Real.mul_rpow (by linarith) (by linarith), Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity)]
    ring
  rw [hv, hv, hv, hv, ← mul_add, ← mul_add, ← mul_add, div_mul_eq_mul_div,
    div_lt_iff₀ (mul_pos hP hQ)] at key
  rw [← e4, div_mul_eq_mul_div, lt_div_iff₀ h4]
  unfold T ws at *
  push_cast at *
  rw [show (n:ℝ) + q + p = n + p + q by ring, show (n:ℝ) + q - p = n - p + q by ring,
    show (n:ℝ) - q + p = n + p - q by ring, show (n:ℝ) - q - p = n - p - q by ring]
  nlinarith [key]

/-- Bước 2 trên `ℤ`. -/
theorem step2 {s : ℝ} (hs : 0 < s) {p : ℤ} (hp : 2 ≤ p) (n : ℕ) (hn : 2 ≤ n) :
    avg n (T p (ws s)) 0 < ws s p / ws s 1 * avg (n + 1) (ws s) 0 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hP := ws_pos s p; have h1 := ws_pos s 1
  have h := dl_combo hs hp' n hn
  have e : (fun z : ℤ => dl s p z) = fun z : ℤ => 2 * T 1 (ws s) z +
      (-(2 * ws s 1 / ws s p)) * T p (ws s) z := by
    funext z
    have hv : ∀ u : ℝ, (2 * (1 + |u|) / (1 + p)) ^ s = ws s 1 / ws s p * (1 + |u|) ^ s := fun u => by
      rw [ws_one]; unfold ws
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ p), Real.div_rpow (by positivity) (by linarith),
        Real.mul_rpow (by norm_num) (by positivity)]
      ring
    unfold dl
    rw [hv, hv]
    generalize ws s 1 = A; generalize ws s p = B
    unfold T ws; push_cast; ring
  rw [e, avg_add (fun z => 2 * T 1 (ws s) z) (fun z => (-(2 * ws s 1 / ws s p)) * T p (ws s) z),
    avg_smul, avg_smul] at h
  have hl : avg (n + 1) (ws s) 0 = avg n (T 1 (ws s)) 0 := avg_last _ _ _
  rw [hl]
  have h2 : ws s 1 / ws s p * avg n (T p (ws s)) 0 < avg n (T 1 (ws s)) 0 := by
    have : 2 * ws s 1 / ws s p = 2 * (ws s 1 / ws s p) := by ring
    rw [this] at h; linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hP] at h2
  rw [div_mul_eq_mul_div, lt_div_iff₀ h1]
  linarith

/-- Quy nạp: thay lần lượt mọi tọa độ `≥ 2` bằng `1`. -/
theorem reduce {s : ℝ} (hs : 0 < s) : ∀ (l : List ℤ) (n : ℕ), (∀ p ∈ l, 2 ≤ p) → l ≠ [] →
    3 ≤ l.length + n → avL (l ++ List.replicate n 1) (ws s) 0 <
      (l.map (ws s)).prod / (ws s 1) ^ l.length * avg (l.length + n) (ws s) 0
  | [], _, _, h, _ => absurd rfl h
  | [p], n, hl, _, h3 => by
    have := step2 hs (hl p (by simp)) n (by simpa [add_comm] using h3)
    show avL (List.replicate n 1) (T p (ws s)) 0 < _
    rw [avL_ones]
    simpa [add_comm] using this
  | p :: q :: l, n, hl, _, h3 => by
    have h1 := ws_pos s 1
    have hP := ws_pos s p; have hQ := ws_pos s q
    have a1 : avL (p :: q :: l ++ List.replicate n 1) (ws s) 0 <
        ws s p * ws s q / (ws s 1 * ws s 1) *
          avL (l ++ List.replicate n 1) (T 1 (T 1 (ws s))) 0 := by
      show avL (l ++ List.replicate n 1) (T q (T p (ws s))) 0 < _
      have := avL_lt (l ++ List.replicate n 1) (step1 hs (hl p (by simp)) (hl q (by simp))) 0
      rwa [avL_smul] at this
    have a2 : avL (l ++ List.replicate n 1) (T 1 (T 1 (ws s))) =
        avL (l ++ List.replicate (n + 2) 1) (ws s) := by
      refine (avL_perm (l := 1 :: 1 :: (l ++ List.replicate n 1)) ?_ (ws s))
      rw [show List.replicate (n + 2) (1:ℤ) = 1 :: 1 :: List.replicate n 1 from rfl]
      exact ((List.perm_middle (a := (1:ℤ)) (l₁ := l) (l₂ := 1 :: List.replicate n 1)).trans
        ((List.perm_middle (a := (1:ℤ)) (l₁ := l) (l₂ := List.replicate n 1)).cons 1)).symm
    have hc : 0 < ws s p * ws s q / (ws s 1 * ws s 1) := by positivity
    have a3 : avL (l ++ List.replicate (n + 2) 1) (ws s) 0 ≤
        (l.map (ws s)).prod / (ws s 1) ^ l.length * avg (l.length + (n + 2)) (ws s) 0 := by
      by_cases h0 : l = []
      · subst h0; rw [List.nil_append, avL_ones]; simp
      · exact (reduce hs l (n + 2) (fun x hx => hl x (by simp [hx])) h0
          (by simp at h3; omega)).le
    rw [a2] at a1
    refine a1.trans_le ((mul_le_mul_of_nonneg_left a3 hc.le).trans (le_of_eq ?_))
    have hlen : (p :: q :: l).length + n = l.length + (n + 2) := by simp; omega
    rw [hlen]
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    field_simp

/-- `M_k(m)` của (poly:M). -/
noncomputable def M (s : ℝ) (ms : List ℤ) : ℝ :=
  2 ^ (ms.length / 2) * avL ms (ws s) 0 / (ms.map (ws s)).prod

theorem prod_ws_pos (s : ℝ) (ms : List ℤ) : 0 < (ms.map (ws s)).prod :=
  List.prod_pos (by simpa using fun n _ => ws_pos s n)

theorem M_abs (s : ℝ) (ms : List ℤ) : M s (ms.map fun m => |m|) = M s ms := by
  unfold M
  rw [avL_abs, List.length_map, List.map_map]
  rw [show (ws s ∘ fun m : ℤ => |m|) = ws s from funext fun n => ws_abs s n]

theorem M_perm (s : ℝ) {l l' : List ℤ} (h : l.Perm l') : M s l = M s l' := by
  unfold M; rw [avL_perm h, h.length_eq, (h.map _).prod_eq]

/-- `a_k = M_k(1,…,1)`. -/
theorem M_ones (s : ℝ) (k : ℕ) : M s (List.replicate k 1) = a s k := by
  unfold M a
  rw [avL_ones, List.length_replicate, List.map_replicate, List.prod_replicate, ws_one]; ring

theorem M_lt {s : ℝ} (hs : 0 < s) (l : List ℤ) (n : ℕ) (hl : ∀ p ∈ l, 2 ≤ p) (h0 : l ≠ [])
    (h3 : 3 ≤ l.length + n) : M s (l ++ List.replicate n 1) < a s (l.length + n) := by
  have h := reduce hs l n hl h0 h3
  have h1 := ws_pos s 1
  have hP := prod_ws_pos s l
  rw [← M_ones]; unfold M
  rw [avL_ones, List.length_append, List.length_replicate, List.length_replicate, List.map_append,
    List.map_replicate, List.map_replicate, List.prod_append, List.prod_replicate,
    List.prod_replicate, mul_div_assoc, mul_div_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  refine h.trans_le (le_of_eq ?_)
  rw [pow_add]; field_simp

/-- [Định lý 4.3 (poly:thm)] Với `s > 0`, `k ≥ 3` và `m ∈ (ℤ∖{0})^k`: `M_k(m) ≤ a_k`, dấu bằng khi
và chỉ khi mọi `|m_i| = 1`. -/
theorem poly_thm {s : ℝ} (hs : 0 < s) (ms : List ℤ) (hnz : ∀ m ∈ ms, m ≠ 0) (h3 : 3 ≤ ms.length) :
    M s ms ≤ a s ms.length ∧ (M s ms = a s ms.length ↔ ∀ m ∈ ms, |m| = 1) := by
  set ns := ms.map fun m => |m| with hns
  have hns1 : ∀ m ∈ ns, 1 ≤ m := by
    intro m hm; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm; exact Int.one_le_abs (hnz x hx)
  set l := ns.filter fun m => decide (m ≠ 1)
  set r := ns.filter fun m => !decide (m ≠ 1)
  have hperm : (l ++ r).Perm ns := List.filter_append_perm _ _
  have hr : r = List.replicate r.length 1 := List.eq_replicate_iff.2 ⟨rfl, fun b hb => by
    have := (List.mem_filter.1 hb).2; simpa using this⟩
  have hl : ∀ p ∈ l, 2 ≤ p := fun p hp => by
    obtain ⟨a1, a2⟩ := List.mem_filter.1 hp
    have := hns1 p a1; have : p ≠ 1 := by simpa using a2
    omega
  have hlen : l.length + r.length = ms.length := by
    have := hperm.length_eq; rwa [List.length_append, hns, List.length_map] at this
  have hM : M s ms = M s (l ++ List.replicate r.length 1) := by
    rw [← hr, M_perm s hperm, hns, M_abs]
  by_cases h0 : l = []
  · have hones : ∀ m ∈ ms, |m| = 1 := fun m hm => by
      by_contra h
      have : |m| ∈ l := List.mem_filter.2 ⟨List.mem_map.2 ⟨m, hm, rfl⟩, by simpa using h⟩
      rw [h0] at this; simp at this
    have : M s ms = a s ms.length := by
      rw [hM, h0, List.nil_append, M_ones, ← hlen, h0]; simp
    exact ⟨this.le, fun _ => hones, fun _ => this⟩
  · have := M_lt hs l r.length hl h0 (by omega)
    rw [← hM, hlen] at this
    refine ⟨this.le, fun h => absurd h this.ne, fun h => absurd ?_ h0⟩
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    have h2 := hl p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hp).1
    simp only [h x hx] at h2; omega

/-! ### Bước 3: công thức (poly:nu) -/

open S2S3a.Bilin S2S3a.Sign S2S3a.OddUniv

/-- `avL` đúng là trung bình trên các bộ dấu. -/
theorem avL_eq_sum (ms : List ℤ) : ∀ (f : ℤ → ℝ) (c : ℤ),
    ∑ σ : Fin ms.length → Bool, f (c + ss ms σ) = 2 ^ ms.length * avL ms f c := by
  induction ms with
  | nil => intro f c; simp [ss, avL]
  | cons m ms ih =>
    intro f c
    show ∑ σ : Fin (ms.length + 1) → Bool, f (c + ss (m :: ms) σ) = 2 ^ (ms.length + 1) * _
    have hss : ∀ (b : Bool) (σ : Fin ms.length → Bool),
        ss (m :: ms) (Fin.cons b σ : Fin (ms.length + 1) → Bool) =
          (if b then m else -m) + ss ms σ := fun b σ => by
      unfold ss
      exact Fin.sum_univ_succ (n := ms.length) (fun i : Fin (ms.length + 1) =>
        if (Fin.cons b σ : Fin (ms.length + 1) → Bool) i then (m :: ms).get i else -(m :: ms).get i)
    rw [← (Fin.consEquiv (fun _ : Fin (ms.length + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have e1 : ∀ σ : Fin ms.length → Bool,
        f (c + ss (m :: ms) ((Fin.consEquiv (fun _ : Fin (ms.length + 1) => Bool)) (true, σ))) =
          f (c + ss ms σ + m) := fun σ => by
      rw [show (Fin.consEquiv (fun _ : Fin (ms.length + 1) => Bool)) (true, σ) =
        (Fin.cons true σ : Fin (ms.length + 1) → Bool) from rfl, hss]
      congr 1; simp; ring
    have e2 : ∀ σ : Fin ms.length → Bool,
        f (c + ss (m :: ms) ((Fin.consEquiv (fun _ : Fin (ms.length + 1) => Bool)) (false, σ))) =
          f (c + ss ms σ - m) := fun σ => by
      rw [show (Fin.consEquiv (fun _ : Fin (ms.length + 1) => Bool)) (false, σ) =
        (Fin.cons false σ : Fin (ms.length + 1) → Bool) from rfl, hss]
      congr 1; simp; ring
    simp only [e1, e2]
    rw [← Finset.sum_add_distrib]
    have := ih (T m f) c
    show _ = 2 ^ (ms.length + 1) * avL ms (T m f) c
    calc _ = ∑ σ : Fin ms.length → Bool, 2 * T m f (c + ss ms σ) :=
          Finset.sum_congr rfl fun σ _ => by unfold T; ring
      _ = 2 * (2 ^ ms.length * avL ms (T m f) c) := by rw [← Finset.mul_sum, this]
      _ = _ := by ring

theorem atoms_M {s : ℝ} (ms : List ℤ) :
    wn (ws s) (hpL (ms.map e)) ≤ M s ms * (ms.map (ws s)).prod := by
  refine (S4Nu.atoms_le (fun n => (ws_pos s n).le) (ws_neg s) ms).trans (le_of_eq ?_)
  have h := avL_eq_sum ms (ws s) 0
  simp only [zero_add] at h
  have hP := prod_ws_pos s ms
  rw [h]; unfold M; field_simp

theorem ones_M (s : ℝ) (l : ℕ) : wn (ws s) (hpL ((List.replicate l (1:ℤ)).map e)) =
    a s l * ((List.replicate l (1:ℤ)).map (ws s)).prod := by
  have h := avL_eq_sum (List.replicate l 1) (ws s) 0
  simp only [zero_add] at h
  have hP := prod_ws_pos s (List.replicate l 1)
  rw [S4Nu.ones_eq (ws_neg s), h, ← M_ones]; unfold M
  rw [List.length_replicate]; field_simp

/-- Mọi hằng số của tích `k` thừa số chặn được tích `l ≤ k` nguyên tử `e_1`. -/
theorem lower_ones {w : ℤ → ℝ} (hw0 : w 0 = 1) {k l : ℕ} (hl : l ≤ k) {C : ℝ} (hC : C ∈ nuB w k) :
    wn w (hpL ((List.replicate l (1:ℤ)).map e)) ≤ C * ((List.replicate l (1:ℤ)).map w).prod := by
  have h := hC.2 ((List.replicate l (1:ℤ) ++ List.replicate (k - l) 0).map e) (by simp; omega)
  have hfil : (List.replicate l (1:ℤ) ++ List.replicate (k - l) 0).filter (fun m => m ≠ 0) =
      List.replicate l 1 := by
    simp [List.filter_append, List.filter_replicate]
  have hP : (((List.replicate l (1:ℤ) ++ List.replicate (k - l) 0).map e).map (wn w)).prod =
      ((List.replicate l (1:ℤ)).map w).prod := by
    rw [List.map_map, show (wn w ∘ e) = w from funext fun n => wn_e _ n, prod_filter hw0, hfil]
  rwa [hP, hpL_filter, hfil] at h

/-- Hằng số của tích `k ≥ 2` thừa số là hằng số song tuyến tính. -/
theorem nuB_bilin {w : ℤ → ℝ} (hw0 : w 0 = 1) {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : C ∈ nuB w k) :
    C ∈ bilinBounds w := by
  intro u v
  have h := hC.2 (u :: v :: List.replicate (k - 2) 1) (by simp; omega)
  have h1 : ∀ n : ℕ, hpL (List.replicate n (1 : L)) = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; show hp 1 (hpL _) = 1; rw [ih, hp_one_right]
  have hw1 : wn w 1 = 1 := by rw [← e_zero, wn_e, hw0]
  have e1 : hpL (u :: v :: List.replicate (k - 2) 1) = hp u v := by
    show hp u (hp v (hpL _)) = _; rw [h1, hp_one_right]
  rw [e1] at h
  simpa [hw1, mul_assoc] using h

/-- Vế phải của (poly:nu). -/
noncomputable def V (s : ℝ) (k : ℕ) : ℝ :=
  (insert ((2:ℝ) ^ (1 - s)) ((Finset.Icc 2 (k / 2)).image fun j => a s (2 * j))).max'
    (Finset.insert_nonempty _ _)

theorem V_ge_C (s : ℝ) (k : ℕ) : (2:ℝ) ^ (1 - s) ≤ V s k :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem V_ge_a (s : ℝ) {k j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ k / 2) : a s (2 * j) ≤ V s k := by
  unfold V
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (fun j => a s (2 * j)) (Finset.mem_Icc.2 ⟨h2, hj⟩)))

theorem V_le {s : ℝ} {k : ℕ} {C : ℝ} (h1 : (2:ℝ) ^ (1 - s) ≤ C)
    (h2 : ∀ j, 2 ≤ j → j ≤ k / 2 → a s (2 * j) ≤ C) : V s k ≤ C := by
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact h1
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    exact h2 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2

theorem V_mono (s : ℝ) : Monotone (V s) := fun i j hij =>
  V_le (V_ge_C s j) fun l h1 h2 => V_ge_a s h1 (h2.trans (Nat.div_le_div_right hij))

theorem ws_eq_mix (s : ℝ) : ws s = S4.Mix.w s 0 := by
  funext n; simp [ws, S4.Mix.w, S4.Mix.W]

/-- [Định lý 4.3, (poly:nu)] Với `0 < s < 1`, `k ≥ 2`:
`ν_k = max({2^{1-s}} ∪ {a_{2j} : 2 ≤ j ≤ ⌊k/2⌋})`. -/
theorem poly_nu {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {k : ℕ} (hk : 2 ≤ k) :
    IsLeast (nuB (ws s) k) (V s k) := by
  have hCw : IsLeast (bilinBounds (ws s)) ((2:ℝ) ^ (1 - s)) := by
    rw [ws_eq_mix]; exact S4Link.Cw_poly hs.le hs1
  have hw : ∀ n, 0 ≤ ws s n := fun n => (ws_pos s n).le
  have hw0 : ws s 0 = 1 := (ws_val s).1
  have hC1 : (1:ℝ) ≤ 2 ^ (1 - s) := Real.one_le_rpow (by norm_num) (by linarith)
  constructor
  · refine nuB_of_atoms hw (zero_le_one.trans (hC1.trans (V_ge_C s k))) fun ms hms => ?_
    rw [← hms]
    refine drop_zero hw hw0 (V s) (V_mono s) (fun ms hnz => ?_) ms
    have hP := prod_ws_pos s ms
    match ms, hnz, hP with
    | [], _, _ =>
      have h1 : wn (ws s) (hpL (([] : List ℤ).map e)) = 1 := by
        show wn (ws s) 1 = 1; rw [← e_zero, wn_e, hw0]
      rw [h1]; simpa using hC1.trans (V_ge_C s 0)
    | [x], _, hP =>
      have h1 : wn (ws s) (hpL ([x].map e)) = ws s x := by
        show wn (ws s) (hp (e x) 1) = _; rw [hp_one_right, wn_e]
      rw [h1]; simpa using le_mul_of_one_le_left (hw x) (hC1.trans (V_ge_C s 1))
    | [x, y], _, hP =>
      have h1 : wn (ws s) (hpL ([x, y].map e)) ≤ 2 ^ (1 - s) * ws s x * ws s y := by
        have := hCw.1 (e x) (e y)
        show wn (ws s) (hp (e x) (hp (e y) 1)) ≤ _
        rwa [hp_one_right, ← wn_e (ws s) x, ← wn_e (ws s) y]
      refine h1.trans ?_
      rw [mul_assoc]
      simpa using mul_le_mul_of_nonneg_right (V_ge_C s 2) (mul_nonneg (hw x) (hw y))
    | x :: y :: z :: l, hnz, hP =>
      set ms := x :: y :: z :: l
      have h3 : 3 ≤ ms.length := by simp [ms]
      refine (atoms_M ms).trans (mul_le_mul_of_nonneg_right ?_ hP.le)
      refine (poly_thm hs ms hnz h3).1.trans ?_
      generalize ms.length = n at *
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · exact V_ge_a s (by omega) (by omega)
      · refine (a_odd_lt hs j (by omega)).le.trans ?_
        rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj
        · exact (a2_le hs.le hs1.le).trans (V_ge_C s _)
        · exact V_ge_a s hj (by omega)
  · intro C hC
    refine V_le (hCw.2 (nuB_bilin hw0 hk hC)) fun j h2 hj => ?_
    have h := lower_ones hw0 (show 2 * j ≤ k by omega) hC
    rw [ones_M] at h
    exact le_of_mul_le_mul_right h (prod_ws_pos s _)

theorem poly_nu_eq {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {k : ℕ} (hk : 2 ≤ k) :
    nu (ws s) k = V s k := (poly_nu hs hs1 hk).csInf_eq

end S4Poly

#print axioms S4Poly.poly_thm
#print axioms S4Poly.poly_nu
#print axioms S4Poly.poly_nu_eq
#print axioms S4.Prefix.abel_lower
#print axioms S4.Prefix.prefix_major
#print axioms S4.Prefix.step1_y1
#print axioms S4.Prefix.step1_sum
#print axioms S4.Prefix.step1_mean
#print axioms S4.Prefix.step1_small
#print axioms S4.Prefix.step1_x_large
#print axioms S4.Prefix.step1_t3
#print axioms S4.Prefix.step1_t2
#print axioms S4.Prefix.step1_total
#print axioms S4.Prefix.step1_total'
#print axioms S4.Prefix.step2_large
#print axioms S4.Prefix.step2_ratio
#print axioms S4.Prefix.step2_ratio_le
#print axioms S4.Prefix.step2_t1
#print axioms S4.Prefix.step2_t3
#print axioms S4.Prefix.step2_prefix
#print axioms S4.Prefix.step2_combine
#print axioms S4.Prefix.step3_shift

