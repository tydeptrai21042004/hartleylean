import KQ3_2_BoDe_sign
import KQ3_3_DinhLy_odd_sharp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Định lý odd:univ, Hệ quả truncate, Mệnh đề strict: phần đại số / bất đẳng thức

Tệp này hình thức hóa các bước đại số và bất đẳng thức hữu hạn mà chứng minh trong bài dựa
vào (các đồng nhất thức cho `A*`, `L(C)`, `32C³ − 27(2C−1)² = (2C−3)²(8C−3)`, đệ quy `B_j`,
công thức xác suất lẻ, các bước 3–6), cùng với phần tương đương
`2c − 1 > c^{3/2} ⇔ 1 < c < (3+√5)/2` của Định lý odd:sharp.
-/

namespace S2S3a.Univ

open Real

/-! ## Định lý odd:sharp — phần tương đương -/

/-- [Định lý odd:sharp] Với `c ≥ 1`: `2c − 1 > c^{3/2} ⇔ 1 < c < (3+√5)/2`. -/
theorem odd_equiv (c : ℝ) (hc : 1 ≤ c) :
    c ^ ((3 : ℝ) / 2) < 2 * c - 1 ↔ 1 < c ∧ c < (3 + Real.sqrt 5) / 2 := by
  have hc0 : 0 ≤ c := by linarith
  set s := Real.sqrt c with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg c
  have hss : s ^ 2 = c := Real.sq_sqrt hc0
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hc
  have hpow : c ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc0]; norm_num
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h52 : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  -- golden ratio `φ = (1+√5)/2`, `φ² = (3+√5)/2`
  set φ := (1 + Real.sqrt 5) / 2
  have hφ : φ ^ 2 = (3 + Real.sqrt 5) / 2 := by simp only [φ]; nlinarith
  have hφ1 : 1 < φ := by simp only [φ]; linarith
  rw [hpow, ← hss, ← hφ]
  -- `2s² − 1 − s³ = −(s − 1)(s² − s − 1)`, và `s² − s − 1 < 0 ⇔ s < φ` (với `s ≥ 1`)
  have key : s ^ 2 - s - 1 = (s - φ) * (s + φ - 1) := by
    simp only [φ]; ring_nf; nlinarith
  constructor
  · intro h
    have h1 : 0 < (s - 1) * (-(s ^ 2 - s - 1)) := by nlinarith
    have hs1' : 1 < s := by
      by_contra hh; push Not at hh
      have h' : s = 1 := le_antisymm hh hs1
      rw [h'] at h1; norm_num at h1
    have hq : s ^ 2 - s - 1 < 0 := by
      by_contra hh; push Not at hh; nlinarith
    have hsφ : s < φ := by
      by_contra hh; push Not at hh
      have : 0 ≤ (s - φ) * (s + φ - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    refine ⟨by nlinarith, ?_⟩
    exact pow_lt_pow_left₀ hsφ hs0 (by norm_num)
  · rintro ⟨h1, h2⟩
    have hs1' : 1 < s := by nlinarith
    have hsφ : s < φ := by
      by_contra hh; push Not at hh
      have := pow_le_pow_left₀ (by linarith) hh 2
      linarith
    have hq : s ^ 2 - s - 1 < 0 := by
      rw [key]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith

/-! ## Định lý odd:univ — các đồng nhất thức và bất đẳng thức đại số -/

/-- `L(C) = C²(3C−1)/(C²+2C−1)`. -/
noncomputable def Lf (C : ℝ) : ℝ := C ^ 2 * (3 * C - 1) / (C ^ 2 + 2 * C - 1)

theorem Delta_pos {C : ℝ} (hC : 1 ≤ C) : 0 < C ^ 2 + 2 * C - 1 := by nlinarith

/-- [Định lý odd:univ] `L(C) − (2C−1) = (C−1)Q/Δ`, `Q = C² − 3C + 1`, `Δ = C² + 2C − 1`. -/
theorem L_sub {C : ℝ} (hC : 1 ≤ C) :
    Lf C - (2 * C - 1) = (C - 1) * (C ^ 2 - 3 * C + 1) / (C ^ 2 + 2 * C - 1) := by
  have hΔ := (Delta_pos hC).ne'
  have hL : Lf C * (C ^ 2 + 2 * C - 1) = C ^ 2 * (3 * C - 1) := by
    unfold Lf; exact div_mul_cancel₀ _ hΔ
  rw [eq_div_iff hΔ]; linear_combination hL

/-- [Định lý odd:univ] `L(C)² − C³ = −C³(C−1)²Q/Δ²`. -/
theorem L_sq_sub {C : ℝ} (hC : 1 ≤ C) :
    Lf C ^ 2 - C ^ 3 =
      -(C ^ 3 * (C - 1) ^ 2 * (C ^ 2 - 3 * C + 1)) / (C ^ 2 + 2 * C - 1) ^ 2 := by
  have hΔ := (Delta_pos hC).ne'
  have hL : Lf C * (C ^ 2 + 2 * C - 1) = C ^ 2 * (3 * C - 1) := by
    unfold Lf; exact div_mul_cancel₀ _ hΔ
  rw [eq_div_iff (pow_ne_zero 2 hΔ)]
  linear_combination (Lf C * (C ^ 2 + 2 * C - 1) + C ^ 2 * (3 * C - 1)) * hL

/-- [Định lý odd:univ] Hai biểu thức ở bước 5 bằng nhau tại `A* = C²/(C²+2C−1)`, và bằng `2L(C)`. -/
theorem Astar_eq {C : ℝ} (hC : 1 ≤ C) :
    let A := C ^ 2 / (C ^ 2 + 2 * C - 1)
    A + 3 * C * (2 * C - A) / (C + 2) = 2 * Lf C ∧
      A + 3 * (4 * C ^ 2 - A) / (2 * C + 5) = 2 * Lf C := by
  intro A
  have h1 := (Delta_pos hC).ne'
  have h2 : C + 2 ≠ 0 := by linarith
  have h3 : 2 * C + 5 ≠ 0 := by linarith
  have hA : A * (C ^ 2 + 2 * C - 1) = C ^ 2 := div_mul_cancel₀ _ h1
  have hL : Lf C * (C ^ 2 + 2 * C - 1) = C ^ 2 * (3 * C - 1) := by
    unfold Lf; exact div_mul_cancel₀ _ h1
  have hY : 3 * C * (2 * C - A) / (C + 2) * (C + 2) = 3 * C * (2 * C - A) :=
    div_mul_cancel₀ _ h2
  have hZ : 3 * (4 * C ^ 2 - A) / (2 * C + 5) * (2 * C + 5) = 3 * (4 * C ^ 2 - A) :=
    div_mul_cancel₀ _ h3
  constructor
  · apply mul_right_cancel₀ (mul_ne_zero h2 h1)
    linear_combination (C + 2 - 3 * C) * hA + (C ^ 2 + 2 * C - 1) * hY - 2 * (C + 2) * hL
  · apply mul_right_cancel₀ (mul_ne_zero h3 h1)
    linear_combination (2 * C + 2) * hA + (C ^ 2 + 2 * C - 1) * hZ - 2 * (2 * C + 5) * hL

/-- [Định lý odd:univ, bước 5] Từ `(1+2/C)T + max{A, (A+T)/(2C)} ≤ 2C` suy ra
`(A + 3T)/2 ≤ L(C)`. -/
theorem step5 {C A T : ℝ} (hC : 1 ≤ C)
    (h : (1 + 2 / C) * T + max A ((A + T) / (2 * C)) ≤ 2 * C) : (A + 3 * T) / 2 ≤ Lf C := by
  have hC0 : 0 < C := by linarith
  have hΔ := Delta_pos hC
  have ha := (le_max_left A ((A + T) / (2 * C))).trans' le_rfl
  have hb := le_max_right A ((A + T) / (2 * C))
  have h1 : (1 + 2 / C) * T + A ≤ 2 * C := by linarith
  have h2 : (1 + 2 / C) * T + (A + T) / (2 * C) ≤ 2 * C := by linarith
  -- `T ≤ C(2C − A)/(C+2)` và `T ≤ (4C² − A)/(2C+5)`
  have t1 : T * (C + 2) ≤ C * (2 * C - A) := by
    have : (1 + 2 / C) * T * C = T * (C + 2) := by field_simp
    nlinarith
  have t2 : T * (2 * C + 5) ≤ 4 * C ^ 2 - A := by
    have : ((1 + 2 / C) * T + (A + T) / (2 * C)) * (2 * C) = T * (2 * C + 5) + A := by
      field_simp; ring
    nlinarith
  unfold Lf
  rw [div_le_div_iff₀ (by norm_num) hΔ]
  set As := C ^ 2 / (C ^ 2 + 2 * C - 1)
  by_cases hA : A ≤ As
  · -- dùng biểu thức thứ hai (tăng theo `A`)
    have hAs : A * (C ^ 2 + 2 * C - 1) ≤ C ^ 2 := by
      have := mul_le_mul_of_nonneg_right hA hΔ.le
      rwa [div_mul_cancel₀ _ hΔ.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_right t2 hΔ.le]
  · push Not at hA
    have hAs : C ^ 2 < A * (C ^ 2 + 2 * C - 1) := by
      have := mul_lt_mul_of_pos_right hA hΔ
      rwa [div_mul_cancel₀ _ hΔ.ne'] at this
    have hc1 : 0 ≤ C - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right t1 hΔ.le, mul_le_mul_of_nonneg_left hAs.le hc1]

/-- [Định lý odd:univ] `L(C) ≤ max(2C−1, C^{3/2})` (dùng hai đồng nhất thức trên). -/
theorem L_le_max {C : ℝ} (hC : 1 ≤ C) : Lf C ≤ max (2 * C - 1) (C ^ ((3 : ℝ) / 2)) := by
  have hΔ := Delta_pos hC
  have hC0 : 0 ≤ C := by linarith
  by_cases hQ : C ^ 2 - 3 * C + 1 ≤ 0
  · refine le_trans ?_ (le_max_left _ _)
    have := L_sub hC
    have : (C - 1) * (C ^ 2 - 3 * C + 1) / (C ^ 2 + 2 * C - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hQ) hΔ.le
    linarith
  · push Not at hQ
    refine le_trans ?_ (le_max_right _ _)
    have hL0 : 0 ≤ Lf C := by unfold Lf; apply div_nonneg <;> nlinarith
    have h := L_sq_sub hC
    have : -(C ^ 3 * (C - 1) ^ 2 * (C ^ 2 - 3 * C + 1)) / (C ^ 2 + 2 * C - 1) ^ 2 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have : 0 ≤ C ^ 3 * (C - 1) ^ 2 * (C ^ 2 - 3 * C + 1) := by positivity
      linarith
    have hsq : Lf C ^ 2 ≤ C ^ 3 := by linarith
    have hpow : C ^ ((3 : ℝ) / 2) = Real.sqrt (C ^ 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hC0]; norm_num
    rw [hpow]
    exact Real.le_sqrt_of_sq_le hsq

/-- [Định lý odd:univ] `32C³ − 27(2C−1)² = (2C−3)²(8C−3)`. -/
theorem key_identity (C : ℝ) : 32 * C ^ 3 - 27 * (2 * C - 1) ^ 2 = (2 * C - 3) ^ 2 * (8 * C - 3) := by
  ring

/-- `(2C−1)^{1/3} ≤ (32/27)^{1/6} √C` với `C ≥ 1/2`, dấu bằng chỉ khi `C = 3/2` (với `C ≥ 1`). -/
theorem cube_root_le {C : ℝ} (hC : 1 ≤ C) :
    (2 * C - 1) ^ ((1 : ℝ) / 3) ≤ (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C := by
  have hC0 : 0 ≤ C := by linarith
  have h1 : 0 ≤ 2 * C - 1 := by linarith
  -- so sánh lũy thừa 6
  have lhs : ((2 * C - 1) ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) = (2 * C - 1) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1]; norm_num
  have rhs : ((32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C) ^ (6 : ℕ) = 32 / 27 * C ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hC0]
  have hle : (2 * C - 1) ^ 2 ≤ 32 / 27 * C ^ 3 := by
    have := key_identity C
    have : 0 ≤ (2 * C - 3) ^ 2 * (8 * C - 3) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have a0 : 0 ≤ (2 * C - 1) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg h1 _
  have b0 : 0 ≤ (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C := by positivity
  have := (pow_le_pow_iff_left₀ a0 b0 (by norm_num : (6 : ℕ) ≠ 0)).1 (by rw [lhs, rhs]; exact hle)
  exact this

theorem cube_root_eq_iff {C : ℝ} (hC : 1 ≤ C) :
    (2 * C - 1) ^ ((1 : ℝ) / 3) = (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C ↔ C = 3 / 2 := by
  have hC0 : 0 ≤ C := by linarith
  have h1 : 0 ≤ 2 * C - 1 := by linarith
  have lhs : ((2 * C - 1) ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) = (2 * C - 1) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1]; norm_num
  have rhs : ((32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C) ^ (6 : ℕ) = 32 / 27 * C ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hC0]
  have a0 : 0 ≤ (2 * C - 1) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg h1 _
  have b0 : 0 ≤ (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C := by positivity
  constructor
  · intro h
    have h6 : ((2 * C - 1) ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) =
        ((32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C) ^ (6 : ℕ) := by rw [h]
    rw [lhs, rhs] at h6
    have := key_identity C
    have h0 : (2 * C - 3) ^ 2 * (8 * C - 3) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h; linarith
    · linarith
  · intro h
    apply (pow_left_inj₀ a0 b0 (by norm_num : (6 : ℕ) ≠ 0)).1
    rw [lhs, rhs, h]; norm_num

/-- [Định lý odd:univ] `√C ≤ max{√C, (2C−1)^{1/3}} ≤ (32/27)^{1/6}√C`, và hệ số trên đạt
khi và chỉ khi `C = 3/2`. -/
theorem univ_constants {C : ℝ} (hC : 1 ≤ C) :
    Real.sqrt C ≤ max (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3)) ∧
    max (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3)) ≤ (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C ∧
    (max (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3)) =
        (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C ↔ C = 3 / 2) := by
  have hs : 0 < Real.sqrt C := Real.sqrt_pos.2 (by linarith)
  have hk : 1 < (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlt : Real.sqrt C < (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C := by nlinarith
  refine ⟨le_max_left _ _, max_le hlt.le (cube_root_le hC), ?_⟩
  constructor
  · intro h
    rcases max_choice (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3)) with h' | h'
    · rw [h'] at h; linarith
    · rw [h'] at h; exact (cube_root_eq_iff hC).1 h
  · intro h
    have := (cube_root_eq_iff hC).2 h
    rw [this]; exact max_eq_right hlt.le

/-! ### Bước 3: đệ quy `B_j` và công thức xác suất -/

/-- `B_j(c)`. -/
noncomputable def B (j : ℕ) (c : ℝ) : ℝ :=
  if c ≤ 2 then 2 - 1 / c else 1 + (c - 1) / 2 * (1 - (1 - 2 / c) ^ j)

/-- [Định lý odd:univ] Đệ quy `B_j − 1 = (1 − 1/C) + (1 − 2/C)(B_{j−1} − 1)` khi `C > 2`,
với `B_0 = 1`. -/
theorem B_rec {C : ℝ} (hC : 2 < C) (j : ℕ) :
    B (j + 1) C - 1 = (1 - 1 / C) + (1 - 2 / C) * (B j C - 1) := by
  have hC' : ¬ C ≤ 2 := not_le.2 hC
  have : C ≠ 0 := by linarith
  simp only [B, hC', if_false, pow_succ]
  field_simp
  try ring

theorem B_zero {C : ℝ} (hC : 2 < C) : B 0 C = 1 := by
  simp [B, not_le.2 hC]

/-- [Định lý odd:univ, bước 3] Bước quy nạp: nếu `p > 1/C`, `F' ≤ (C−1)ϖ`, `F' ≤ B_{j−1} − 1`,
`0 ≤ ϖ ≤ 1` thì `(1−p)(1 − ϖ + F') ≤ B_j − 1`. -/
theorem step3_ind {C p ϖ F' : ℝ} (hC : 1 ≤ C) (hp : 1 / C ≤ p) (hp1 : p ≤ 1)
    (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1) (hF0 : 0 ≤ F') (hF1 : F' ≤ (C - 1) * ϖ) (j : ℕ)
    (hF2 : C > 2 → F' ≤ B j C - 1) :
    (1 - p) * (1 - ϖ + F') ≤ B (j + 1) C - 1 := by
  have hC0 : 0 < C := by linarith
  have h1p : 1 - p ≤ 1 - 1 / C := by linarith
  by_cases hC2 : C ≤ 2
  · simp only [B, hC2, if_true]
    have : F' ≤ ϖ := by nlinarith
    have h2 : 1 - ϖ + F' ≤ 1 := by linarith
    have h3 : 0 ≤ 1 - p := by linarith
    nlinarith
  · push Not at hC2
    rw [B_rec hC2 j]
    have hF := hF2 hC2
    have hC1 : 0 < C - 1 := by linarith
    -- `1 − ϖ + F' ≤ 1 + (C−2)/(C−1) (B_{j} − 1)`
    have hsplit : 1 - ϖ + F' ≤ 1 + (C - 2) / (C - 1) * (B j C - 1) := by
      have e1 : F' = F' / (C - 1) + (C - 2) / (C - 1) * F' := by field_simp; ring
      have e2 : F' / (C - 1) ≤ ϖ := by rw [div_le_iff₀ hC1]; linarith
      have e3 : (C - 2) / (C - 1) * F' ≤ (C - 2) / (C - 1) * (B j C - 1) :=
        mul_le_mul_of_nonneg_left hF (div_nonneg (by linarith) hC1.le)
      linarith
    have h0 : 0 ≤ 1 - ϖ + F' := by linarith
    have hB : 0 ≤ B j C - 1 := le_trans hF0 hF
    calc (1 - p) * (1 - ϖ + F') ≤ (1 - 1 / C) * (1 - ϖ + F') :=
          mul_le_mul_of_nonneg_right h1p h0
      _ ≤ (1 - 1 / C) * (1 + (C - 2) / (C - 1) * (B j C - 1)) :=
          mul_le_mul_of_nonneg_left hsplit (by rw [sub_nonneg, div_le_one hC0]; exact hC)
      _ = (1 - 1 / C) + (1 - 2 / C) * (B j C - 1) := by field_simp; try ring

/-- Tích các số trong `[a, 1]` với `-1 ≤ a ≤ 0` không nhỏ hơn `a`. -/
theorem prod_ge_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ) {a : ℝ} (ha0 : a ≤ 0)
    (ha1 : -1 ≤ a) (hf : ∀ i ∈ s, a ≤ f i ∧ f i ≤ 1) : a ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; linarith
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    obtain ⟨h1, h2⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    obtain ⟨g1, g2⟩ := hf i (Finset.mem_insert_self i s)
    set P := ∏ i ∈ s, f i
    constructor
    · by_cases hfi : 0 ≤ f i
      · by_cases hP : 0 ≤ P
        · nlinarith
        · push Not at hP; nlinarith
      · push Not at hfi
        by_cases hP : 0 ≤ P
        · nlinarith
        · push Not at hP; nlinarith
    · by_cases hfi : 0 ≤ f i
      · by_cases hP : 0 ≤ P
        · nlinarith
        · push Not at hP; nlinarith
      · push Not at hfi
        by_cases hP : 0 ≤ P
        · nlinarith
        · push Not at hP; nlinarith

/-- [Định lý odd:univ, bước 3] Công thức xác suất lẻ cho các biến chỉ báo độc lập:
`P(|S| lẻ) = (1 − ∏(1 − 2pᵢ))/2`. -/
theorem prob_odd {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) :
    ∑ t ∈ s.powerset, (if Odd t.card then (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i) else 0) =
      (1 - ∏ i ∈ s, (1 - 2 * p i)) / 2 := by
  have hall : ∑ t ∈ s.powerset, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i) = 1 := by
    rw [← Finset.prod_add]; simp
  have hsgn : ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ((∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)) =
      ∏ i ∈ s, (1 - 2 * p i) := by
    have := Finset.prod_add (fun i => -p i) (fun i => 1 - p i) s
    rw [show (∏ i ∈ s, (-p i + (1 - p i))) = ∏ i ∈ s, (1 - 2 * p i) by
      congr 1; ext i; ring] at this
    rw [this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_neg]; ring
  have hsplit : ∀ t : Finset ι, (if Odd t.card then (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)
      else 0) = ((∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)
        - (-1 : ℝ) ^ t.card * ((∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i))) / 2 := by
    intro t
    rcases Nat.even_or_odd t.card with h | h
    · rw [if_neg (Nat.not_odd_iff_even.2 h), h.neg_one_pow]; ring
    · rw [if_pos h, h.neg_one_pow]; ring
  simp only [hsplit, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, hall, hsgn]

/-- [Định lý odd:univ, bước 3] Trường hợp mọi `pᵢ ≤ 1/C`: `F = (C−1)P(|S| lẻ) ≤ B_j(C) − 1`. -/
theorem step3_small {C : ℝ} (hC : 1 ≤ C) (j : ℕ) (p : Fin j → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / C) :
    (C - 1) * ((1 - ∏ i, (1 - 2 * p i)) / 2) ≤ B j C - 1 := by
  have hC0 : 0 < C := by linarith
  by_cases hC2 : C ≤ 2
  · simp only [B, hC2, if_true]
    have hP := prod_ge_of_mem Finset.univ (fun i => 1 - 2 * p i) (a := 1 - 2 / C)
      (by rw [sub_nonpos, le_div_iff₀ hC0]; linarith)
      (by have : 2 / C ≤ 2 := by rw [div_le_iff₀ hC0]; linarith
          linarith)
      (fun i _ => by
        obtain ⟨h0, h1⟩ := hp i
        constructor
        · have : 2 * p i ≤ 2 / C := by
            calc 2 * p i ≤ 2 * (1 / C) := by linarith
              _ = 2 / C := by ring
          linarith
        · linarith)
    have h1 : (1 - ∏ i, (1 - 2 * p i)) / 2 ≤ 1 / C := by
      have := hP.1; rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      have : 2 / C = 1 / C * 2 := by ring
      linarith
    calc (C - 1) * ((1 - ∏ i, (1 - 2 * p i)) / 2) ≤ (C - 1) * (1 / C) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 2 - 1 / C - 1 := by field_simp; ring
  · push Not at hC2
    simp only [B, not_le.2 hC2, if_false]
    have hq0 : 0 ≤ 1 - 2 / C := by rw [sub_nonneg, div_le_one hC0]; linarith
    have hprod : (1 - 2 / C) ^ j ≤ ∏ i, (1 - 2 * p i) := by
      have hc : ∏ _i : Fin j, (1 - 2 / C) = (1 - 2 / C) ^ j := by simp
      rw [← hc]
      · apply Finset.prod_le_prod₀
        · intro i _; exact hq0
        · intro i _
          obtain ⟨_, h1⟩ := hp i
          have : 2 * p i ≤ 2 / C := by
            calc 2 * p i ≤ 2 * (1 / C) := by linarith
              _ = 2 / C := by ring
          linarith
    have : (1 - ∏ i, (1 - 2 * p i)) / 2 ≤ (1 - (1 - 2 / C) ^ j) / 2 := by linarith
    have hc1 : 0 ≤ C - 1 := by linarith
    nlinarith

/-! ### Bước 4 -/

/-- [Định lý odd:univ, bước 4] `q₁(1+F') + p₁ϖ + min(1,Cp₁)(1−ϖ) ≤ 3/2 ≤ 2 − 1/C` khi `C > 2`,
`q₁ ≤ 1/C`, `p₁ ≤ 1 − q₁`, `F' ≤ min{(C−1)ϖ, (C−1)/2}`, `0 ≤ ϖ ≤ 1`. -/
theorem step4 {C q₁ p₁ ϖ F' : ℝ} (hC : 2 < C) (hq0 : 0 ≤ q₁) (hq : q₁ ≤ 1 / C)
    (hp0 : 0 ≤ p₁) (hp : p₁ ≤ 1 - q₁) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1) (hF0 : 0 ≤ F')
    (hF1 : F' ≤ (C - 1) * ϖ) (hF2 : F' ≤ (C - 1) / 2) :
    q₁ * (1 + F') + p₁ * ϖ + min 1 (C * p₁) * (1 - ϖ) ≤ 3 / 2 ∧ (3 : ℝ) / 2 ≤ 2 - 1 / C := by
  have hC0 : 0 < C := by linarith
  have hC1 : 0 < C - 1 := by linarith
  have hm : min 1 (C * p₁) ≤ 1 := min_le_left _ _
  have s1 : q₁ * (1 + F') + p₁ * ϖ + min 1 (C * p₁) * (1 - ϖ) ≤ 1 + q₁ * (1 + F' - ϖ) := by
    nlinarith
  have s2 : F' - ϖ ≤ (C - 2) / (C - 1) * F' := by
    have : F' / (C - 1) ≤ ϖ := by rw [div_le_iff₀ hC1]; linarith
    have e : F' = F' / (C - 1) + (C - 2) / (C - 1) * F' := by field_simp; ring
    linarith
  have s3 : (C - 2) / (C - 1) * F' ≤ (C - 2) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hC1 (by norm_num)]; nlinarith
  have h0 : 0 ≤ 1 + F' - ϖ := by linarith
  have s4 : q₁ * (1 + F' - ϖ) ≤ 1 / C * (1 + (C - 2) / 2) :=
    mul_le_mul hq (by linarith) h0 (by positivity)
  have s5 : 1 / C * (1 + (C - 2) / 2) = 1 / 2 := by field_simp; ring
  refine ⟨by linarith, ?_⟩
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  rw [div_le_iff₀ hC0]; nlinarith

/-! ### Bước 6: từ cận của các tích đến `K_w ≤ M` -/

/-- [Định lý odd:univ, bước 6] Với `M = max{√C,(2C−1)^{1/3}}`:
`C^j ≤ M^{2j}` và `C^{j−1}max(2C−1, C^{3/2}) ≤ M^{2j+1}` (`j ≥ 1`). -/
theorem step6 {C : ℝ} (hC : 1 ≤ C) (j : ℕ) (hj : 1 ≤ j) :
    let M := max (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3))
    C ^ j ≤ M ^ (2 * j) ∧ C ^ (j - 1) * max (2 * C - 1) (C ^ ((3 : ℝ) / 2)) ≤ M ^ (2 * j + 1) := by
  intro M
  have hC0 : 0 ≤ C := by linarith
  have hs0 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hM0 : 0 ≤ M := hs0.trans (le_max_left _ _)
  have hM2 : C ≤ M ^ 2 := by
    have := pow_le_pow_left₀ hs0 (le_max_left (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3))) 2
    rwa [Real.sq_sqrt hC0] at this
  have h1 : 0 ≤ 2 * C - 1 := by linarith
  have hM3a : 2 * C - 1 ≤ M ^ 3 := by
    have := pow_le_pow_left₀ (Real.rpow_nonneg h1 _)
      (le_max_right (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3))) 3
    rwa [← Real.rpow_natCast, ← Real.rpow_mul h1, show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by
      norm_num, Real.rpow_one] at this
  have hM3b : C ^ ((3 : ℝ) / 2) ≤ M ^ 3 := by
    have e : C ^ ((3 : ℝ) / 2) = Real.sqrt C ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hC0]; norm_num
    rw [e]; exact pow_le_pow_left₀ hs0 (le_max_left _ _) 3
  have hCj : ∀ i : ℕ, C ^ i ≤ M ^ (2 * i) := by
    intro i; rw [pow_mul]; exact pow_le_pow_left₀ hC0 hM2 i
  refine ⟨hCj j, ?_⟩
  have e : 2 * j + 1 = 2 * (j - 1) + 3 := by omega
  rw [e, pow_add]
  exact mul_le_mul (hCj (j - 1)) (max_le hM3a hM3b) (le_max_of_le_left h1) (pow_nonneg hM0 _)

/-! ## Hệ quả truncate — phần thực -/

/-- `Γ^{1/k} ≤ 1 + (Γ−1)/k` (Bernoulli). -/
theorem rpow_inv_le {Γ : ℝ} (hΓ : 1 ≤ Γ) (k : ℕ) (hk : 1 ≤ k) :
    Γ ^ ((1 : ℝ) / k) ≤ 1 + (Γ - 1) / k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := rpow_one_add_le_one_add_mul_self (s := Γ - 1) (by linarith) (p := 1 / k)
    (by positivity) (by rw [div_le_one (by linarith)]; exact hk')
  rw [show 1 + (Γ - 1) = Γ by ring] at this
  calc Γ ^ ((1 : ℝ) / k) ≤ 1 + 1 / k * (Γ - 1) := this
    _ = 1 + (Γ - 1) / k := by ring

/-- [Hệ quả truncate] Phần thực của (trunc). Cho dãy `a_k = ν_k^{1/k}` (`k ≥ 1`) với
`a_k ≤ √C Γ^{1/k}` (cận chẵn/lẻ của Định lý odd:univ, giả thiết ở đây), `Γ ≥ 1`, và
`K = sup_{k≥1} a_k`. Khi đó `M_n ≤ K ≤ max{M_n, √C Γ^{1/(n+1)}}`. -/
theorem truncate_bound {C Γ K Mn : ℝ} (a : ℕ → ℝ) (hΓ : 1 ≤ Γ) (hC : 0 ≤ C)
    (ha : ∀ k, 1 ≤ k → a k ≤ Real.sqrt C * Γ ^ ((1 : ℝ) / k))
    (hK : IsLUB {x | ∃ k, 1 ≤ k ∧ x = a k} K) (n : ℕ) (hn : 1 ≤ n)
    (hMn : IsGreatest {x | ∃ k, 1 ≤ k ∧ k ≤ n ∧ x = a k} Mn) :
    Mn ≤ K ∧ K ≤ max Mn (Real.sqrt C * Γ ^ ((1 : ℝ) / (n + 1 : ℕ))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk1, _, rfl⟩ := hMn.1
    exact hK.1 ⟨k, hk1, rfl⟩
  · apply hK.2
    rintro _ ⟨k, hk1, rfl⟩
    by_cases hkn : k ≤ n
    · exact le_max_of_le_left (hMn.2 ⟨k, hk1, hkn, rfl⟩)
    · refine le_max_of_le_right ((ha k hk1).trans ?_)
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg C)
      apply Real.rpow_le_rpow_of_exponent_le hΓ
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show n + 1 ≤ k by omega)
      exact one_div_le_one_div_of_le (by positivity) h1

/-- Cực đại hữu hạn. -/
theorem finite_max (a : ℕ → ℝ) {K b : ℝ} (hb : b < K) :
    ∀ N : ℕ, (∀ k, 1 ≤ k → k ≤ N → a k < K) → ∃ m, m < K ∧ ∀ k, 1 ≤ k → k ≤ N → a k ≤ m := by
  intro N
  induction N with
  | zero => intro _; exact ⟨b, hb, fun k h1 h2 => by omega⟩
  | succ N ih =>
    intro h
    obtain ⟨m, hmK, hm⟩ := ih (fun k h1 h2 => h k h1 (by omega))
    refine ⟨max m (a (N + 1)), max_lt hmK (h _ (by omega) le_rfl), fun k h1 h2 => ?_⟩
    rcases Nat.lt_or_ge k (N + 1) with hk | hk
    · exact le_max_of_le_left (hm k h1 (by omega))
    · rw [show k = N + 1 by omega]; exact le_max_right _ _

/-- [Hệ quả truncate] Nếu `K > √C` (với `a_k ≤ √C` khi `k` chẵn) thì `K = a_k` với một số lẻ `k`. -/
theorem truncate_attained {C Γ K : ℝ} (a : ℕ → ℝ) (hΓ : 1 ≤ Γ) (hC : 0 ≤ C)
    (ha : ∀ k, 1 ≤ k → a k ≤ Real.sqrt C * Γ ^ ((1 : ℝ) / k))
    (heven : ∀ k, 1 ≤ k → Even k → a k ≤ Real.sqrt C)
    (hK : IsLUB {x | ∃ k, 1 ≤ k ∧ x = a k} K) (hgt : Real.sqrt C < K) :
    ∃ k, 1 ≤ k ∧ Odd k ∧ a k = K := by
  have hs0 := Real.sqrt_nonneg C
  have hKs : 0 < K - Real.sqrt C := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt C * (Γ - 1) / (K - Real.sqrt C))
  set B := Real.sqrt C * (1 + (Γ - 1) / ((N : ℝ) + 1)) with hB
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hBK : B < K := by
    have h1 : Real.sqrt C * (Γ - 1) < (K - Real.sqrt C) * ((N : ℝ) + 1) := by
      have := (div_lt_iff₀ hKs).1 hN
      nlinarith
    have h2 : Real.sqrt C * (Γ - 1) / ((N : ℝ) + 1) < K - Real.sqrt C := by
      rw [div_lt_iff₀ hpos]; linarith
    have : B = Real.sqrt C + Real.sqrt C * (Γ - 1) / ((N : ℝ) + 1) := by rw [hB]; ring
    linarith
  have hbig : ∀ k, N + 1 ≤ k → a k ≤ B := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hkR : (N : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have h1 := ha k hk1
    have h2 := rpow_inv_le hΓ k hk1
    have h3 : (Γ - 1) / (k : ℝ) ≤ (Γ - 1) / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by linarith) hpos hkR
    calc a k ≤ Real.sqrt C * Γ ^ ((1 : ℝ) / k) := h1
      _ ≤ Real.sqrt C * (1 + (Γ - 1) / k) := mul_le_mul_of_nonneg_left h2 hs0
      _ ≤ B := by rw [hB]; exact mul_le_mul_of_nonneg_left (by linarith) hs0
  by_contra hno
  push Not at hno
  have hlt : ∀ k, 1 ≤ k → k ≤ N → a k < K := by
    intro k hk1 _
    rcases Nat.even_or_odd k with he | ho
    · exact lt_of_le_of_lt (heven k hk1 he) hgt
    · exact lt_of_le_of_ne (hK.1 ⟨k, hk1, rfl⟩) (hno k hk1 ho)
  obtain ⟨m, hmK, hm⟩ := finite_max a hgt N hlt
  have : K ≤ max m B := by
    apply hK.2
    rintro _ ⟨k, hk1, rfl⟩
    by_cases hkN : k ≤ N
    · exact le_max_of_le_left (hm k hk1 hkN)
    · exact le_max_of_le_right (hbig k (by omega))
  exact absurd this (not_le.2 (max_lt hmK hBK))

/-! ## Mệnh đề strict — phần thực -/

/-- [Mệnh đề strict] `C + (Cη − 1)π₀ ≤ max{C, C − 1 + Cη} < 2C − 1` với `0 ≤ π₀ ≤ 1`,
`0 ≤ η < 1`, `C > 1`. -/
theorem strict_arith {C η π₀ : ℝ} (hC : 1 < C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hπ0 : 0 ≤ π₀) (hπ1 : π₀ ≤ 1) :
    C + (C * η - 1) * π₀ ≤ max C (C - 1 + C * η) ∧ max C (C - 1 + C * η) < 2 * C - 1 := by
  refine ⟨?_, max_lt (by linarith) (by nlinarith)⟩
  by_cases h : 0 ≤ C * η - 1
  · exact le_max_of_le_right (by nlinarith)
  · push Not at h; exact le_max_of_le_left (by nlinarith)

/-- `η = ρ/(1+ρ) < 1`. -/
theorem eta_lt_one {ρ : ℝ} (hρ : 0 ≤ ρ) : ρ / (1 + ρ) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

/-- [Mệnh đề strict] Phần thực của kết luận thứ hai: nếu `1 < C < (3+√5)/2` (nên
`Γ = (2C−1)/C^{3/2} > 1`), `ν₃ < 2C − 1`, các tích lẻ bậc `≥ 5` cho căn `≤ √C Γ^{1/5}` và các
tích chẵn cho `≤ √C` (giả thiết lấy từ Định lý odd:univ), thì `K_w < (2C−1)^{1/3}`.
Ở đây ta chứng minh bất đẳng thức giữa các hằng số:
`max{ν₃^{1/3}, √C Γ^{1/5}, √C} < √C Γ^{1/3} = (2C−1)^{1/3}`. -/
theorem strict_constants {C ν3 : ℝ} (hC : 1 < C) (hC' : C < (3 + Real.sqrt 5) / 2)
    (hν0 : 0 ≤ ν3) (hν : ν3 < 2 * C - 1) :
    let Γ := (2 * C - 1) / C ^ ((3 : ℝ) / 2)
    1 < Γ ∧ Real.sqrt C * Γ ^ ((1 : ℝ) / 3) = (2 * C - 1) ^ ((1 : ℝ) / 3) ∧
      max (ν3 ^ ((1 : ℝ) / 3)) (max (Real.sqrt C * Γ ^ ((1 : ℝ) / 5)) (Real.sqrt C)) <
        (2 * C - 1) ^ ((1 : ℝ) / 3) := by
  intro Γ
  have hC0 : 0 < C := by linarith
  have hp : 0 < C ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hC0 _
  have hlt := (odd_equiv C hC.le).2 ⟨hC, hC'⟩
  have hΓ : 1 < Γ := by
    show 1 < (2 * C - 1) / C ^ ((3 : ℝ) / 2)
    rw [one_lt_div hp]; exact hlt
  have h1 : 0 < 2 * C - 1 := by linarith
  have hs : Real.sqrt C = C ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow C
  have heq : Real.sqrt C * Γ ^ ((1 : ℝ) / 3) = (2 * C - 1) ^ ((1 : ℝ) / 3) := by
    show Real.sqrt C * ((2 * C - 1) / C ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 3) = _
    rw [Real.div_rpow h1.le hp.le, ← Real.rpow_mul hC0.le, hs]
    norm_num
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self (Real.rpow_pos_of_pos hC0 _).ne',
      mul_one]
  refine ⟨hΓ, heq, ?_⟩
  rw [← heq]
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.2 hC0
  have g1 : Γ ^ ((1 : ℝ) / 5) < Γ ^ ((1 : ℝ) / 3) :=
    Real.rpow_lt_rpow_of_exponent_lt hΓ (by norm_num)
  have g2 : 1 < Γ ^ ((1 : ℝ) / 3) := Real.one_lt_rpow hΓ (by norm_num)
  refine max_lt ?_ (max_lt (by nlinarith) (by nlinarith))
  rw [heq]
  exact Real.rpow_lt_rpow hν0 hν (by norm_num)

/-- [Mệnh đề strict] Đẳng thức ở hệ số trên của (odd:K) đòi hỏi `C = 3/2`, mà `3/2` nằm trong
`(1, (3+√5)/2)`. -/
theorem three_halves_in_range : (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < (3 + Real.sqrt 5) / 2 := by
  refine ⟨by norm_num, ?_⟩
  have : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  linarith

end S2S3a.Univ


/-!
# Định lý 3.4 (odd:univ) — chứng minh đầy đủ

`√C ≤ K_w ≤ max{√C, (2C−1)^{1/3}} ≤ (32/27)^{1/6} √C` với mọi trọng tựa đối xứng.

Phần tổ hợp (Bước 1–5 của bài) được chứng minh dưới dạng đại số: tách mỗi tích thành phần
chẵn `E` (`RE = E`) và phần lẻ `O` (`RO = −O`); khi đó `E ⋆ v = E * v`, `O ⋆ v = O * Rv`.
-/

namespace S2S3a.OddUniv

open S2S3a.Bilin S2S3a.Sign S2S3a.OddSharp S2S3a.Univ

/-! ### Giao hoán, kết hợp, hoán vị -/

theorem J_inj {x y : L} (h : J x = J y) : x = y := by
  rw [← Jinv_J x, ← Jinv_J y, h]

theorem hp_comm (u v : L) : hp u v = hp v u := J_inj (by rw [J_hp, J_hp, mul_comm])

theorem hp_assoc (u v t : L) : hp (hp u v) t = hp u (hp v t) :=
  J_inj (by simp only [J_hp, mul_assoc])

theorem hpL_perm {l l' : List L} (h : l.Perm l') : hpL l = hpL l' :=
  J_inj (by rw [J_hpL, J_hpL]; exact (h.map J).prod_eq)

/-! ### Phần chẵn, phần lẻ -/

theorem hp_even {E : L} (hE : refl E = E) (v : L) : hp E v = E * v := by
  simp only [hp, hE]; module

theorem hp_odd {O : L} (hO : refl O = -O) (v : L) : hp O v = O * refl v := by
  simp only [hp, hO, neg_mul]; module

section W

variable {w : ℤ → ℝ}

theorem wn_mul_le (hw : ∀ n, 0 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n) (u v : L) :
    wn w (u * v) ≤ wn w u * wn w v := by
  have hatom : ∀ m, wn w (e m * v) ≤ w m * wn w v := by
    intro m
    refine lin_bound hw (fun v => e m * v) (fun a b => mul_add _ _ _)
      (fun c a => mul_smul_comm c _ _) (w m) (fun n => ?_) v
    simp only [e, AddMonoidAlgebra.single_mul_single, mul_one, wn_single, norm_one, one_mul]
    exact hsub m n
  have := lin_bound hw (fun u => u * v) (fun a b => add_mul _ _ _)
    (fun c a => smul_mul_assoc c _ _) (wn w v) (fun m => by
      rw [mul_comm (wn w v)]; exact hatom m) u
  simpa [mul_comm] using this

/-- `½(e_a + e_{−a})` và `½(e_a − e_{−a})`. -/
noncomputable def Ev (a : ℤ) : L := (1 / 2 : ℂ) • (e a + e (-a))
noncomputable def Od (a : ℤ) : L := (1 / 2 : ℂ) • (e a - e (-a))

theorem refl_e (a : ℤ) : refl (e a) = e (-a) := by simp only [e, refl_single]

theorem refl_Ev (a : ℤ) : refl (Ev a) = Ev a := by
  simp only [Ev, map_smul, map_add, refl_e, neg_neg]; rw [add_comm]

theorem refl_Od (a : ℤ) : refl (Od a) = -Od a := by
  simp only [Od, map_smul, map_sub, refl_e, neg_neg]; module

theorem norm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp

theorem wn_Ev (hw : ∀ n, 0 ≤ w n) (a : ℤ) : wn w (Ev a) ≤ (w a + w (-a)) / 2 := by
  have := wn_add_le hw (e a) (e (-a))
  rw [wn_e, wn_e] at this
  rw [Ev, wn_smul, norm_half]; linarith

theorem wn_Od (hw : ∀ n, 0 ≤ w n) (a : ℤ) : wn w (Od a) ≤ (w a + w (-a)) / 2 := by
  have := wn_sub_le hw (e a) (e (-a))
  rw [wn_e, wn_e] at this
  rw [Od, wn_smul, norm_half]; linarith

theorem wn_Od_mul (hw : ∀ n, 0 ≤ w n) (a z : ℤ) :
    wn w (Od a * e (-z)) ≤ (w (a - z) + w (-a - z)) / 2 := by
  have h : Od a * e (-z) = (1 / 2 : ℂ) • (e (a - z) - e (-a - z)) := by
    rw [Od, smul_mul_assoc, sub_mul, e_mul_e, e_mul_e, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have := wn_sub_le hw (e (a - z)) (e (-a - z))
  rw [wn_e, wn_e] at this
  rw [h, wn_smul, norm_half]; linarith

/-- `e_x ⋆ e_y = Ev(x−y) + Od(x+y)`. -/
theorem hp_split (x y : ℤ) : hp (e x) (e y) = Ev (x - y) + Od (x + y) := by
  rw [hp_e_e, Ev, Od, show -(x - y) = y - x by ring, show -(x + y) = -x - y by ring]; module

/-- `Q = E + O`, `E` chẵn, `O` lẻ, `‖E‖ + ‖O‖ ≤ B`. -/
def Inv (w : ℤ → ℝ) (Q : L) (B : ℝ) : Prop :=
  ∃ E O : L, Q = E + O ∧ refl E = E ∧ refl O = -O ∧ wn w E + wn w O ≤ B

theorem Inv.norm_le (hw : ∀ n, 0 ≤ w n) {Q : L} {B : ℝ} (h : Inv w Q B) : wn w Q ≤ B := by
  obtain ⟨E, O, rfl, -, -, h⟩ := h
  exact (wn_add_le hw _ _).trans h

theorem split_hp {E₁ O₁ E₂ O₂ : L} (h1 : refl E₁ = E₁) (h2 : refl O₁ = -O₁) (h3 : refl E₂ = E₂)
    (h4 : refl O₂ = -O₂) :
    hp (E₁ + O₁) (E₂ + O₂) = (E₁ * E₂ - O₁ * O₂) + (E₁ * O₂ + O₁ * E₂) := by
  rw [hp_add_left, hp_even h1, hp_odd h2, map_add, h3, h4]; ring

theorem Inv.mul (hw : ∀ n, 0 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n) {P Q : L} {A B : ℝ}
    (hP : Inv w P A) (hQ : Inv w Q B) : Inv w (hp P Q) (A * B) := by
  obtain ⟨E₁, O₁, rfl, h1, h2, h3⟩ := hP
  obtain ⟨E₂, O₂, rfl, k1, k2, k3⟩ := hQ
  refine ⟨E₁ * E₂ - O₁ * O₂, E₁ * O₂ + O₁ * E₂, split_hp h1 h2 k1 k2, ?_, ?_, ?_⟩
  · simp only [map_sub, map_mul, h1, h2, k1, k2]; ring
  · simp only [map_add, map_mul, h1, h2, k1, k2]; ring
  · have a1 := wn_sub_le hw (E₁ * E₂) (O₁ * O₂)
    have a2 := wn_add_le hw (E₁ * O₂) (O₁ * E₂)
    have b1 := wn_mul_le hw hsub E₁ E₂
    have b2 := wn_mul_le hw hsub O₁ O₂
    have b3 := wn_mul_le hw hsub E₁ O₂
    have b4 := wn_mul_le hw hsub O₁ E₂
    have n1 := wn_nonneg hw E₁
    have n2 := wn_nonneg hw O₁
    have n3 := wn_nonneg hw E₂
    have n4 := wn_nonneg hw O₂
    calc _ ≤ (wn w E₁ + wn w O₁) * (wn w E₂ + wn w O₂) := by linarith
      _ ≤ A * B := mul_le_mul h3 k3 (by linarith) (by linarith)

theorem Inv.one (hw0 : w 0 = 1) : Inv w 1 1 :=
  ⟨1, 0, by simp, map_one _, by simp, by rw [← e_zero, wn_e, hw0, wn_zero]; norm_num⟩

/-! ### Các giả thiết chung -/

/-- Trọng dưới nhân `w ≥ 1`, `w(0) = 1` với (odd:pair) `D(x,y) ≤ 2C d(x)d(y)`. -/
structure Hyp (w : ℤ → ℝ) (C : ℝ) : Prop where
  one_le : ∀ n, 1 ≤ w n
  zero : w 0 = 1
  sub : ∀ m n, w (m + n) ≤ w m * w n
  C1 : 1 ≤ C
  pair : ∀ x y, x ≠ 0 → y ≠ 0 → D w x y ≤ 2 * C * d w x * d w y

variable {C : ℝ}

theorem Hyp.nn (H : Hyp w C) : ∀ n, 0 ≤ w n := fun n => zero_le_one.trans (H.one_le n)

theorem Hyp.of_least (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hC : IsLeast (bilinBounds w) C) : Hyp w C := by
  obtain ⟨hC1, hr⟩ := ratio_le_of_mem hw hw0 hC.1
  refine ⟨hw, hw0, hsub, hC1, fun x y hx hy => ?_⟩
  have h := hr _ ⟨x, y, hx, hy, rfl⟩
  have := d_pos hw x; have := d_pos hw y
  rw [div_le_iff₀ (by positivity)] at h; linarith

theorem Hyp.dd (H : Hyp w C) (x y : ℤ) : d w x * d w y ≤ w x * w y :=
  mul_le_mul (d_le w x) (d_le w y) (d_pos H.one_le y).le (H.nn x)

theorem Hyp.pair' (H : Hyp w C) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    D w x y ≤ 2 * C * (w x * w y) := by
  have := H.pair x y hx hy
  have := mul_le_mul_of_nonneg_left (H.dd x y) (by linarith [H.C1] : 0 ≤ 2 * C)
  linarith

/-- [Bước 1] cặp `e_x ⋆ e_y`. -/
theorem Hyp.inv_pair (H : Hyp w C) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Inv w (hp (e x) (e y)) (C * (w x * w y)) := by
  refine ⟨Ev (x - y), Od (x + y), hp_split x y, refl_Ev _, refl_Od _, ?_⟩
  have h1 := wn_Ev H.nn (x - y)
  have h2 := wn_Od H.nn (x + y)
  have h3 := H.pair' hx hy
  unfold D at h3
  rw [show -(x - y) = y - x by ring] at h1
  rw [show -(x + y) = -x - y by ring] at h2
  linarith

/-- [Bước 1] tích chẵn các nguyên tử khác đơn vị. -/
theorem Hyp.inv_even (H : Hyp w C) : ∀ (j : ℕ) (ms : List ℤ), ms.length = 2 * j →
    (∀ m ∈ ms, m ≠ 0) → Inv w (hpL (ms.map e)) (C ^ j * (ms.map w).prod) := by
  intro j
  induction j with
  | zero =>
    intro ms h _
    have : ms = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simpa [hpL] using Inv.one H.zero
  | succ j ih =>
    intro ms h hnz
    match ms, h, hnz with
    | x :: y :: l, h, hnz =>
      have hl : l.length = 2 * j := by simp only [List.length_cons] at h; omega
      have I := (H.inv_pair (hnz x (by simp)) (hnz y (by simp))).mul H.nn H.sub
        (ih l hl fun m hm => hnz m (by simp [hm]))
      simp only [List.map_cons, hpL, List.prod_cons]
      rw [← hp_assoc]
      convert I using 1
      ring
    | [_], h, _ => simp only [List.length_cons, List.length_nil] at h; omega
    | [], h, _ => simp only [List.length_nil] at h; omega

/-! ### Bước 5: ba chỉ số có trị tuyệt đối đôi một khác nhau -/

/-- Hai bất đẳng thức cho một cách tách `{l, m}, i` của ba chỉ số. -/
theorem Hyp.tri_i (H : Hyp w C) {l m i : ℤ} (hl : l ≠ 0) (hm : m ≠ 0) (hi : i ≠ 0)
    (hs : l + m ≠ 0) (hd : l - m ≠ 0) :
    C * w (l + m + i) + C * w (i - l - m) + (w (l - m - i) + w (m - l - i)) ≤
        2 * C ^ 2 * (w l * w m * w i) ∧
      w (l + m + i) + w (i - l - m) + 2 * C * w (i - l - m) + 2 * (w (l - m - i) + w (m - l - i)) ≤
        4 * C ^ 2 * (w l * w m * w i) := by
  have hC := H.C1
  have wi := H.one_le i
  have nn := H.nn
  have a1 := H.sub (l + m) i
  have a2 : w (i - l - m) ≤ w (-(l + m)) * w i := by
    have := H.sub (-(l + m)) i; rwa [show -(l + m) + i = i - l - m by ring] at this
  have a3 := H.pair (l + m) i hs hi
  have a4 := H.pair (l - m) i hd hi
  have a5 := H.pair' hl hm
  unfold D at a3 a4 a5
  rw [show i - (l + m) = i - l - m by ring] at a3
  rw [show -(l - m) - i = m - l - i by ring] at a4
  have k1 := nn (l + m - i)
  have k2 := nn (-(l + m) - i)
  have k3 := nn (l - m + i)
  have k4 := nn (i - (l - m))
  have d1 : d w (l + m) * d w i ≤ w (l + m) * w i := H.dd _ _
  have d2 : d w (l - m) * d w i ≤ (w (l - m) + w (m - l)) / 2 * w i := by
    refine mul_le_mul ?_ (d_le w i) (d_pos H.one_le i).le (by linarith [nn (l - m), nn (m - l)])
    have := d_le w (l - m); have h := d_le' w (l - m)
    rw [show -(l - m) = m - l by ring] at h; linarith
  have e1 := mul_le_mul_of_nonneg_left d1 (by linarith : 0 ≤ 2 * C)
  have e2 := mul_le_mul_of_nonneg_left d2 (by linarith : 0 ≤ 2 * C)
  -- (5) nhân với `w i`
  have a6 := mul_le_mul_of_nonneg_right a5 (nn i)
  rw [show -(l + m) = -l - m by ring] at a2
  set U := w (l + m) * w i
  set U' := w (-l - m) * w i
  set V := (w (l - m) + w (m - l)) * w i
  have b1 : w (l + m + i) + w (i - l - m) ≤ 2 * C * U := by linarith
  have b2 : w (l - m - i) + w (m - l - i) ≤ C * V := by
    have : 2 * C * ((w (l - m) + w (m - l)) / 2 * w i) = C * V := by simp only [V]; ring
    linarith
  have b3 : U + U' + V ≤ 2 * C * (w l * w m * w i) := by
    have : (w (l + m) + w (l - m) + w (m - l) + w (-l - m)) * w i = U + U' + V := by
      simp only [U, U', V]; ring
    rw [this] at a6; linarith
  have c0 : 0 ≤ C := by linarith
  have c1 := mul_le_mul_of_nonneg_left a1 c0
  have c2 := mul_le_mul_of_nonneg_left a2 c0
  have c3 := mul_le_mul_of_nonneg_left b3 c0
  constructor <;> nlinarith

theorem refl_hp3 (x y z : ℤ) : refl (hp (hp (e x) (e y)) (e z)) =
    (1 / 2 : ℂ) • (e (z - x - y) - e (x + y + z) + e (y - x - z) + e (x - y - z)) := by
  rw [hp3_e, map_smul, map_add, map_add, map_sub]
  simp only [refl_e]
  rw [show -(x + y - z) = z - x - y by ring, show -(-x - y - z) = x + y + z by ring,
    show -(x - y + z) = y - x - z by ring, show -(-x + y + z) = x - y - z by ring]

/-- [Bước 5] `‖R(e_x ⋆ e_y ⋆ e_z)‖ ≤ L(C) w(x)w(y)w(z)`. -/
theorem Hyp.refl_triple (H : Hyp w C) {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h1 : x + y ≠ 0) (h2 : x - y ≠ 0) (h3 : x + z ≠ 0) (h4 : x - z ≠ 0) (h5 : y + z ≠ 0)
    (h6 : y - z ≠ 0) :
    wn w (refl (hp (hp (e x) (e y)) (e z))) ≤ Lf C * (w x * w y * w z) := by
  have nn := H.nn
  have hC := H.C1
  have hC0 : 0 < C := by linarith
  set W := w x * w y * w z with hW
  have hWp : 0 < W := by
    have := H.one_le x; have := H.one_le y; have := H.one_le z; positivity
  obtain ⟨p1, q1⟩ := H.tri_i hx hy hz h1 h2
  obtain ⟨p2, q2⟩ := H.tri_i hx hz hy h3 h4
  obtain ⟨p3, q3⟩ := H.tri_i hy hz hx h5 h6
  rw [show x + z + y = x + y + z by ring, show y - x - z = y - x - z by ring] at p2 q2
  rw [show y + z + x = x + y + z by ring] at p3 q3
  rw [show w x * w z * w y = W by rw [hW]; ring] at p2 q2
  rw [show w y * w z * w x = W by rw [hW]; ring] at p3 q3
  rw [show z - x - y = z - x - y by ring] at p1 q1
  rw [show z - y - x = z - x - y by ring, show y - z - x = y - x - z by ring] at p3 q3
  rw [show x - z - y = x - y - z by ring] at p2 q2
  set A := w (x + y + z)
  set T1 := w (x - y - z)
  set T2 := w (y - x - z)
  set T3 := w (z - x - y)
  have key := step5 (C := C) (A := A / W) (T := (T1 + T2 + T3) / 3 / W) hC (by
    have s1 : 3 * C * A + (C + 2) * (T1 + T2 + T3) ≤ 6 * C ^ 2 * W := by linarith
    have s2 : 3 * A + (2 * C + 5) * (T1 + T2 + T3) ≤ 12 * C ^ 2 * W := by linarith
    rw [← le_sub_iff_add_le']
    refine max_le ?_ ?_
    · rw [le_sub_iff_add_le', ← sub_nonneg]
      have : 2 * C - ((1 + 2 / C) * ((T1 + T2 + T3) / 3 / W) + A / W) =
          (6 * C ^ 2 * W - (3 * C * A + (C + 2) * (T1 + T2 + T3))) / (3 * C * W) := by
        field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (by positivity)
    · rw [le_sub_iff_add_le', ← sub_nonneg]
      have : 2 * C - ((1 + 2 / C) * ((T1 + T2 + T3) / 3 / W) +
          (A / W + (T1 + T2 + T3) / 3 / W) / (2 * C)) =
          (12 * C ^ 2 * W - (3 * A + (2 * C + 5) * (T1 + T2 + T3))) / (6 * C * W) := by
        field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (by positivity))
  have key' : (A + (T1 + T2 + T3)) / 2 ≤ Lf C * W := by
    have h := mul_le_mul_of_nonneg_right key hWp.le
    have : (A / W + 3 * ((T1 + T2 + T3) / 3 / W)) / 2 * W = (A + (T1 + T2 + T3)) / 2 := by
      field_simp
    rwa [this] at h
  rw [refl_hp3, wn_smul, norm_half]
  have n1 := wn_add_le nn (e (z - x - y) - e (x + y + z) + e (y - x - z)) (e (x - y - z))
  have n2 := wn_add_le nn (e (z - x - y) - e (x + y + z)) (e (y - x - z))
  have n3 := wn_sub_le nn (e (z - x - y)) (e (x + y + z))
  simp only [wn_e] at n1 n2 n3
  linarith

theorem Hyp.triple (H : Hyp w C) {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h1 : x + y ≠ 0) :
    wn w (hp (hp (e x) (e y)) (e z)) ≤ (2 * C - 1) * (w x * w y * w z) := by
  have := triple_bound H.one_le H.sub H.C1 H.pair x y z hx hy hz h1
  have := wn_hp3_le H.nn x y z
  linarith

/-- [Bước 5] tách ba chỉ số khỏi phần còn lại. -/
theorem Hyp.odd_distinct (H : Hyp w C) {G : ℝ} (hG1 : 2 * C - 1 ≤ G) (hG2 : Lf C ≤ G) (j : ℕ)
    {x y z : ℤ} (l : List ℤ) (hl : l.length = 2 * j) (hnz : ∀ m ∈ x :: y :: z :: l, m ≠ 0)
    (h1 : x.natAbs ≠ y.natAbs) (h2 : x.natAbs ≠ z.natAbs) (h3 : y.natAbs ≠ z.natAbs) :
    wn w (hpL ((x :: y :: z :: l).map e)) ≤ C ^ j * G * ((x :: y :: z :: l).map w).prod := by
  have nn := H.nn
  have hx := hnz x (by simp)
  have hy := hnz y (by simp)
  have hz := hnz z (by simp)
  obtain ⟨E, O, hQ, hE, hO, hB⟩ := H.inv_even j l hl fun m hm => hnz m (by simp [hm])
  set T := hp (hp (e x) (e y)) (e z)
  have hW : 0 ≤ w x * w y * w z := mul_nonneg (mul_nonneg (nn x) (nn y)) (nn z)
  have t1 : wn w T ≤ G * (w x * w y * w z) :=
    (H.triple hx hy hz (by omega)).trans (mul_le_mul_of_nonneg_right hG1 hW)
  have t2 : wn w (refl T) ≤ G * (w x * w y * w z) :=
    (H.refl_triple hx hy hz (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (mul_le_mul_of_nonneg_right hG2 hW)
  have eq : hpL ((x :: y :: z :: l).map e) = E * T + O * refl T := by
    simp only [List.map_cons, hpL]
    rw [← hp_assoc, ← hp_assoc, hp_comm, hQ, hp_add_left, hp_even hE, hp_odd hO]
  rw [eq]
  have a1 := wn_add_le nn (E * T) (O * refl T)
  have a2 := (wn_mul_le nn H.sub E T).trans (mul_le_mul_of_nonneg_left t1 (wn_nonneg nn E))
  have a3 := (wn_mul_le nn H.sub O (refl T)).trans (mul_le_mul_of_nonneg_left t2 (wn_nonneg nn O))
  have hG0 : 0 ≤ G * (w x * w y * w z) := (wn_nonneg nn T).trans t1
  have a4 := mul_le_mul_of_nonneg_right hB hG0
  simp only [List.map_cons, List.prod_cons]
  calc _ ≤ (wn w E + wn w O) * (G * (w x * w y * w z)) := by linarith
    _ ≤ _ := a4
    _ = _ := by ring

/-! ### Bước 2–4: các cặp có trị tuyệt đối bằng nhau -/

/-- Danh sách `j` cặp `(x, y)` khác không với `|x| = |y|`. -/
inductive Paired : ℕ → List ℤ → Prop
  | nil : Paired 0 []
  | cons {j : ℕ} {l : List ℤ} (x y : ℤ) (hx : x ≠ 0) (hxy : y = x ∨ y = -x) (h : Paired j l) :
      Paired (j + 1) (x :: y :: l)

/-- Bất biến cho tích các cặp: `Y = E + O`, `‖E‖ ≤ a`, `‖O‖ ≤ b`, `‖O * e_{−z}‖ ≤ C b w(z)`. -/
def Inv3 (w : ℤ → ℝ) (C : ℝ) (z : ℤ) (Y : L) (B : ℝ) : Prop :=
  ∃ (E O : L) (a b : ℝ), Y = E + O ∧ refl E = E ∧ refl O = -O ∧ 0 ≤ a ∧ 0 ≤ b ∧ wn w E ≤ a ∧
    wn w O ≤ b ∧ wn w (O * e (-z)) ≤ C * b * w z ∧ a + b ≤ B

/-- nửa tổng `o(x) = ½(w(2x) + w(−2x))`. -/
noncomputable def ho (w : ℤ → ℝ) (x : ℤ) : ℝ := (w (x + x) + w (-(x + x))) / 2

theorem Hyp.ho_nonneg (H : Hyp w C) (x : ℤ) : 0 ≤ ho w x := by
  unfold ho; linarith [H.nn (x + x), H.nn (-(x + x))]

theorem Hyp.ho_le (H : Hyp w C) {x y : ℤ} (hx : x ≠ 0) (hxy : y = x ∨ y = -x) :
    1 + ho w x ≤ C * (w x * w y) := by
  have hy : y ≠ 0 := by rcases hxy with rfl | rfl <;> omega
  have h := H.pair' hx hy
  unfold D at h; unfold ho
  rcases hxy with rfl | rfl
  · rw [sub_self, H.zero, show -y - y = -(y + y) by ring] at h; linarith
  · rw [show x + -x = 0 by ring, show x - -x = x + x by ring, show -x - x = -(x + x) by ring,
      show -x - -x = 0 by ring, H.zero] at h; linarith

/-- `‖O_x * e_{−z}‖ ≤ C d(2x) w(z)`. -/
theorem Hyp.Od_shift (H : Hyp w C) {x z : ℤ} (hx : x ≠ 0) (hz : z ≠ 0) :
    wn w (Od (x + x) * e (-z)) ≤ C * d w (x + x) * w z := by
  have h := H.pair (x + x) z (by omega) hz
  have h1 := wn_Od_mul H.nn (x + x) z
  unfold D at h
  have := H.nn (x + x + z); have := H.nn (z - (x + x))
  have h2 : d w (x + x) * d w z ≤ d w (x + x) * w z :=
    mul_le_mul_of_nonneg_left (d_le w z) (d_pos H.one_le _).le
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [H.C1] : 0 ≤ 2 * C)
  linarith

theorem d_le_ho (w : ℤ → ℝ) (x : ℤ) : d w (x + x) ≤ ho w x := by
  have := d_le w (x + x); have := d_le' w (x + x); unfold ho; linarith

theorem pair_same (x : ℤ) : hp (e x) (e x) = 1 + Od (x + x) := by
  rw [hp_split, sub_self, Ev, neg_zero, e_zero]; module

theorem pair_opp (x : ℤ) : hp (e x) (e (-x)) = Ev (x + x) := by
  rw [hp_split, show x + -x = 0 by ring, show x - -x = x + x by ring, Od, neg_zero, sub_self,
    smul_zero, add_zero]

theorem Hyp.inv3 (H : Hyp w C) {z : ℤ} (hz : z ≠ 0) {j : ℕ} {l : List ℤ} (h : Paired j l) :
    Inv3 w C z (hpL (l.map e)) (C ^ j * (l.map w).prod) := by
  have nn := H.nn
  have hC0 : 0 ≤ C := by linarith [H.C1]
  induction h with
  | nil =>
    refine ⟨1, 0, 1, 0, by simp [hpL], map_one _, by simp, zero_le_one, le_rfl, ?_, ?_, ?_, ?_⟩
    · rw [← e_zero, wn_e, H.zero]
    · rw [wn_zero]
    · rw [zero_mul, wn_zero]; simp
    · simp
  | @cons j l x y hx hxy h ih =>
    obtain ⟨E, O, a, b, hY, hE, hO, ha, hb, hEa, hOb, hOz, hab⟩ := ih
    have ho0 := H.ho_nonneg x
    have hoW := H.ho_le hx hxy
    have hp0 : 0 ≤ C ^ j * (l.map w).prod := by linarith
    have tot : (1 + ho w x) * (a + b) ≤ C ^ (j + 1) * ((x :: y :: l).map w).prod := by
      simp only [List.map_cons, List.prod_cons]
      calc (1 + ho w x) * (a + b) ≤ (C * (w x * w y)) * (C ^ j * (l.map w).prod) :=
            mul_le_mul hoW hab (by linarith) (by linarith)
        _ = _ := by ring
    have nE := wn_nonneg nn E
    have nO := wn_nonneg nn O
    simp only [List.map_cons, hpL]
    rw [← hp_assoc, hY]
    rcases hxy with rfl | rfl
    · -- cặp cùng dấu
      have o1 := wn_Od nn (y + y)
      change wn w (Od (y + y)) ≤ ho w y at o1
      have no := wn_nonneg nn (Od (y + y))
      refine ⟨1 * E - Od (y + y) * O, 1 * O + Od (y + y) * E, a + ho w y * b, b + ho w y * a,
        ?_, ?_, ?_, by positivity, by positivity, ?_, ?_, ?_,
        le_trans (le_of_eq (by ring)) tot⟩
      · rw [pair_same]; exact split_hp (map_one _) (refl_Od _) hE hO
      · simp only [map_sub, map_mul, map_one, hE, hO, refl_Od]; ring
      · simp only [map_add, map_mul, map_one, hE, hO, refl_Od]; ring
      · rw [one_mul]
        have := wn_sub_le nn E (Od (y + y) * O)
        have := wn_mul_le nn H.sub (Od (y + y)) O
        have := mul_le_mul o1 hOb nO ho0
        linarith
      · rw [one_mul]
        have := wn_add_le nn O (Od (y + y) * E)
        have := wn_mul_le nn H.sub (Od (y + y)) E
        have := mul_le_mul o1 hEa nE ho0
        linarith
      · have s := H.Od_shift hx hz
        have s' : wn w (Od (y + y) * e (-z)) ≤ C * ho w y * w z :=
          s.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (d_le_ho w y) hC0) (nn z))
        rw [show (1 * O + Od (y + y) * E) * e (-z) = O * e (-z) + E * (Od (y + y) * e (-z)) by ring]
        have a1 := wn_add_le nn (O * e (-z)) (E * (Od (y + y) * e (-z)))
        have a2 := wn_mul_le nn H.sub E (Od (y + y) * e (-z))
        have a3 := mul_le_mul hEa s' (wn_nonneg nn _) ha
        calc _ ≤ C * b * w z + a * (C * ho w y * w z) := by linarith
          _ = _ := by ring
    · -- cặp trái dấu
      have o1 := wn_Ev nn (x + x)
      change wn w (Ev (x + x)) ≤ ho w x at o1
      refine ⟨Ev (x + x) * E, Ev (x + x) * O, ho w x * a, ho w x * b, ?_, ?_, ?_, by positivity,
        by positivity, ?_, ?_, ?_, ?_⟩
      · rw [pair_opp, hp_even (refl_Ev _), mul_add]
      · simp only [map_mul, refl_Ev, hE]
      · simp only [map_mul, refl_Ev, hO]; ring
      · exact (wn_mul_le nn H.sub _ _).trans (mul_le_mul o1 hEa nE ho0)
      · exact (wn_mul_le nn H.sub _ _).trans (mul_le_mul o1 hOb nO ho0)
      · rw [mul_assoc]
        refine (wn_mul_le nn H.sub _ _).trans
          ((mul_le_mul o1 hOz (wn_nonneg nn _) ho0).trans (le_of_eq (by ring)))
      · refine le_trans ?_ tot
        nlinarith

/-- `Bd C 0 = 1`, `Bd C (j+1) = C^j (2C − 1)`. -/
def Bd (C : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => C ^ j * (2 * C - 1)

theorem Bd_succ {C : ℝ} (hC : 1 ≤ C) (j : ℕ) : C * Bd C j ≤ Bd C (j + 1) := by
  cases j with
  | zero => simp only [Bd]; linarith
  | succ j => simp only [Bd]; exact le_of_eq (by ring)

/-- [Bước 2–4] tích của `j` cặp có trị tuyệt đối bằng nhau và `e_z`. -/
theorem Hyp.odd_paired (H : Hyp w C) {z : ℤ} (hz : z ≠ 0) {j : ℕ} {l : List ℤ} (h : Paired j l) :
    wn w (hp (hpL (l.map e)) (e z)) ≤ Bd C j * ((l.map w).prod * w z) := by
  have nn := H.nn
  have hC := H.C1
  have hC0 : 0 ≤ C := by linarith
  induction h with
  | nil => simp only [List.map_nil, hpL, hp_one_left, wn_e, Bd, List.prod_nil]; linarith
  | @cons j l x y hx hxy h ih =>
    have ho0 := H.ho_nonneg x
    have hoW := H.ho_le hx hxy
    have hP0 : 0 ≤ (l.map w).prod := List.prod_nonneg (by simpa using fun a _ => nn a)
    simp only [List.map_cons, hpL, List.prod_cons]
    rw [← hp_assoc]
    rcases hxy with rfl | rfl
    · -- cặp cùng dấu
      obtain ⟨E, O, a, b, hY, hE, hO, ha, hb, hEa, hOb, hOz, hab⟩ := H.inv3 hz h
      set W := w y * w y with hW
      have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (H.one_le y) (H.one_le y)
      set o := ho w y
      set δ := d w (y + y)
      have hδo : δ ≤ o := d_le_ho w y
      have hδW : δ ≤ W := (d_le w (y + y)).trans (H.sub y y)
      have o1 := wn_Od nn (y + y)
      change wn w (Od (y + y)) ≤ o at o1
      have s := H.Od_shift hx hz
      have eq : hp (hp (hp (e y) (e y)) (hpL (l.map e))) (e z) =
          E * (e z + Od (y + y) * e (-z)) + (O * e (-z) - O * (Od (y + y) * e z)) := by
        rw [pair_same, hY, split_hp (map_one _) (refl_Od _) hE hO, hp_add_left, hp_even, hp_odd,
          refl_e]
        · ring
        · simp only [map_add, map_mul, map_one, hE, hO, refl_Od]; ring
        · simp only [map_sub, map_mul, map_one, hE, hO, refl_Od]; ring
      rw [eq]
      have wz := nn z
      have n1 : wn w (e z + Od (y + y) * e (-z)) ≤ (1 + C * δ) * w z := by
        have := wn_add_le nn (e z) (Od (y + y) * e (-z)); rw [wn_e] at this; linarith
      have n2 : wn w (Od (y + y) * e z) ≤ o * w z := by
        have := wn_mul_le nn H.sub (Od (y + y)) (e z); rw [wn_e] at this
        exact this.trans (mul_le_mul_of_nonneg_right o1 wz)
      have m1 := (wn_mul_le nn H.sub E _).trans (mul_le_mul hEa n1 (wn_nonneg nn _) ha)
      have m2 := (wn_mul_le nn H.sub O _).trans (mul_le_mul hOb n2 (wn_nonneg nn _) hb)
      have m3 := wn_add_le nn (E * (e z + Od (y + y) * e (-z)))
        (O * e (-z) - O * (Od (y + y) * e z))
      have m4 := wn_sub_le nn (O * e (-z)) (O * (Od (y + y) * e z))
      have k1 : 1 + C * δ ≤ (2 * C - 1) * W := by
        rcases le_or_gt 1 ((C - 1) * W) with h1 | h1
        · have := mul_le_mul_of_nonneg_left hδW hC0; linarith
        · have h2 : C * δ ≤ C * (C * W - 1) := mul_le_mul_of_nonneg_left (by linarith) hC0
          have h3 := mul_le_mul_of_nonneg_left h1.le (by linarith : 0 ≤ C - 1)
          nlinarith
      have k2 : o + C ≤ (2 * C - 1) * W := by
        have := mul_le_mul_of_nonneg_left hW1 (by linarith : 0 ≤ C - 1); linarith
      have k1' := mul_le_mul_of_nonneg_left k1 (mul_nonneg ha wz)
      have k2' := mul_le_mul_of_nonneg_left k2 (mul_nonneg hb wz)
      have k3 := mul_le_mul_of_nonneg_left hab
        (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * C - 1) (by linarith : 0 ≤ W)) wz)
      simp only [Bd]
      calc _ ≤ a * ((1 + C * δ) * w z) + (C * b * w z + b * (o * w z)) := by linarith
        _ = a * w z * (1 + C * δ) + b * w z * (o + C) := by ring
        _ ≤ (2 * C - 1) * W * w z * (a + b) := by linarith
        _ ≤ _ := k3
        _ = _ := by rw [hW]; ring
    · -- cặp trái dấu
      have o1 := wn_Ev nn (x + x)
      change wn w (Ev (x + x)) ≤ ho w x at o1
      rw [pair_opp, hp_assoc, hp_even (refl_Ev _)]
      have h1 : wn w (Ev (x + x)) ≤ C * (w x * w (-x)) := by linarith
      have hW : 0 ≤ C * (w x * w (-x)) := mul_nonneg hC0 (mul_nonneg (nn _) (nn _))
      have h2 := (wn_mul_le nn H.sub (Ev (x + x)) _).trans (mul_le_mul h1 ih (wn_nonneg nn _) hW)
      refine h2.trans ?_
      have h3 := mul_le_mul_of_nonneg_right (Bd_succ hC j)
        (mul_nonneg (mul_nonneg (nn x) (nn (-x))) (mul_nonneg hP0 (nn z)))
      calc _ = C * Bd C j * (w x * w (-x) * ((l.map w).prod * w z)) := by ring
        _ ≤ _ := h3
        _ = _ := by ring

/-! ### Phân loại các bộ có bậc lẻ -/

theorem classify : ∀ (j : ℕ) (ms : List ℤ), ms.length = 2 * j + 1 → (∀ m ∈ ms, m ≠ 0) →
    (∃ (x y z : ℤ) (l : List ℤ), ms.Perm (x :: y :: z :: l) ∧ x.natAbs ≠ y.natAbs ∧
      x.natAbs ≠ z.natAbs ∧ y.natAbs ≠ z.natAbs) ∨
    ∃ (z : ℤ) (l : List ℤ), ms.Perm (z :: l) ∧ Paired j l := by
  intro j
  induction j with
  | zero =>
    intro ms h _
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 (by omega : ms.length = 1)
    exact Or.inr ⟨z, [], List.Perm.refl _, Paired.nil⟩
  | succ j ih =>
    -- bước chung: hai phần tử đầu có trị tuyệt đối bằng nhau
    have step : ∀ (p q r : ℤ) (l ms : List ℤ), ms.Perm (p :: q :: r :: l) → l.length = 2 * j →
        (∀ m ∈ ms, m ≠ 0) → p.natAbs = q.natAbs →
        (∃ (x y z : ℤ) (l : List ℤ), ms.Perm (x :: y :: z :: l) ∧ x.natAbs ≠ y.natAbs ∧
          x.natAbs ≠ z.natAbs ∧ y.natAbs ≠ z.natAbs) ∨
        ∃ (z : ℤ) (l : List ℤ), ms.Perm (z :: l) ∧ Paired (j + 1) l := by
      intro p q r l ms hp hl hnz hpq
      have hnz' : ∀ m ∈ p :: q :: r :: l, m ≠ 0 := fun m hm => hnz m (hp.mem_iff.2 hm)
      rcases ih (r :: l) (by simp [hl]) (fun m hm => hnz' m (by simp only [List.mem_cons] at hm ⊢; tauto))
        with ⟨x, y, z, l', hl', h1, h2, h3⟩ | ⟨z, l', hl', h1⟩
      · refine Or.inl ⟨x, y, z, l' ++ [p, q], hp.trans ?_, h1, h2, h3⟩
        have a : (p :: q :: r :: l).Perm ([p, q] ++ (x :: y :: z :: l')) :=
          (List.Perm.refl [p, q]).append hl'
        exact a.trans List.perm_append_comm
      · refine Or.inr ⟨z, p :: q :: l', hp.trans ?_, Paired.cons p q (hnz' p (by simp)) (by omega) h1⟩
        have a : (p :: q :: r :: l).Perm ([p, q] ++ (z :: l')) :=
          (List.Perm.refl [p, q]).append hl'
        exact a.trans (List.perm_middle (l₁ := [p, q]))
    intro ms h hnz
    match ms, h, hnz with
    | x :: y :: z :: l, h, hnz =>
      have hl : l.length = 2 * j := by simp only [List.length_cons] at h; omega
      by_cases h1 : x.natAbs = y.natAbs
      · exact step x y z l _ (List.Perm.refl _) hl hnz h1
      by_cases h2 : x.natAbs = z.natAbs
      · exact step x z y l _ ((List.Perm.swap z y l).cons x) hl hnz h2
      by_cases h3 : y.natAbs = z.natAbs
      · exact step y z x l _ ((List.Perm.swap y x (z :: l)).trans
          ((List.Perm.swap z x l).cons y)) hl hnz h3
      exact Or.inl ⟨x, y, z, l, List.Perm.refl _, h1, h2, h3⟩
    | [_, _], h, _ => simp only [List.length_cons, List.length_nil] at h; omega
    | [_], h, _ => simp only [List.length_cons, List.length_nil] at h; omega
    | [], h, _ => simp only [List.length_nil] at h; omega

/-- `G(C) = max(2C − 1, C^{3/2})`. -/
noncomputable def Gm (C : ℝ) : ℝ := max (2 * C - 1) (C ^ ((3 : ℝ) / 2))

/-- [Bước 1–5] Tích của `2j+1 ≥ 3` nguyên tử khác đơn vị có tỉ số chuẩn không quá
`C^{j−1} max(2C−1, C^{3/2})`. -/
theorem Hyp.odd_atoms (H : Hyp w C) (j : ℕ) (ms : List ℤ) (hl : ms.length = 2 * (j + 1) + 1)
    (hnz : ∀ m ∈ ms, m ≠ 0) :
    wn w (hpL (ms.map e)) ≤ C ^ j * Gm C * (ms.map w).prod := by
  rcases classify (j + 1) ms hl hnz with ⟨x, y, z, l, hp, h1, h2, h3⟩ | ⟨z, l, hp, h⟩
  · rw [hpL_perm (hp.map e), (hp.map w).prod_eq]
    have := hp.length_eq
    exact H.odd_distinct (le_max_left _ _) (L_le_max H.C1) j l
      (by simp only [List.length_cons] at this; omega)
      (fun m hm => hnz m (hp.mem_iff.2 hm)) h1 h2 h3
  · rw [hpL_perm (hp.map e), (hp.map w).prod_eq]
    have hz : z ≠ 0 := hnz z (hp.mem_iff.2 (by simp))
    have h1 := H.odd_paired hz h
    simp only [List.map_cons, hpL, List.prod_cons]
    rw [hp_comm]
    refine h1.trans ?_
    have hP0 : 0 ≤ (l.map w).prod * w z :=
      mul_nonneg (List.prod_nonneg (by simpa using fun a _ => H.nn a)) (H.nn z)
    have hCj : 0 ≤ C ^ j := pow_nonneg (by linarith [H.C1]) j
    calc _ ≤ C ^ j * Gm C * ((l.map w).prod * w z) := by
          simp only [Bd]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hCj) hP0
      _ = _ := by ring

/-- `M = max{√C, (2C−1)^{1/3}}`. -/
noncomputable def Mc (C : ℝ) : ℝ := max (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3))

theorem one_le_Mc {C : ℝ} (hC : 1 ≤ C) : 1 ≤ Mc C :=
  (Real.one_le_sqrt.2 hC).trans (le_max_left _ _)

/-- Cận theo bậc cho các nguyên tử khác đơn vị. -/
theorem Hyp.atoms_nz (H : Hyp w C) (ms : List ℤ) (hnz : ∀ m ∈ ms, m ≠ 0) :
    wn w (hpL (ms.map e)) ≤ Mc C ^ ms.length * (ms.map w).prod := by
  have hP0 : 0 ≤ (ms.map w).prod := List.prod_nonneg (by simpa using fun a _ => H.nn a)
  have hM := one_le_Mc H.C1
  rcases Nat.even_or_odd' ms.length with ⟨j, hj | hj⟩
  · refine ((H.inv_even j ms hj hnz).norm_le H.nn).trans (mul_le_mul_of_nonneg_right ?_ hP0)
    rw [hj]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact (step6 H.C1 j hj0).1
  · rw [hj]
    cases j with
    | zero =>
      obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 (by omega : ms.length = 1)
      simp only [List.map_cons, List.map_nil, hpL, hp_one_right, wn_e, List.prod_cons,
        List.prod_nil, mul_one, Nat.mul_zero, Nat.zero_add, pow_one]
      exact le_mul_of_one_le_left (H.nn z) hM
    | succ j =>
      refine (H.odd_atoms j ms hj hnz).trans (mul_le_mul_of_nonneg_right ?_ hP0)
      have := (step6 H.C1 (j + 1) (by omega)).2
      simpa only [Nat.add_sub_cancel, Gm, Mc] using this

theorem Hyp.atoms (H : Hyp w C) (ms : List ℤ) :
    wn w (hpL (ms.map e)) ≤ Mc C ^ ms.length * (ms.map w).prod := by
  have hP0 : 0 ≤ (ms.map w).prod := List.prod_nonneg (by simpa using fun a _ => H.nn a)
  rw [hpL_filter]
  refine (H.atoms_nz _ (fun m hm => by simpa using (List.mem_filter.1 hm).2)).trans ?_
  rw [← prod_filter H.zero]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_Mc H.C1) (List.length_filter_le _ _)) hP0

/-- `K_w ≤ max{√C, (2C−1)^{1/3}}`. -/
theorem Hyp.Mc_mem (H : Hyp w C) : Mc C ∈ KBounds w := ⟨zero_le_one.trans (one_le_Mc H.C1), fun us =>
  multi_of_atoms H.nn us.length _ (fun ms hms => by rw [← hms]; exact H.atoms ms) us rfl⟩

end W

/-- Cận dưới của mỗi hằng số `K ∈ KBounds w`: `C ≤ K²`. -/
theorem le_sq_of_mem {w : ℤ → ℝ} {C K : ℝ} (hC : IsLeast (bilinBounds w) C)
    (hK : K ∈ KBounds w) : C ≤ K ^ 2 := by
  refine hC.2 fun u v => ?_
  have := hK.2 [u, v]
  simp only [hpL, hp_one_right, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] at this
  norm_num at this
  linarith

/-- [Định lý 3.4, (odd:K) và cận trên của (odd:kexact)] Với mọi trọng dưới nhân `w ≥ 1`,
`w(0) = 1`, `C = C_w` và `K = K_w` (sự tồn tại của `C_w`, `K_w` ở file `KQ3_7b`):
`√C ≤ K_w ≤ max{√C, (2C−1)^{1/3}} ≤ (32/27)^{1/6} √C`. -/
theorem odd_univ {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) {C K : ℝ} (hC : IsLeast (bilinBounds w) C)
    (hK : IsLeast (KBounds w) K) :
    Real.sqrt C ≤ K ∧ K ≤ max (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3)) ∧
      K ≤ (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C := by
  have H := Hyp.of_least hw hw0 hsub hC
  have h1 : K ≤ Mc C := hK.2 H.Mc_mem
  exact ⟨Real.sqrt_le_iff.2 ⟨hK.1.1, le_sq_of_mem hC hK.1⟩, h1,
    h1.trans (univ_constants H.C1).2.1⟩

/-- [Định lý 3.4, (odd:kexact), tính đúng] Với mọi `c ≥ 1` và `δ > 0` có trọng tựa đối xứng với
`C_w = c` mà mọi hằng số `K` trong `KBounds w` thỏa `K ≥ √c` và `K³ ≥ 2c − 1 − δ`. Cùng với
`odd_univ`, `sup_{C_w = c} K_w = max{√c, (2c−1)^{1/3}}`. -/
theorem odd_univ_sharp (c : ℝ) (hc : 1 ≤ c) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : ℤ → ℝ, (∀ n, 1 ≤ w n) ∧ w 0 = 1 ∧ (∀ m n, w (m + n) ≤ w m * w n) ∧
      BddAbove (rhoSet w) ∧ IsLeast (bilinBounds w) c ∧
      ∀ K ∈ KBounds w, Real.sqrt c ≤ K ∧ 2 * c - 1 - δ ≤ K ^ 3 := by
  obtain ⟨w, hw, hw0, hsub, hρ, hC, x, y, z, h⟩ := (odd_sharp c hc).2 δ hδ
  refine ⟨w, hw, hw0, hsub, hρ, hC, fun K hK => ⟨Real.sqrt_le_iff.2 ⟨hK.1, le_sq_of_mem hC hK⟩, ?_⟩⟩
  have := hK.2 [e x, e y, e z]
  simp only [hpL, hp_one_right, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, wn_e] at this
  norm_num at this
  rw [← hp_assoc] at this
  have hW : 0 < w x * w y * w z := by
    have := hw x; have := hw y; have := hw z; positivity
  refine le_of_mul_le_mul_right ?_ hW
  linarith

/-- [Định lý 3.4] Hệ số `(32/27)^{1/6}` là tốt nhất: đẳng thức
`max{√c, (2c−1)^{1/3}} = (32/27)^{1/6}√c` xảy ra đúng khi `c = 3/2`. -/
theorem upper_coeff_sharp {c : ℝ} (hc : 1 ≤ c) :
    max (Real.sqrt c) ((2 * c - 1) ^ ((1 : ℝ) / 3)) = (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt c ↔
      c = 3 / 2 := (univ_constants hc).2.2

/-- [Định lý 3.4] Hệ số dưới `1` đạt được: `K_w = √C_w` với mọi trọng đối xứng. -/
theorem lower_coeff_attained {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) (hsym : ∀ n, w (-n) = w n)
    {C : ℝ} (hC : IsLeast (bilinBounds w) C) : IsLeast (KBounds w) (Real.sqrt C) :=
  sign_K hw hw0 hsub hsym hC

end S2S3a.OddUniv

#print axioms S2S3a.OddUniv.odd_univ
#print axioms S2S3a.OddUniv.odd_univ_sharp
#print axioms S2S3a.OddUniv.upper_coeff_sharp
#print axioms S2S3a.OddUniv.lower_coeff_attained
