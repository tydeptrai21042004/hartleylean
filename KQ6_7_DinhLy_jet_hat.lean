import KQ6_6b_BoTro_spline_Poisson
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Định lý jet:hat và bao (jet:bracket)

Định lý đầy đủ là `AS.jet_hat`, `AS.jet_hat_width` ở cuối tệp. Phần đầu là các bước:

* (iii) tính lõm `(1-t)a^s + t b^s ≤ λ^s` và cận phần dư nội suy `≤ ς_D²/16`;
* (ii) cận sinc `(|v|/y)^s |sinc(v/2)|^r ≤ (y/|v|)^{r-s} ≤ 1`, `v = y + 2πk`;
* (iii) chuỗi Cauchy–Schwarz cho hệ số sin rời rạc với cận `√(2n/(n+1))` và `n√(2/(n+1)) ≤ √(2n)`
  (đẳng thức Parseval của DST-I được dùng làm giả thiết);
* phép đổi tỉ lệ `K_ν(ax) = a^s K_{aν}(x)` (κ = 1, m = 0);
* `ϑ_n = O(n^{s-2})` với hằng số tường minh và `(1-h)^{s-1} ≤ 1 + 2h`;
* lắp ráp chuỗi (jet:bracket) từ các bước (i)–(iii) và độ rộng `O(n^{-1})`.
-/

open Real Finset

namespace S6Hat

/-- [Định lý jet:hat (iii)] tính lõm của `u ↦ u^s`, `0 ≤ s ≤ 1`:
`(1-t)a^s + t b^s ≤ ((1-t)a + tb)^s`. -/
theorem concave_weights {s a b t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * a ^ s + t * b ^ s ≤ ((1 - t) * a + t * b) ^ s := by
  have h := (Real.concaveOn_rpow hs0 hs1).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by linarith : (0:ℝ) ≤ 1 - t) ht0 (by ring)
  simpa [smul_eq_mul] using h

/-- [Định lý jet:hat (iii)] tổng trọng số `(1-t)(a/λ)^s + t(b/λ)^s ≤ 1` với `λ=(1-t)a+tb>0`. -/
theorem weights_le_one {s a b t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hl : 0 < (1 - t) * a + t * b) :
    (1 - t) * (a / ((1 - t) * a + t * b)) ^ s + t * (b / ((1 - t) * a + t * b)) ^ s ≤ 1 := by
  set l := (1 - t) * a + t * b
  rw [Real.div_rpow ha hl.le, Real.div_rpow hb hl.le]
  have hp : 0 < l ^ s := Real.rpow_pos_of_pos hl s
  have := concave_weights hs0 hs1 ha hb ht0 ht1
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_one hp]
  exact this

/-- [Định lý jet:hat (iii)] cận phần dư nội suy hàm sin sau chuẩn hóa:
`½ ς² t(1-t) λ^{-s} x² min(1,bx) ≤ ς²/16` với `λ=(1-t)a+tb`, `0<λ`, `0≤x≤1/2`. -/
theorem interp_residual {s a b t x ς : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hl : 0 < (1 - t) * a + t * b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 / 2 * ς ^ 2 * (t * (1 - t)) * ((1 - t) * a + t * b) ^ (-s) * x ^ 2 * min 1 (b * x)
      ≤ ς ^ 2 / 16 := by
  set l := (1 - t) * a + t * b with hldef
  have hς := sq_nonneg ς
  have hlp : 0 < l ^ (-s) := Real.rpow_pos_of_pos hl _
  have htt : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have hmin0 : 0 ≤ min 1 (b * x) := le_min zero_le_one (mul_nonneg hb hx0)
  rcases le_total l 1 with hl1 | hl1
  · -- λ ≤ 1: dùng t b ≤ λ, λ^{1-s} ≤ 1, x ≤ 1/2
    have htb : t * b ≤ l := by rw [hldef]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) ha]
    have hmin : min 1 (b * x) ≤ b * x := min_le_right _ _
    have h1 : t * (1 - t) * min 1 (b * x) ≤ t * b * x := by
      calc t * (1 - t) * min 1 (b * x) ≤ t * min 1 (b * x) :=
            mul_le_mul_of_nonneg_right (by nlinarith) hmin0
        _ ≤ t * (b * x) := mul_le_mul_of_nonneg_left hmin ht0
        _ = t * b * x := by ring
    have h2 : l ^ (-s) * l ≤ 1 := by
      have : l ^ (-s) * l = l ^ (1 - s) := by
        rw [sub_eq_neg_add, Real.rpow_add hl, Real.rpow_one]
      rw [this]; exact Real.rpow_le_one hl.le hl1 (by linarith)
    have h3 : t * (1 - t) * l ^ (-s) * min 1 (b * x) ≤ x := by
      calc t * (1 - t) * l ^ (-s) * min 1 (b * x)
          = l ^ (-s) * (t * (1 - t) * min 1 (b * x)) := by ring
        _ ≤ l ^ (-s) * (t * b * x) := mul_le_mul_of_nonneg_left h1 hlp.le
        _ ≤ l ^ (-s) * (l * x) := by
            apply mul_le_mul_of_nonneg_left _ hlp.le
            exact mul_le_mul_of_nonneg_right htb hx0
        _ = (l ^ (-s) * l) * x := by ring
        _ ≤ 1 * x := mul_le_mul_of_nonneg_right h2 hx0
        _ = x := one_mul x
    have hx3 : x * x ^ 2 ≤ 1 / 8 := by nlinarith [sq_nonneg x]
    calc 1 / 2 * ς ^ 2 * (t * (1 - t)) * l ^ (-s) * x ^ 2 * min 1 (b * x)
        = 1 / 2 * ς ^ 2 * x ^ 2 * (t * (1 - t) * l ^ (-s) * min 1 (b * x)) := by ring
      _ ≤ 1 / 2 * ς ^ 2 * x ^ 2 * x :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ ς ^ 2 / 16 := by nlinarith
  · -- λ ≥ 1: λ^{-s} ≤ 1, t(1-t) ≤ 1/4, x² ≤ 1/4, min ≤ 1
    have hls : l ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl1 (by linarith)
    have htt' : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hmin : min 1 (b * x) ≤ 1 := min_le_left _ _
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have : (t * (1 - t)) * l ^ (-s) * x ^ 2 * min 1 (b * x) ≤ 1 / 4 * 1 * (1 / 4) * 1 := by
      gcongr
    calc 1 / 2 * ς ^ 2 * (t * (1 - t)) * l ^ (-s) * x ^ 2 * min 1 (b * x)
        = 1 / 2 * ς ^ 2 * ((t * (1 - t)) * l ^ (-s) * x ^ 2 * min 1 (b * x)) := by ring
      _ ≤ 1 / 2 * ς ^ 2 * (1 / 4 * 1 * (1 / 4) * 1) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ ς ^ 2 / 16 := by nlinarith

/-- [Định lý jet:hat (ii)] `|sin((y+2πk)/2)| = |sin(y/2)| ≤ y/2` khi `y ≥ 0`. -/
theorem sin_alias (y : ℝ) (k : ℤ) (hy : 0 ≤ y) :
    |Real.sin ((y + 2 * π * k) / 2)| ≤ y / 2 := by
  have : (y + 2 * π * k) / 2 = y / 2 + k * π := by ring
  rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  calc |Real.sin (y / 2)| ≤ |y / 2| := Real.abs_sin_le_abs
    _ = y / 2 := abs_of_nonneg (by linarith)

/-- [Định lý jet:hat (ii)] với `0<y≤π` và `k ≠ 0`, tần số chồng phổ `v=y+2πk` thỏa `|v| ≥ π ≥ y`. -/
theorem alias_ge (y : ℝ) (k : ℤ) (hy0 : 0 < y) (hyπ : y ≤ π) (hk : k ≠ 0) :
    y ≤ |y + 2 * π * k| := by
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hk with h | h
  · have : (k:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    rw [abs_of_neg (by nlinarith)]; nlinarith
  · have : (1:ℝ) ≤ k := by exact_mod_cast h
    rw [abs_of_pos (by nlinarith)]; nlinarith

/-- [Định lý jet:hat (ii) và (jet:hatk)] cận sinc: nếu `0 < y ≤ |v|`, `|sin(v/2)| ≤ y/2`,
`r ∈ ℕ`, `0 ≤ s ≤ r` thì `(|v|/y)^s |sin(v/2)/(v/2)|^r ≤ (y/|v|)^{r-s} ≤ 1`. -/
theorem sinc_weight {y v s : ℝ} (r : ℕ) (hy : 0 < y) (hyv : y ≤ |v|)
    (hsin : |Real.sin (v / 2)| ≤ y / 2) (hs : 0 ≤ s) (hsr : s ≤ r) :
    (|v| / y) ^ s * |Real.sin (v / 2) / (v / 2)| ^ r ≤ (y / |v|) ^ ((r:ℝ) - s) ∧
      (y / |v|) ^ ((r:ℝ) - s) ≤ 1 := by
  have hv : 0 < |v| := lt_of_lt_of_le hy hyv
  have hq0 : 0 < y / |v| := div_pos hy hv
  have hq1 : y / |v| ≤ 1 := (div_le_one hv).mpr hyv
  have hsinc : |Real.sin (v / 2) / (v / 2)| ≤ y / |v| := by
    rw [abs_div, abs_div, abs_two]
    rw [div_le_div_iff₀ (by positivity) hv]
    have := mul_le_mul_of_nonneg_right hsin hv.le
    linarith
  refine ⟨?_, Real.rpow_le_one hq0.le hq1 (by linarith)⟩
  have h1 : |Real.sin (v / 2) / (v / 2)| ^ r ≤ (y / |v|) ^ r :=
    pow_le_pow_left₀ (abs_nonneg _) hsinc r
  have h2 : (|v| / y) ^ s = ((y / |v|) ^ s)⁻¹ := by
    rw [← Real.inv_rpow hq0.le, inv_div]
  have h3 : (y / |v|) ^ ((r:ℝ) - s) = (y / |v|) ^ r / (y / |v|) ^ s := by
    rw [Real.rpow_sub hq0, Real.rpow_natCast]
  rw [h2, h3]
  calc ((y / |v|) ^ s)⁻¹ * |Real.sin (v / 2) / (v / 2)| ^ r
      ≤ ((y / |v|) ^ s)⁻¹ * (y / |v|) ^ r :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.rpow_nonneg hq0.le _))
    _ = (y / |v|) ^ r / (y / |v|) ^ s := (div_eq_inv_mul _ _).symm

/-- [Định lý jet:hat (iii)] `n·√(2/(n+1)) ≤ √(2n)`. -/
theorem dst_factor (n : ℕ) : (n:ℝ) * Real.sqrt (2 / (n + 1)) ≤ Real.sqrt (2 * n) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc',
    div_le_iff₀ (by positivity)]
  nlinarith

/-- [Định lý jet:hat (iii)] chuỗi Cauchy–Schwarz: nếu `S_l = Σ_j e_j sin(ζ_l x_j)` thỏa Parseval
DST-I `Σ_l S_l² = (n+1)/2 · Σ_j e_j²` (giả thiết; hệ quả của trực giao ở (i)),
`|ê_l| ≤ C·(2/(n+1))|S_l|` (`C = (π/h)^s ≥ ζ_l^s`) và `|e_j| ≤ E`, thì
`Σ_l |ê_l| ≤ C √(2n) E`. -/
theorem dst_chain (n : ℕ) (e S ehat : Fin n → ℝ) {C E : ℝ} (hC : 0 ≤ C)
    (hpars : ∑ l, S l ^ 2 = ((n:ℝ) + 1) / 2 * ∑ j, e j ^ 2)
    (hcoef : ∀ l, |ehat l| ≤ C * (2 / ((n:ℝ) + 1)) * |S l|)
    (he : ∀ j, |e j| ≤ E) :
    ∑ l, |ehat l| ≤ C * Real.sqrt (2 * n) * E := by
  have hn1 : (0:ℝ) < n + 1 := by positivity
  have hE : 0 ≤ E ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (he ⟨0, h⟩))
  rcases hE with hE | hn0
  swap
  · subst hn0; simp
  -- Σ|S_l| ≤ √n √(Σ S²)
  have hcs : (∑ l, |S l|) ^ 2 ≤ (n:ℝ) * ∑ l, S l ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1:ℝ))
      (fun l => |S l|)
    simpa [sq_abs] using this
  have he2 : ∑ j, e j ^ 2 ≤ n * E ^ 2 := by
    calc ∑ j, e j ^ 2 ≤ ∑ _j : Fin n, E ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (he j) 2
      _ = n * E ^ 2 := by simp
  have hS : (∑ l, |S l|) ^ 2 ≤ ((n:ℝ) * Real.sqrt ((n + 1) / 2) * E) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc (∑ l, |S l|) ^ 2 ≤ (n:ℝ) * ∑ l, S l ^ 2 := hcs
      _ = n * (((n:ℝ) + 1) / 2 * ∑ j, e j ^ 2) := by rw [hpars]
      _ ≤ n * (((n:ℝ) + 1) / 2 * (n * E ^ 2)) := by gcongr
      _ = _ := by ring
  have hS' : ∑ l, |S l| ≤ (n:ℝ) * Real.sqrt ((n + 1) / 2) * E :=
    (abs_le_of_sq_le_sq' hS (by positivity)).2
  calc ∑ l, |ehat l| ≤ ∑ l, C * (2 / ((n:ℝ) + 1)) * |S l| := Finset.sum_le_sum fun l _ => hcoef l
    _ = C * (2 / ((n:ℝ) + 1)) * ∑ l, |S l| := by rw [Finset.mul_sum]
    _ ≤ C * (2 / ((n:ℝ) + 1)) * ((n:ℝ) * Real.sqrt ((n + 1) / 2) * E) := by gcongr
    _ = C * ((n:ℝ) * (2 / ((n:ℝ) + 1) * Real.sqrt ((n + 1) / 2))) * E := by ring
    _ = C * ((n:ℝ) * Real.sqrt (2 / ((n:ℝ) + 1))) * E := by
        congr 3
        have h2 : (2:ℝ) / (n + 1) = Real.sqrt (2 / (n + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        have h3 : Real.sqrt ((n + 1) / 2) = (Real.sqrt (2 / (n + 1)))⁻¹ := by
          rw [← Real.sqrt_inv, inv_div]
        rw [h3]; nth_rewrite 1 [h2]
        have : Real.sqrt (2 / ((n:ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
    _ ≤ C * Real.sqrt (2 * n) * E := by
        gcongr; exact dst_factor n

/-- [Định lý jet:hat (ii)] phép đổi tỉ lệ `K_ν(ax) = a^s K_{aν}(x)` với
`K_λ(x) = λ^{-s} sin(λx)` (κ = 1, m = 0). -/
theorem kernel_scale {s a ν x : ℝ} (ha : 0 < a) (hν : 0 < ν) :
    ν ^ (-s) * Real.sin (ν * (a * x)) = a ^ s * ((a * ν) ^ (-s) * Real.sin ((a * ν) * x)) := by
  have hne : a ^ s ≠ 0 := (Real.rpow_pos_of_pos ha s).ne'
  rw [Real.mul_rpow ha.le hν.le, Real.rpow_neg ha.le, show ν * (a * x) = a * ν * x by ring,
    show a ^ s * ((a ^ s)⁻¹ * ν ^ (-s) * Real.sin (a * ν * x)) =
      (a ^ s * (a ^ s)⁻¹) * ν ^ (-s) * Real.sin (a * ν * x) by ring,
    mul_inv_cancel₀ hne, one_mul]

/-- [Định lý jet:hat] `(1-h)^{s-1} ≤ 1 + 2h` khi `0 ≤ h ≤ 1/2`, `0 ≤ s ≤ 1`. -/
theorem one_sub_h_pow {h s : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - h) ^ (s - 1) ≤ 1 + 2 * h := by
  have hp : 0 < 1 - h := by linarith
  have : (1 - h) ^ (s - 1) ≤ (1 - h) ^ (-1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hp (by linarith) (by linarith)
  refine this.trans ?_
  rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ hp]
  nlinarith

/-- [Định lý jet:hat] với `ς = 2π/((n+1)k)`, `k ≥ n^{1/4}`, `h = 1/(2n)`:
`ϑ_n = ς²/16·√(2n)·(π/h)^s ≤ (π²√2/4)(2π)^s n^{s-2}`, tức `ϑ_n = O_s(n^{s-2})`. -/
theorem theta_bound {n : ℕ} (hn : 1 ≤ n) {k s : ℝ} (hk : (n:ℝ) ^ ((1:ℝ) / 4) ≤ k) (hs : 0 ≤ s) :
    (2 * π / ((n + 1) * k)) ^ 2 / 16 * Real.sqrt (2 * n) * (π / (1 / (2 * n))) ^ s ≤
      π ^ 2 * Real.sqrt 2 / 4 * (2 * π) ^ s * (n:ℝ) ^ (s - 2) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hk0 : 0 < k := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) hk
  have hk2 : Real.sqrt n ≤ k ^ 2 := by
    have : Real.sqrt n = ((n:ℝ) ^ ((1:ℝ) / 4)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [this]; exact pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) hk 2
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have e1 : π / (1 / (2 * (n:ℝ))) = 2 * π * n := by field_simp
  rw [e1, Real.mul_rpow (by positivity) hn0.le]
  have e2 : (n:ℝ) ^ (s - 2) = n ^ s / n ^ 2 := by
    rw [Real.rpow_sub hn0, Real.rpow_two]
  rw [e2]
  have e3 : Real.sqrt (2 * n) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) _
  rw [e3]
  have hns : 0 < (n:ℝ) ^ s := Real.rpow_pos_of_pos hn0 s
  have hps : 0 < (2 * π) ^ s := Real.rpow_pos_of_pos (by positivity) s
  -- (2π/((n+1)k))² ≤ 4π²/(n²√n)
  have hς : (2 * π / ((n + 1) * k)) ^ 2 * Real.sqrt n ≤ 4 * π ^ 2 / n ^ 2 := by
    rw [div_pow, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n:ℝ) ^ 2 ≤ ((n:ℝ) + 1) ^ 2 := by nlinarith
    have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have : (2 * π) ^ 2 * Real.sqrt n * (n:ℝ) ^ 2 ≤
        4 * π ^ 2 * ((n + 1) ^ 2 * k ^ 2) := by
      have := mul_le_mul h1 hk2 hsq.le (by positivity)
      nlinarith [sq_nonneg π]
    linarith
  have hs2 := Real.sqrt_nonneg 2
  calc (2 * π / ((n + 1) * k)) ^ 2 / 16 * (Real.sqrt 2 * Real.sqrt n) * ((2 * π) ^ s * n ^ s)
      = ((2 * π / ((n + 1) * k)) ^ 2 * Real.sqrt n) * (Real.sqrt 2 / 16 * (2 * π) ^ s * n ^ s) := by
        ring
    _ ≤ (4 * π ^ 2 / n ^ 2) * (Real.sqrt 2 / 16 * (2 * π) ^ s * n ^ s) := by gcongr
    _ = π ^ 2 * Real.sqrt 2 / 4 * (2 * π) ^ s * (n ^ s / n ^ 2) := by ring

/-- [(jet:bracket)] lắp ráp chuỗi bất đẳng thức từ (i) `L_n ≤ β`, `L_n ≤ L(D)`
(vì `D ⊂ [0,π/h]`), (ii) `β ≤ (1-h)^{s-1} L_n`, (iii) `L(D) ≤ (1+ϑ)L_n`. -/
theorem bracket_chain {LD Ln β c ϑ : ℝ} (hϑ : 0 ≤ ϑ) (hc : 0 ≤ c)
    (hi : Ln ≤ β) (hsub : Ln ≤ LD) (hii : β ≤ c * Ln) (hiii : LD ≤ (1 + ϑ) * Ln) :
    LD / (1 + ϑ) ≤ Ln ∧ Ln ≤ β ∧ β ≤ c * Ln ∧ c * Ln ≤ c * LD := by
  refine ⟨?_, hi, hii, mul_le_mul_of_nonneg_left hsub hc⟩
  rw [div_le_iff₀ (by linarith)]; linarith

/-- [Định lý jet:hat] độ rộng giữa hai cận ngoài: nếu `c ≤ 1 + 1/n` và `L(D) ≥ 0` thì
`c·L(D) - L(D)/(1+ϑ) ≤ L(D)(1/n + ϑ)`; cùng `ϑ = O(n^{s-2})` cho `O_s(n^{-1})`. -/
theorem bracket_width {LD ϑ c n : ℝ} (hL : 0 ≤ LD) (hϑ : 0 ≤ ϑ) (hc : c ≤ 1 + 1 / n) :
    c * LD - LD / (1 + ϑ) ≤ LD * (1 / n + ϑ) := by
  have h1 : 1 - 1 / (1 + ϑ) ≤ ϑ := by
    have hp : 0 < 1 + ϑ := by linarith
    rw [one_sub_div hp.ne', div_le_iff₀ hp]; nlinarith
  have h2 : LD - LD / (1 + ϑ) ≤ LD * ϑ := by
    have := mul_le_mul_of_nonneg_left h1 hL
    rw [mul_sub, mul_one, mul_one_div] at this; linarith
  nlinarith [mul_le_mul_of_nonneg_right hc hL]

end S6Hat

#print axioms S6Hat.concave_weights
#print axioms S6Hat.weights_le_one
#print axioms S6Hat.interp_residual
#print axioms S6Hat.sin_alias
#print axioms S6Hat.alias_ge
#print axioms S6Hat.sinc_weight
#print axioms S6Hat.dst_factor
#print axioms S6Hat.dst_chain
#print axioms S6Hat.kernel_scale
#print axioms S6Hat.one_sub_h_pow
#print axioms S6Hat.theta_bound
#print axioms S6Hat.bracket_chain
#print axioms S6Hat.bracket_width

/-!
# Định lý 6.7 đầy đủ

`h = hn n = 1/(2n)`, `x_j = xn n j` (`j : Fin n` ứng với chỉ số `j+1`), `Av s n λ = (λ^{-s} sin(λx_j))_j`
(bằng `0` khi `λ = 0`), `Ln s n D = L(D)`, `gapD D = ς_D`.

* `AS.jet_hat`: toàn bộ (jet:bracket);
* `AS.jet_hat_width`: với lưới đều bước `2π/((n+1)⌈n^{1/4}⌉)`, `ϑ_n = O_s(n^{s-2})` và hiệu hai cận ngoài
  là `O_s(n^{-1})`.
-/

namespace AS

open Real Finset

noncomputable def hn (n : ℕ) : ℝ := 1 / (2 * n)
noncomputable def xn (n : ℕ) (j : Fin n) : ℝ := ((j:ℕ) + 1) * hn n
noncomputable def Av (s : ℝ) (n : ℕ) (l : ℝ) (j : Fin n) : ℝ := l ^ (-s) * sin (l * xn n j)
noncomputable def zt (n : ℕ) (l : Fin n) : ℝ := π * ((l:ℕ) + 1) / ((n + 1) * hn n)

/-- Tập chi phí của các biểu diễn `X = Σ c_l A(λ_l)`, `λ_l ∈ D`. -/
def Reps (s : ℝ) (n : ℕ) (D : Set ℝ) : Set ℝ :=
  {t | ∃ (r : ℕ) (c l : Fin r → ℝ), (∀ i, l i ∈ D) ∧ (∀ j, xn n j = ∑ i, c i * Av s n (l i) j) ∧ t = ∑ i, |c i|}

noncomputable def Ln (s : ℝ) (n : ℕ) (D : Set ℝ) : ℝ := sInf (Reps s n D)

/-- `ς_D`: khoảng cách lớn nhất giữa hai nút kề nhau. -/
noncomputable def gapD (D : Finset ℝ) : ℝ :=
  sSup {g | ∃ a ∈ D, ∃ b ∈ D, a < b ∧ (∀ c ∈ D, ¬(a < c ∧ c < b)) ∧ g = b - a}

theorem gap_finite (D : Finset ℝ) :
    {g | ∃ a ∈ D, ∃ b ∈ D, a < b ∧ (∀ c ∈ D, ¬(a < c ∧ c < b)) ∧ g = b - a}.Finite := by
  refine ((D ×ˢ D).image fun p => p.2 - p.1).finite_toSet.subset ?_
  rintro _ ⟨a, ha, b, hb, _, _, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩)

theorem gap_le {D : Finset ℝ} {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a < b)
    (h : ∀ c ∈ D, ¬(a < c ∧ c < b)) : b - a ≤ gapD D :=
  le_csSup (gap_finite D).bddAbove ⟨a, ha, b, hb, hab, h, rfl⟩

theorem gap_nonneg (D : Finset ℝ) : 0 ≤ gapD D :=
  Real.sSup_nonneg (by rintro _ ⟨a, _, b, _, h, _, rfl⟩; linarith)

theorem hn_pos {n : ℕ} (h : 1 ≤ n) : 0 < hn n := by
  have : (0:ℝ) < n := by exact_mod_cast h
  unfold hn; positivity

theorem hn_le {n : ℕ} (h : 1 ≤ n) : hn n ≤ 1 / 2 := by
  have : (1:ℝ) ≤ n := by exact_mod_cast h
  unfold hn; exact one_div_le_one_div_of_le two_pos (by linarith)

theorem hn_n {n : ℕ} (h : 1 ≤ n) : (n:ℝ) * hn n = 1 / 2 := by
  have : (0:ℝ) < n := by exact_mod_cast h
  unfold hn; field_simp

theorem xn_bd {n : ℕ} (h : 1 ≤ n) (j : Fin n) : 0 ≤ xn n j ∧ xn n j ≤ 1 / 2 := by
  have h0 := hn_pos h
  have h1 : ((j:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast j.2
  unfold xn
  exact ⟨by positivity, (mul_le_mul_of_nonneg_right h1 h0.le).trans_eq (hn_n h)⟩

theorem Reps.of {s : ℝ} {n : ℕ} {D : Set ℝ} {ι : Type} [Fintype ι] (c l : ι → ℝ) (h1 : ∀ i, l i ∈ D)
    (h2 : ∀ j, xn n j = ∑ i, c i * Av s n (l i) j) : ∑ i, |c i| ∈ Reps s n D := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, c ∘ e, l ∘ e, fun i => h1 _, fun j => (h2 j).trans (e.sum_comp fun i => c i * Av s n (l i) j).symm,
    (e.sum_comp fun i => |c i|).symm⟩

theorem Reps.bdd (s : ℝ) (n : ℕ) (D : Set ℝ) : BddBelow (Reps s n D) :=
  ⟨0, by rintro _ ⟨r, c, l, -, -, rfl⟩; exact Finset.sum_nonneg fun _ _ => abs_nonneg _⟩

theorem Ln_nonneg (s : ℝ) (n : ℕ) (D : Set ℝ) : 0 ≤ Ln s n D :=
  Real.sInf_nonneg (by rintro _ ⟨r, c, l, -, -, rfl⟩; exact Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem zt_pos {n : ℕ} (h : 1 ≤ n) (l : Fin n) : 0 < zt n l := by
  have := hn_pos h; have := pi_pos; unfold zt; positivity

theorem zt_le {n : ℕ} (h : 1 ≤ n) (l : Fin n) : zt n l ≤ π / hn n := by
  have h0 := hn_pos h
  have h1 : ((l:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast l.2
  unfold zt
  rw [div_le_div_iff₀ (by positivity) h0]
  have := mul_pos pi_pos h0
  nlinarith

/-- Khai triển theo cơ sở sin rời rạc. -/
theorem dst {s : ℝ} (hs0 : 0 ≤ s) {n : ℕ} (h : 1 ≤ n) (e : Fin n → ℝ) {E : ℝ} (he : ∀ j, |e j| ≤ E) :
    ∃ c : Fin n → ℝ, ∑ l, |c l| ≤ (π / hn n) ^ s * √(2 * n) * E ∧ ∀ j, e j = ∑ l, c l * Av s n (zt n l) j := by
  have h0 := hn_pos h
  have hN : (0:ℝ) < n + 1 := by positivity
  let T : Fin n → ℝ := fun l => ∑ j, e j * Hat.Mt n l j
  have hinv : ∀ j, ∑ l, T l * Hat.Mt n l j = ((n:ℝ) + 1) / 2 * e j := fun j => by
    simp only [T, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ l, e k * Hat.Mt n l k * Hat.Mt n l j = if k = j then ((n:ℝ) + 1) / 2 * e j else 0 := fun k => by
      have h1 := Hat.orth n k j
      simp only [Hat.Mt_symm n k, Hat.Mt_symm n j] at h1
      simp only [mul_assoc, ← Finset.mul_sum]; rw [h1]
      split_ifs with hk
      · rw [hk]; ring
      · ring
    simp only [this]; simp
  have hpars : ∑ l, T l ^ 2 = ((n:ℝ) + 1) / 2 * ∑ j, e j ^ 2 := by
    have : ∀ l, T l ^ 2 = ∑ j, e j * (T l * Hat.Mt n l j) := fun l => by
      rw [sq]; nth_rewrite 2 [show T l = ∑ j, e j * Hat.Mt n l j from rfl]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hinv]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun l => zt n l ^ s * (2 / ((n:ℝ) + 1)) * T l, ?_, fun j => ?_⟩
  · refine S6Hat.dst_chain n e T _ (rpow_nonneg (by have := pi_pos; positivity) _) hpars (fun l => ?_) he
    rw [abs_mul, abs_of_nonneg (mul_nonneg (rpow_nonneg (zt_pos h l).le _) (by positivity))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (rpow_le_rpow (zt_pos h l).le (zt_le h l) hs0) (by positivity)) (abs_nonneg _)
  · have h1 : ∀ l, zt n l ^ s * (2 / ((n:ℝ) + 1)) * T l * Av s n (zt n l) j =
        2 / ((n:ℝ) + 1) * (T l * Hat.Mt n l j) := fun l => by
      have h2 : sin (zt n l * xn n j) = Hat.Mt n l j := by
        unfold zt xn Hat.Mt; congr 1; field_simp
      have h3 : zt n l ^ s * zt n l ^ (-s) = 1 := by
        rw [← rpow_add (zt_pos h l), add_neg_cancel, rpow_zero]
      unfold Av; rw [h2]
      linear_combination (2 / ((n:ℝ) + 1) * T l * Hat.Mt n l j) * h3
    simp only [h1]; rw [← Finset.mul_sum, hinv]; field_simp

theorem Reps.ne {s : ℝ} (hs0 : 0 ≤ s) {n : ℕ} (h : 1 ≤ n) {D : Set ℝ} (hD : ∀ l, zt n l ∈ D) :
    (Reps s n D).Nonempty := by
  obtain ⟨c, _, h2⟩ := dst hs0 h (xn n) (E := 1 / 2) fun j => by
    rw [abs_of_nonneg (xn_bd h j).1]; exact (xn_bd h j).2
  exact ⟨_, Reps.of c (zt n) hD h2⟩

/-- Phép thay `λ` bởi `ω`. -/
theorem alias_red {s : ℝ} (hs0 : 0 ≤ s) {n : ℕ} (h : 1 ≤ n) {l : ℝ} (hl : 0 < l) :
    ∃ w ∈ Set.Icc 0 (π / hn n), ∃ q : ℝ, |q| ≤ 1 ∧ ∀ j, Av s n l j = q * Av s n w j := by
  have h0 := hn_pos h
  have hπ := pi_pos
  set y := l * hn n
  have hy : 0 < y := by positivity
  set k := round (y / (2 * π))
  set ρ := y - 2 * π * k with hρ
  have e0 : ρ = 2 * π * (y / (2 * π) - k) := by rw [hρ]; field_simp
  have b1 : |ρ| ≤ π := by
    have h1 : |y / (2 * π) - k| ≤ 1 / 2 := abs_sub_round _
    rw [e0, abs_mul, abs_of_pos (by positivity)]; nlinarith
  have b2 : |ρ| ≤ y := by
    have h1 := round_le (y / (2 * π)) 0
    rw [Int.cast_zero, sub_zero, abs_of_pos (by positivity : 0 < y / (2 * π))] at h1
    have h1' : |y / (2 * π) - k| ≤ y / (2 * π) := h1
    rw [e0, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 2 * π * (y / (2 * π)) := mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = y := by field_simp
  have hsin : ∀ j : Fin n, sin (l * xn n j) = sin (((j:ℕ) + 1) * ρ) := fun j => by
    rw [show l * xn n j = ((j:ℕ) + 1) * ρ + ((((j:ℕ):ℤ) + 1) * k : ℤ) * (2 * π) by
      unfold xn; push_cast; rw [hρ]; simp only [y]; ring, sin_add_int_mul_two_pi]
  refine ⟨|ρ| / hn n, ⟨by positivity, div_le_div_of_nonneg_right b1 h0.le⟩, ?_⟩
  by_cases hρ0 : ρ = 0
  · exact ⟨0, by simp, fun j => by unfold Av; rw [hsin, hρ0]; simp⟩
  have hw : 0 < |ρ| / hn n := div_pos (abs_pos.2 hρ0) h0
  have hwl : |ρ| / hn n / l ≤ 1 := by rw [div_div, div_le_one (by positivity), mul_comm]; exact b2
  let σ : ℝ := if ρ < 0 then -1 else 1
  have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
  refine ⟨σ * (|ρ| / hn n / l) ^ s, ?_, fun j => ?_⟩
  · rw [abs_mul, hσ, one_mul, abs_of_nonneg (rpow_nonneg (by positivity) _)]
    exact rpow_le_one (by positivity) hwl hs0
  · have h1 : sin (((j:ℕ) + 1) * ρ) = σ * sin (|ρ| / hn n * xn n j) := by
      rw [show |ρ| / hn n * xn n j = ((j:ℕ) + 1) * |ρ| by unfold xn; field_simp]
      simp only [σ]
      split_ifs with h2
      · rw [abs_of_neg h2, mul_neg, sin_neg]; ring
      · rw [abs_of_nonneg (not_lt.1 h2), one_mul]
    have h2 : (|ρ| / hn n / l) ^ s * (|ρ| / hn n) ^ (-s) = l ^ (-s) := by
      rw [div_rpow hw.le hl.le, rpow_neg hw.le, rpow_neg hl.le]
      have := (rpow_pos_of_pos hw s).ne'
      field_simp
    unfold Av; rw [hsin, h1, ← h2]; ring

/-! ### (iii) -/

theorem interp_sin {x a b t : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |sin (((1 - t) * a + t * b) * x) - ((1 - t) * sin (a * x) + t * sin (b * x))| ≤
      1 / 2 * (x ^ 2 * min 1 (b * x)) * (t * (1 - t)) * (b - a) ^ 2 := by
  set M := x ^ 2 * min 1 (b * x)
  have hcv : ∀ σ : ℝ, |σ| = 1 → ConvexOn ℝ (Set.Icc a b) fun z => M / 2 * z ^ 2 + σ * sin (z * x) := fun σ hσ => by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (by fun_prop)
      (f' := fun z => M * z + σ * (cos (z * x) * x)) (f'' := fun z => M - σ * (sin (z * x) * x ^ 2))
      (fun z _ => ?_) (fun z _ => ?_) fun z hz => ?_
    · have h1 := ((hasDerivAt_pow 2 z).const_mul (M / 2)).add
        ((((hasDerivAt_id z).mul_const x).sin).const_mul σ)
      refine (h1.congr_deriv ?_).hasDerivWithinAt
      simp only [id]; push_cast; ring
    · have h1 := ((hasDerivAt_id z).const_mul M).add
        (((((hasDerivAt_id z).mul_const x).cos).mul_const x).const_mul σ)
      refine (h1.congr_deriv ?_).hasDerivWithinAt
      simp only [id]; ring
    · rw [interior_Icc] at hz
      have h1 : |sin (z * x)| ≤ min 1 (b * x) := by
        refine le_min (abs_sin_le_one _) (abs_sin_le_abs.trans ?_)
        rw [abs_of_nonneg (mul_nonneg (ha.trans hz.1.le) hx)]
        exact mul_le_mul_of_nonneg_right hz.2.le hx
      have h2 : |σ * (sin (z * x) * x ^ 2)| ≤ M := by
        rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (sq_nonneg x), mul_comm]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
      show 0 ≤ M - _
      linarith [le_abs_self (σ * (sin (z * x) * x ^ 2))]
  have key : ∀ σ : ℝ, |σ| = 1 → σ * (sin (((1 - t) * a + t * b) * x) - ((1 - t) * sin (a * x) + t * sin (b * x))) ≤
      1 / 2 * M * (t * (1 - t)) * (b - a) ^ 2 := fun σ hσ => by
    have h := (hcv σ hσ).2 (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul] at h
    nlinarith [h]
  rw [abs_le]
  constructor
  · linarith [key (-1) (by simp)]
  · linarith [key 1 (by simp)]

theorem between {D : Finset ℝ} {T : ℝ} (h0 : (0:ℝ) ∈ D) (hT : T ∈ D) {l : ℝ} (hl : 0 < l) (hlT : l ≤ T) :
    ∃ a ∈ D, ∃ b ∈ D, a < l ∧ l ≤ b ∧ b - a ≤ gapD D := by
  classical
  have n1 : (D.filter (· < l)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, hl⟩⟩
  have n2 : (D.filter (l ≤ ·)).Nonempty := ⟨T, Finset.mem_filter.2 ⟨hT, hlT⟩⟩
  have m1 := Finset.mem_filter.1 (Finset.max'_mem _ n1)
  have m2 := Finset.mem_filter.1 (Finset.min'_mem _ n2)
  refine ⟨_, m1.1, _, m2.1, m1.2, m2.2, gap_le m1.1 m2.1 (m1.2.trans_le m2.2) fun c hc hcab => ?_⟩
  rcases lt_or_ge c l with h | h
  · exact absurd (Finset.le_max' _ c (Finset.mem_filter.2 ⟨hc, h⟩)) (not_le.2 hcab.1)
  · exact absurd (Finset.min'_le _ c (Finset.mem_filter.2 ⟨hc, h⟩)) (not_le.2 hcab.2)

theorem Av_zero (s : ℝ) (n : ℕ) (j : Fin n) : Av s n 0 j = 0 := by unfold Av; simp

theorem node_interp {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {n : ℕ} (h : 1 ≤ n) {D : Finset ℝ}
    (h0 : (0:ℝ) ∈ D) (hT : π / hn n ∈ D) (hD : ∀ d ∈ D, 0 ≤ d) {l : ℝ} (hl : l ∈ Set.Icc 0 (π / hn n)) :
    ∃ a ∈ D, ∃ b ∈ D, ∃ p q : ℝ, |p| + |q| ≤ 1 ∧
      ∀ j, |Av s n l j - (p * Av s n a j + q * Av s n b j)| ≤ gapD D ^ 2 / 16 := by
  rcases hl.1.eq_or_lt with h1 | h1
  · refine ⟨0, h0, 0, h0, 0, 0, by simp, fun j => ?_⟩
    rw [← h1, Av_zero]; simp; positivity
  obtain ⟨a, ha, b, hb, hal, hlb, hg⟩ := between h0 hT h1 hl.2
  have ha0 := hD a ha
  have hb0 : 0 < b := h1.trans_le hlb
  have hba : 0 < b - a := by linarith
  set t := (l - a) / (b - a) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).2 (by linarith)
  have hlt : (1 - t) * a + t * b = l := by rw [ht]; field_simp; ring
  have hw := S6Hat.weights_le_one hs0.le hs1.le ha0 hb0.le ht0 ht1 (by rw [hlt]; exact h1)
  rw [hlt] at hw
  refine ⟨a, ha, b, hb, (1 - t) * (a / l) ^ s, t * (b / l) ^ s, ?_, fun j => ?_⟩
  · rw [abs_of_nonneg (mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)),
      abs_of_nonneg (mul_nonneg ht0 (rpow_nonneg (by positivity) _))]
    exact hw
  have hA : ∀ d, 0 ≤ d → (d / l) ^ s * Av s n d j = l ^ (-s) * sin (d * xn n j) := fun d hd => by
    rcases hd.eq_or_lt with hd | hd
    · rw [← hd, Av_zero]; simp
    · have : (d / l) ^ s * d ^ (-s) = l ^ (-s) := by
        rw [div_rpow hd.le h1.le, rpow_neg hd.le, rpow_neg h1.le]
        have := (rpow_pos_of_pos hd s).ne'
        field_simp
      unfold Av; rw [← mul_assoc, this]
  have hx := xn_bd h j
  have hr := S6Hat.interp_residual (ς := gapD D) hs0.le hs1.le ha0 hb0.le ht0 ht1 (by rw [hlt]; exact h1) hx.1 hx.2
  rw [hlt] at hr
  have hi := interp_sin hx.1 ha0 (by linarith : a ≤ b) ht0 ht1
  rw [hlt] at hi
  have hlp : 0 < l ^ (-s) := rpow_pos_of_pos h1 _
  have e : Av s n l j - ((1 - t) * (a / l) ^ s * Av s n a j + t * (b / l) ^ s * Av s n b j) =
      l ^ (-s) * (sin (l * xn n j) - ((1 - t) * sin (a * xn n j) + t * sin (b * xn n j))) := by
    rw [mul_assoc (1 - t), mul_assoc t, hA a ha0, hA b hb0.le]; unfold Av; ring
  rw [e, abs_mul, abs_of_pos hlp]
  refine le_trans ?_ hr
  have hmin : 0 ≤ min 1 (b * xn n j) := le_min zero_le_one (mul_nonneg hb0.le hx.1)
  have hsq : (b - a) ^ 2 ≤ gapD D ^ 2 := pow_le_pow_left₀ hba.le hg 2
  have htt : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  calc _ ≤ l ^ (-s) * (1 / 2 * (xn n j ^ 2 * min 1 (b * xn n j)) * (t * (1 - t)) * gapD D ^ 2) :=
        mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hsq (by positivity))) hlp.le
    _ = _ := by ring

noncomputable def vt (s : ℝ) (n : ℕ) (D : Finset ℝ) : ℝ := gapD D ^ 2 / 16 * √(2 * n) * (π / hn n) ^ s

theorem vt_nonneg (s : ℝ) {n : ℕ} (h : 1 ≤ n) (D : Finset ℝ) : 0 ≤ vt s n D := by
  have := hn_pos h; have := pi_pos; unfold vt; positivity

theorem disc {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {n : ℕ} (h : 1 ≤ n) {D : Finset ℝ}
    (h0 : (0:ℝ) ∈ D) (hT : π / hn n ∈ D) (hD : ∀ d ∈ D, 0 ≤ d) (hz : ∀ l, zt n l ∈ D) :
    Ln s n D ≤ (1 + vt s n D) * Ln s n (Set.Icc 0 (π / hn n)) := by
  have hv := vt_nonneg s h D
  have hv1 : 0 < 1 + vt s n D := by linarith
  rw [← div_le_iff₀' hv1]
  refine le_csInf (Reps.ne hs0.le h fun l => ⟨(zt_pos h l).le, zt_le h l⟩) ?_
  rintro _ ⟨r, c, l, h1, h2, rfl⟩
  rw [div_le_iff₀' hv1]
  choose a ha b hb p q hpq herr using fun i => node_interp hs0 hs1 h h0 hT hD (h1 i)
  obtain ⟨c', k1, k2⟩ := dst hs0.le h
    (fun j => ∑ i, c i * (Av s n (l i) j - (p i * Av s n (a i) j + q i * Av s n (b i) j)))
    (E := (∑ i, |c i|) * (gapD D ^ 2 / 16)) fun j => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (herr i j) (abs_nonneg _)
  have hmem := Reps.of (s := s) (n := n) (D := (D : Set ℝ)) (ι := (Fin r ⊕ Fin r) ⊕ Fin n)
    (Sum.elim (Sum.elim (fun i => c i * p i) fun i => c i * q i) c') (Sum.elim (Sum.elim a b) (zt n))
    (by rintro ((i | i) | i); exacts [ha i, hb i, hz i]) fun j => by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [← k2 j, h2 j, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  refine (csInf_le (Reps.bdd _ _ _) hmem).trans ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h3 : ∑ i, |c i * p i| + ∑ i, |c i * q i| ≤ ∑ i, |c i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_mul, ← mul_add]; exact mul_le_of_le_one_right (abs_nonneg _) (hpq i)
  have h4 : (π / hn n) ^ s * √(2 * n) * ((∑ i, |c i|) * (gapD D ^ 2 / 16)) = vt s n D * ∑ i, |c i| := by
    unfold vt; ring
  rw [h4] at k1
  linarith

/-! ### (i) và (ii) -/

section
variable {s : ℝ} [hs : Fact (0 ≤ s)] (hs0 : 0 < s) (hs1 : s < 1)
include hs0 hs1

omit hs in
theorem ceil_one : ⌈s⌉₊ = 1 := (Nat.ceil_eq_iff one_ne_zero).2 ⟨by simpa using hs0, by simpa using hs1.le⟩

omit hs in
theorem Kf_one (l x : ℝ) : Kf s 1 l x = l ^ (-s) * sin (l * x) := by
  have h : ∀ u, Pk 1 u = sin u := fun u => if_neg (by decide)
  unfold Kf
  rw [ceil_one hs0 hs1, Finset.sum_range_one, iteratedDeriv_zero, h, h]; simp

theorem lower_grid {n : ℕ} (h : 1 ≤ n) : Ln s n (Set.Icc 0 (π / hn n)) ≤ beta s 1 := by
  have hν : 0 < ⌈s⌉₊ := by rw [ceil_one hs0 hs1]; exact one_pos
  refine le_csInf (beta_ne hν (by simpa using hs1)) ?_
  rintro r ⟨hr, hB⟩
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  have hπ := pi_pos
  have h0 := hn_pos h
  set K := (π / hn n) ^ s * √(2 * n)
  have hK : 0 ≤ K := by positivity
  obtain ⟨N, a, l, k1, k2, k3⟩ := hB (τ / (K + 1)) (by positivity)
  choose w hw q hq hAv using fun j => alias_red hs0.le h (k1 j) (s := s)
  obtain ⟨c', m1, m2⟩ := dst hs0.le h
    (fun i => xn n i - ∑ j, (a j).re * q j * Av s n (w j) i) (E := τ / (K + 1)) fun i => by
      have hx := xn_bd h i
      have h1 := (Complex.abs_re_le_norm _).trans (k3 (xn n i) (by rw [abs_of_nonneg hx.1]; exact hx.2))
      have e : (∑ j, a j * (Kf s 1 (l j) (xn n i) : ℂ) - pk 1 (xn n i)).re =
          ∑ j, (a j).re * q j * Av s n (w j) i - xn n i := by
        unfold pk
        rw [Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.re_mul_ofReal, Kf_one hs0 hs1, mul_assoc, ← hAv]; rfl
        · simp
      rwa [e, abs_sub_comm] at h1
  have hmem := Reps.of (s := s) (n := n) (D := Set.Icc 0 (π / hn n)) (ι := Fin N ⊕ Fin n)
    (Sum.elim (fun j => (a j).re * q j) c') (Sum.elim w (zt n))
    (by rintro (i | i); exacts [hw i, ⟨(zt_pos h i).le, zt_le h i⟩]) fun j => by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [← m2 j]; ring
  refine (csInf_le (Reps.bdd _ _ _) hmem).trans ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine add_le_add ((Finset.sum_le_sum fun j _ => ?_).trans k2) (m1.trans ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq j)).trans (Complex.abs_re_le_norm _)
  · calc K * (τ / (K + 1)) ≤ (K + 1) * (τ / (K + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = τ := by field_simp

omit hs hs0 hs1 in
theorem far_node {n : ℕ} (h : 1 ≤ n) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ∀ j ∉ Finset.Icc (-(n:ℤ)) n, 3 / 2 ≤ |(1 - hn n) * x / hn n - (j:ℝ)| := by
  intro j hj
  have h0 := hn_pos h
  have h1 := hn_le h
  have hu : |(1 - hn n) * x / hn n| ≤ n - 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos h0, abs_of_nonneg (by linarith : 0 ≤ 1 - hn n), div_le_iff₀ h0]
    have h2 := hn_n h
    nlinarith
  have hj1 : (n:ℤ) + 1 ≤ |j| := by
    by_contra h2
    have := abs_le.1 (Int.lt_add_one_iff.1 (not_le.1 h2))
    exact hj (Finset.mem_Icc.2 this)
  have hj2 : (n:ℝ) + 1 ≤ |(j:ℝ)| := by exact_mod_cast hj1
  have := abs_sub_abs_le_abs_sub (j:ℝ) ((1 - hn n) * x / hn n)
  rw [abs_sub_comm] at this
  linarith

/-- Mở rộng một hạt nhân từ lưới. -/
theorem InB_lam {n : ℕ} (h : 1 ≤ n) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ π / hn n) :
    InB s 1 ((1 - hn n) ^ s) (fun x => ((∑ j ∈ Finset.Icc (-(n:ℤ)) n,
      l ^ (-s) * (sin (l * hn n * j) * Hat.N ((1 - hn n) * x / hn n - j)) : ℝ) : ℂ)) := by
  have hν : 0 < ⌈s⌉₊ := by rw [ceil_one hs0 hs1]; exact one_pos
  have h0 := hn_pos h
  have h1 := hn_le h
  have hπ := pi_pos
  set a := 1 - hn n
  have ha : 0 < a := by simp only [a]; linarith
  set y := l * hn n
  have hy : 0 < y := by positivity
  have hyπ : y ≤ π := (le_div_iff₀ h0).1 hl1
  let v : ℤ → ℝ := fun k => y + 2 * π * k
  have hv : ∀ k, v k ≠ 0 := Hat.v_ne hy hyπ
  let μ : ℤ → ℝ := fun k => |v k| * a / hn n
  have hμ : ∀ k, 0 < μ k := fun k => div_pos (mul_pos (abs_pos.2 (hv k)) ha) h0
  let σ : ℤ → ℝ := fun k => if v k < 0 then -1 else 1
  have hσ : ∀ k, |σ k| = 1 := fun k => by simp only [σ]; split_ifs <;> simp
  let b : ℤ → ℝ := fun k => l ^ (-s) * Hat.S (v k) ^ 3 * σ k * μ k ^ s
  have hyv : ∀ k, y ≤ |v k| := fun k => by
    by_cases hk : k = 0
    · simp only [v, hk]; simp [abs_of_pos hy]
    · exact S6Hat.alias_ge y k hy hyπ hk
  have hbS : ∀ k, |b k| ≤ a ^ s * Hat.S (v k) ^ 2 := fun k => by
    obtain ⟨w1, w2⟩ := S6Hat.sinc_weight 1 hy (hyv k) (S6Hat.sin_alias y k hy.le) hs0.le (by simpa using hs1.le)
    have h2 := w1.trans w2
    rw [pow_one] at h2
    have h3 : l ^ (-s) * μ k ^ s = a ^ s * (|v k| / y) ^ s := by
      rw [rpow_neg hl.le, ← div_eq_inv_mul, ← div_rpow (hμ k).le hl.le, ← mul_rpow ha.le (by positivity)]
      congr 1; simp only [μ, y]; field_simp
    have h4 : |b k| = a ^ s * ((|v k| / y) ^ s * |Hat.S (v k)|) * Hat.S (v k) ^ 2 := by
      simp only [b]
      rw [abs_mul, abs_mul, abs_mul, hσ, abs_of_pos (rpow_pos_of_pos hl _), abs_of_pos (rpow_pos_of_pos (hμ k) _),
        abs_pow, ← sq_abs (Hat.S (v k))]
      linear_combination |Hat.S (v k)| ^ 3 * h3
    rw [h4]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_of_le_one_right (rpow_nonneg ha.le _) h2
  have hS := (Hat.sinc_sq_sum hy hyπ).mul_left (a ^ s)
  rw [mul_one] at hS
  have hbn : ∀ k, ‖((b k : ℝ) : ℂ)‖ = |b k| := fun k => by rw [Complex.norm_real, Real.norm_eq_abs]
  have hbs : Summable fun k => ‖((b k : ℝ) : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => by rw [hbn]; exact hbS k) hS.summable
  refine (InB.hasSum (s := s) (κ := 1) hν (fun k => ((b k : ℝ) : ℂ)) μ hμ hbs fun x hx => ?_).mono ?_
  · have h2 := (Hat.spline_sin hy hyπ (a * x / hn n) _ (far_node h hx)).mul_left (l ^ (-s))
    have h3 := Complex.hasSum_ofReal.2 h2
    rw [Finset.mul_sum] at h3
    convert h3 using 1
    funext k
    rw [← Complex.ofReal_mul]; congr 1
    rw [Kf_one hs0 hs1]
    have e1 : μ k ^ s * μ k ^ (-s) = 1 := by rw [← rpow_add (hμ k), add_neg_cancel, rpow_zero]
    have e2 : σ k * sin (μ k * x) = sin ((y + 2 * π * k) * (a * x / hn n)) := by
      simp only [σ]
      split_ifs with hk
      · rw [show μ k * x = -((y + 2 * π * k) * (a * x / hn n)) by
          simp only [μ]; rw [abs_of_neg hk]; simp only [v]; ring, sin_neg]; ring
      · rw [one_mul]; congr 1; simp only [μ]; rw [abs_of_nonneg (not_lt.1 hk)]; simp only [v]; ring
    simp only [b]; rw [← e2]
    linear_combination (l ^ (-s) * Hat.S (v k) ^ 3 * σ k * sin (μ k * x)) * e1
  · rw [← hS.tsum_eq]
    exact hbs.tsum_le_tsum (fun k => by rw [hbn]; exact hbS k) hS.summable

theorem upper_grid {n : ℕ} (h : 1 ≤ n) :
    beta s 1 ≤ (1 - hn n) ^ (s - 1) * Ln s n (Set.Icc 0 (π / hn n)) := by
  have h0 := hn_pos h
  have h1 := hn_le h
  set a := 1 - hn n with had
  have ha : 0 < a := by simp only [a]; linarith
  have hap : 0 < a ^ (s - 1) := rpow_pos_of_pos ha _
  rw [← div_le_iff₀' hap]
  refine le_csInf (Reps.ne hs0.le h fun l => ⟨(zt_pos h l).le, zt_le h l⟩) ?_
  rintro _ ⟨r, c, l, k1, k2, rfl⟩
  rw [div_le_iff₀' hap]
  -- mở rộng lẻ
  have hodd : ∀ j ∈ Finset.Icc (-(n:ℤ)) n, (j:ℝ) * hn n = ∑ i, c i * (l i ^ (-s) * sin (l i * hn n * j)) := by
    have hpos : ∀ j : ℕ, 1 ≤ j → j ≤ n → (j:ℝ) * hn n = ∑ i, c i * (l i ^ (-s) * sin (l i * hn n * j)) := by
      intro j j1 j2
      have h2 := k2 ⟨j - 1, by omega⟩
      have e : (((j - 1 : ℕ) : ℝ)) + 1 = j := by rw [Nat.cast_sub j1]; push_cast; ring
      unfold xn Av xn at h2
      simp only [e] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 3; ring
    intro j hj
    have hj' := Finset.mem_Icc.1 hj
    rcases lt_trichotomy j 0 with h2 | h2 | h2
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -j)
      have h3 := hpos m (by omega) (by omega)
      have e : (j:ℝ) = -(m:ℝ) := by have : j = -(m:ℤ) := by omega
                                    rw [this]; push_cast; ring
      rw [e, neg_mul, h3, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_neg, sin_neg]; ring
    · subst h2; simp
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h2.le
      have h3 := hpos m (by omega) (by omega)
      have e : (j:ℝ) = (m:ℝ) := by rw [hm]; simp
      rw [e]; exact h3
  let G : Fin r → ℝ → ℂ := fun i x => ((∑ j ∈ Finset.Icc (-(n:ℤ)) n,
      l i ^ (-s) * (sin (l i * hn n * j) * Hat.N (a * x / hn n - j)) : ℝ) : ℂ)
  have hG : ∀ i, InB s 1 (a ^ s) (G i) := fun i => by
    rcases (k1 i).1.eq_or_lt with h2 | h2
    · refine ((InB.zero 1).mono (rpow_nonneg ha.le _)).congr fun x _ => ?_
      simp only [G]; rw [← h2]; simp
    · exact InB_lam hs0 hs1 h h2 (k1 i).2
  have hsum := InB.sum (s := s) (κ := 1) (r := fun i => ‖((c i * a⁻¹ : ℝ) : ℂ)‖ * a ^ s)
    (V := fun i x => ((c i * a⁻¹ : ℝ) : ℂ) * G i x) Finset.univ fun i _ => (hG i).smul ((c i * a⁻¹ : ℝ) : ℂ)
  have hfin : InB s 1 (a ^ (s - 1) * ∑ i, |c i|) (pk 1) := by
    refine (hsum.mono (le_of_eq ?_)).congr fun x hx => ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ha), rpow_sub_one ha.ne']; ring
    · have h2 := Hat.spline_id (a * x / hn n) _ (far_node h hx)
      have h3 : ∑ i, (c i * a⁻¹) * ∑ j ∈ Finset.Icc (-(n:ℤ)) n,
          l i ^ (-s) * (sin (l i * hn n * j) * Hat.N (a * x / hn n - j)) = x := by
        have h4 : ∑ j ∈ Finset.Icc (-(n:ℤ)) n, ((j:ℝ) * hn n) * Hat.N (a * x / hn n - j) = a * x := by
          have : ∀ j : ℤ, ((j:ℝ) * hn n) * Hat.N (a * x / hn n - j) = hn n * ((j:ℝ) * Hat.N (a * x / hn n - j)) :=
            fun j => by ring
          simp only [this]; rw [← Finset.mul_sum, h2]; field_simp
        have h6 : ∑ j ∈ Finset.Icc (-(n:ℤ)) n, ((j:ℝ) * hn n) * Hat.N (a * x / hn n - j) =
            ∑ i, ∑ j ∈ Finset.Icc (-(n:ℤ)) n,
              c i * (l i ^ (-s) * sin (l i * hn n * j)) * Hat.N (a * x / hn n - j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j hj => by rw [hodd j hj, Finset.sum_mul]
        have h5 : ∑ i, (c i * a⁻¹) * ∑ j ∈ Finset.Icc (-(n:ℤ)) n,
            l i ^ (-s) * (sin (l i * hn n * j) * Hat.N (a * x / hn n - j)) =
            a⁻¹ * ∑ i, ∑ j ∈ Finset.Icc (-(n:ℤ)) n,
              c i * (l i ^ (-s) * sin (l i * hn n * j)) * Hat.N (a * x / hn n - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h5, ← h6, h4]; field_simp
      simp only [G, ← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum, h3]; unfold pk; simp
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  have hc0 : 0 ≤ a ^ (s - 1) * ∑ i, |c i| := mul_nonneg hap.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact beta_le (by linarith) (hfin.mono (by linarith))

/-- [Định lý 6.7, (jet:bracket)] -/
theorem jet_hat {n : ℕ} (h : 1 ≤ n) {D : Finset ℝ} (hD : (D : Set ℝ) ⊆ Set.Icc 0 (π / hn n))
    (h0 : (0:ℝ) ∈ D) (hT : π / hn n ∈ D) (hz : ∀ l, zt n l ∈ D) :
    Ln s n D / (1 + gapD D ^ 2 / 16 * √(2 * n) * (π / hn n) ^ s) ≤ Ln s n (Set.Icc 0 (π / hn n)) ∧
    Ln s n (Set.Icc 0 (π / hn n)) ≤ beta s 1 ∧
    beta s 1 ≤ (1 - hn n) ^ (s - 1) * Ln s n (Set.Icc 0 (π / hn n)) ∧
    (1 - hn n) ^ (s - 1) * Ln s n (Set.Icc 0 (π / hn n)) ≤ (1 - hn n) ^ (s - 1) * Ln s n D := by
  have hv := vt_nonneg s h D
  refine ⟨?_, lower_grid hs0 hs1 h, upper_grid hs0 hs1 h, ?_⟩
  · have := disc hs0 hs1 h h0 hT (fun d hd => (hD hd).1) hz
    exact (div_le_iff₀' (by unfold vt at hv; linarith)).2 this
  · refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (by linarith [hn_le h]) _)
    refine csInf_le_csInf (Reps.bdd _ _ _) (Reps.ne hs0.le h hz) ?_
    rintro _ ⟨r, c, l, k1, k2, k3⟩
    exact ⟨r, c, l, fun i => hD (k1 i), k2, k3⟩

/-- `⌈n^{1/4}⌉`. -/
noncomputable def kn (n : ℕ) : ℕ := ⌈(n:ℝ) ^ ((1:ℝ) / 4)⌉₊

/-- Lưới đều trên `[0,π/h]`, bước `2π/((n+1)⌈n^{1/4}⌉)`. -/
noncomputable def Dn (n : ℕ) : Finset ℝ :=
  (Finset.range (n * (n + 1) * kn n + 1)).image fun i : ℕ => (i:ℝ) * (2 * π / ((n + 1) * kn n))

omit hs hs0 hs1 in
theorem kn_pos {n : ℕ} (h : 1 ≤ n) : 0 < kn n :=
  Nat.ceil_pos.2 (rpow_pos_of_pos (by exact_mod_cast h) _)

omit hs hs0 hs1 in
theorem Dn_facts {n : ℕ} (h : 1 ≤ n) : (Dn n : Set ℝ) ⊆ Set.Icc 0 (π / hn n) ∧ (0:ℝ) ∈ Dn n ∧ π / hn n ∈ Dn n ∧
    (∀ l, zt n l ∈ Dn n) ∧ gapD (Dn n) ≤ 2 * π / ((n + 1) * kn n) := by
  have hk : (0:ℝ) < kn n := by exact_mod_cast kn_pos h
  have hn0 : (0:ℝ) < n := by exact_mod_cast h
  have hπ := pi_pos
  have e1 : π / hn n = 2 * π * n := by unfold hn; field_simp
  set δ := 2 * π / ((n + 1) * kn n) with hδ
  have hδ0 : 0 < δ := by positivity
  have e2 : ((n * (n + 1) * kn n : ℕ) : ℝ) * δ = 2 * π * n := by rw [hδ]; push_cast; field_simp
  have hmem : ∀ i : ℕ, i ≤ n * (n + 1) * kn n → (i:ℝ) * δ ∈ Dn n := fun i hi =>
    Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩
  refine ⟨?_, by simpa using hmem 0 (Nat.zero_le _), by rw [e1, ← e2]; exact hmem _ le_rfl, fun l => ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    have h1 : (i:ℝ) ≤ (n * (n + 1) * kn n : ℕ) := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact ⟨by positivity, by rw [e1, ← e2]; exact mul_le_mul_of_nonneg_right h1 hδ0.le⟩
  · have h1 : ((l:ℕ) + 1) ≤ n := l.2
    have : zt n l = (((n * ((l:ℕ) + 1) * kn n : ℕ)) : ℝ) * δ := by
      unfold zt hn; rw [hδ]; push_cast; field_simp
    rw [this]
    exact hmem _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  · refine Real.sSup_le ?_ hδ0.le
    rintro _ ⟨a, ha, b, hb, hab, hc, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
    have hij : i < j := by exact_mod_cast lt_of_mul_lt_mul_right hab hδ0.le
    have hj1 : j ≤ i + 1 := by
      by_contra h2
      push Not at h2
      refine hc (((i + 1 : ℕ) : ℝ) * δ) (hmem _ ?_) ⟨?_, ?_⟩
      · have := Finset.mem_range.1 hj; omega
      · exact mul_lt_mul_of_pos_right (by push_cast; linarith) hδ0
      · exact mul_lt_mul_of_pos_right (by exact_mod_cast h2) hδ0
    have h3 : (j:ℝ) ≤ i + 1 := by exact_mod_cast hj1
    nlinarith

/-- [Định lý 6.7, phần cuối] -/
theorem jet_hat_width : ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
    gapD (Dn n) ^ 2 / 16 * √(2 * n) * (π / hn n) ^ s ≤ C * (n:ℝ) ^ (s - 2) ∧
    (1 - hn n) ^ (s - 1) * Ln s n (Dn n) -
      Ln s n (Dn n) / (1 + gapD (Dn n) ^ 2 / 16 * √(2 * n) * (π / hn n) ^ s) ≤ C / n := by
  have hπ := pi_pos
  set C0 := π ^ 2 * √2 / 4 * (2 * π) ^ s
  have hC0 : 0 < C0 := by positivity
  set β0 := beta s 1
  have hβ : 0 ≤ β0 := beta_nonneg 1
  refine ⟨C0 + (1 + C0) * β0 * (1 + C0), by positivity, fun n h => ?_⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := Dn_facts h
  have hn0 : (0:ℝ) < n := by exact_mod_cast h
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h
  have hv0 := vt_nonneg s h (Dn n)
  have h0 := hn_pos h
  have hq : 0 < (n:ℝ) ^ (s - 2) := rpow_pos_of_pos hn0 _
  have hv : vt s n (Dn n) ≤ C0 * (n:ℝ) ^ (s - 2) := by
    refine le_trans ?_ (S6Hat.theta_bound h (k := kn n) (Nat.le_ceil _) hs0.le)
    unfold vt
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (gap_nonneg _) d5 2) (by norm_num)) (sqrt_nonneg _)) (rpow_nonneg (by positivity) _)
  have hq1 : (n:ℝ) ^ (s - 2) ≤ 1 / n := by
    rw [one_div, ← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hq2 : 1 / (n:ℝ) ≤ 1 := (div_le_one hn0).2 hn1
  obtain ⟨b1, b2, _, _⟩ := jet_hat hs0 hs1 h d1 d2 d3 d4
  show vt s n (Dn n) ≤ _ ∧ _ - _ / (1 + vt s n (Dn n)) ≤ _
  replace b1 : Ln s n (Dn n) / (1 + vt s n (Dn n)) ≤ _ := b1
  set ϑ := vt s n (Dn n)
  set L := Ln s n (Dn n)
  have hL : 0 ≤ L := Ln_nonneg _ _ _
  have hϑ1 : ϑ ≤ C0 * (1 / n) := hv.trans (mul_le_mul_of_nonneg_left hq1 hC0.le)
  have hϑ2 : ϑ ≤ C0 := hϑ1.trans (mul_le_of_le_one_right hC0.le hq2)
  have hLb : L ≤ (1 + C0) * β0 := by
    have h1 := (div_le_iff₀' (by linarith : 0 < 1 + ϑ)).1 (b1.trans b2)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hβ)
  have hP : 0 ≤ (1 + C0) * β0 * (1 + C0) := by positivity
  refine ⟨hv.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le), ?_⟩
  have hc := S6Hat.one_sub_h_pow h0.le (hn_le h) hs0.le hs1.le
  have h2h : 2 * hn n = 1 / n := by unfold hn; field_simp
  rw [h2h] at hc
  have h3 : 1 - ϑ ≤ 1 / (1 + ϑ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  calc _ = L * ((1 - hn n) ^ (s - 1) - 1 / (1 + ϑ)) := by ring
    _ ≤ L * ((1 + C0) * (1 / n)) := mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ (1 + C0) * β0 * ((1 + C0) * (1 / n)) := mul_le_mul_of_nonneg_right hLb (by positivity)
    _ = ((1 + C0) * β0 * (1 + C0)) / n := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn0.le

end

end AS

#print axioms AS.jet_hat
#print axioms AS.jet_hat_width
