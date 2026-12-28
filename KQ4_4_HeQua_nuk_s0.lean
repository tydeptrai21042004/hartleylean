import KQ4_3_DinhLy_poly
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# S4 — Các đại lượng `a_k` của Định lý `poly:thm` và Hệ quả về ngưỡng `s_0`

`avg k f c = 𝔼 f(c + S_k)`, với `S_k = ε_1 + ⋯ + ε_k`, các `ε_i = ±1` độc lập, đều
(định nghĩa đệ quy; `avg_eq_sum` chứng minh đó đúng là trung bình trên `{±1}^k`).
`a s k = 2^{⌊k/2⌋ - ks} 𝔼 w_s(S_k)` đúng như (poly:M) (`a_eq_rpow`).

Kết quả:
* `a_odd_lt`  : `a_{2j+1} < a_{2j}` (`j ≥ 1`) — Bước 3 của `poly:thm`;
* `a2_le`     : `a_2 ≤ 2^{1-s}`;
* `Fj_two`    : `a_4 / 2^{1-s} = (3 + 4·3^s + 5^s)/(4·8^s)`;
* `a_jensen`  : `a_{2j} ≤ 2^{(1-2s)j}(1+√(2j))^s` (Jensen + `𝔼|S| ≤ √(𝔼 S²)`);
* `a_bounds`  : `2^{⌊k/2⌋-ks} ≤ a_k ≤ 2^{⌊k/2⌋-ks}(1+k)^s` (các bất đẳng thức cho giới hạn);
* `Fj_anti`   : `a_{2j}/2^{1-s}` giảm nghiêm theo `s` (`j ≥ 2`);
* `s0_iff`    : `a_{2j} ≤ 2^{1-s}` với mọi `j ≥ 2`  ⟺  `s ≥ s_0`,
  trong đó `s_0` là nghiệm của `3 + 4·3^s + 5^s = 4·8^s`.
-/

open Finset Real

namespace S4.Walk

/-- `F_j(s) = a_{2j}(s) / 2^{1-s}`. -/
noncomputable def Fj (s : ℝ) (j : ℕ) : ℝ := a s (2 * j) / (2:ℝ) ^ (1 - s)

/-- `F(s) = (3 + 4·3^s + 5^s)/(4·8^s)`. -/
noncomputable def Fs (s : ℝ) : ℝ := (3 + 4 * 3 ^ s + 5 ^ s) / (4 * 8 ^ s)

lemma eight_rpow (s : ℝ) : (8:ℝ) ^ s = ((2:ℝ) ^ s) ^ 3 := by
  rw [show (8:ℝ) = 2 * 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
    Real.mul_rpow (by norm_num) (by norm_num)]; ring

/-- [Hệ quả của poly:thm]  `a_4/2^{1-s} = (3 + 4·3^s + 5^s)/(4·8^s)`. -/
theorem Fj_two (s : ℝ) : Fj s 2 = Fs s := by
  have hT : 0 < (2:ℝ) ^ s := by positivity
  unfold Fj Fs a
  rw [avg4, two_rpow_one_sub, eight_rpow]
  norm_num
  field_simp
  ring

/-- `F` giảm nghiêm. -/
theorem Fs_anti {s t : ℝ} (h : s < t) : Fs t < Fs s := by
  have e : ∀ x : ℝ, Fs x = 3 / 4 * (1 / 8) ^ x + (3 / 8) ^ x + 1 / 4 * (5 / 8) ^ x := by
    intro x
    unfold Fs
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
    have : (0:ℝ) < 8 ^ x := by positivity
    field_simp
  rw [e, e]
  have h1 : ((1:ℝ) / 8) ^ t < (1 / 8) ^ s := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h
  have h2 : ((3:ℝ) / 8) ^ t < (3 / 8) ^ s := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h
  have h3 : ((5:ℝ) / 8) ^ t < (5 / 8) ^ s := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h
  linarith

/-! ## Jensen và các cận cho giới hạn -/

/-- `𝔼 w_s(S_k) ≤ (1+√k)^s` (`0 ≤ s ≤ 1`): Jensen và `𝔼|S_k| ≤ √(𝔼 S_k^2) = √k`. -/
theorem avg_ws_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    avg k (ws s) 0 ≤ (1 + Real.sqrt k) ^ s := by
  have h1 := avg_jensen (Real.concaveOn_rpow hs0 hs1) (f := fun n : ℤ => 1 + |(n:ℝ)|)
    (fun n => by positivity) k 0
  have e2 : avg k (fun n : ℤ => 1 + |(n:ℝ)|) 0 = 1 + avg k (fun n : ℤ => |(n:ℝ)|) 0 := by
    rw [avg_add (fun _ => (1:ℝ)) (fun n : ℤ => |(n:ℝ)|), avg_const]
  have h2 := avg_sq_jensen (fun n : ℤ => |(n:ℝ)|) k 0
  have e3 : avg k (fun n : ℤ => |(n:ℝ)| ^ 2) 0 = k := by
    simp_rw [sq_abs]; rw [avg_sq]; simp
  have h3 : avg k (fun n : ℤ => |(n:ℝ)|) 0 ≤ Real.sqrt k :=
    (le_abs_self _).trans (Real.abs_le_sqrt (h2.trans (le_of_eq e3)))
  have h0 : 0 ≤ avg k (fun n : ℤ => |(n:ℝ)|) 0 := avg_nonneg (fun n => abs_nonneg _) k 0
  calc avg k (ws s) 0 ≤ (avg k (fun n : ℤ => 1 + |(n:ℝ)|) 0) ^ s := h1
    _ = (1 + avg k (fun n : ℤ => |(n:ℝ)|) 0) ^ s := by rw [e2]
    _ ≤ (1 + Real.sqrt k) ^ s := Real.rpow_le_rpow (by linarith) (by linarith) hs0

/-- [Hệ quả của poly:thm, cận Jensen]  `a_{2j} ≤ 2^{(1-2s)j}(1+√(2j))^s`. -/
theorem a_jensen {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (j : ℕ) :
    a s (2 * j) ≤ (2:ℝ) ^ j / ((2:ℝ) ^ s) ^ (2 * j) * (1 + Real.sqrt ((2 * j : ℕ) : ℝ)) ^ s ∧
    (2:ℝ) ^ j / ((2:ℝ) ^ s) ^ (2 * j) = (2:ℝ) ^ ((1 - 2 * s) * j) := by
  constructor
  · unfold a
    rw [show (2 * j) / 2 = j by omega]
    exact mul_le_mul_of_nonneg_left (avg_ws_le hs0 hs1 _) (by positivity)
  · rw [Real.rpow_mul (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one,
      ← Real.rpow_natCast, Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [show (2:ℝ) * s * j = s * (2 * j) by ring]

/-- [Hệ quả của poly:thm, các bất đẳng thức cho giới hạn `ν_k^{1/k}`]
`1 ≤ 𝔼 w_s(S_k) ≤ (1+k)^s`, do đó `2^{⌊k/2⌋-ks} ≤ a_k ≤ 2^{⌊k/2⌋-ks}(1+k)^s`. -/
theorem a_bounds {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    (1 ≤ avg k (ws s) 0 ∧ avg k (ws s) 0 ≤ (1 + k) ^ s) ∧
    ((2:ℝ) ^ (k / 2) / ((2:ℝ) ^ s) ^ k ≤ a s k ∧
      a s k ≤ (2:ℝ) ^ (k / 2) / ((2:ℝ) ^ s) ^ k * (1 + k) ^ s) := by
  have hlo : 1 ≤ avg k (ws s) 0 := by
    have := avg_mono (f := fun _ => (1:ℝ)) (g := ws s) k 0 (fun n _ _ => ws_ge_one hs n)
    rwa [avg_const] at this
  have hhi : avg k (ws s) 0 ≤ (1 + k) ^ s := by
    have := avg_mono (f := ws s) (g := fun _ => ((1:ℝ) + k) ^ s) k 0 (fun n h1 h2 => by
      unfold ws
      apply Real.rpow_le_rpow (by positivity) _ hs
      have : |n| ≤ (k:ℤ) := abs_le.2 ⟨by omega, by omega⟩
      have : |(n:ℝ)| ≤ (k:ℝ) := by rw [← Int.cast_abs]; exact_mod_cast this
      linarith)
    rwa [avg_const] at this
  have hP : 0 ≤ (2:ℝ) ^ (k / 2) / ((2:ℝ) ^ s) ^ k := by positivity
  refine ⟨⟨hlo, hhi⟩, ?_, ?_⟩
  · unfold a; nlinarith [mul_le_mul_of_nonneg_left hlo hP]
  · unfold a; exact mul_le_mul_of_nonneg_left hhi hP

/-! ## Tính đơn điệu theo `s` -/

/-- `h_j^s(n) = ((1+|n|)/2^{2j-1})^s`. -/
noncomputable def hj (j : ℕ) (s : ℝ) (n : ℤ) : ℝ := ((1 + |(n:ℝ)|) / (2:ℝ) ^ (2 * j - 1)) ^ s

/-- `a_{2j}/2^{1-s} = 2^{j-1} 𝔼((1+|S_{2j}|)/2^{2j-1})^s`. -/
theorem Fj_eq (s : ℝ) (j : ℕ) (hj1 : 1 ≤ j) : Fj s j = 2 ^ (j - 1) * avg (2 * j) (hj j s) 0 := by
  have hT : 0 < (2:ℝ) ^ s := by positivity
  have e : ∀ n : ℤ, hj j s n = 1 / ((2:ℝ) ^ s) ^ (2 * j - 1) * ws s n := by
    intro n
    unfold hj ws
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    ring
  have : avg (2 * j) (hj j s) 0 = 1 / ((2:ℝ) ^ s) ^ (2 * j - 1) * avg (2 * j) (ws s) 0 := by
    rw [← avg_smul]; congr 1; funext n; exact e n
  rw [this]
  unfold Fj a
  rw [two_rpow_one_sub, show (2 * j) / 2 = j by omega]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [show i + 1 - 1 = i by omega, show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
    show 2 * (i + 1) = (2 * i + 1) + 1 by omega, pow_succ, pow_succ]
  field_simp

lemma key_nat (n : ℕ) : 5 + 2 * n < 2 ^ (2 * n + 3) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (2 * (k + 1) + 3) = 4 * 2 ^ (2 * k + 3) := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, Nat.pow_add]
      omega
    rw [h]; omega

/-- `1 + 2j < 2^{2j-1}` với `j ≥ 2`. -/
lemma key_real (j : ℕ) (hj : 2 ≤ j) : (1 + 2 * j : ℝ) < (2:ℝ) ^ (2 * j - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  have := key_nat n
  rw [show 2 * (n + 2) - 1 = 2 * n + 3 by omega]
  have h : (1 + 2 * (n + 2) : ℕ) < 2 ^ (2 * n + 3) := by omega
  exact_mod_cast h

/-- [Hệ quả của poly:thm]  Với `j ≥ 2`, `s ↦ a_{2j}/2^{1-s}` giảm nghiêm
(vì `1 + |S_{2j}| < 2^{2j-1}`). -/
theorem Fj_anti (j : ℕ) (hj2 : 2 ≤ j) {s t : ℝ} (hst : s < t) : Fj t j < Fj s j := by
  rw [Fj_eq t j (by omega), Fj_eq s j (by omega)]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hK := key_real j hj2
  have base : ∀ n : ℤ, -((2 * j : ℕ) : ℤ) ≤ n → n ≤ ((2 * j : ℕ) : ℤ) →
      hj j t n < hj j s n := by
    intro n h1 h2
    unfold hj
    have hn : |(n:ℝ)| ≤ 2 * j := by
      have : |n| ≤ ((2 * j : ℕ) : ℤ) := abs_le.2 ⟨h1, h2⟩
      have : |(n:ℝ)| ≤ ((2 * j : ℕ) : ℝ) := by rw [← Int.cast_abs]; exact_mod_cast this
      push_cast at this; linarith
    have hD : (0:ℝ) < (2:ℝ) ^ (2 * j - 1) := by positivity
    apply Real.rpow_lt_rpow_of_exponent_gt (by positivity) _ hst
    rw [div_lt_one hD]; linarith
  apply avg_strict
  · intro n h1 h2; exact (base n (by omega) (by omega)).le
  · exact base _ (by omega) (by omega)

/-! ## Các bổ đề lũy thừa hữu tỉ -/

lemma rpow_le_of {β u e : ℝ} {p q : ℕ} (hq : 0 < q) (he : e * q = p) (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (h : β ^ p ≤ u ^ q) : β ^ e ≤ u := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have e1 : β ^ e = (β ^ p) ^ ((1:ℝ) / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]; congr 1; rw [← he]; field_simp
  have e2 : (u ^ q) ^ ((1:ℝ) / q) = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, mul_one_div_cancel hq', Real.rpow_one]
  rw [e1, ← e2]
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

lemma rpow_lt_of {β u e : ℝ} {p q : ℕ} (hq : 0 < q) (he : e * q = p) (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (h : β ^ p < u ^ q) : β ^ e < u := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have e1 : β ^ e = (β ^ p) ^ ((1:ℝ) / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]; congr 1; rw [← he]; field_simp
  have e2 : (u ^ q) ^ ((1:ℝ) / q) = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, mul_one_div_cancel hq', Real.rpow_one]
  rw [e1, ← e2]
  exact Real.rpow_lt_rpow (by positivity) h (by positivity)

lemma le_rpow_of {β l e : ℝ} {p q : ℕ} (hq : 0 < q) (he : e * q = p) (hβ : 0 ≤ β) (hl : 0 ≤ l)
    (h : l ^ q ≤ β ^ p) : l ≤ β ^ e := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have e1 : β ^ e = (β ^ p) ^ ((1:ℝ) / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]; congr 1; rw [← he]; field_simp
  have e2 : (l ^ q) ^ ((1:ℝ) / q) = l := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl, mul_one_div_cancel hq', Real.rpow_one]
  rw [e1, ← e2]
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

/-- `F(9/16) > 1`, nên `s_0 > 9/16`. -/
theorem Fs_916 : 1 < Fs (9 / 16) := by
  have h3 : (92757 / 50000 : ℝ) ≤ (3:ℝ) ^ ((9:ℝ) / 16) :=
    le_rpow_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : (61817 / 25000 : ℝ) ≤ (5:ℝ) ^ ((9:ℝ) / 16) :=
    le_rpow_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : (8:ℝ) ^ ((9:ℝ) / 16) ≤ 3221 / 1000 :=
    rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8' : 0 < (8:ℝ) ^ ((9:ℝ) / 16) := by positivity
  unfold Fs
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- [Hệ quả của poly:thm]  `a_4/2^{1-s} > 1` tại `s = 1/2`. -/
theorem Fs_half : 1 < Fs (1 / 2) := by
  have h3 : (43301 / 25000 : ℝ) ≤ (3:ℝ) ^ ((1:ℝ) / 2) :=
    le_rpow_of (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : (44721 / 20000 : ℝ) ≤ (5:ℝ) ^ ((1:ℝ) / 2) :=
    le_rpow_of (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : (8:ℝ) ^ ((1:ℝ) / 2) ≤ 70711 / 25000 :=
    rpow_le_of (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8' : 0 < (8:ℝ) ^ ((1:ℝ) / 2) := by positivity
  unfold Fs
  rw [lt_div_iff₀ (by positivity)]
  linarith


/-! ## Phần đuôi `j ≥ 7` -/

/-- `(1+√(2j))^9 < 2^{2j+7}` với mọi `j ≥ 7`. -/
theorem sqrt_bound (j : ℕ) (hj : 7 ≤ j) :
    (1 + Real.sqrt ((2 * j : ℕ) : ℝ)) ^ 9 < (2:ℝ) ^ (2 * j + 7) := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h14 : Real.sqrt ((2 * 7 : ℕ) : ℝ) ≤ 37417 / 10000 := by
      rw [show ((2 * 7 : ℕ) : ℝ) = 14 by norm_num]
      calc Real.sqrt 14 ≤ Real.sqrt ((37417 / 10000) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 37417 / 10000 := Real.sqrt_sq (by norm_num)
    calc (1 + Real.sqrt ((2 * 7 : ℕ) : ℝ)) ^ 9 ≤ (1 + 37417 / 10000) ^ 9 := by gcongr
      _ < (2:ℝ) ^ (2 * 7 + 7) := by norm_num
  | succ j hj ih =>
    have hx0 := Real.sqrt_nonneg ((2 * j : ℕ) : ℝ)
    have hy0 := Real.sqrt_nonneg ((2 * (j + 1) : ℕ) : ℝ)
    have hx2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (2 * j))
    have hy2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (2 * (j + 1)))
    set x := Real.sqrt ((2 * j : ℕ) : ℝ)
    set y := Real.sqrt ((2 * (j + 1) : ℕ) : ℝ)
    have hj' : (7:ℝ) ≤ j := by exact_mod_cast hj
    push_cast at hx2 hy2
    have hx14 : 14 ≤ x ^ 2 := by rw [hx2]; linarith
    have hyx : y ≤ x + 27 / 100 := by
      by_contra h
      push Not at h
      have h1 : (x + 27 / 100) ^ 2 < y ^ 2 := by nlinarith
      have h2 : x < 357 / 100 := by nlinarith
      nlinarith
    have hx1 : 1 ≤ x := by nlinarith
    have h13 : 1 + y ≤ 15 / 13 * (1 + x) := by linarith
    calc (1 + y) ^ 9 ≤ (15 / 13 * (1 + x)) ^ 9 := by gcongr
      _ = (15 / 13) ^ 9 * (1 + x) ^ 9 := by rw [mul_pow]
      _ < 4 * (2:ℝ) ^ (2 * j + 7) := by
          have : (0:ℝ) < (1 + x) ^ 9 := by positivity
          nlinarith [ih, (by norm_num : ((15:ℝ) / 13) ^ 9 < 4)]
      _ = (2:ℝ) ^ (2 * (j + 1) + 7) := by
          rw [show 2 * (j + 1) + 7 = (2 * j + 7) + 2 by omega, pow_add]; ring

/-- [Hệ quả của poly:thm, phần `j ≥ 7`]  Nếu `9/16 ≤ s ≤ 1` và `j ≥ 7` thì
`a_{2j} < 2^{1-s}` (cận Jensen `2^{(1-2s)j}(1+√(2j))^s` nhỏ hơn `2^{1-s}`). -/
theorem a_lt_ge7 {s : ℝ} (hs : 9 / 16 ≤ s) (hs1 : s ≤ 1) (j : ℕ) (hj : 7 ≤ j) :
    a s (2 * j) < (2:ℝ) ^ (1 - s) := by
  have hT : 0 < (2:ℝ) ^ s := by positivity
  have h1 := (a_jensen (by linarith) hs1 j).1
  set x := Real.sqrt ((2 * j : ℕ) : ℝ) with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 2 * j := by rw [hxdef, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have hj' : (7:ℝ) ≤ j := by exact_mod_cast hj
  have hxle : x ≤ 2 * j := by nlinarith
  have hK := key_real j (by omega)
  have hD : (0:ℝ) < (2:ℝ) ^ (2 * j - 1) := by positivity
  set β := (1 + x) / (2:ℝ) ^ (2 * j - 1) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one hD]; linarith
  have hpow : β ^ s ≤ β ^ ((9:ℝ) / 16) := Real.rpow_le_rpow_of_exponent_ge hβ0 hβ1 hs
  have hlt : β ^ ((9:ℝ) / 16) < 1 / (2:ℝ) ^ (j - 1) := by
    apply rpow_lt_of (p := 9) (q := 16) (by norm_num) (by norm_num) hβ0.le (by positivity)
    rw [hβ, div_pow, one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_mul, ← pow_mul, show (2 * j - 1) * 9 = (2 * j + 7) + (j - 1) * 16 by omega, pow_add]
    exact mul_lt_mul_of_pos_right (sqrt_bound j hj) (by positivity)
  have hβs : β ^ s = (1 + x) ^ s / ((2:ℝ) ^ s) ^ (2 * j - 1) := by
    rw [hβ, Real.div_rpow (by positivity) hD.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hid : (2:ℝ) ^ j / ((2:ℝ) ^ s) ^ (2 * j) * (1 + x) ^ s =
      (2:ℝ) ^ (1 - s) * ((2:ℝ) ^ (j - 1) * β ^ s) := by
    rw [hβs, two_rpow_one_sub]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [show i + 1 - 1 = i by omega, show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
      show 2 * (i + 1) = (2 * i + 1) + 1 by omega, pow_succ, pow_succ]
    field_simp
  have hP : 0 < (2:ℝ) ^ (1 - s) := by positivity
  have hJ : 0 < (2:ℝ) ^ (j - 1) := by positivity
  calc a s (2 * j) ≤ (2:ℝ) ^ (1 - s) * ((2:ℝ) ^ (j - 1) * β ^ s) := h1.trans (le_of_eq hid)
    _ ≤ (2:ℝ) ^ (1 - s) * ((2:ℝ) ^ (j - 1) * β ^ ((9:ℝ) / 16)) := by gcongr
    _ < (2:ℝ) ^ (1 - s) * ((2:ℝ) ^ (j - 1) * (1 / (2:ℝ) ^ (j - 1))) := by gcongr
    _ = (2:ℝ) ^ (1 - s) := by field_simp

/-! ## Kiểm tra số `3 ≤ j ≤ 6` tại `s = 9/16` -/

/-- [Hệ quả của poly:thm, kiểm tra số]  `F_3(9/16) < 1`, tức `a_{6}(9/16) < 2^{1-9/16}`. -/
theorem Fj_916_3 : Fj (9 / 16) 3 < 1 := by
  rw [Fj_eq (9 / 16) 3 (by norm_num), avg_binom]
  have c0 : Nat.choose 6 0 = 1 := by decide
  have c1 : Nat.choose 6 1 = 6 := by decide
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c3 : Nat.choose 6 3 = 20 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  have c5 : Nat.choose 6 5 = 6 := by decide
  have c6 : Nat.choose 6 6 = 1 := by decide
  have b0p : hj 3 (9 / 16) 0 ≤ 1423487 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((0 : ℤ) : ℝ)|) / 2 ^ (2 * 3 - 1) = 1 / 32 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2p : hj 3 (9 / 16) 2 ≤ 2640791 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((2 : ℤ) : ℝ)|) / 2 ^ (2 * 3 - 1) = 3 / 32 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2m : hj 3 (9 / 16) (-2) ≤ 2640791 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-2) : ℤ) : ℝ)|) / 2 ^ (2 * 3 - 1) = 3 / 32 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4p : hj 3 (9 / 16) 4 ≤ 439981 / 1250000 := by
    unfold hj
    rw [show ((1:ℝ) + |((4 : ℤ) : ℝ)|) / 2 ^ (2 * 3 - 1) = 5 / 32 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4m : hj 3 (9 / 16) (-4) ≤ 439981 / 1250000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-4) : ℤ) : ℝ)|) / 2 ^ (2 * 3 - 1) = 5 / 32 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6p : hj 3 (9 / 16) 6 ≤ 17013 / 40000 := by
    unfold hj
    rw [show ((1:ℝ) + |((6 : ℤ) : ℝ)|) / 2 ^ (2 * 3 - 1) = 7 / 32 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6m : hj 3 (9 / 16) (-6) ≤ 17013 / 40000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-6) : ℤ) : ℝ)|) / 2 ^ (2 * 3 - 1) = 7 / 32 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_add, Nat.reduceMul]
  norm_num
  linarith [b0p, b2p, b2m, b4p, b4m, b6p, b6m]

/-- [Hệ quả của poly:thm, kiểm tra số]  `F_4(9/16) < 1`, tức `a_{8}(9/16) < 2^{1-9/16}`. -/
theorem Fj_916_4 : Fj (9 / 16) 4 < 1 := by
  rw [Fj_eq (9 / 16) 4 (by norm_num), avg_binom]
  have c0 : Nat.choose 8 0 = 1 := by decide
  have c1 : Nat.choose 8 1 = 8 := by decide
  have c2 : Nat.choose 8 2 = 28 := by decide
  have c3 : Nat.choose 8 3 = 56 := by decide
  have c4 : Nat.choose 8 4 = 70 := by decide
  have c5 : Nat.choose 8 5 = 56 := by decide
  have c6 : Nat.choose 8 6 = 28 := by decide
  have c7 : Nat.choose 8 7 = 8 := by decide
  have c8 : Nat.choose 8 8 = 1 := by decide
  have b0p : hj 4 (9 / 16) 0 ≤ 652673 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((0 : ℤ) : ℝ)|) / 2 ^ (2 * 4 - 1) = 1 / 128 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2p : hj 4 (9 / 16) 2 ≤ 1210809 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((2 : ℤ) : ℝ)|) / 2 ^ (2 * 4 - 1) = 3 / 128 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2m : hj 4 (9 / 16) (-2) ≤ 1210809 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-2) : ℤ) : ℝ)|) / 2 ^ (2 * 4 - 1) = 3 / 128 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4p : hj 4 (9 / 16) 4 ≤ 806929 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((4 : ℤ) : ℝ)|) / 2 ^ (2 * 4 - 1) = 5 / 128 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4m : hj 4 (9 / 16) (-4) ≤ 806929 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-4) : ℤ) : ℝ)|) / 2 ^ (2 * 4 - 1) = 5 / 128 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6p : hj 4 (9 / 16) 6 ≤ 15601 / 80000 := by
    unfold hj
    rw [show ((1:ℝ) + |((6 : ℤ) : ℝ)|) / 2 ^ (2 * 4 - 1) = 7 / 128 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6m : hj 4 (9 / 16) (-6) ≤ 15601 / 80000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-6) : ℤ) : ℝ)|) / 2 ^ (2 * 4 - 1) = 7 / 128 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8p : hj 4 (9 / 16) 8 ≤ 14039 / 62500 := by
    unfold hj
    rw [show ((1:ℝ) + |((8 : ℤ) : ℝ)|) / 2 ^ (2 * 4 - 1) = 9 / 128 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8m : hj 4 (9 / 16) (-8) ≤ 14039 / 62500 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-8) : ℤ) : ℝ)|) / 2 ^ (2 * 4 - 1) = 9 / 128 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_add, Nat.reduceMul]
  norm_num
  linarith [b0p, b2p, b2m, b4p, b4m, b6p, b6m, b8p, b8m]

/-- [Hệ quả của poly:thm, kiểm tra số]  `F_5(9/16) < 1`, tức `a_{10}(9/16) < 2^{1-9/16}`. -/
theorem Fj_916_5 : Fj (9 / 16) 5 < 1 := by
  rw [Fj_eq (9 / 16) 5 (by norm_num), avg_binom]
  have c0 : Nat.choose 10 0 = 1 := by decide
  have c1 : Nat.choose 10 1 = 10 := by decide
  have c2 : Nat.choose 10 2 = 45 := by decide
  have c3 : Nat.choose 10 3 = 120 := by decide
  have c4 : Nat.choose 10 4 = 210 := by decide
  have c5 : Nat.choose 10 5 = 252 := by decide
  have c6 : Nat.choose 10 6 = 210 := by decide
  have c7 : Nat.choose 10 7 = 120 := by decide
  have c8 : Nat.choose 10 8 = 45 := by decide
  have c9 : Nat.choose 10 9 = 10 := by decide
  have c10 : Nat.choose 10 10 = 1 := by decide
  have b0p : hj 5 (9 / 16) 0 ≤ 299253 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((0 : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 1 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2p : hj 5 (9 / 16) 2 ≤ 555159 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((2 : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 3 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2m : hj 5 (9 / 16) (-2) ≤ 555159 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-2) : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 3 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4p : hj 5 (9 / 16) 4 ≤ 369979 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((4 : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 5 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4m : hj 5 (9 / 16) (-4) ≤ 369979 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-4) : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 5 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6p : hj 5 (9 / 16) 6 ≤ 894137 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((6 : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 7 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6m : hj 5 (9 / 16) (-6) ≤ 894137 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-6) : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 7 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8p : hj 5 (9 / 16) 8 ≤ 514953 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((8 : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 9 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8m : hj 5 (9 / 16) (-8) ≤ 514953 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-8) : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 9 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10p : hj 5 (9 / 16) 10 ≤ 576487 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((10 : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 11 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10m : hj 5 (9 / 16) (-10) ≤ 576487 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-10) : ℤ) : ℝ)|) / 2 ^ (2 * 5 - 1) = 11 / 512 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_add, Nat.reduceMul]
  norm_num
  linarith [b0p, b2p, b2m, b4p, b4m, b6p, b6m, b8p, b8m, b10p, b10m]

/-- [Hệ quả của poly:thm, kiểm tra số]  `F_6(9/16) < 1`, tức `a_{12}(9/16) < 2^{1-9/16}`. -/
theorem Fj_916_6 : Fj (9 / 16) 6 < 1 := by
  rw [Fj_eq (9 / 16) 6 (by norm_num), avg_binom]
  have c0 : Nat.choose 12 0 = 1 := by decide
  have c1 : Nat.choose 12 1 = 12 := by decide
  have c2 : Nat.choose 12 2 = 66 := by decide
  have c3 : Nat.choose 12 3 = 220 := by decide
  have c4 : Nat.choose 12 4 = 495 := by decide
  have c5 : Nat.choose 12 5 = 792 := by decide
  have c6 : Nat.choose 12 6 = 924 := by decide
  have c7 : Nat.choose 12 7 = 792 := by decide
  have c8 : Nat.choose 12 8 = 495 := by decide
  have c9 : Nat.choose 12 9 = 220 := by decide
  have c10 : Nat.choose 12 10 = 66 := by decide
  have c11 : Nat.choose 12 11 = 12 := by decide
  have c12 : Nat.choose 12 12 = 1 := by decide
  have b0p : hj 6 (9 / 16) 0 ≤ 137209 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((0 : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 1 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2p : hj 6 (9 / 16) 2 ≤ 127271 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((2 : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 3 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2m : hj 6 (9 / 16) (-2) ≤ 127271 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-2) : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 3 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4p : hj 6 (9 / 16) 4 ≤ 339273 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((4 : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 5 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4m : hj 6 (9 / 16) (-4) ≤ 339273 / 10000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-4) : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 5 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6p : hj 6 (9 / 16) 6 ≤ 102491 / 2500000 := by
    unfold hj
    rw [show ((1:ℝ) + |((6 : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 7 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6m : hj 6 (9 / 16) (-6) ≤ 102491 / 2500000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-6) : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 7 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8p : hj 6 (9 / 16) 8 ≤ 94443 / 2000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((8 : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 9 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8m : hj 6 (9 / 16) (-8) ≤ 94443 / 2000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-8) : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 9 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10p : hj 6 (9 / 16) 10 ≤ 264321 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((10 : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 11 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10m : hj 6 (9 / 16) (-10) ≤ 264321 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-10) : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 11 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12p : hj 6 (9 / 16) 12 ≤ 290363 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |((12 : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 13 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12m : hj 6 (9 / 16) (-12) ≤ 290363 / 5000000 := by
    unfold hj
    rw [show ((1:ℝ) + |(((-12) : ℤ) : ℝ)|) / 2 ^ (2 * 6 - 1) = 13 / 2048 by norm_num]
    exact rpow_le_of (p := 9) (q := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_add, Nat.reduceMul]
  norm_num
  linarith [b0p, b2p, b2m, b4p, b4m, b6p, b6m, b8p, b8m, b10p, b10m, b12p, b12m]

/-- [Hệ quả của poly:thm, khẳng định về `s_0`]  Với `0 < s < 1` và `r` là nghiệm của
`3 + 4·3^r + 5^r = 4·8^r` (tức `F(r) = 1`):
`a_{2j} ≤ 2^{1-s}` với mọi `j ≥ 2`  ⟺  `r ≤ s`.
Kết hợp với (poly:nu) (`ν_k = max({2^{1-s}} ∪ {a_{2j} : 2 ≤ j ≤ ⌊k/2⌋})`), đây chính là
khẳng định "`ν_k = 2^{1-s}` với mọi `k ≥ 2` khi và chỉ khi `s ≥ s_0`". -/
theorem s0_iff {s r : ℝ} (hs : 0 < s) (hs1 : s < 1) (hr : Fs r = 1) :
    (∀ j : ℕ, 2 ≤ j → a s (2 * j) ≤ (2:ℝ) ^ (1 - s)) ↔ r ≤ s := by
  have hP : ∀ t : ℝ, 0 < (2:ℝ) ^ (1 - t) := fun t => by positivity
  have hFj : ∀ j, a s (2 * j) = Fj s j * (2:ℝ) ^ (1 - s) := by
    intro j; unfold Fj; field_simp
  have hr916 : 9 / 16 < r := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with h' | h'
    · rw [h'] at hr; linarith [Fs_916]
    · have := Fs_anti h'; linarith [Fs_916]
  constructor
  · intro H
    by_contra h
    push Not at h
    have h1 := Fs_anti h
    have h2 := H 2 le_rfl
    rw [hFj, Fj_two] at h2
    have : Fs s ≤ 1 := by
      have := hP s
      by_contra h3; push Not at h3
      nlinarith
    linarith
  · intro hrs j hj
    have hs916 : 9 / 16 < s := lt_of_lt_of_le hr916 hrs
    rw [hFj]
    suffices h : Fj s j ≤ 1 by nlinarith [hP s]
    rcases (show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ 7 ≤ j by omega) with h | h | h | h | h | h
    · subst h; rw [Fj_two]
      rcases eq_or_lt_of_le hrs with e | e
      · rw [← e, hr]
      · linarith [Fs_anti e]
    · subst h; linarith [Fj_anti 3 (by norm_num) hs916, Fj_916_3]
    · subst h; linarith [Fj_anti 4 (by norm_num) hs916, Fj_916_4]
    · subst h; linarith [Fj_anti 5 (by norm_num) hs916, Fj_916_5]
    · subst h; linarith [Fj_anti 6 (by norm_num) hs916, Fj_916_6]
    · have := a_lt_ge7 hs916.le hs1.le j h
      unfold Fj; rw [div_le_one (hP s)]; exact this.le

/-! ## Giới hạn `a_{2j}^{1/(2j)} → 2^{1/2-s}` -/

open Filter Topology in
lemma log_ratio_tendsto :
    Tendsto (fun j : ℕ => Real.log (1 + 2 * (j:ℝ)) / (2 * j)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hx : Tendsto (fun j : ℕ => (1 + 2 * (j:ℝ))) atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      tendsto_natCast_atTop_atTop
  refine (h.comp hx).congr (fun j => ?_)
  simp only [Function.comp, pow_one]
  congr 1; ring

open Filter Topology in
/-- Bổ đề kẹp: nếu `2^{(1-2s)j} ≤ b_j ≤ 2^{(1-2s)j}(1+2j)^s` thì
`b_j^{1/(2j)} → 2^{1/2-s}`. -/
theorem root_tendsto {s : ℝ} (hs : 0 ≤ s) (b : ℕ → ℝ)
    (hlo : ∀ j : ℕ, (2:ℝ) ^ ((1 - 2 * s) * j) ≤ b j)
    (hhi : ∀ j : ℕ, b j ≤ (2:ℝ) ^ ((1 - 2 * s) * j) * (1 + 2 * (j:ℝ)) ^ s) :
    Tendsto (fun j : ℕ => b j ^ (1 / (2 * (j:ℝ)))) atTop (𝓝 ((2:ℝ) ^ ((1:ℝ) / 2 - s))) := by
  have hc : (2:ℝ) ^ ((1:ℝ) / 2 - s) = (2:ℝ) ^ ((1:ℝ) / 2 - s) * Real.exp (s * 0) := by simp
  have hg : Tendsto (fun j : ℕ => (2:ℝ) ^ ((1:ℝ) / 2 - s) *
      Real.exp (s * (Real.log (1 + 2 * (j:ℝ)) / (2 * j)))) atTop
      (𝓝 ((2:ℝ) ^ ((1:ℝ) / 2 - s) * Real.exp (s * 0))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul log_ratio_tendsto))
  rw [← hc] at hg
  have key : ∀ j : ℕ, 1 ≤ j → ((2:ℝ) ^ ((1 - 2 * s) * j)) ^ (1 / (2 * (j:ℝ))) =
      (2:ℝ) ^ ((1:ℝ) / 2 - s) := by
    intro j hj
    have : (0:ℝ) < j := by exact_mod_cast hj
    rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun j hj => ?_⟩
    have : (0:ℝ) < j := by exact_mod_cast hj
    rw [← key j hj]
    exact Real.rpow_le_rpow (by positivity) (hlo j) (by positivity)
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun j hj => ?_⟩
    have : (0:ℝ) < j := by exact_mod_cast hj
    have hp : (0:ℝ) < 1 + 2 * j := by linarith
    calc b j ^ (1 / (2 * (j:ℝ))) ≤ ((2:ℝ) ^ ((1 - 2 * s) * j) * (1 + 2 * (j:ℝ)) ^ s) ^
          (1 / (2 * (j:ℝ))) :=
          Real.rpow_le_rpow (le_trans (by positivity) (hlo j)) (hhi j) (by positivity)
      _ = (2:ℝ) ^ ((1:ℝ) / 2 - s) * Real.exp (s * (Real.log (1 + 2 * (j:ℝ)) / (2 * j))) := by
          rw [Real.mul_rpow (by positivity) (by positivity), key j hj,
            ← Real.rpow_mul hp.le, Real.rpow_def_of_pos hp]
          congr 2; ring

open Filter Topology in
/-- [Hệ quả của poly:thm, giới hạn]  `a_{2j}^{1/(2j)} → 2^{1/2-s}` với `0 ≤ s ≤ 1`.
Phần ghép với `ν_k` ở `S4Cor.lim_nu`. -/
theorem a_root_tendsto {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Tendsto (fun j : ℕ => (a s (2 * j)) ^ (1 / (2 * (j:ℝ)))) atTop
      (𝓝 ((2:ℝ) ^ ((1:ℝ) / 2 - s))) := by
  apply root_tendsto hs0
  · intro j
    have h := (a_bounds hs0 (2 * j)).2.1
    rw [show 2 * j / 2 = j by omega, (a_jensen hs0 hs1 j).2] at h
    exact h
  · intro j
    have h := (a_bounds hs0 (2 * j)).2.2
    rw [show 2 * j / 2 = j by omega, (a_jensen hs0 hs1 j).2] at h
    push_cast at h
    exact h

/-- [Hệ quả của poly:thm]  `2^{max(0,1/2-s)} < 2^{(1-s)/2} = K_{w_s}` với `0 < s < 1`. -/
theorem limit_lt_K {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (2:ℝ) ^ (max 0 ((1:ℝ) / 2 - s)) < (2:ℝ) ^ ((1 - s) / 2) :=
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (max_lt (by linarith) (by linarith))

end S4.Walk

#print axioms S4.Walk.Fj_two
#print axioms S4.Walk.Fs_anti
#print axioms S4.Walk.a_jensen
#print axioms S4.Walk.a_bounds
#print axioms S4.Walk.Fj_anti
#print axioms S4.Walk.Fs_916
#print axioms S4.Walk.Fs_half
#print axioms S4.Walk.sqrt_bound
#print axioms S4.Walk.a_lt_ge7
#print axioms S4.Walk.Fj_916_3
#print axioms S4.Walk.Fj_916_4
#print axioms S4.Walk.Fj_916_5
#print axioms S4.Walk.Fj_916_6
#print axioms S4.Walk.s0_iff
#print axioms S4.Walk.root_tendsto
#print axioms S4.Walk.a_root_tendsto
#print axioms S4.Walk.limit_lt_K



/-!
# S4 — Ngưỡng `s_0`: nghiệm duy nhất trên `[0,1]` của `3 + 4·3^s + 5^s = 4·8^s`

* `s0_exists_unique` : tồn tại duy nhất `s ∈ [0,1]` với `3 + 4·3^s + 5^s = 4·8^s`;
* `s0_enclosure`     : nghiệm đó thuộc khoảng hữu tỉ `(0.5631403, 0.5631412)`, độ rộng
  `9·10^{-7} ≤ 10^{-6}` (giá trị bài báo: `s_0 ≈ 0.5631407606571456`).
Các cận số dùng `log 2 ∈ (0.6931471803, 0.6931471808)` (Mathlib), chuỗi `log(1-x)` với
phần dư (Mathlib `Real.abs_log_sub_add_sum_range_le`) và khai triển Taylor của `exp`
với phần dư (Mathlib `Real.exp_bound`); mọi phép tính là số hữu tỉ chính xác.
-/

open Real Finset

namespace S4.S0

/-- `F(s) = (3 + 4·3^s + 5^s)/(4·8^s)` (bằng `a_4/2^{1-s}` của `poly:thm`). -/
noncomputable def F (s : ℝ) : ℝ := (3 + 4 * 3 ^ s + 5 ^ s) / (4 * 8 ^ s)

lemma F_eq (x : ℝ) : F x = 3 / 4 * (1 / 8) ^ x + (3 / 8) ^ x + 1 / 4 * (5 / 8) ^ x := by
  unfold F
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
    Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
  have : (0:ℝ) < 8 ^ x := by positivity
  field_simp

theorem F_anti {s t : ℝ} (h : s < t) : F t < F s := by
  rw [F_eq, F_eq]
  have h1 : ((1:ℝ) / 8) ^ t < (1 / 8) ^ s :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h
  have h2 : ((3:ℝ) / 8) ^ t < (3 / 8) ^ s :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h
  have h3 : ((5:ℝ) / 8) ^ t < (5 / 8) ^ s :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h
  linarith

theorem F_cont : Continuous F := by
  have c : ∀ b : ℝ, 0 < b → Continuous (fun x : ℝ => b ^ x) := fun b hb =>
    continuous_const.rpow continuous_id (fun _ => Or.inl hb.ne')
  have : F = fun x => 3 / 4 * (1 / 8 : ℝ) ^ x + (3 / 8 : ℝ) ^ x + 1 / 4 * (5 / 8 : ℝ) ^ x :=
    funext F_eq
  rw [this]
  exact ((continuous_const.mul (c _ (by norm_num))).add (c _ (by norm_num))).add
    (continuous_const.mul (c _ (by norm_num)))

lemma eq_iff (s : ℝ) : 3 + 4 * (3:ℝ) ^ s + 5 ^ s = 4 * 8 ^ s ↔ F s = 1 := by
  unfold F
  rw [div_eq_one_iff_eq (by positivity)]

/-- [Hệ quả của poly:thm, ngưỡng `s_0`]  Phương trình `3 + 4·3^s + 5^s = 4·8^s` có đúng một
nghiệm trên `[0,1]`. -/
theorem s0_exists_unique :
    ∃! s : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ 3 + 4 * (3:ℝ) ^ s + 5 ^ s = 4 * 8 ^ s := by
  have hF0 : F 0 = 2 := by unfold F; norm_num
  have hF1 : F 1 = 5 / 8 := by unfold F; norm_num
  have hivt := intermediate_value_Icc' (zero_le_one' ℝ) F_cont.continuousOn
  have h1 : (1:ℝ) ∈ Set.Icc (F 1) (F 0) := by rw [hF0, hF1]; constructor <;> norm_num
  obtain ⟨c, hc, hFc⟩ := hivt h1
  refine ⟨c, ⟨hc, (eq_iff c).2 hFc⟩, ?_⟩
  rintro t ⟨_, ht⟩
  rw [eq_iff] at ht
  rcases lt_trichotomy t c with h | h | h
  · have := F_anti h; linarith
  · exact h
  · have := F_anti h; linarith

lemma exp_lower (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    ∑ m ∈ range n, x ^ m / m.factorial - |x| ^ n * (n.succ / (n.factorial * n)) ≤ Real.exp x := by
  have := abs_le.1 (Real.exp_bound hx hn)
  linarith [this.1]

lemma exp_upper (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    Real.exp x ≤ ∑ m ∈ range n, x ^ m / m.factorial + |x| ^ n * (n.succ / (n.factorial * n)) := by
  have := abs_le.1 (Real.exp_bound hx hn)
  linarith [this.2]

lemma log18 : Real.log (1 / 8) = -(3 * Real.log 2) := by
  rw [one_div, Real.log_inv, show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring

lemma log38 : Real.log (3 / 8) = Real.log (3 / 2) - 2 * Real.log 2 := by
  rw [show (3 / 8 : ℝ) = (3 / 2) / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]; push_cast; ring

lemma log58 : Real.log (5 / 8) = Real.log (5 / 4) - Real.log 2 := by
  rw [show (5 / 8 : ℝ) = (5 / 4) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]

lemma log32 : (8109302161831 / 20000000000000 : ℝ) ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ (20273255406171 / 50000000000000 : ℝ) := by
  have h := abs_le.1 (Real.abs_log_sub_add_sum_range_le (show |(1 / 3 : ℝ)| < 1 by norm_num) 22)
  have hl : Real.log (1 - 1 / 3) = - Real.log (3 / 2) := by
    rw [show (1 - 1 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  rw [hl] at h
  obtain ⟨h1, h2⟩ := h
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith

lemma log54 : (22314355131247 / 100000000000000 : ℝ) ≤ Real.log (5 / 4) ∧ Real.log (5 / 4) ≤ (2789294391447 / 12500000000000 : ℝ) := by
  have h := abs_le.1 (Real.abs_log_sub_add_sum_range_le (show |(1 / 5 : ℝ)| < 1 by norm_num) 16)
  have hl : Real.log (1 - 1 / 5) = - Real.log (5 / 4) := by
    rw [show (1 - 1 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv]
  rw [hl] at h
  obtain ⟨h1, h2⟩ := h
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith

lemma rpow_exp_half {b : ℝ} (hb : 0 < b) (s : ℝ) :
    b ^ s = Real.exp (Real.log b * s / 2) * Real.exp (Real.log b * s / 2) := by
  rw [Real.rpow_def_of_pos hb, ← Real.exp_add]; congr 1; ring

/-- `F(0.5631403) > 1`. -/
theorem F_lo : 1 < F (5631403 / 10 ^ 7) := by
  have l2u := Real.log_two_lt_d9
  norm_num at l2u
  obtain ⟨h3a, h3b⟩ := log32
  obtain ⟨h5a, h5b⟩ := log54
  rw [F_eq, rpow_exp_half (by norm_num : (0:ℝ) < 1 / 8),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3 / 8),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5 / 8), log18, log38, log58]
  have m1 : Real.exp (-2927543335049 / 5000000000000 : ℝ) ≤ Real.exp (-(3 * Real.log 2) * (5631403 / 10 ^ 7) / 2) :=
    Real.exp_le_exp.2 (by norm_num; linarith)
  have m2 : Real.exp (-690430600087 / 1250000000000 : ℝ) ≤ Real.exp ((Real.log (3 / 2) - 2 * Real.log 2) * (5631403 / 10 ^ 7)) :=
    Real.exp_le_exp.2 (by norm_num; linarith)
  have m3 : Real.exp (-2646779849107 / 10000000000000 : ℝ) ≤ Real.exp ((Real.log (5 / 4) - Real.log 2) * (5631403 / 10 ^ 7)) :=
    Real.exp_le_exp.2 (by norm_num; linarith)
  have t1 : (27841127625023 / 50000000000000 : ℝ) ≤ Real.exp (-2927543335049 / 5000000000000 : ℝ) := le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (exp_lower (-2927543335049 / 5000000000000 : ℝ) (by norm_num [abs_le]) 16 (by norm_num))
  have t2 : (57559874743781 / 100000000000000 : ℝ) ≤ Real.exp (-690430600087 / 1250000000000 : ℝ) := le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (exp_lower (-690430600087 / 1250000000000 : ℝ) (by norm_num [abs_le]) 16 (by norm_num))
  have t3 : (76745304164983 / 100000000000000 : ℝ) ≤ Real.exp (-2646779849107 / 10000000000000 : ℝ) := le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (exp_lower (-2646779849107 / 10000000000000 : ℝ) (by norm_num [abs_le]) 16 (by norm_num))
  have p1 := Real.exp_pos (-(3 * Real.log 2) * (5631403 / 10 ^ 7) / 2)
  have k1 := le_trans t1 m1
  have k1' := mul_le_mul k1 k1 (by linarith) p1.le
  linarith

/-- `F(0.5631412) < 1`. -/
theorem F_hi : F (5631412 / 10 ^ 7) < 1 := by
  have l2l := Real.log_two_gt_d9
  norm_num at l2l
  obtain ⟨h3a, h3b⟩ := log32
  obtain ⟨h5a, h5b⟩ := log54
  rw [F_eq, rpow_exp_half (by norm_num : (0:ℝ) < 1 / 8),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3 / 8),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5 / 8), log18, log38, log58]
  have m1 : Real.exp (-(3 * Real.log 2) * (5631412 / 10 ^ 7) / 2) ≤ Real.exp (-5855096023361 / 10000000000000 : ℝ) :=
    Real.exp_le_exp.2 (by norm_num; linarith)
  have m2 : Real.exp ((Real.log (3 / 2) - 2 * Real.log 2) * (5631412 / 10 ^ 7)) ≤ Real.exp (-5523453622347 / 10000000000000 : ℝ) :=
    Real.exp_le_exp.2 (by norm_num; linarith)
  have m3 : Real.exp ((Real.log (5 / 4) - Real.log 2) * (5631412 / 10 ^ 7)) ≤ Real.exp (-529356815261 / 2000000000000 : ℝ) :=
    Real.exp_le_exp.2 (by norm_num; linarith)
  have t1 : Real.exp (-5855096023361 / 10000000000000 : ℝ) ≤ (55682203168993 / 100000000000000 : ℝ) := le_trans
    (exp_upper (-5855096023361 / 10000000000000 : ℝ) (by norm_num [abs_le]) 16 (by norm_num)) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have t2 : Real.exp (-5523453622347 / 10000000000000 : ℝ) ≤ (14389955991623 / 25000000000000 : ℝ) := le_trans
    (exp_upper (-5523453622347 / 10000000000000 : ℝ) (by norm_num [abs_le]) 16 (by norm_num)) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have t3 : Real.exp (-529356815261 / 2000000000000 : ℝ) ≤ (76745271723231 / 100000000000000 : ℝ) := le_trans
    (exp_upper (-529356815261 / 2000000000000 : ℝ) (by norm_num [abs_le]) 16 (by norm_num)) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have p1 := Real.exp_pos (-(3 * Real.log 2) * (5631412 / 10 ^ 7) / 2)
  have k1 := le_trans m1 t1
  have k1' := mul_le_mul k1 k1 p1.le (by linarith)
  linarith

/-- [Hệ quả của poly:thm, ngưỡng `s_0`]  Nghiệm `s_0` (duy nhất trên `[0,1]`) của
`3 + 4·3^s + 5^s = 4·8^s` thỏa `0.5631403 < s_0 < 0.5631412`; khoảng có độ rộng
`9·10^{-7} ≤ 10^{-6}`.  (Thực ra mọi nghiệm thực đều nằm trong khoảng này.) -/
theorem s0_enclosure :
    (∀ s : ℝ, 3 + 4 * (3:ℝ) ^ s + 5 ^ s = 4 * 8 ^ s →
      (5631403 / 10 ^ 7 : ℝ) < s ∧ s < 5631412 / 10 ^ 7) ∧
    (5631412 / 10 ^ 7 : ℝ) - 5631403 / 10 ^ 7 ≤ 1 / 10 ^ 6 := by
  refine ⟨fun s hs => ?_, by norm_num⟩
  rw [eq_iff] at hs
  constructor
  · by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with h' | h'
    · rw [h'] at hs; linarith [F_lo]
    · have := F_anti h'; linarith [F_lo]
  · by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with h' | h'
    · rw [← h'] at hs; linarith [F_hi]
    · have := F_anti h'; linarith [F_hi]

end S4.S0

#print axioms S4.S0.F_anti
#print axioms S4.S0.s0_exists_unique
#print axioms S4.S0.F_lo
#print axioms S4.S0.F_hi
#print axioms S4.S0.s0_enclosure


/-! # Hệ quả 4.4 cho chính `ν_k` -/

namespace S4Cor

open S4.Walk S4Poly S2S3a.Bilin S2S3a.Sign S2S3a.OddUniv Finset Filter Topology

/-! ### `𝔼 w_s(S_{2j})` tăng nghiêm -/

/-- Với `f` chẵn, không giảm theo `|n|` trên các số chẵn, `f 0 < f 2`:
`𝔼 f(S_{2j}) < 𝔼 f(S_{2j+2})`. -/
theorem avg_incr {f : ℤ → ℝ} (hev : ∀ n, f (-n) = f n) (hmono : ∀ n : ℤ, 0 ≤ n → f n ≤ f (n + 2))
    (h02 : f 0 < f 2) (j : ℕ) : avg (2 * j) f 0 < avg (2 * j + 2) f 0 := by
  set D : ℤ → ℝ := fun n => f (n + 2) - f n with hD
  have hDneg : ∀ n : ℤ, n ≤ -2 → D n ≤ 0 := fun n hn => by
    have h := hmono (-n - 2) (by omega)
    rw [show -n - 2 + 2 = -n by ring, hev, show -n - 2 = -(n + 2) by ring, hev] at h
    simp only [hD]; linarith
  have hDpos : ∀ n : ℤ, 0 ≤ n → 0 ≤ D n := fun n hn => by
    simp only [hD]; linarith [hmono n hn]
  have e1 : avg (2 * j + 2) f 0 - avg (2 * j) f 0 =
      avg (2 * j) (fun n => (D n - D (n - 2)) / 4) 0 := by
    have h : avg (2 * j + 2) f 0 =
        avg (2 * j) (fun n => f n + (D n - D (n - 2)) / 4) 0 := by
      rw [avg_last, avg_last]; congr 1; funext n; simp only [hD]
      rw [show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by ring, show n - 1 + 1 = n by ring,
        show n - 1 - 1 = n - 2 by ring, show n - 2 + 2 = n by ring]; ring
    rw [h, avg_add f fun n => (D n - D (n - 2)) / 4]; ring
  suffices h : 0 < avg (2 * j) (fun n => (D n - D (n - 2)) / 4) 0 by linarith
  rw [avg_binom]
  apply mul_pos (by positivity)
  set c : ℕ → ℝ := fun i => ((2 * j).choose i : ℝ) with hc
  set E : ℕ → ℝ := fun i => D (2 * (i:ℤ) - 2 * j) with hE
  have hce : c (2 * j + 1) = 0 := by simp [hc]
  have h2 : ∑ i ∈ range (2 * j + 1), c i * D (2 * (i:ℤ) - 2 * j - 2) =
      ∑ i ∈ range (2 * j + 1), c (i + 1) * E i + D (-2 * j - 2) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => c (i + 1) * E i), hce, zero_mul,
      add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hE]; congr 2; push_cast; ring
    · simp only [hc]; simp
  have h3 : ∑ i ∈ range (2 * j + 1), ((2 * j).choose i : ℝ) *
      ((fun n => (D n - D (n - 2)) / 4) (0 + 2 * (i:ℤ) - ((2 * j : ℕ) : ℤ))) =
      (∑ i ∈ range (2 * j + 1), (c i - c (i + 1)) * E i - D (-2 * j - 2)) / 4 := by
    have h4 : ∑ i ∈ range (2 * j + 1), (c i - c (i + 1)) * E i - D (-2 * j - 2) =
        ∑ i ∈ range (2 * j + 1), c i * E i -
          ∑ i ∈ range (2 * j + 1), c i * D (2 * (i:ℤ) - 2 * j - 2) := by
      rw [h2]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [h4, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc, hE]
    rw [show (0:ℤ) + 2 * (i:ℤ) - ((2 * j : ℕ) : ℤ) = 2 * (i:ℤ) - 2 * j by push_cast; ring]
    ring
  rw [h3]
  have h5 := hDneg (-2 * j - 2) (by omega)
  have hch : ∀ i, (2 * j).choose (i + 1) * (i + 1) = (2 * j).choose i * (2 * j - i) :=
    fun i => Nat.choose_succ_right_eq _ _
  have h6 : 0 < ∑ i ∈ range (2 * j + 1), (c i - c (i + 1)) * E i := by
    apply Finset.sum_pos'
    · intro i hi
      rcases le_or_gt j i with h | h
      · refine mul_nonneg (sub_nonneg.2 ?_) (hDpos _ (by omega))
        simp only [hc]
        have : (2 * j).choose (i + 1) ≤ (2 * j).choose i := by
          have h7 := hch i
          have h8 : (2 * j).choose i * (2 * j - i) ≤ (2 * j).choose i * (i + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [← h7] at h8
          exact Nat.le_of_mul_le_mul_right h8 (Nat.succ_pos i)
        exact_mod_cast this
      · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ?_) (hDneg _ (by omega))
        simp only [hc]
        exact_mod_cast Nat.choose_le_succ_of_lt_half_left (show i < 2 * j / 2 by omega)
    · refine ⟨j, by simp; omega, mul_pos (sub_pos.2 ?_) ?_⟩
      · simp only [hc]
        have hp : 0 < (2 * j).choose j := Nat.choose_pos (by omega)
        have : (2 * j).choose (j + 1) < (2 * j).choose j := by
          have h7 := hch j
          rw [show 2 * j - j = j by omega] at h7
          have h8 : (2 * j).choose (j + 1) * (j + 1) < (2 * j).choose j * (j + 1) := by
            rw [h7]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self j) hp
          exact Nat.lt_of_mul_lt_mul_right h8
        exact_mod_cast this
      · simp only [hE, hD]; rw [sub_self]; norm_num; exact h02
  linarith

theorem ws_incr {s : ℝ} (hs : 0 < s) (j : ℕ) :
    avg (2 * j) (ws s) 0 < avg (2 * j + 2) (ws s) 0 := by
  refine avg_incr (ws_neg s) (fun n hn => ?_) ?_ j
  · have hn' : (0:ℝ) ≤ n := by exact_mod_cast hn
    unfold ws
    apply Real.rpow_le_rpow (by positivity) _ hs.le
    push_cast
    rw [abs_of_nonneg hn', abs_of_nonneg (by linarith)]; linarith
  · rw [(ws_val s).1, (ws_val s).2.1]
    exact Real.one_lt_rpow (by norm_num) hs

theorem a_even (s : ℝ) (j : ℕ) :
    a s (2 * j) = (2 / ((2:ℝ) ^ s) ^ 2) ^ j * avg (2 * j) (ws s) 0 := by
  unfold a
  rw [show 2 * j / 2 = j by omega, div_pow, ← pow_mul]

theorem base_ge {s : ℝ} (hs : s ≤ 1 / 2) : 1 ≤ 2 / ((2:ℝ) ^ s) ^ 2 := by
  rw [one_le_div (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (2:ℝ) ^ (s * ((2:ℕ):ℝ)) ≤ 2 ^ (1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    _ = 2 := Real.rpow_one 2

theorem avg_ws_pos {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : 0 < avg k (ws s) 0 :=
  lt_of_lt_of_le one_pos (a_bounds hs k).1.1

/-- `a_{2j}` tăng nghiêm khi `0 < s ≤ 1/2`. -/
theorem a_incr {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) : StrictMono fun j : ℕ => a s (2 * j) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  simp only [a_even]
  have hb := base_ge hs2
  have h1 := ws_incr hs j
  have h0 := avg_ws_pos hs.le (2 * j)
  rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_succ]
  have hp : 0 < (2 / ((2:ℝ) ^ s) ^ 2) ^ j := by positivity
  calc _ < (2 / ((2:ℝ) ^ s) ^ 2) ^ j * avg (2 * j + 2) (ws s) 0 := mul_lt_mul_of_pos_left h1 hp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (h0.trans h1).le
      exact le_mul_of_one_le_right hp.le hb

/-! ### `𝔼 w_s(S_k) → ∞` (qua mômen bậc hai và bậc bốn) -/

theorem avg_four (k : ℕ) : ∀ c : ℤ, avg k (fun n => (n:ℝ) ^ 4) c =
    (c:ℝ) ^ 4 + 6 * (c:ℝ) ^ 2 * k + 3 * (k:ℝ) ^ 2 - 2 * k := by
  induction k with
  | zero => intro c; simp [avg]
  | succ k ih => intro c; rw [avg_succ, ih, ih]; push_cast; ring

theorem avg_lower {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ((6:ℝ) * k) ^ (s / 2) / 12 ≤ avg k (ws s) 0 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  set N2 : ℝ := 6 * k with hN2
  have hN : 0 < N2 := by positivity
  set A : ℝ := N2 ^ (1 - s / 2) with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos hN _
  have hpt : ∀ n : ℤ, (n:ℝ) ^ 2 ≤ A * ws s n + 1 / N2 * (n:ℝ) ^ 4 := by
    intro n
    set t := |(n:ℝ)| with ht
    have ht0 : 0 ≤ t := abs_nonneg _
    have e2 : (n:ℝ) ^ 2 = t ^ 2 := (sq_abs _).symm
    have e4 : (n:ℝ) ^ 4 = (t ^ 2) ^ 2 := by rw [← e2]; ring
    rw [e4, e2]
    have hw0 : 0 ≤ ws s n := (ws_pos s n).le
    rcases le_total (t ^ 2) N2 with h | h
    · have h1 : t ^ 2 ≤ A * ws s n := by
        rcases ht0.eq_or_lt with h0 | h0
        · rw [← h0]; have := mul_nonneg hA0.le hw0; simpa using this
        · have h2 : t ^ 2 = (t ^ 2) ^ (1 - s / 2) * t ^ s := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0, ← Real.rpow_add h0]
            congr 1; push_cast; ring
          calc t ^ 2 = (t ^ 2) ^ (1 - s / 2) * t ^ s := h2
            _ ≤ A * ws s n := mul_le_mul
              (Real.rpow_le_rpow (sq_nonneg t) h (by linarith))
              (Real.rpow_le_rpow ht0 (by linarith) hs.le) (Real.rpow_nonneg ht0 _) hA0.le
      have : 0 ≤ 1 / N2 * (t ^ 2) ^ 2 := by positivity
      linarith
    · have h1 : t ^ 2 ≤ 1 / N2 * (t ^ 2) ^ 2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hN]; nlinarith [sq_nonneg t]
      have := mul_nonneg hA0.le hw0
      linarith
  have h := avg_mono k 0 fun n _ _ => hpt n
  rw [avg_sq, avg_add (fun n => A * ws s n) (fun n => 1 / N2 * (n:ℝ) ^ 4), avg_smul, avg_smul,
    avg_four] at h
  have h4 : 1 / N2 * (((0:ℤ):ℝ) ^ 4 + 6 * ((0:ℤ):ℝ) ^ 2 * k + 3 * (k:ℝ) ^ 2 - 2 * k) ≤ k / 2 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hN, hN2]; push_cast; nlinarith
  have h5 : (k:ℝ) / 2 ≤ A * avg k (ws s) 0 := by
    have : ((0:ℤ):ℝ) ^ 2 + (k:ℝ) = k := by push_cast; ring
    rw [this] at h; linarith
  have h6 : A * N2 ^ (s / 2) = N2 := by
    rw [hA, ← Real.rpow_add hN, show 1 - s / 2 + s / 2 = 1 by ring, Real.rpow_one]
  refine le_of_mul_le_mul_left ?_ hA0
  calc A * (N2 ^ (s / 2) / 12) = (A * N2 ^ (s / 2)) / 12 := by ring
    _ = (k:ℝ) / 2 := by rw [h6, hN2]; ring
    _ ≤ _ := h5

/-! ### Các khẳng định về `ν_k` -/

theorem ws_submul {s : ℝ} (hs : 0 ≤ s) (m n : ℤ) : ws s (m + n) ≤ ws s m * ws s n := by
  unfold ws
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hs
  push_cast
  nlinarith [abs_add_le (m:ℝ) n, abs_nonneg (m:ℝ), abs_nonneg (n:ℝ),
    mul_nonneg (abs_nonneg (m:ℝ)) (abs_nonneg (n:ℝ))]

theorem four_gt {s : ℝ} (hs2 : s ≤ 1 / 2) : (2:ℝ) ^ (1 - s) < a s (2 * 2) := by
  have h : 1 < Fj s 2 := by
    rw [Fj_two]
    rcases hs2.eq_or_lt with rfl | h
    · exact Fs_half
    · exact Fs_half.trans (Fs_anti h)
  unfold Fj at h
  rwa [one_lt_div (by positivity)] at h

/-- `ν_1 = 1`. -/
theorem nu_one (s : ℝ) : nu (ws s) 1 = 1 := by
  refine IsLeast.csInf_eq ⟨⟨zero_le_one, fun us h => ?_⟩, fun C hC => ?_⟩
  · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 h
    show wn (ws s) (hp u 1) ≤ _
    rw [hp_one_right]; simp
  · have h := hC.2 [e 0] rfl
    change wn (ws s) (hp (e 0) 1) ≤ _ at h
    rw [hp_one_right] at h
    simpa [wn_e, (ws_val s).1] using h

/-- [Hệ quả 4.4, `0 < s ≤ 1/2`] `ν_2 = ν_3 = 2^{1-s}`. -/
theorem nu_23 {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    nu (ws s) 2 = (2:ℝ) ^ (1 - s) ∧ nu (ws s) 3 = (2:ℝ) ^ (1 - s) := by
  constructor
  · rw [poly_nu_eq hs hs1 le_rfl]
    exact le_antisymm (V_le le_rfl fun j h1 h2 => absurd h2 (by omega)) (V_ge_C s 2)
  · rw [poly_nu_eq hs hs1 (by norm_num)]
    exact le_antisymm (V_le le_rfl fun j h1 h2 => absurd h2 (by omega)) (V_ge_C s 3)

/-- [Hệ quả 4.4, `0 < s ≤ 1/2`] `ν_k = a_{2⌊k/2⌋} > 2^{1-s}` khi `k ≥ 4`. -/
theorem nu_ge4 {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) {k : ℕ} (hk : 4 ≤ k) :
    nu (ws s) k = a s (2 * (k / 2)) ∧ (2:ℝ) ^ (1 - s) < nu (ws s) k := by
  have hinc := a_incr hs hs2
  have h2 : 2 ≤ k / 2 := by omega
  have h4 : (2:ℝ) ^ (1 - s) < a s (2 * (k / 2)) :=
    (four_gt hs2).trans_le (hinc.monotone h2)
  have h : nu (ws s) k = a s (2 * (k / 2)) := by
    rw [poly_nu_eq hs (by linarith) (by omega)]
    exact le_antisymm (V_le h4.le fun j _ hj => hinc.monotone hj) (V_ge_a s h2 le_rfl)
  exact ⟨h, h ▸ h4⟩

/-- [Hệ quả 4.4] Dãy `(ν_k)_{k ≥ 1}` không giảm (`0 < s < 1`). -/
theorem nu_mono {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    nu (ws s) k ≤ nu (ws s) l := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | h
  · rcases (show l = 1 ∨ 2 ≤ l by omega) with rfl | h
    · exact le_rfl
    · rw [nu_one, poly_nu_eq hs hs1 h]
      exact (Real.one_le_rpow (by norm_num) (by linarith)).trans (V_ge_C s l)
  · rw [poly_nu_eq hs hs1 h, poly_nu_eq hs hs1 (h.trans hkl)]; exact V_mono s hkl

/-- [Hệ quả 4.4, `0 < s ≤ 1/2`] `(ν_k)` không bị chặn. -/
theorem nu_unbounded {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) (B : ℝ) :
    ∃ k, 4 ≤ k ∧ B < nu (ws s) k := by
  have ht : Tendsto (fun j : ℕ => ((6:ℝ) * ((2 * j : ℕ) : ℝ)) ^ (s / 2) / 12) atTop atTop := by
    refine Tendsto.atTop_div_const (by norm_num) ((tendsto_rpow_atTop (by linarith)).comp ?_)
    refine Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun j => by omega : ∀ j : ℕ, j ≤ 2 * j) tendsto_id
  obtain ⟨j, hj1, hj2⟩ := ((ht.eventually_gt_atTop B).and (eventually_ge_atTop 2)).exists
  refine ⟨2 * j, by omega, hj1.trans_le ?_⟩
  rw [(nu_ge4 hs hs2 (by omega)).1, show 2 * (2 * j / 2) = 2 * j by omega, a_even]
  refine (avg_lower hs (by linarith) (by omega)).trans ?_
  exact le_mul_of_one_le_left (avg_ws_pos hs.le _).le (one_le_pow₀ (base_ge hs2))

/-- `a_{2j} ≤ 2^{1-s}` khi `j` lớn, với `1/2 < s`. -/
theorem a_small {s : ℝ} (hs2 : 1 / 2 < s) (hs1 : s < 1) :
    ∃ J : ℕ, ∀ j, J ≤ j → a s (2 * j) ≤ (2:ℝ) ^ (1 - s) := by
  set q : ℝ := (2:ℝ) ^ (1 - 2 * s) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 : Tendsto (fun j : ℕ => q ^ j + 2 * ((j:ℝ) * q ^ j)) atTop (𝓝 (0 + 2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).add
      ((tendsto_self_mul_const_pow_of_lt_one hq0.le hq1).const_mul 2)
  have hC : (0:ℝ) + 2 * 0 < 2 ^ (1 - s) := by norm_num; positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.eventually_lt_const hC)
  refine ⟨J, fun j hj => ?_⟩
  have h2 := (a_bounds (by linarith : 0 ≤ s) (2 * j)).2.2
  rw [show 2 * j / 2 = j by omega, (a_jensen (by linarith) hs1.le j).2] at h2
  have h3 : (1 + ((2 * j : ℕ) : ℝ)) ^ s ≤ 1 + 2 * j := by
    push_cast
    calc (1 + 2 * (j:ℝ)) ^ s ≤ (1 + 2 * (j:ℝ)) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) hs1.le
      _ = _ := Real.rpow_one _
  have h4 : (2:ℝ) ^ ((1 - 2 * s) * j) = q ^ j := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [h4] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
  have := hJ j hj
  nlinarith

/-- [Hệ quả 4.4, `1/2 < s < 1`] `(ν_k)` hằng từ một chỉ số hữu hạn trở đi. -/
theorem nu_eventually_const {s : ℝ} (hs2 : 1 / 2 < s) (hs1 : s < 1) :
    ∃ K, 2 ≤ K ∧ ∀ k, K ≤ k → nu (ws s) k = nu (ws s) K := by
  obtain ⟨J, hJ⟩ := a_small hs2 hs1
  refine ⟨2 * J + 2, by omega, fun k hk => ?_⟩
  rw [poly_nu_eq (by linarith) hs1 (by omega), poly_nu_eq (by linarith) hs1 (by omega)]
  refine le_antisymm (V_le (V_ge_C s _) fun j h2 _ => ?_) (V_mono s hk)
  rcases le_total J j with h | h
  · exact (hJ j h).trans (V_ge_C s _)
  · exact V_ge_a s h2 (by omega)

/-- [Hệ quả 4.4] `ν_k = 2^{1-s}` với mọi `k ≥ 2` khi và chỉ khi `s ≥ s_0`. -/
theorem nu_const_iff {s r : ℝ} (hs : 0 < s) (hs1 : s < 1) (hr : Fs r = 1) :
    (∀ k, 2 ≤ k → nu (ws s) k = (2:ℝ) ^ (1 - s)) ↔ r ≤ s := by
  rw [← s0_iff hs hs1 hr]
  constructor
  · intro H j hj
    rw [← H (2 * j) (by omega), poly_nu_eq hs hs1 (by omega)]
    exact V_ge_a s hj (by omega)
  · intro H k hk
    rw [poly_nu_eq hs hs1 hk]
    exact le_antisymm (V_le le_rfl fun j h2 _ => H j h2) (V_ge_C s k)

/-- [Hệ quả 4.4] `K_{w_s} = 2^{(1-s)/2}`. -/
theorem Kw_poly {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    IsLeast (KBounds (ws s)) ((2:ℝ) ^ ((1 - s) / 2)) := by
  have hC : IsLeast (bilinBounds (ws s)) ((2:ℝ) ^ (1 - s)) := by
    rw [ws_eq_mix]; exact S4Link.Cw_poly hs.le hs1
  have h := sign_K (ws_ge_one hs.le) (ws_val s).1 (ws_submul hs.le) (ws_neg s) hC
  rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
    show (1 - s) * (1 / 2) = (1 - s) / 2 by ring] at h

/-- [Hệ quả 4.4] `lim ν_k^{1/k} = 2^{max(0, 1/2-s)}` với `0 < s < 1`. -/
theorem lim_nu {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Tendsto (fun k : ℕ => nu (ws s) k ^ (1 / (k:ℝ))) atTop (𝓝 ((2:ℝ) ^ (max 0 (1 / 2 - s)))) := by
  set m := max 0 (1 / 2 - s) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have hms : 1 - 2 * s ≤ 2 * m := by have := le_max_right 0 (1 / 2 - s); linarith
  have hinv : Tendsto (fun k : ℕ => 1 / (k:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlow : Tendsto (fun k : ℕ => (2:ℝ) ^ (m - m * (1 / (k:ℝ)))) atTop (𝓝 ((2:ℝ) ^ m)) := by
    have h1 : Tendsto (fun k : ℕ => m - m * (1 / (k:ℝ))) atTop (𝓝 m) := by
      simpa using (hinv.const_mul m).const_sub m
    exact ((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).tendsto m).comp h1
  have hx : Tendsto (fun k : ℕ => 2 * (k:ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hup : Tendsto (fun k : ℕ => (2:ℝ) ^ m * (2 * (k:ℝ) + 2) ^ (1 / (k:ℝ))) atTop
      (𝓝 ((2:ℝ) ^ m)) := by
    have h1 := (tendsto_rpow_div_mul_add 2 1 (-2) one_ne_zero.symm).comp hx
    have h2 : Tendsto (fun k : ℕ => (2 * (k:ℝ) + 2) ^ (1 / (k:ℝ))) atTop (𝓝 1) := by
      refine h1.congr fun k => ?_
      simp only [Function.comp]
      congr 1
      rw [show 1 * (2 * (k:ℝ) + 2) + -2 = 2 * k by ring, div_mul_eq_div_div]
      norm_num
    simpa using h2.const_mul ((2:ℝ) ^ m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with k hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h1 : (2:ℝ) ^ (m * (k - 1)) ≤ nu (ws s) k := by
      rw [poly_nu_eq hs hs1 (by omega)]
      rcases le_total (1 / 2 - s) 0 with h | h
      · have : m = 0 := max_eq_left h
        rw [this, zero_mul, Real.rpow_zero]
        exact (Real.one_le_rpow (by norm_num) (by linarith)).trans (V_ge_C s k)
      · have hme : m = 1 / 2 - s := max_eq_right h
        refine le_trans ?_ (V_ge_a s (show 2 ≤ k / 2 by omega) le_rfl)
        have h2 := (a_bounds hs.le (2 * (k / 2))).2.1
        rw [show 2 * (k / 2) / 2 = k / 2 by omega, (a_jensen hs.le hs1.le (k / 2)).2] at h2
        refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) h2
        have h3 : (k:ℝ) - 1 ≤ 2 * ((k / 2 : ℕ) : ℝ) := by
          have : k ≤ 2 * (k / 2) + 1 := by omega
          have : (k:ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        rw [hme]; nlinarith
    calc (2:ℝ) ^ (m - m * (1 / (k:ℝ))) = ((2:ℝ) ^ (m * (k - 1))) ^ (1 / (k:ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  · filter_upwards [eventually_ge_atTop 4] with k hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hmk : (1:ℝ) ≤ 2 ^ (m * k) := Real.one_le_rpow (by norm_num) (by positivity)
    have h0 : 0 ≤ nu (ws s) k := by
      rw [poly_nu_eq hs hs1 (by omega)]; exact le_trans (by positivity) (V_ge_C s k)
    have h1 : nu (ws s) k ≤ 2 ^ (m * k) * (2 * k + 2) := by
      rw [poly_nu_eq hs hs1 (by omega)]
      refine V_le ?_ fun j h2 hj => ?_
      · calc (2:ℝ) ^ (1 - s) ≤ 2 ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
          _ ≤ _ := by nlinarith
      · have hj' : 2 * (j:ℝ) ≤ k := by exact_mod_cast (show 2 * j ≤ k by omega)
        have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
        have h3 := (a_bounds hs.le (2 * j)).2.2
        rw [show 2 * j / 2 = j by omega, (a_jensen hs.le hs1.le j).2] at h3
        refine h3.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
        · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
        · push_cast
          calc (1 + 2 * (j:ℝ)) ^ s ≤ (1 + 2 * (j:ℝ)) ^ (1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hs1.le
            _ = 1 + 2 * j := Real.rpow_one _
            _ ≤ _ := by linarith
    calc nu (ws s) k ^ (1 / (k:ℝ)) ≤ (2 ^ (m * k) * (2 * k + 2)) ^ (1 / (k:ℝ)) :=
          Real.rpow_le_rpow h0 h1 (by positivity)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
          congr 2; field_simp

end S4Cor

#print axioms S4Cor.nu_23
#print axioms S4Cor.nu_ge4
#print axioms S4Cor.nu_mono
#print axioms S4Cor.nu_unbounded
#print axioms S4Cor.nu_eventually_const
#print axioms S4Cor.nu_const_iff
#print axioms S4Cor.Kw_poly
#print axioms S4Cor.lim_nu
