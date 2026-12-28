import KQ2_2_DinhLy_bilin
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# S4 — Mệnh đề `mix` (Mục 4): `C_w` cho các trọng `w_s`, `w^{(a)}` và `w_s w^{(a)}`

Trọng `w(n) = (1+|n|)^s e^{a|n|}`.  Theo Định lý `bilin` (công thức (bil)), với trọng
đối xứng (`d = w`),
`C_w = max {1, sup_{x,y ≠ 0} D(x,y) / (2 w(x) w(y))}`.
Ở đây `ratio s a x y` là đúng tỉ số `D(x,y)/(2 w(x) w(y))`, và tập
`Sset s a = {1} ∪ {ratio s a x y : x,y ≠ 0}` là tập mà cận trên đúng của nó là `C_w`
theo (bil).  Ta tính *chính xác* cận trên đúng của `Sset`; phần `S4Link` ở cuối file dùng Định lý 2.2
để kết luận về chính `C_w` (phần tử nhỏ nhất của `bilinBounds w`).
Tính không đạt của `2^{1-s}` ở đây được chứng minh ở mức tập tỉ số (`poly_Cw`); phát biểu cho mọi cặp dãy
khác không của `ℓ¹_w` nằm ở file KQ4_1b.
-/

open Real Filter Topology

namespace S4.Mix

/-- Hồ sơ bán kính `W(t) = (1+t)^s e^{a t}`. -/
noncomputable def W (s a t : ℝ) : ℝ := (1 + t) ^ s * Real.exp (a * t)

/-- Trọng `w(n) = w_s(n) w^{(a)}(n) = (1+|n|)^s e^{a|n|}`. -/
noncomputable def w (s a : ℝ) (n : ℤ) : ℝ := W s a |(n : ℝ)|

/-- Tỉ số `D(x,y)/(2 d(x) d(y))` trong (bil), với `d = w` (trọng đối xứng). -/
noncomputable def ratio (s a : ℝ) (x y : ℤ) : ℝ :=
  (w s a (x + y) + w s a (x - y) + w s a (-x + y) + w s a (-x - y)) /
    (2 * (w s a x * w s a y))

/-- Tập có cận trên đúng là `C_w` theo (bil). -/
def Sset (s a : ℝ) : Set ℝ :=
  {r | r = 1 ∨ ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ r = ratio s a x y}

/-- `Q(p,q) = (w(p+q) + w(q-p)) / (w(p) w(q))`. -/
noncomputable def Q (s a p q : ℝ) : ℝ := (W s a (p + q) + W s a |q - p|) / (W s a p * W s a q)

/-- `Θ(q) = 2^{-s}[(1 + 1/(q+1))^s + e^{-2a}(1 - 1/(q+1))^s]`. -/
noncomputable def Theta (s a q : ℝ) : ℝ :=
  (2:ℝ) ^ (-s) * ((1 + 1 / (q + 1)) ^ s + Real.exp (-2 * a) * (1 - 1 / (q + 1)) ^ s)

/-- Cận trên trong (theta): `(1 + e^{-2a/(1-s)})^{1-s}`. -/
noncomputable def B (s a : ℝ) : ℝ := (1 + Real.exp (-2 * a / (1 - s))) ^ (1 - s)

/-- `g(x) = (1+x)^s + c (1-x)^s`, so `Θ(q) = 2^{-s} g(1/(q+1))` với `c = e^{-2a}`. -/
noncomputable def g (s c x : ℝ) : ℝ := (1 + x) ^ s + c * (1 - x) ^ s

/-- Điểm ngoặt `x_* = tanh(a/(1-s))`, viết dưới dạng `(1-E)/(1+E)`, `E = e^{-2a/(1-s)}`. -/
noncomputable def xs (s a : ℝ) : ℝ :=
  (1 - Real.exp (-2 * (a / (1 - s)))) / (1 + Real.exp (-2 * (a / (1 - s))))

/-- `q_* = coth(a/(1-s)) - 1 = 1/x_* - 1`. -/
noncomputable def qs (s a : ℝ) : ℝ := 1 / xs s a - 1

/-- `q_- = max{1, ⌊q_*⌋}`. -/
noncomputable def qm (s a : ℝ) : ℕ := max 1 ⌊qs s a⌋₊
/-- `q_+ = max{1, ⌈q_*⌉}`. -/
noncomputable def qp (s a : ℝ) : ℕ := max 1 ⌈qs s a⌉₊

lemma Theta_eq_g (s a q : ℝ) : Theta s a q = (2:ℝ) ^ (-s) * g s (Real.exp (-2 * a)) (1 / (q + 1)) :=
  rfl

/-- `x_* = tanh (a/(1-s))`. -/
theorem xs_eq_tanh (s a : ℝ) : xs s a = Real.tanh (a / (1 - s)) := by
  set b := a / (1 - s)
  rw [xs, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp (-2 * b) = Real.exp (-b) * Real.exp (-b) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
  have hb : 0 < Real.exp (-b) := Real.exp_pos _
  have hb' : 0 < Real.exp b := Real.exp_pos _
  rw [he, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (- Real.exp (-b)) * h1

lemma W_pos (s a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < W s a t :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)

lemma W_mono {s a t t' : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (ht : 0 ≤ t) (htt : t ≤ t') :
    W s a t ≤ W s a t' := by
  unfold W
  apply mul_le_mul (Real.rpow_le_rpow (by linarith) (by linarith) hs)
    (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
  exact Real.rpow_nonneg (by linarith) _

lemma abs_pair (x y : ℤ) :
    (|x + y| = |x| + |y| ∧ |x - y| = |(|x| - |y|)|) ∨
    (|x + y| = |(|x| - |y|)| ∧ |x - y| = |x| + |y|) := by
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (x + y) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (x - y) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  rcases abs_cases (|x| - |y|) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
  omega

/-- Với trọng đối xứng, `D(x,y)/(2w(x)w(y)) = Q(|x|,|y|)`. -/
theorem ratio_eq (s a : ℝ) (x y : ℤ) : ratio s a x y = Q s a |(x:ℝ)| |(y:ℝ)| := by
  have e1 : w s a (-x + y) = w s a (x - y) := by
    simp only [w]; congr 1; push_cast
    rw [show -(x:ℝ) + y = -((x:ℝ) - y) by ring, abs_neg]
  have e2 : w s a (-x - y) = w s a (x + y) := by
    simp only [w]; congr 1; push_cast
    rw [show -(x:ℝ) - y = -((x:ℝ) + y) by ring, abs_neg]
  have key : w s a (x + y) + w s a (x - y) =
      W s a (|(x:ℝ)| + |(y:ℝ)|) + W s a |(|(y:ℝ)| - |(x:ℝ)|)| := by
    simp only [w]; push_cast
    rcases abs_pair x y with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : |(x:ℝ) + y| = |(x:ℝ)| + |(y:ℝ)| := by exact_mod_cast h1
      have h2' : |(x:ℝ) - y| = |(|(y:ℝ)| - |(x:ℝ)|)| := by
        rw [abs_sub_comm (|(y:ℝ)|)]; exact_mod_cast h2
      rw [h1', h2']
    · have h1' : |(x:ℝ) + y| = |(|(y:ℝ)| - |(x:ℝ)|)| := by
        rw [abs_sub_comm (|(y:ℝ)|)]; exact_mod_cast h1
      have h2' : |(x:ℝ) - y| = |(x:ℝ)| + |(y:ℝ)| := by exact_mod_cast h2
      rw [h1', h2', add_comm]
  unfold ratio Q
  rw [e1, e2, show w s a (x + y) + w s a (x - y) + w s a (x - y) + w s a (x + y)
      = 2 * (w s a (x + y) + w s a (x - y)) by ring, key]
  simp only [w]
  rw [mul_div_mul_left _ _ (two_ne_zero)]

lemma Q_symm (s a p q : ℝ) : Q s a p q = Q s a q p := by
  unfold Q; rw [add_comm p q, abs_sub_comm, mul_comm]

/-- Bước rút gọn: `Q(p,q) ≤ Q(1,q)` khi `1 ≤ p ≤ q` (vì `φ(p+q)-φ(p)` và `φ(q-p)-φ(p)`
không tăng theo `p`). -/
theorem Q_le_Q1 {s a p q : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hp : 1 ≤ p) (hpq : p ≤ q) :
    Q s a p q ≤ Q s a 1 q := by
  have hq : 1 ≤ q := le_trans hp hpq
  have hWp := W_pos s a (show 0 ≤ p by linarith)
  have hW1 := W_pos s a (show (0:ℝ) ≤ 1 by norm_num)
  have hWq := W_pos s a (show 0 ≤ q by linarith)
  have t1 : W s a (p + q) * W s a 1 ≤ W s a (1 + q) * W s a p := by
    unfold W
    have e : Real.exp (a * (p + q)) * Real.exp (a * 1) =
        Real.exp (a * (1 + q)) * Real.exp (a * p) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hr : (1 + (p + q)) ^ s * (1 + 1) ^ s ≤ (1 + (1 + q)) ^ s * (1 + p) ^ s := by
      rw [← Real.mul_rpow (by linarith : (0:ℝ) ≤ 1 + (p + q)) (by norm_num : (0:ℝ) ≤ 1 + 1),
        ← Real.mul_rpow (by linarith : (0:ℝ) ≤ 1 + (1 + q)) (by linarith : (0:ℝ) ≤ 1 + p)]
      apply Real.rpow_le_rpow (by nlinarith) _ hs
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q by linarith) (show (0:ℝ) ≤ p - 1 by linarith)]
    calc (1 + (p + q)) ^ s * Real.exp (a * (p + q)) * ((1 + 1) ^ s * Real.exp (a * 1))
        = ((1 + (p + q)) ^ s * (1 + 1) ^ s) * (Real.exp (a * (p + q)) * Real.exp (a * 1)) := by
          ring
      _ ≤ ((1 + (1 + q)) ^ s * (1 + p) ^ s) * (Real.exp (a * (p + q)) * Real.exp (a * 1)) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by rw [e]; ring
  have t2 : W s a |q - p| ≤ W s a |q - 1| := by
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ q - p), abs_of_nonneg (by linarith : (0:ℝ) ≤ q - 1)]
    exact W_mono hs ha (by linarith) (by linarith)
  have t3 : W s a 1 ≤ W s a p := W_mono hs ha (by norm_num) hp
  have hW2 : 0 ≤ W s a |q - p| := (W_pos s a (abs_nonneg _)).le
  unfold Q
  rw [add_div, add_div]
  have hA : W s a (p + q) / (W s a p * W s a q) ≤ W s a (1 + q) / (W s a 1 * W s a q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right t1 hWq.le]
  have hB : W s a |q - p| / (W s a p * W s a q) ≤ W s a |q - 1| / (W s a 1 * W s a q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul t2 (mul_le_mul_of_nonneg_right t3 hWq.le) (by positivity) (by
      exact (W_pos s a (abs_nonneg _)).le)
    linarith
  rw [show (1:ℝ) + q = q + 1 by ring] at hA
  rw [show (q:ℝ) + 1 = 1 + q by ring] at hA
  linarith

/-- `Q(1,q) = Θ(q)` khi `q ≥ 1`. -/
theorem Q1_eq {s a q : ℝ} (hq : 1 ≤ q) : Q s a 1 q = Theta s a q := by
  unfold Q Theta W
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ q - 1)]
  have e1 : 1 + 1 / (q + 1) = (q + 2) / (q + 1) := by field_simp; ring
  have e2 : 1 - 1 / (q + 1) = q / (q + 1) := by field_simp; ring
  rw [e1, e2, Real.div_rpow (by linarith : (0:ℝ) ≤ q + 2) (by linarith : (0:ℝ) ≤ q + 1),
    Real.div_rpow (by linarith : (0:ℝ) ≤ q) (by linarith : (0:ℝ) ≤ q + 1),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have x1 : (1:ℝ) + (1 + q) = q + 2 := by ring
  have x2 : (1:ℝ) + (q - 1) = q := by ring
  have x3 : (1:ℝ) + 1 = 2 := by norm_num
  have ex1 : Real.exp (a * (1 + q)) = Real.exp (a * 1) * Real.exp (a * q) := by
    rw [← Real.exp_add]; congr 1; ring
  have ex2 : Real.exp (a * (q - 1)) = Real.exp (-2 * a) * (Real.exp (a * 1) * Real.exp (a * q)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [x1, x2, x3, ex1, ex2, show (1:ℝ) + q = q + 1 by ring]
  have h2 : (0:ℝ) < 2 ^ s := by positivity
  have h3 : (0:ℝ) < (q + 1) ^ s := Real.rpow_pos_of_pos (by linarith) _
  have h4 : (0:ℝ) < Real.exp (a * 1) := Real.exp_pos _
  have h5 : (0:ℝ) < Real.exp (a * q) := Real.exp_pos _
  field_simp

/-- Bất đẳng thức Hölder hai số hạng:
`(1+x)^s + c(1-x)^s ≤ 2^s (1 + c^{1/(1-s)})^{1-s}`. -/
theorem holder2 {s c x : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hc : 0 < c) (hx0 : -1 ≤ x)
    (hx1 : x ≤ 1) :
    (1 + x) ^ s + c * (1 - x) ^ s ≤ 2 ^ s * (1 + c ^ (1 / (1 - s))) ^ (1 - s) := by
  have h1s : 0 < 1 - s := by linarith
  set d := c ^ (1 / (1 - s)) with hd
  have hd0 : 0 < d := Real.rpow_pos_of_pos hc _
  have hdc : d ^ (1 - s) = c := by
    rw [hd, ← Real.rpow_mul hc.le, one_div, inv_mul_cancel₀ h1s.ne', Real.rpow_one]
  have hU : 0 < 1 + d := by linarith
  have A1 := Real.geom_mean_le_arith_mean2_weighted hs0 h1s.le
    (by linarith : (0:ℝ) ≤ (1 + x) / 2) (div_pos one_pos hU).le (by ring : s + (1 - s) = 1)
  have A2 := Real.geom_mean_le_arith_mean2_weighted hs0 h1s.le
    (by linarith : (0:ℝ) ≤ (1 - x) / 2) (div_pos hd0 hU).le (by ring : s + (1 - s) = 1)
  rw [Real.div_rpow (by linarith : (0:ℝ) ≤ 1 + x) (by norm_num : (0:ℝ) ≤ 2),
    Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) hU.le, Real.one_rpow] at A1
  rw [Real.div_rpow (by linarith : (0:ℝ) ≤ 1 - x) (by norm_num : (0:ℝ) ≤ 2),
    Real.div_rpow hd0.le hU.le, hdc] at A2
  have hU' : (1 + d) ≠ 0 := hU.ne'
  have hsum : s * ((1 + x) / 2) + (1 - s) * (1 / (1 + d)) +
      (s * ((1 - x) / 2) + (1 - s) * (d / (1 + d))) = 1 := by
    field_simp; ring
  have h2 : 0 < (2:ℝ) ^ s := by positivity
  have hUs : 0 < (1 + d) ^ (1 - s) := Real.rpow_pos_of_pos hU _
  have key : ((1 + x) ^ s + c * (1 - x) ^ s) / (2 ^ s * (1 + d) ^ (1 - s)) ≤ 1 := by
    have : ((1 + x) ^ s + c * (1 - x) ^ s) / (2 ^ s * (1 + d) ^ (1 - s)) =
        (1 + x) ^ s / 2 ^ s * (1 / (1 + d) ^ (1 - s)) +
          (1 - x) ^ s / 2 ^ s * (c / (1 + d) ^ (1 - s)) := by
      field_simp
    rw [this]; linarith
  rwa [div_le_one (mul_pos h2 hUs)] at key

lemma exp_pow_eq (s a : ℝ) :
    Real.exp (-2 * a) ^ (1 / (1 - s)) = Real.exp (-2 * a / (1 - s)) := by
  rw [← Real.exp_mul]; congr 1; ring

/-- `Θ(q) ≤ (1+e^{-2a/(1-s)})^{1-s}` (vế phải của (theta)). -/
theorem gnorm_le_B {s a x : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    (2:ℝ) ^ (-s) * g s (Real.exp (-2 * a)) x ≤ B s a := by
  have h := holder2 hs0 hs1 (Real.exp_pos (-2 * a)) hx0 hx1
  rw [exp_pow_eq] at h
  have h2 : (2:ℝ) ^ (-s) * 2 ^ s = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; simp
  have hpos : 0 < (2:ℝ) ^ (-s) := by positivity
  unfold g B
  calc (2:ℝ) ^ (-s) * ((1 + x) ^ s + Real.exp (-2 * a) * (1 - x) ^ s)
      ≤ (2:ℝ) ^ (-s) * (2 ^ s * (1 + Real.exp (-2 * a / (1 - s))) ^ (1 - s)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = _ := by rw [← mul_assoc, h2, one_mul]

theorem Theta_le_B {s a q : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hq : 0 ≤ q) :
    Theta s a q ≤ B s a := by
  rw [Theta_eq_g]
  have h1 : 0 < 1 / (q + 1) := by positivity
  have h2 : 1 / (q + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  exact gnorm_le_B hs0 hs1 (by linarith) h2

lemma E_facts {s a : ℝ} (hs1 : s < 1) (ha : 0 < a) :
    0 < Real.exp (-2 * (a / (1 - s))) ∧ Real.exp (-2 * (a / (1 - s))) < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  have : 0 < a / (1 - s) := div_pos ha (by linarith)
  linarith

lemma xs_pos {s a : ℝ} (hs1 : s < 1) (ha : 0 < a) : 0 < xs s a := by
  obtain ⟨h0, h1⟩ := E_facts hs1 ha
  unfold xs; apply div_pos <;> linarith

lemma xs_lt_one {s a : ℝ} (hs1 : s < 1) (ha : 0 < a) : xs s a < 1 := by
  obtain ⟨h0, h1⟩ := E_facts hs1 ha
  unfold xs; rw [div_lt_one (by linarith)]; linarith

/-- Đồng nhất thức tại điểm ngoặt: `2^{-s} g(x_*) = (1+e^{-2a/(1-s)})^{1-s}`. -/
theorem g_at_xs {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (2:ℝ) ^ (-s) * g s (Real.exp (-2 * a)) (xs s a) = B s a := by
  have h1s : 0 < 1 - s := by linarith
  set b := a / (1 - s) with hb'
  have hb : b * (1 - s) = a := div_mul_cancel₀ a h1s.ne'
  set E := Real.exp (-2 * b) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1E : 0 < 1 + E := by linarith
  have h1E' : 1 + E ≠ 0 := h1E.ne'
  have hx : xs s a = (1 - E) / (1 + E) := rfl
  have hp : 1 + xs s a = 2 / (1 + E) := by
    rw [hx, eq_div_iff h1E', add_mul, div_mul_cancel₀ _ h1E']; ring
  have hm : 1 - xs s a = 2 * E / (1 + E) := by
    rw [hx, eq_div_iff h1E', sub_mul, div_mul_cancel₀ _ h1E']; ring
  have hBE : B s a = (1 + E) ^ (1 - s) := by
    unfold B; congr 2; rw [hE, hb']; congr 1; ring
  rw [hBE]
  unfold g
  rw [hp, hm, Real.div_rpow (by norm_num : (0:ℝ) ≤ 2) h1E.le,
    Real.div_rpow (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hE0.le) h1E.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hE0.le]
  have hEs : Real.exp (-2 * a) * E ^ s = E := by
    rw [hE, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    linear_combination 2 * hb
  have h2 : (2:ℝ) ^ (-s) * (2:ℝ) ^ s = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have hsub : (1 + E) ^ (1 - s) = (1 + E) / (1 + E) ^ s := by
    rw [Real.rpow_sub h1E, Real.rpow_one]
  rw [hsub]
  have hEs' : (1 + E) ^ s > 0 := by positivity
  calc (2:ℝ) ^ (-s) * (2 ^ s / (1 + E) ^ s + Real.exp (-2 * a) * (2 ^ s * E ^ s / (1 + E) ^ s))
      = ((2:ℝ) ^ (-s) * 2 ^ s) * (1 + Real.exp (-2 * a) * E ^ s) / (1 + E) ^ s := by ring
    _ = (1 + E) / (1 + E) ^ s := by rw [h2, hEs]; ring

/-- Tính lõm của `g` (theo từng cặp điểm). -/
lemma g_conc {s c : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 ≤ c) {u v l : ℝ}
    (hu0 : -1 ≤ u) (hu1 : u ≤ 1) (hv0 : -1 ≤ v) (hv1 : v ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    l * g s c u + (1 - l) * g s c v ≤ g s c (l * u + (1 - l) * v) := by
  have H := (Real.concaveOn_rpow hs0 hs1).2
  have h1 := H (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ 1 + u))
    (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ 1 + v)) hl0 (by linarith : 0 ≤ 1 - l)
    (by ring : l + (1 - l) = 1)
  have h2 := H (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ 1 - u))
    (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ 1 - v)) hl0 (by linarith : 0 ≤ 1 - l)
    (by ring : l + (1 - l) = 1)
  simp only [smul_eq_mul] at h1 h2
  rw [show l * (1 + u) + (1 - l) * (1 + v) = 1 + (l * u + (1 - l) * v) by ring] at h1
  rw [show l * (1 - u) + (1 - l) * (1 - v) = 1 - (l * u + (1 - l) * v) by ring] at h2
  unfold g
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

lemma unimodal_left {G : ℝ → ℝ} {m x y : ℝ}
    (hconc : ∀ u v l : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ l → l ≤ 1 →
      l * G u + (1 - l) * G v ≤ G (l * u + (1 - l) * v))
    (hmax : ∀ z, 0 ≤ z → z ≤ 1 → G z ≤ G m) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hym : y ≤ m) : G x ≤ G y := by
  rcases eq_or_lt_of_le (hxy.trans hym) with h | h
  · have : x = y := le_antisymm hxy (by linarith)
    rw [this]
  · have hmx : 0 < m - x := by linarith
    have hmx' : m - x ≠ 0 := hmx.ne'
    have hl0 : 0 ≤ (m - y) / (m - x) := div_nonneg (by linarith) hmx.le
    have hl1 : (m - y) / (m - x) ≤ 1 := (div_le_one hmx).2 (by linarith)
    have hy : (m - y) / (m - x) * x + (1 - (m - y) / (m - x)) * m = y := by
      field_simp; ring
    have := hconc x m ((m - y) / (m - x)) hx0 (by linarith) hm0 hm1 hl0 hl1
    rw [hy] at this
    have hGx := hmax x hx0 (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hGx)]

lemma unimodal_right {G : ℝ → ℝ} {m x y : ℝ}
    (hconc : ∀ u v l : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ l → l ≤ 1 →
      l * G u + (1 - l) * G v ≤ G (l * u + (1 - l) * v))
    (hmax : ∀ z, 0 ≤ z → z ≤ 1 → G z ≤ G m) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hx1 : x ≤ 1) (hyx : y ≤ x) (hmy : m ≤ y) : G x ≤ G y := by
  rcases eq_or_lt_of_le (hmy.trans hyx) with h | h
  · have : x = y := le_antisymm (by linarith) hyx
    rw [this]
  · have hmx : 0 < x - m := by linarith
    have hmx' : x - m ≠ 0 := hmx.ne'
    have hl0 : 0 ≤ (y - m) / (x - m) := div_nonneg (by linarith) hmx.le
    have hl1 : (y - m) / (x - m) ≤ 1 := (div_le_one hmx).2 (by linarith)
    have hy : (y - m) / (x - m) * x + (1 - (y - m) / (x - m)) * m = y := by
      field_simp; ring
    have := hconc x m ((y - m) / (x - m)) (by linarith) hx1 hm0 hm1 hl0 hl1
    rw [hy] at this
    have hGx := hmax x (by linarith) hx1
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hGx)]

lemma G_conc {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∀ u v l : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ l → l ≤ 1 →
      l * ((2:ℝ) ^ (-s) * g s (Real.exp (-2 * a)) u) +
        (1 - l) * ((2:ℝ) ^ (-s) * g s (Real.exp (-2 * a)) v) ≤
      (2:ℝ) ^ (-s) * g s (Real.exp (-2 * a)) (l * u + (1 - l) * v) := by
  intro u v l hu0 hu1 hv0 hv1 hl0 hl1
  have h := g_conc hs0 hs1.le (Real.exp_pos (-2 * a)).le (by linarith : -1 ≤ u) hu1
    (by linarith : -1 ≤ v) hv1 hl0 hl1
  have hp : 0 < (2:ℝ) ^ (-s) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

lemma one_div_xs {s a : ℝ} (hs1 : s < 1) (ha : 0 < a) : 1 / (qs s a + 1) = xs s a := by
  unfold qs; rw [sub_add_cancel, one_div_one_div]

lemma qs_nonneg {s a : ℝ} (hs1 : s < 1) (ha : 0 < a) : 0 ≤ qs s a := by
  unfold qs
  have h0 := xs_pos hs1 ha; have h1 := xs_lt_one hs1 ha
  have : 1 ≤ 1 / xs s a := by rw [le_div_iff₀ h0]; linarith
  linarith

lemma inv_anti {q q' : ℝ} (hq : 0 ≤ q) (h : q ≤ q') : 1 / (q' + 1) ≤ 1 / (q + 1) :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Cực đại trên các số nguyên `q ≥ 1` của `Θ` đạt tại `q_-` hoặc `q_+`. -/
theorem Theta_le_M {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ha : 0 < a) (q : ℕ) (hq : 1 ≤ q) :
    Theta s a q ≤ max (Theta s a (qm s a)) (Theta s a (qp s a)) := by
  set G := fun z => (2:ℝ) ^ (-s) * g s (Real.exp (-2 * a)) z with hG
  have hconc := G_conc (a := a) hs0 hs1
  have hx0 := xs_pos hs1 ha
  have hx1 := xs_lt_one hs1 ha
  have hmax : ∀ z, 0 ≤ z → z ≤ 1 → G z ≤ G (xs s a) := by
    intro z hz0 hz1
    simp only [hG]
    rw [g_at_xs hs0 hs1]; exact gnorm_le_B hs0 hs1 (by linarith) hz1
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
  have hqs := qs_nonneg hs1 ha
  have hxsq := one_div_xs hs1 ha
  have zle : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have zpos : ∀ n : ℕ, 0 ≤ 1 / ((n:ℝ) + 1) := fun n => by positivity
  rcases le_or_gt (q:ℝ) (qs s a) with h | h
  · -- q ≤ q_*  ⇒  q ≤ q_- ≤ q_*
    have hf : q ≤ ⌊qs s a⌋₊ := Nat.le_floor h
    have hqm : qm s a = ⌊qs s a⌋₊ := by unfold qm; omega
    have hqm1 : ((qm s a : ℕ) : ℝ) ≤ qs s a := by rw [hqm]; exact Nat.floor_le hqs
    have hqm2 : (q:ℝ) ≤ (qm s a : ℕ) := by rw [hqm]; exact_mod_cast hf
    have := unimodal_right (G := G) (m := xs s a) (x := 1 / ((q:ℝ) + 1))
      (y := 1 / (((qm s a : ℕ) : ℝ) + 1)) hconc hmax hx0.le hx1.le (zle q)
      (inv_anti hq0 hqm2) (by rw [← hxsq]; exact inv_anti (Nat.cast_nonneg _) hqm1)
    rw [Theta_eq_g, Theta_eq_g]
    exact le_max_of_le_left this
  · -- q_* < q  ⇒  q_* ≤ q_+ ≤ q
    have hc : ⌈qs s a⌉₊ ≤ q := Nat.ceil_le.2 h.le
    have hqp : qp s a ≤ q := by unfold qp; omega
    have hqp1 : qs s a ≤ ((qp s a : ℕ) : ℝ) := by
      unfold qp
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hqp2 : ((qp s a : ℕ) : ℝ) ≤ q := by exact_mod_cast hqp
    have := unimodal_left (G := G) (m := xs s a) (x := 1 / ((q:ℝ) + 1))
      (y := 1 / (((qp s a : ℕ) : ℝ) + 1)) hconc hmax hx0.le hx1.le (zpos q)
      (inv_anti (Nat.cast_nonneg _) hqp2) (by rw [← hxsq]; exact inv_anti hqs hqp1)
    rw [Theta_eq_g, Theta_eq_g]
    exact le_max_of_le_right this

lemma one_le_abs_cast {x : ℤ} (hx : x ≠ 0) : (1:ℝ) ≤ |(x:ℝ)| := by
  have : (1:ℤ) ≤ |x| := Int.one_le_abs hx
  rw [← Int.cast_abs]; exact_mod_cast this

lemma abs_cast_nat (y : ℤ) : ∃ n : ℕ, |(y:ℝ)| = (n:ℝ) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg y)
  exact ⟨n, by rw [← Int.cast_abs, hn, Int.cast_natCast]⟩

/-- `D(x,y)/(2w(x)w(y)) ≤ Θ(max(|x|,|y|))` khi `x,y ≠ 0`, `s,a ≥ 0`. -/
theorem ratio_le_Theta {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ratio s a x y ≤ Theta s a n := by
  rw [ratio_eq]
  have h1 := one_le_abs_cast hx
  have h2 := one_le_abs_cast hy
  rcases le_total |(x:ℝ)| |(y:ℝ)| with h | h
  · obtain ⟨n, hn⟩ := abs_cast_nat y
    refine ⟨n, by exact_mod_cast (hn ▸ h2), ?_⟩
    rw [← hn, ← Q1_eq h2]; exact Q_le_Q1 hs ha h1 h
  · obtain ⟨n, hn⟩ := abs_cast_nat x
    refine ⟨n, by exact_mod_cast (hn ▸ h1), ?_⟩
    rw [Q_symm, ← hn, ← Q1_eq h1]; exact Q_le_Q1 hs ha h2 h

lemma ratio_one (s a : ℝ) (n : ℕ) (hn : 1 ≤ n) : ratio s a 1 n = Theta s a n := by
  rw [ratio_eq, ← Q1_eq (by exact_mod_cast hn : (1:ℝ) ≤ n)]
  congr 1 <;> simp

/-- [Mệnh đề mix, phần `a > 0`, `0 ≤ s < 1`]  Với `w = w_s w^{(a)}`:
cận trên đúng của `{1} ∪ {D(x,y)/(2w(x)w(y))}` (tức `C_w` theo (bil)) là
`max{1, Θ(q_-), Θ(q_+)}`, đạt được, và `≤ (1+e^{-2a/(1-s)})^{1-s}`. -/
theorem mix_Cw {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ha : 0 < a) :
    IsGreatest (Sset s a) (max 1 (max (Theta s a (qm s a)) (Theta s a (qp s a)))) ∧
      max 1 (max (Theta s a (qm s a)) (Theta s a (qp s a))) ≤ B s a := by
  have hqm : 1 ≤ qm s a := le_max_left _ _
  have hqp : 1 ≤ qp s a := le_max_left _ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases le_total 1 (max (Theta s a (qm s a)) (Theta s a (qp s a))) with h | h
    · rw [max_eq_right h]
      rcases le_total (Theta s a (qm s a)) (Theta s a (qp s a)) with h' | h'
      · rw [max_eq_right h']; exact Or.inr ⟨1, qp s a, one_ne_zero,
          by exact_mod_cast (show qp s a ≠ 0 by omega), (ratio_one s a _ hqp).symm⟩
      · rw [max_eq_left h']; exact Or.inr ⟨1, qm s a, one_ne_zero,
          by exact_mod_cast (show qm s a ≠ 0 by omega), (ratio_one s a _ hqm).symm⟩
    · rw [max_eq_left h]; exact Or.inl rfl
  · rintro r (rfl | ⟨x, y, hx, hy, rfl⟩)
    · exact le_max_left _ _
    · obtain ⟨n, hn, hle⟩ := ratio_le_Theta hs0 ha.le hx hy
      exact le_max_of_le_right (hle.trans (Theta_le_M hs0 hs1 ha n hn))
  · have h1 : (1:ℝ) ≤ B s a := by
      unfold B
      exact Real.one_le_rpow (by linarith [Real.exp_pos (-2 * a / (1 - s))]) (by linarith)
    exact max_le h1 (max_le (Theta_le_B hs0 hs1 (Nat.cast_nonneg _))
      (Theta_le_B hs0 hs1 (Nat.cast_nonneg _)))

/-- Tính nghiêm: nếu `0 < s < 1`, `x ∈ [0,1]`, `x ≠ x_*` thì `2^{-s} g(x) < B`. -/
theorem g_lt_B {s a x : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hne : x ≠ xs s a) : (2:ℝ) ^ (-s) * g s (Real.exp (-2 * a)) x < B s a := by
  have hX0 := xs_pos hs1 ha
  have hX1 := xs_lt_one hs1 ha
  have H := (Real.strictConcaveOn_rpow hs0 hs1).2
  have h1 := H (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ 1 + x))
    (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ 1 + xs s a))
    (by intro h; exact hne (by linarith)) (by norm_num : (0:ℝ) < 1 / 2)
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num)
  have h2 := H (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ 1 - x))
    (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ 1 - xs s a))
    (by intro h; exact hne (by linarith)) (by norm_num : (0:ℝ) < 1 / 2)
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  rw [show 1 / 2 * (1 + x) + 1 / 2 * (1 + xs s a) = 1 + (x + xs s a) / 2 by ring] at h1
  rw [show 1 / 2 * (1 - x) + 1 / 2 * (1 - xs s a) = 1 - (x + xs s a) / 2 by ring] at h2
  have hmid := gnorm_le_B (a := a) hs0.le hs1 (x := (x + xs s a) / 2) (by linarith) (by linarith)
  have hat := g_at_xs (a := a) hs0.le hs1
  have hc := Real.exp_pos (-2 * a)
  have hp : 0 < (2:ℝ) ^ (-s) := by positivity
  have hg : g s (Real.exp (-2 * a)) x + g s (Real.exp (-2 * a)) (xs s a) <
      2 * g s (Real.exp (-2 * a)) ((x + xs s a) / 2) := by
    unfold g; nlinarith [mul_lt_mul_of_pos_left h2 hc]
  have := mul_lt_mul_of_pos_left hg hp
  linarith

/-- [Mệnh đề mix, điều kiện dấu bằng]  Với `0 < s < 1`, `a > 0`:
dấu bằng trong (theta) xảy ra khi và chỉ khi `q_* ∈ ℕ`. -/
theorem mix_equality {s a : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    max 1 (max (Theta s a (qm s a)) (Theta s a (qp s a))) = B s a ↔ ∃ n : ℕ, qs s a = n := by
  have hB1 : 1 < B s a := by
    unfold B
    exact Real.one_lt_rpow (by linarith [Real.exp_pos (-2 * a / (1 - s))]) (by linarith)
  have hX0 := xs_pos hs1 ha
  have hX1 := xs_lt_one hs1 ha
  have hxsq := one_div_xs hs1 ha
  -- Θ(n) = B ⇒ q_* = n
  have key : ∀ n : ℕ, Theta s a n = B s a → qs s a = n := by
    intro n hn
    by_contra hne
    have hz : 1 / ((n:ℝ) + 1) ≠ xs s a := by
      intro h; apply hne
      rw [← hxsq] at h
      have h' : (n:ℝ) + 1 = qs s a + 1 := by
        have := congrArg (fun t => 1 / t) h
        simpa using this
      linarith
    have := g_lt_B hs0 hs1 ha (by positivity) (by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hz
    rw [← Theta_eq_g] at this
    linarith
  constructor
  · intro h
    have hM : max (Theta s a (qm s a)) (Theta s a (qp s a)) = B s a := by
      rcases le_total 1 (max (Theta s a (qm s a)) (Theta s a (qp s a))) with h' | h'
      · rwa [max_eq_right h'] at h
      · rw [max_eq_left h'] at h; linarith
    rcases max_choice (Theta s a (qm s a)) (Theta s a (qp s a)) with h' | h'
    · exact ⟨_, key _ (h' ▸ hM)⟩
    · exact ⟨_, key _ (h' ▸ hM)⟩
  · rintro ⟨n, hn⟩
    have hn1 : 1 ≤ n := by
      have : 0 < qs s a := by
        unfold qs
        have : 1 < 1 / xs s a := by rw [lt_div_iff₀ hX0]; linarith
        linarith
      rw [hn] at this
      exact_mod_cast this
    have hqm : qm s a = n := by
      unfold qm; rw [hn, Nat.floor_natCast]; omega
    have hT : Theta s a n = B s a := by
      rw [Theta_eq_g, show 1 / ((n:ℝ) + 1) = xs s a by rw [← hn, hxsq]]
      exact g_at_xs hs0.le hs1
    obtain ⟨hG, hle⟩ := mix_Cw hs0.le hs1 ha
    apply le_antisymm hle
    rw [← hT, ← hqm]
    exact le_max_of_le_right (le_max_left _ _)

/-- `Θ(q) < 2^{1-s}` khi `a = 0`, `0 < s < 1`, `q > 0`. -/
theorem Theta0_lt {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hq : 0 < q) :
    Theta s 0 q < (2:ℝ) ^ (1 - s) := by
  have H := (Real.strictConcaveOn_rpow hs0 hs1).2
  set x := 1 / (q + 1)
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    simp only [x]; rw [div_lt_one (by linarith)]; linarith
  have h1 := H (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ 1 + x))
    (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ 1 - x))
    (by intro h; linarith) (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (0:ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at h1
  rw [show 1 / 2 * (1 + x) + 1 / 2 * (1 - x) = 1 by ring, Real.one_rpow] at h1
  have hp : 0 < (2:ℝ) ^ (-s) := by positivity
  have e : (2:ℝ) ^ (1 - s) = 2 ^ (-s) * 2 := by
    rw [show 1 - s = -s + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [e]
  unfold Theta
  simp only [mul_zero, Real.exp_zero, one_mul]
  apply mul_lt_mul_of_pos_left _ hp
  linarith

theorem Theta_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => Theta s 0 n) atTop (𝓝 ((2:ℝ) ^ (1 - s))) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hA : Tendsto (fun n : ℕ => (1 + 1 / ((n:ℝ) + 1)) ^ s) atTop (𝓝 ((1 + 0) ^ s)) :=
    (tendsto_const_nhds.add h0).rpow_const (Or.inr hs.le)
  have hB : Tendsto (fun n : ℕ => (1 - 1 / ((n:ℝ) + 1)) ^ s) atTop (𝓝 ((1 - 0) ^ s)) :=
    (tendsto_const_nhds.sub h0).rpow_const (Or.inr hs.le)
  have hC := (hA.add (hB.const_mul (Real.exp (-2 * 0)))).const_mul ((2:ℝ) ^ (-s))
  have hv : (2:ℝ) ^ (-s) * ((1 + 0) ^ s + Real.exp (-2 * 0) * (1 - 0) ^ s) = 2 ^ (1 - s) := by
    simp only [add_zero, sub_zero, Real.one_rpow, mul_zero, Real.exp_zero, one_mul]
    rw [show 1 - s = -s + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    norm_num
  rw [hv] at hC
  exact hC

/-- [Mệnh đề mix, `C_{w_s} = 2^{1-s}` với `0 < s < 1`, và không đạt]
Cận trên đúng của tập (bil) cho `w_s` là `2^{1-s}`, và giá trị này không thuộc tập:
mọi tỉ số nguyên tử `D(x,y)/(2w(x)w(y))` (và tỉ số `1` khi có chỉ số `0`) đều `< 2^{1-s}`. -/
theorem poly_Cw {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsLUB (Sset s 0) ((2:ℝ) ^ (1 - s)) ∧ (2:ℝ) ^ (1 - s) ∉ Sset s 0 ∧
      ∀ r ∈ Sset s 0, r < (2:ℝ) ^ (1 - s) := by
  have h1 : (1:ℝ) < 2 ^ (1 - s) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hlt : ∀ r ∈ Sset s 0, r < (2:ℝ) ^ (1 - s) := by
    rintro r (rfl | ⟨x, y, hx, hy, rfl⟩)
    · exact h1
    · obtain ⟨n, hn, hle⟩ := ratio_le_Theta hs0.le le_rfl hx hy
      exact hle.trans_lt (Theta0_lt hs0 hs1 (by exact_mod_cast hn))
  refine ⟨⟨fun r hr => (hlt r hr).le, ?_⟩, fun h => lt_irrefl _ (hlt _ h), hlt⟩
  intro b hb
  apply le_of_tendsto (Theta_tendsto hs0)
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => hb (Or.inr ⟨1, n, one_ne_zero, by exact_mod_cast (show n ≠ 0 by omega),
    (ratio_one s 0 n hn).symm⟩)⟩

/-- Bổ đề trung bình: nếu mọi tỉ số `r_i < M` và các hệ số không âm có tổng dương thì
`Σ c_i r_i < M Σ c_i` (bước cuối của lập luận "không đạt" trên các cặp dãy). -/
theorem weighted_strict {ι : Type*} (S : Finset ι) (c r : ι → ℝ) (M : ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hpos : 0 < ∑ i ∈ S, c i) (hr : ∀ i ∈ S, r i < M) :
    ∑ i ∈ S, c i * r i < M * ∑ i ∈ S, c i := by
  rw [Finset.mul_sum]
  obtain ⟨j, hj, hcj⟩ : ∃ j ∈ S, 0 < c j := by
    by_contra h; push Not at h
    have : ∑ i ∈ S, c i ≤ 0 := Finset.sum_nonpos h
    linarith
  apply Finset.sum_lt_sum
  · intro i hi; rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hr i hi).le (hc i hi)
  · exact ⟨j, hj, by rw [mul_comm M]; exact mul_lt_mul_of_pos_left (hr j hj) hcj⟩

/-- [Mệnh đề mix, trường hợp `s ≥ 1`]  Với `w = w_s w^{(a)}`, `s ≥ 1`, `a ≥ 0`:
cận trên đúng của tập (bil) bằng `1`, tức `C_w = 1`. -/
theorem mix_s_ge_one {s a : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) : IsGreatest (Sset s a) 1 := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro r (rfl | ⟨x, y, hx, hy, rfl⟩)
  · exact le_rfl
  obtain ⟨n, hn, hle⟩ := ratio_le_Theta (s := s) (by linarith) ha hx hy
  refine hle.trans ?_
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  set x := 1 / ((n:ℝ) + 1)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    simp only [x]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have e1 : (2:ℝ) ^ (-s) * (1 + x) ^ s = ((1 + x) / 2) ^ s := by
    rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num)]; ring
  have e2 : (2:ℝ) ^ (-s) * (1 - x) ^ s = ((1 - x) / 2) ^ s := by
    rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num)]; ring
  have k1 : ((1 + x) / 2) ^ s ≤ ((1 + x) / 2) ^ (1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hs
  have k2 : ((1 - x) / 2) ^ s ≤ ((1 - x) / 2) ^ (1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hs
  rw [Real.rpow_one] at k1 k2
  have he : Real.exp (-2 * a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 := Real.exp_pos (-2 * a)
  have h3 : 0 ≤ ((1 - x) / 2) ^ s := Real.rpow_nonneg (by linarith) _
  have : Theta s a n = ((1 + x) / 2) ^ s + Real.exp (-2 * a) * ((1 - x) / 2) ^ s := by
    unfold Theta; rw [← e1, ← e2]; ring
  rw [this]
  nlinarith [mul_le_mul he k2 h3 zero_le_one]

/-- [Mệnh đề mix, `C_{w^{(a)}} = 1 + e^{-2a}`]  Với trọng mũ `w^{(a)}` (`s = 0`), `a ≥ 0`:
cận trên đúng của tập (bil) là `1 + e^{-2a}` và đạt tại `(x,y) = (1,1)`. -/
theorem exp_Cw {a : ℝ} (ha : 0 ≤ a) : IsGreatest (Sset 0 a) (1 + Real.exp (-2 * a)) := by
  have hT : ∀ q : ℝ, Theta 0 a q = 1 + Real.exp (-2 * a) := by
    intro q; unfold Theta; simp
  refine ⟨Or.inr ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩, ?_⟩
  · have := ratio_one 0 a 1 le_rfl
    simp only [Nat.cast_one] at this
    rw [this, hT]
  · rintro r (rfl | ⟨x, y, hx, hy, rfl⟩)
    · linarith [Real.exp_pos (-2 * a)]
    · obtain ⟨n, hn, hle⟩ := ratio_le_Theta le_rfl ha hx hy
      exact hle.trans (le_of_eq (hT _))

end S4.Mix

/-! ## Nối với `C_w` của Định lý 2.2 (`C_w` = phần tử nhỏ nhất của `bilinBounds w`) -/

namespace S4Link

open S4.Mix S2S3a.Bilin

theorem w_nonneg' {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (n : ℤ) : 1 ≤ S4.Mix.w s a n := by
  have h : 0 ≤ |(n : ℝ)| := abs_nonneg _
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) hs)
    (Real.one_le_exp (mul_nonneg ha h))

theorem w_zero' (s a : ℝ) : S4.Mix.w s a 0 = 1 := by simp [S4.Mix.w, W]

theorem w_neg' (s a : ℝ) (n : ℤ) : S4.Mix.w s a (-n) = S4.Mix.w s a n := by
  simp [S4.Mix.w]

/-- `Sset = {1} ∪ ratioSet`. -/
theorem Sset_eq (s a : ℝ) : Sset s a = insert 1 (ratioSet (S4.Mix.w s a)) := by
  have key : ∀ x y : ℤ, ratio s a x y =
      D (S4.Mix.w s a) x y / (2 * d (S4.Mix.w s a) x * d (S4.Mix.w s a) y) := fun x y => by
    unfold ratio D d
    rw [w_neg', w_neg', min_self, min_self, mul_assoc, show -x + y = y - x by ring]
  ext r
  simp only [Sset, ratioSet, Set.mem_setOf_eq, Set.mem_insert_iff, key]

/-- Cận trên đúng của `Sset` chính là `C_w`. -/
theorem Cw_of_Sset {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) {M : ℝ} (h : IsLUB (Sset s a) M) :
    IsLeast (bilinBounds (S4.Mix.w s a)) M := by
  rw [Sset_eq] at h
  have hne : (ratioSet (S4.Mix.w s a)).Nonempty := ⟨_, 1, 1, one_ne_zero, one_ne_zero, rfl⟩
  have hb : BddAbove (ratioSet (S4.Mix.w s a)) := ⟨M, fun r hr => h.1 (Set.mem_insert_of_mem _ hr)⟩
  have hS := isLUB_csSup hne hb
  have := bilin_formula (w_nonneg' hs ha) (w_zero' s a) hS
  rwa [(hS.insert 1).unique h] at this

/-- (mixed) `C_{w^{(a)}} = 1 + e^{-2a}`. -/
theorem Cw_exp {a : ℝ} (ha : 0 ≤ a) :
    IsLeast (bilinBounds (S4.Mix.w 0 a)) (1 + Real.exp (-2 * a)) :=
  Cw_of_Sset le_rfl ha (exp_Cw ha).isLUB

/-- (mixed) `C_{w_s} = 2^{1-s}`, `0 ≤ s < 1`. -/
theorem Cw_poly {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IsLeast (bilinBounds (S4.Mix.w s 0)) ((2:ℝ) ^ (1 - s)) := by
  rcases hs0.eq_or_lt with rfl | h
  · have := Cw_exp (a := 0) le_rfl
    norm_num at this ⊢
    exact this
  · exact Cw_of_Sset hs0 le_rfl (poly_Cw h hs1).1

/-- `C_w = 1` khi `s ≥ 1`. -/
theorem Cw_s_ge_one {s a : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) :
    IsLeast (bilinBounds (S4.Mix.w s a)) 1 :=
  Cw_of_Sset (by linarith) ha (mix_s_ge_one hs ha).isLUB

/-- (theta) `C_w = max{1, Θ(q_-), Θ(q_+)}`. -/
theorem Cw_theta {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ha : 0 < a) :
    IsLeast (bilinBounds (S4.Mix.w s a))
      (max 1 (max (Theta s a (qm s a)) (Theta s a (qp s a)))) :=
  Cw_of_Sset hs0 ha.le (mix_Cw hs0 hs1 ha).1.isLUB

end S4Link

#print axioms S4Link.Cw_exp
#print axioms S4Link.Cw_poly
#print axioms S4Link.Cw_s_ge_one
#print axioms S4Link.Cw_theta
#print axioms S4.Mix.ratio_eq
#print axioms S4.Mix.Q_le_Q1
#print axioms S4.Mix.Q1_eq
#print axioms S4.Mix.holder2
#print axioms S4.Mix.g_at_xs
#print axioms S4.Mix.xs_eq_tanh
#print axioms S4.Mix.Theta_le_M
#print axioms S4.Mix.mix_Cw
#print axioms S4.Mix.mix_equality
#print axioms S4.Mix.poly_Cw
#print axioms S4.Mix.mix_s_ge_one
#print axioms S4.Mix.exp_Cw
#print axioms S4.Mix.weighted_strict

