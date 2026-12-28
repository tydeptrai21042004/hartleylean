import KQ5_1_DinhLy_spec
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Trigonometric

/-!
# S5 — Ví dụ `resol`: nghịch đảo của `u = e_0 − γ e_1`

Cho `0 < |γ| < 1/√2`, `θ = π/4` (γ > 0) hoặc `5π/4` (γ < 0), `b = arcosh(1/(√2|γ|))`,
`s = √(1 − 2γ²)`. Ta chứng minh
* `ψ_t(u) = 1 − γ cas t = 1 − √2|γ| cos(t − θ)` với mọi `t ∈ ℂ`, và các không điểm của
  `ψ_t(u)` đúng là `θ ± ib` theo môđun `2π`; do đó `ψ_t(u)` có không điểm trong dải
  `|Im t| ≤ a` khi và chỉ khi `b ≤ a`;
* dãy `v(n) = cas(nθ) e^{-b|n|}/s` thỏa `u ⋆ v = e_0` (tích Hartley `(def)`, tính trực tiếp).
-/

open Real

namespace DCP2.S5.Resol

variable (γ : ℝ)

/-- `θ = π/4` nếu `γ > 0`, `θ = 5π/4` nếu `γ < 0`. -/
noncomputable def θ : ℝ := if 0 < γ then π / 4 else 5 * π / 4
/-- `b = arcosh(1/(√2|γ|))`. -/
noncomputable def b : ℝ := Real.arcosh (1 / (Real.sqrt 2 * |γ|))
/-- `s = √(1 − 2γ²)`. -/
noncomputable def s : ℝ := Real.sqrt (1 - 2 * γ ^ 2)

/-- `u = e_0 − γ e_1`. -/
noncomputable def u (n : ℤ) : ℝ := if n = 0 then 1 else if n = 1 then -γ else 0

/-- Ứng viên nghịch đảo `v(n) = cas(nθ) e^{-b|n|}/s`. -/
noncomputable def v (n : ℤ) : ℝ :=
  (Real.cos (n * θ γ) + Real.sin (n * θ γ)) * Real.exp (-(b γ) * |(n : ℝ)|) / s γ

/-- Chập `(u*v)(n) = Σ_{k∈S} u(k) v(n-k)` với `u` có giá trong `S`. -/
def conv (S : Finset ℤ) (f g : ℤ → ℝ) (n : ℤ) : ℝ := ∑ k ∈ S, f k * g (n - k)
/-- Phản xạ `Rf(n) = f(-n)`. -/
def R (f : ℤ → ℝ) (n : ℤ) : ℝ := f (-n)
/-- Tích Hartley `(def)`: `u ⋆ v = ½(u*v + Ru*v + u*Rv − Ru*Rv)`, với `u` có giá trong `S`
(khi đó `Ru` có giá trong `−S`). -/
noncomputable def hstar (S : Finset ℤ) (f g : ℤ → ℝ) (n : ℤ) : ℝ :=
  (conv S f g n + conv (S.image (fun k => -k)) (R f) g n + conv S f (R g) n
    - conv (S.image (fun k => -k)) (R f) (R g) n) / 2

section facts
variable {γ}

lemma sqrt2_pos : 0 < Real.sqrt 2 := by positivity
lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- `κ = cos θ = sin θ`, `γκ = √2|γ|/2`. -/
lemma cos_sin_theta (hγ : γ ≠ 0) :
    Real.sin (θ γ) = Real.cos (θ γ) ∧ γ * Real.cos (θ γ) = Real.sqrt 2 * |γ| / 2 ∧
      Real.sqrt 2 * |γ| * Real.cos (θ γ) = γ := by
  unfold θ
  split_ifs with h
  · rw [Real.cos_pi_div_four, Real.sin_pi_div_four, abs_of_pos h]
    exact ⟨rfl, by ring, by linear_combination γ / 2 * sqrt2_sq⟩
  · have h' : γ < 0 := lt_of_le_of_ne (not_lt.1 h) hγ
    have e : 5 * π / 4 = π / 4 + π := by ring
    rw [e, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four,
      abs_of_neg h']
    exact ⟨rfl, by ring, by linear_combination γ / 2 * sqrt2_sq⟩

lemma one_lt_arg (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) :
    1 < 1 / (Real.sqrt 2 * |γ|) := by
  have : Real.sqrt 2 * |γ| < 1 := by
    rw [lt_div_iff₀ sqrt2_pos] at h1; linarith
  rw [lt_div_iff₀ (by positivity)]; linarith

lemma b_pos (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) : 0 < b γ :=
  Real.arcosh_pos (one_lt_arg h0 h1)

lemma cosh_b (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) :
    Real.cosh (b γ) = 1 / (Real.sqrt 2 * |γ|) :=
  Real.cosh_arcosh (one_lt_arg h0 h1).le

/-- Đồng nhất thức then chốt: `γκ(e^b + e^{-b}) = 1`. -/
lemma key (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) :
    γ * Real.cos (θ γ) * (Real.exp (b γ) + Real.exp (-(b γ))) = 1 := by
  have hc := cosh_b h0 h1
  rw [Real.cosh_eq] at hc
  rw [(cos_sin_theta (abs_pos.1 h0)).2.1]
  have : Real.exp (b γ) + Real.exp (-(b γ)) = 2 / (Real.sqrt 2 * |γ|) := by
    linear_combination 2 * hc
  rw [this]; field_simp

/-- `s = (e^b − e^{-b})/(e^b + e^{-b})`. -/
lemma s_eq (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) :
    s γ = (Real.exp (b γ) - Real.exp (-(b γ))) / (Real.exp (b γ) + Real.exp (-(b γ))) := by
  have hb := b_pos h0 h1
  set P := Real.exp (b γ); set Q := Real.exp (-(b γ))
  have hP : 0 < P := Real.exp_pos _
  have hQ : 0 < Q := Real.exp_pos _
  have hPQ : P * Q = 1 := by rw [← Real.exp_add]; simp
  have hlt : Q < P := Real.exp_lt_exp.2 (by linarith)
  have hk := key h0 h1
  have hcs := (cos_sin_theta (abs_pos.1 h0)).2.1
  -- γ² = 2(γκ)², γκ = 1/(P+Q)
  have hgk : γ * Real.cos (θ γ) = 1 / (P + Q) := by
    rw [eq_div_iff (by positivity)]; exact hk
  have hγ2 : γ ^ 2 = 2 * (γ * Real.cos (θ γ)) ^ 2 := by
    rw [hcs, div_pow, mul_pow, sqrt2_sq, sq_abs]; ring
  have hnn : 0 ≤ (P - Q) / (P + Q) := div_nonneg (by linarith) (by linarith)
  rw [s, ← Real.sqrt_sq hnn]
  congr 1
  rw [hγ2, hgk]
  field_simp
  linear_combination 4 * hPQ

end facts

/-- `ψ_t(u) = Σ_n u(n) cas(nt)`, `t ∈ ℂ` (công thức `(char)`; `u` có giá trong `{0,1}`). -/
noncomputable def psi (t : ℂ) : ℂ :=
  ∑ n ∈ ({0, 1} : Finset ℤ), (u γ n : ℂ) * (Complex.cos (n * t) + Complex.sin (n * t))

/-- [Ví dụ resol] `ψ_t(u) = 1 − √2|γ| cos(t − θ)` với mọi `t ∈ ℂ`. -/
theorem psi_eq (hγ : γ ≠ 0) (t : ℂ) :
    psi γ t = 1 - (Real.sqrt 2 * |γ| : ℝ) * Complex.cos (t - θ γ) := by
  obtain ⟨hs, -, hc⟩ := cos_sin_theta hγ
  have u0 : u γ 0 = 1 := by simp [u]
  have u1 : u γ 1 = -γ := by simp [u]
  simp only [psi]
  rw [Finset.sum_pair (by decide), u0, u1]
  simp only [Int.cast_zero, zero_mul, Complex.cos_zero, Complex.sin_zero, Int.cast_one, one_mul,
    Complex.cos_sub]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hs]
  have hc' : ((Real.sqrt 2 * |γ| : ℝ) : ℂ) * (Real.cos (θ γ) : ℂ) = (γ : ℂ) := by
    rw [← Complex.ofReal_mul, hc]
  push_cast at hc' ⊢
  linear_combination (Complex.cos t + Complex.sin t) * hc'

/-- [Ví dụ resol] Các không điểm của `ψ_t(u)` là `θ ± ib` theo môđun `2π`. -/
theorem psi_zero_iff (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) (t : ℂ) :
    psi γ t = 0 ↔ ∃ k : ℤ, t = θ γ + b γ * Complex.I + 2 * k * π ∨
      t = θ γ - b γ * Complex.I + 2 * k * π := by
  rw [psi_eq γ (abs_pos.1 h0)]
  have hc := cosh_b h0 h1
  have hne : (Real.sqrt 2 * |γ| : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 * |γ| := by positivity
    exact_mod_cast this.ne'
  have step : (1 - (Real.sqrt 2 * |γ| : ℝ) * Complex.cos (t - θ γ) = 0) ↔
      Complex.cos (b γ * Complex.I) = Complex.cos (t - θ γ) := by
    rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, hc]
    push_cast
    constructor
    · intro h; rw [div_eq_iff hne]; linear_combination h
    · intro h; rw [← h, mul_one_div_cancel hne, sub_self]
  rw [step, Complex.cos_eq_cos_iff]
  constructor
  · rintro ⟨k, hk | hk⟩
    · exact ⟨k, Or.inl (by linear_combination hk)⟩
    · exact ⟨k, Or.inr (by linear_combination hk)⟩
  · rintro ⟨k, hk | hk⟩
    · exact ⟨k, Or.inl (by linear_combination hk)⟩
    · exact ⟨k, Or.inr (by linear_combination hk)⟩

/-- [Ví dụ resol] `ψ_t(u)` có không điểm trong dải `Σ = {|Im t| ≤ a}` khi và chỉ khi `b ≤ a`;
theo Định lý spec (phổ = ảnh của `ψ`), đó là điều kiện `u` không khả nghịch. -/
theorem zero_in_strip_iff (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) (a : ℝ) :
    (∃ t : ℂ, |t.im| ≤ a ∧ psi γ t = 0) ↔ b γ ≤ a := by
  have hb := b_pos h0 h1
  constructor
  · rintro ⟨t, ht, hz⟩
    obtain ⟨k, hk | hk⟩ := (psi_zero_iff γ h0 h1 t).1 hz
    · have : t.im = b γ := by rw [hk]; simp
      rw [this, abs_of_pos hb] at ht; exact ht
    · have : t.im = -b γ := by rw [hk]; simp
      rw [this, abs_neg, abs_of_pos hb] at ht; exact ht
  · intro hba
    refine ⟨θ γ + b γ * Complex.I, ?_, (psi_zero_iff γ h0 h1 _).2 ⟨0, Or.inl (by simp)⟩⟩
    simp [abs_of_pos hb, hba]

/-- [Ví dụ resol, công thức (inv)] `u ⋆ v = e_0`, tức `v = u⁻¹` trong đại số Hartley. -/
theorem hstar_inverse (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) (n : ℤ) :
    hstar ({0, 1} : Finset ℤ) (u γ) (v γ) n = if n = 0 then 1 else 0 := by
  have hb := b_pos h0 h1
  obtain ⟨hs, -, -⟩ := cos_sin_theta (abs_pos.1 h0)
  have hk := key h0 h1
  have hseq := s_eq h0 h1
  set P := Real.exp (b γ) with hPdef
  set Q := Real.exp (-(b γ)) with hQdef
  have hP : 0 < P := Real.exp_pos _
  have hQ : 0 < Q := Real.exp_pos _
  have hPQ : P * Q = 1 := by rw [hPdef, hQdef, ← Real.exp_add]; simp
  have hspos : 0 < s γ := by rw [hseq]; exact div_pos (by
    have := Real.exp_lt_exp.2 (show -(b γ) < b γ by linarith); linarith) (by linarith)
  -- the Hartley product reduces to a three-term recurrence
  have u0 : u γ 0 = 1 := by simp [u]
  have u1 : u γ 1 = -γ := by simp [u]
  have hred : hstar ({0, 1} : Finset ℤ) (u γ) (v γ) n =
      v γ n - γ / 2 * (v γ (n - 1) + v γ (1 - n) + v γ (n + 1) - v γ (-n - 1)) := by
    simp only [hstar, conv, R]
    rw [Finset.image_insert, Finset.image_singleton, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [neg_zero, sub_zero, neg_neg, u0, u1]
    ring_nf
  rw [hred]
  set κ := Real.cos (θ γ)
  -- trigonometric shifts
  have v1 : v γ (n - 1) + v γ (1 - n) =
      2 * κ * (Real.cos (n * θ γ) + Real.sin (n * θ γ)) * Real.exp (-(b γ) * |(n : ℝ) - 1|) / s γ := by
    simp only [v]; push_cast
    rw [show ((1 : ℝ) - n) = -((n : ℝ) - 1) by ring, abs_neg, neg_mul ((n : ℝ) - 1) (θ γ), Real.cos_neg,
      Real.sin_neg, show ((n : ℝ) - 1) * θ γ = n * θ γ - θ γ by ring, Real.cos_sub, Real.sin_sub,
      hs]
    ring
  have v2 : v γ (n + 1) - v γ (-n - 1) =
      2 * κ * (Real.cos (n * θ γ) + Real.sin (n * θ γ)) * Real.exp (-(b γ) * |(n : ℝ) + 1|) / s γ := by
    simp only [v]; push_cast
    rw [show (-(n : ℝ) - 1) = -((n : ℝ) + 1) by ring, abs_neg, neg_mul ((n : ℝ) + 1) (θ γ), Real.cos_neg, Real.sin_neg,
      show ((n : ℝ) + 1) * θ γ = n * θ γ + θ γ by ring, Real.cos_add, Real.sin_add, hs]
    ring
  rw [show v γ (n - 1) + v γ (1 - n) + v γ (n + 1) - v γ (-n - 1) =
    (v γ (n - 1) + v γ (1 - n)) + (v γ (n + 1) - v γ (-n - 1)) by ring, v1, v2]
  simp only [v]
  have hgk : γ * κ = 1 / (P + Q) := by rw [eq_div_iff (by positivity)]; exact hk
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · -- n ≤ -1
    have hn' : (n : ℝ) ≤ -1 := by
      have : n ≤ -1 := by omega
      exact_mod_cast this
    rw [if_neg hn.ne, abs_of_neg (by linarith : (n : ℝ) < 0),
      abs_of_neg (by linarith : (n : ℝ) - 1 < 0), abs_of_nonpos (by linarith : (n : ℝ) + 1 ≤ 0)]
    have e1 : Real.exp (-(b γ) * -((n : ℝ) - 1)) = Real.exp (-(b γ) * -(n : ℝ)) * Q := by
      rw [hQdef, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(b γ) * -((n : ℝ) + 1)) = Real.exp (-(b γ) * -(n : ℝ)) * P := by
      rw [hPdef, ← Real.exp_add]; ring_nf
    rw [e1, e2]
    generalize Real.exp (-(b γ) * -(n : ℝ)) = E
    generalize Real.cos (n * θ γ) = Cn
    generalize Real.sin (n * θ γ) = Sn
    field_simp
    linear_combination (-(Cn + Sn) * E) * hk
  · -- n = 0
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, abs_zero, mul_zero,
      Real.exp_zero, zero_sub, abs_neg, abs_one, zero_add, if_true, add_zero, mul_one,
      sub_zero, neg_mul, ite_true]
    have hs' : s γ = 1 - 2 * (γ * κ) * Q := by
      rw [hseq, hgk]; field_simp; ring
    rw [← hQdef]
    field_simp
    rw [hs']
    ring
  · -- n ≥ 1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [if_neg hn.ne', abs_of_pos (by linarith : (0 : ℝ) < n),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1),
      abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
    have e1 : Real.exp (-(b γ) * ((n : ℝ) - 1)) = Real.exp (-(b γ) * (n : ℝ)) * P := by
      rw [hPdef, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(b γ) * ((n : ℝ) + 1)) = Real.exp (-(b γ) * (n : ℝ)) * Q := by
      rw [hQdef, ← Real.exp_add]; ring_nf
    rw [e1, e2]
    generalize Real.exp (-(b γ) * (n : ℝ)) = E
    generalize Real.cos (n * θ γ) = Cn
    generalize Real.sin (n * θ γ) = Sn
    field_simp
    linear_combination (-(Cn + Sn) * E) * hk

end DCP2.S5.Resol

#print axioms DCP2.S5.Resol.psi_eq
#print axioms DCP2.S5.Resol.psi_zero_iff
#print axioms DCP2.S5.Resol.zero_in_strip_iff
#print axioms DCP2.S5.Resol.s_eq
#print axioms DCP2.S5.Resol.hstar_inverse



/-!
# S5 — Ví dụ `resol`: hai chuẩn dạng đóng của `u⁻¹`

Với `v(n) = cas(nθ) e^{-b|n|}/s` (`θ = π/4` hoặc `5π/4`, `s > 0`), trọng `w^{(a)}(n) = e^{a|n|}`,
`0 ≤ a < b`, `r = e^{a-b}`:
* `‖v‖_{1,w} = Σ |v(n)| e^{a|n|} = (1 + √2 r + r²)/((1 − r²) s)`;
* `J v(n) = α v(n) + β v(-n) = e^{inθ} e^{-b|n|}/s` và
  `‖v‖_{J,w} = Σ |Jv(n)| e^{a|n|} = (1 + r)/((1 − r) s)`.
(Các hàm dùng ở đây trùng định nghĩa `v` trong namespace `Resol` ở trên, với `s = √(1-2γ²)`.)

Phần `casAbs`/chu kỳ 4 được lấy lại (đổi tên không gian) từ `DCP/Numerics.lean`.
-/

open Real Finset

namespace DCP2.S5.ResolNorm

/-- `|cas(πn/4)|`. -/
noncomputable def casAbs (n : ℤ) : ℝ := |Real.cos (π * n / 4) + Real.sin (π * n / 4)|

theorem casAbs_add_four (n : ℤ) : casAbs (n + 4) = casAbs n := by
  unfold casAbs
  have : π * ((n + 4 : ℤ) : ℝ) / 4 = π * n / 4 + π := by push_cast; ring
  rw [this, Real.cos_add_pi, Real.sin_add_pi, ← neg_add, abs_neg]

theorem casAbs_le (n : ℤ) : casAbs n ≤ 2 := by
  unfold casAbs
  calc _ ≤ |Real.cos (π * n / 4)| + |Real.sin (π * n / 4)| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

theorem casAbs_nonneg (n : ℤ) : 0 ≤ casAbs n := abs_nonneg _

lemma s2 : Real.sqrt 2 / 2 + Real.sqrt 2 / 2 = Real.sqrt 2 := by ring

theorem casAbs_0 : casAbs 0 = 1 := by simp [casAbs]
theorem casAbs_1 : casAbs 1 = Real.sqrt 2 := by
  simp only [casAbs, Int.cast_one, mul_one, Real.cos_pi_div_four, Real.sin_pi_div_four, s2]
  exact abs_of_nonneg (Real.sqrt_nonneg _)
theorem casAbs_2 : casAbs 2 = 1 := by
  simp only [casAbs, Int.cast_ofNat]
  rw [show π * 2 / 4 = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
theorem casAbs_3 : casAbs 3 = 0 := by
  simp only [casAbs, Int.cast_ofNat]
  rw [show π * 3 / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four]; simp
theorem casAbs_m1 : casAbs (-1) = 0 := by
  simp only [casAbs, Int.cast_neg, Int.cast_one]
  rw [show π * -1 / 4 = -(π / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]; simp
theorem casAbs_m2 : casAbs (-2) = 1 := by
  simp only [casAbs, Int.cast_neg, Int.cast_ofNat]
  rw [show π * -2 / 4 = -(π / 2) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
theorem casAbs_m3 : casAbs (-3) = Real.sqrt 2 := by
  simp only [casAbs, Int.cast_neg, Int.cast_ofNat]
  rw [show π * -3 / 4 = -(π - π / 4) by ring, Real.cos_neg, Real.sin_neg, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [show -(√2 / 2) + -(√2 / 2) = -√2 by ring, abs_neg]
  exact abs_of_nonneg (Real.sqrt_nonneg _)
theorem casAbs_m4 : casAbs (-4) = 1 := by
  have := casAbs_add_four (-4); simp only [show (-4 : ℤ) + 4 = 0 by norm_num, casAbs_0] at this
  exact this.symm

/-- A summable sequence with `f(n+4) = r f(n)`, `r ≠ 1`, sums to `(Σ_{j<4} f j)/(1-r)`. -/
theorem tsum_of_period4 (f : ℕ → ℝ) (r : ℝ) (hr : r ≠ 1) (hf : Summable f)
    (hper : ∀ n, f (n + 4) = r * f n) :
    ∑' n, f n = (∑ j ∈ range 4, f j) / (1 - r) := by
  have h := hf.sum_add_tsum_nat_add 4
  simp only [hper] at h
  rw [tsum_mul_left] at h
  have h1 : 1 - r ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
  rw [eq_div_iff h1]; linear_combination -h

theorem summable_bound (g : ℕ → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hg : ∀ n, |g n| ≤ 2 * t ^ n) : Summable g :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one ht0 ht1).mul_left 2)
    (fun n => by rw [Real.norm_eq_abs]; exact hg n)

/-- Remark 4.5: `Σ_{n∈ℤ} |cas(πn/4)| t^{|n|} = 1 + (√2t + 2t² + √2t³ + 2t⁴)/(1 − t⁴)`. -/
theorem inverse_norm_closed_form {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n : ℤ => casAbs n * t ^ n.natAbs)
      (1 + (Real.sqrt 2 * t + 2 * t ^ 2 + Real.sqrt 2 * t ^ 3 + 2 * t ^ 4) / (1 - t ^ 4)) := by
  have ht4 : t ^ 4 < 1 := pow_lt_one₀ ht0 ht1 (by norm_num)
  have ht4' : t ^ 4 ≠ 1 := ht4.ne
  have hden : (1 - t ^ 4) ≠ 0 := by linarith
  -- nonnegative indices
  set f : ℕ → ℝ := fun n => casAbs n * t ^ n with hfdef
  have hfs : Summable f := summable_bound f ht0 ht1 (fun n => by
    simp only [f, abs_mul, abs_of_nonneg (casAbs_nonneg _), abs_pow, abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_right (casAbs_le _) (by positivity))
  have hfp : ∀ n, f (n + 4) = t ^ 4 * f n := by
    intro n; simp only [f]; push_cast; rw [casAbs_add_four]; ring
  have hF := tsum_of_period4 f (t ^ 4) ht4' hfs hfp
  -- negative indices
  set g : ℕ → ℝ := fun n => casAbs (-(n + 1 : ℤ)) * t ^ (n + 1) with hgdef
  have hgs : Summable g := summable_bound g ht0 ht1 (fun n => by
    simp only [g, abs_mul, abs_of_nonneg (casAbs_nonneg _), abs_pow, abs_of_nonneg ht0]
    calc casAbs _ * t ^ (n + 1) ≤ 2 * t ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (casAbs_le _) (by positivity)
      _ ≤ 2 * t ^ n := by
          have h' : t ^ (n + 1) ≤ t ^ n := pow_le_pow_of_le_one ht0 ht1.le (by omega)
          linarith)
  have hgp : ∀ n, g (n + 4) = t ^ 4 * g n := by
    intro n; simp only [g]
    have : (-(((n + 4 : ℕ) : ℤ) + 1)) + 4 = -((n : ℤ) + 1) := by push_cast; ring
    rw [← casAbs_add_four (-(((n + 4 : ℕ) : ℤ) + 1)), this]; ring
  have hG := tsum_of_period4 g (t ^ 4) ht4' hgs hgp
  have h1 : HasSum (fun n : ℕ => casAbs (n : ℤ) * t ^ (n : ℤ).natAbs) (∑' n, f n) := by
    have : (fun n : ℕ => casAbs (n : ℤ) * t ^ (n : ℤ).natAbs) = f := by
      funext n; simp only [f]; rw [show (n : ℤ).natAbs = n by first | rfl | omega | simp]
    rw [this]; exact hfs.hasSum
  have h2 : HasSum (fun n : ℕ => casAbs (-((n : ℤ) + 1)) * t ^ (-((n : ℤ) + 1)).natAbs)
      (∑' n, g n) := by
    have : (fun n : ℕ => casAbs (-((n : ℤ) + 1)) * t ^ (-((n : ℤ) + 1)).natAbs) = g := by
      funext n; simp only [g]; rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by first | rfl | omega | simp]
    rw [this]; exact hgs.hasSum
  have hsum := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => casAbs n * t ^ n.natAbs) h1 h2
  convert hsum using 1
  rw [hF, hG]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, f, g]
  have c1 : casAbs ((1 : ℕ) : ℤ) = Real.sqrt 2 := casAbs_1
  have c2 : casAbs ((2 : ℕ) : ℤ) = 1 := casAbs_2
  have c3 : casAbs ((3 : ℕ) : ℤ) = 0 := casAbs_3
  have c0 : casAbs ((0 : ℕ) : ℤ) = 1 := casAbs_0
  have d0 : casAbs (-(((0:ℕ):ℤ) + 1)) = 0 := by simpa using casAbs_m1
  have d1 : casAbs (-(((1:ℕ):ℤ) + 1)) = 1 := by simpa using casAbs_m2
  have d2 : casAbs (-(((2:ℕ):ℤ) + 1)) = Real.sqrt 2 := by
    rw [show -(((2:ℕ):ℤ) + 1) = -3 by norm_num]; exact casAbs_m3
  have d3 : casAbs (-(((3:ℕ):ℤ) + 1)) = 1 := by
    rw [show -(((3:ℕ):ℤ) + 1) = -4 by norm_num]; exact casAbs_m4
  rw [c0, c1, c2, c3, d0, d1, d2, d3]
  field_simp
  ring

/-! ### Áp dụng cho `u⁻¹` -/

/-- `v(n) = cas(nθ) e^{-b|n|}/s`. -/
noncomputable def v (θ b s : ℝ) (n : ℤ) : ℝ :=
  (Real.cos (n * θ) + Real.sin (n * θ)) * Real.exp (-b * |(n : ℝ)|) / s

lemma abs_cas_eq {θ : ℝ} (hθ : θ = π / 4 ∨ θ = 5 * π / 4) (n : ℤ) :
    |Real.cos (n * θ) + Real.sin (n * θ)| = casAbs n := by
  unfold casAbs
  rcases hθ with rfl | rfl
  · rw [show (n : ℝ) * (π / 4) = π * n / 4 by ring]
  · rw [show (n : ℝ) * (5 * π / 4) = π * n / 4 + n * π by ring, Real.cos_add_int_mul_pi,
      Real.sin_add_int_mul_pi, ← mul_add, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

lemma natAbs_cast (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma exp_combine (a b : ℝ) (n : ℤ) :
    Real.exp (-b * |(n : ℝ)|) * Real.exp (a * |(n : ℝ)|) = Real.exp (a - b) ^ n.natAbs := by
  rw [← Real.exp_add, ← Real.exp_nat_mul, natAbs_cast]; ring_nf

/-- [Ví dụ resol] `‖u⁻¹‖_{1,w^{(a)}} = (1 + √2 r + r²)/((1 − r²)√(1−2γ²))`, `r = e^{a−b}`. -/
theorem norm1_closed {θ a b s : ℝ} (hθ : θ = π / 4 ∨ θ = 5 * π / 4) (hs : 0 < s)
    (ha : 0 ≤ a) (hab : a < b) :
    HasSum (fun n : ℤ => |v θ b s n| * Real.exp (a * |(n : ℝ)|))
      ((1 + Real.sqrt 2 * Real.exp (a - b) + Real.exp (a - b) ^ 2) /
        ((1 - Real.exp (a - b) ^ 2) * s)) := by
  set r := Real.exp (a - b)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h := (inverse_norm_closed_form hr0 hr1).div_const s
  have hfun : (fun n : ℤ => |v θ b s n| * Real.exp (a * |(n : ℝ)|)) =
      fun n : ℤ => casAbs n * r ^ n.natAbs / s := by
    funext n
    simp only [v]
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hs, abs_cas_eq hθ n]
    rw [div_mul_eq_mul_div, mul_assoc, exp_combine]
  rw [hfun]
  convert h using 1
  have h2 : 1 - r ^ 2 ≠ 0 := (sub_pos.2 (pow_lt_one₀ hr0 hr1 (by norm_num))).ne'
  have h4 : 1 - r ^ 4 ≠ 0 := (sub_pos.2 (pow_lt_one₀ hr0 hr1 (by norm_num))).ne'
  field_simp
  ring

/-- `α = (1+i)/2`, `β = (1−i)/2`. -/
noncomputable def α : ℂ := (1 + Complex.I) / 2
noncomputable def β : ℂ := (1 - Complex.I) / 2

/-- `J v(n) = α v(n) + β v(−n)`. -/
noncomputable def Jv (θ b s : ℝ) (n : ℤ) : ℂ := α * v θ b s n + β * v θ b s (-n)

/-- [Ví dụ resol] `J` biến tử số `cas(nθ) e^{-b|n|}` thành `e^{inθ} e^{-b|n|}`. -/
theorem Jv_eq (θ b s : ℝ) (n : ℤ) :
    Jv θ b s n = Complex.exp ((n * θ : ℝ) * Complex.I) * (Real.exp (-b * |(n : ℝ)|) / s : ℝ) := by
  have hv : v θ b s (-n) =
      (Real.cos (n * θ) - Real.sin (n * θ)) * Real.exp (-b * |(n : ℝ)|) / s := by
    unfold v
    rw [Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg, abs_neg]; ring
  rw [Jv, hv, v, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  generalize Real.cos (n * θ) = c
  generalize Real.sin (n * θ) = t
  generalize Real.exp (-b * |(n : ℝ)|) = X
  simp only [α, β]
  push_cast
  ring

/-- [Ví dụ resol] `‖u⁻¹‖_{J,w^{(a)}} = (1 + r)/((1 − r)√(1−2γ²))`, `r = e^{a−b}`. -/
theorem normJ_closed {θ a b s : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a < b) :
    HasSum (fun n : ℤ => ‖Jv θ b s n‖ * Real.exp (a * |(n : ℝ)|))
      ((1 + Real.exp (a - b)) / ((1 - Real.exp (a - b)) * s)) := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (a - b) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := by rw [hr]; exact (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hfun : (fun n : ℤ => ‖Jv θ b s n‖ * Real.exp (a * |(n : ℝ)|)) =
      fun n : ℤ => r ^ n.natAbs / s := by
    funext n
    rw [Jv_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hs,
      div_mul_eq_mul_div, exp_combine, ← hr]
  rw [hfun]
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have h1 : HasSum (fun n : ℕ => r ^ ((n : ℤ)).natAbs / s) ((1 - r)⁻¹ / s) := by
    simpa using hg.div_const s
  have h2 : HasSum (fun n : ℕ => r ^ (-((n : ℤ) + 1)).natAbs / s) (r * (1 - r)⁻¹ / s) := by
    have : (fun n : ℕ => r ^ (-((n : ℤ) + 1)).natAbs / s) = fun n : ℕ => r * r ^ n / s := by
      funext n
      rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ, mul_comm]
    rw [this]; exact (hg.mul_left r).div_const s
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => r ^ n.natAbs / s) h1 h2
  have h4 : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
  have h5 : (1 + r) / ((1 - r) * s) = (1 - r)⁻¹ / s + r * (1 - r)⁻¹ / s := by
    field_simp
  rw [h5]; exact h3

end DCP2.S5.ResolNorm

#print axioms DCP2.S5.ResolNorm.inverse_norm_closed_form
#print axioms DCP2.S5.ResolNorm.norm1_closed
#print axioms DCP2.S5.ResolNorm.Jv_eq
#print axioms DCP2.S5.ResolNorm.normJ_closed

/-!
# Ví dụ 5.2 đầy đủ trên `ℓ¹_w(ℤ)` với trọng `w` bất kỳ

* `invertible_iff_aw`: `u = e_0 − γe_1` khả nghịch trong `(ℓ¹_w, ⋆)` ⇔ `a_w < b`;
* `inverse_eq`: khi đó nghịch đảo duy nhất là `cas(nθ)e^{-b|n|}/√(1−2γ²)`;
* `norms_wa`: hai công thức chuẩn khi `w = w^{(a)}`, `0 ≤ a < b`.
-/

namespace S5Resol

open L1w S5Spec DCP2.S5

variable {w : ℤ → ℝ} [hw : Fact (IsW w)] [hq : Fact (∃ ρ, QuasiSym w ρ)] {γ : ℝ}

variable (w) in
/-- `u = e_0 − γe_1` trong `ℓ¹_w`. -/
noncomputable def U (γ : ℝ) : A w := E 0 - (γ : ℂ) • E 1

theorem U_apply (n : ℤ) : U w γ n = (Resol.u γ n : ℂ) := by
  show (E 0 : A w) n - (γ : ℂ) * (E 1 : A w) n = _
  rw [E_apply, E_apply]; unfold Resol.u
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases h1 : n = 1
    · subst h1; simp
    · simp [h0, h1]

theorem psi_U (t : ℂ) : psi t (U w γ) = Resol.psi γ t := by
  unfold psi Resol.psi
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [U_apply]; rfl
  · intro n hn
    have : n ≠ 0 ∧ n ≠ 1 := by simpa using hn
    rw [U_apply, Resol.u, if_neg this.1, if_neg this.2]; simp

/-- [Ví dụ 5.2] `u` khả nghịch khi và chỉ khi `a_w < b`. -/
theorem invertible_iff_aw (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) :
    (∃ v, hs (U w γ) v = E 0) ↔ aw w < Resol.b γ := by
  rw [invertible_iff, ← not_le, ← Resol.zero_in_strip_iff γ h0 h1]
  push Not
  simp only [psi_U]

theorem inv_unique {u v v' : A w} (h : hs u v = E 0) (h' : hs u v' = E 0) : v = v' := by
  have e := congrArg J h; have e' := congrArg J h'
  rw [J_hs, J_one] at e e'
  apply J.injective
  linear_combination J v' * e - J v * e'

theorem mul_coef (x y : A w) (f g : ℤ → ℝ) (F : Finset ℤ) (hx : ∀ k, x k = (f k : ℂ))
    (hy : ∀ k, y k = (g k : ℂ)) (hf : ∀ k ∉ F, f k = 0) (n : ℤ) :
    (x * y : A w) n = (Resol.conv F f g n : ℂ) := by
  show ∑' k, x k * y (n - k) = _
  rw [tsum_eq_sum (s := F) (fun k hk => by rw [hx, hf k hk]; simp)]
  unfold Resol.conv; push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [hx, hy]

theorem hs_coef (x y : A w) (f g : ℤ → ℝ) (F : Finset ℤ) (hx : ∀ k, x k = (f k : ℂ))
    (hy : ∀ k, y k = (g k : ℂ)) (hf : ∀ k ∉ F, f k = 0) (n : ℤ) :
    hs x y n = (Resol.hstar F f g n : ℂ) := by
  have hf' : ∀ k ∉ F.image (fun k => -k), Resol.R f k = 0 := fun k hk =>
    hf _ fun h => hk (Finset.mem_image.2 ⟨-k, h, neg_neg k⟩)
  have hx' : ∀ k, R x k = (Resol.R f k : ℂ) := fun k => hx _
  have hy' : ∀ k, R y k = (Resol.R g k : ℂ) := fun k => hy _
  show (1 / 2 : ℂ) * ((x * y : A w) n + (R x * y : A w) n + (x * R y : A w) n -
    (R x * R y : A w) n) = _
  rw [mul_coef x y f g F hx hy hf, mul_coef _ _ _ _ _ hx' hy hf', mul_coef _ _ _ _ _ hx hy' hf,
    mul_coef _ _ _ _ _ hx' hy' hf']
  unfold Resol.hstar; push_cast; ring

/-! ### Nhúng vào `ℓ¹` -/

/-- Trọng hằng `1`. -/
def one1 : ℤ → ℝ := fun _ => 1

instance : Fact (IsW one1) := ⟨⟨fun _ => le_rfl, rfl, fun _ _ => by simp [one1]⟩⟩
instance : Fact (∃ ρ, QuasiSym one1 ρ) := ⟨⟨1, fun _ => by simp [one1]⟩⟩

/-- `ℓ¹_w ⊆ ℓ¹`. -/
def inc (u : A w) : A one1 := ⟨u.1, Summable.of_nonneg_of_le (fun n => by simp [one1])
  (fun n => mul_le_mul_of_nonneg_left (hw.out.one_le n) (norm_nonneg _)) u.summ⟩

theorem inc_hs (u v : A w) : hs (inc u) (inc v) = inc (hs u v) := A.ext fun _ => rfl

theorem v_eq (n : ℤ) : Resol.v γ n = ResolNorm.v (Resol.θ γ) (Resol.b γ) (Resol.s γ) n := rfl

theorem theta_cases : Resol.θ γ = Real.pi / 4 ∨ Resol.θ γ = 5 * Real.pi / 4 := by
  unfold Resol.θ; split_ifs <;> simp

theorem s_pos (h1 : |γ| < 1 / Real.sqrt 2) : 0 < Resol.s γ := by
  refine Real.sqrt_pos.2 ?_
  have h2 : |γ| ^ 2 < (1 / Real.sqrt 2) ^ 2 := pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), sq_abs] at h2
  linarith

/-- Dãy `(inv)` trong `ℓ¹`. -/
noncomputable def V1 (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) : A one1 :=
  ⟨fun n => (Resol.v γ n : ℂ), by
    have h := (ResolNorm.norm1_closed (a := 0) (theta_cases (γ := γ)) (s_pos h1) le_rfl
      (Resol.b_pos h0 h1)).summable
    refine h.congr fun n => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, v_eq, zero_mul, Real.exp_zero]; rfl⟩

/-- [Ví dụ 5.2, công thức (inv)] Nghịch đảo của `u` trong `ℓ¹_w` là
`cas(nθ)e^{-b|n|}/√(1−2γ²)`; nói riêng dãy này thuộc `ℓ¹_w` khi `a_w < b`. -/
theorem inverse_eq (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2) (h : aw w < Resol.b γ) :
    ∃! v : A w, hs (U w γ) v = E 0 ∧ ∀ n : ℤ, v n =
      (((Real.cos (n * Resol.θ γ) + Real.sin (n * Resol.θ γ)) *
        Real.exp (-(Resol.b γ) * |(n : ℝ)|) / Real.sqrt (1 - 2 * γ ^ 2) : ℝ) : ℂ) := by
  obtain ⟨v, hv⟩ := (invertible_iff_aw h0 h1).2 h
  have e1 : hs (U one1 γ) (V1 h0 h1) = E 0 := A.ext fun n => by
    rw [hs_coef _ _ (Resol.u γ) (Resol.v γ) {0, 1} U_apply (fun _ => rfl) (fun k hk => by
      have : k ≠ 0 ∧ k ≠ 1 := by simpa using hk
      rw [Resol.u, if_neg this.1, if_neg this.2]), Resol.hstar_inverse γ h0 h1, E_apply]
    split_ifs <;> simp
  have e2 : hs (U one1 γ) (inc v) = E 0 := by
    have : U one1 γ = inc (U w γ) := A.ext fun n => by
      rw [U_apply]; exact (U_apply (w := w) n).symm
    rw [this, inc_hs, hv]; exact A.ext fun n => rfl
  have e3 := inv_unique e2 e1
  refine ⟨v, ⟨hv, fun n => ?_⟩, fun v' hv' => inv_unique hv'.1 hv⟩
  exact congrArg (fun x : A one1 => x n) e3

/-! ### Trọng `w^{(a)}(n) = e^{a|n|}` -/

/-- `w^{(a)}`. -/
noncomputable def wa (a : ℝ) : ℤ → ℝ := fun n => Real.exp (a * |(n : ℝ)|)

theorem wa_isW {a : ℝ} (ha : 0 ≤ a) : IsW (wa a) where
  one_le n := Real.one_le_exp (by positivity)
  zero := by simp [wa]
  submul m n := by
    unfold wa; rw [← Real.exp_add, ← mul_add]; push_cast
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha)

theorem wa_sym (a : ℝ) : ∃ ρ, QuasiSym (wa a) ρ := ⟨1, fun n => by simp [wa]⟩

theorem aw_wa (a : ℝ) : aw (wa a) = a := by
  have : ((fun n : ℕ => Real.log (wa a n) / n) '' Set.Ici 1) = {a} := by
    ext x
    have key : ∀ n : ℕ, 1 ≤ n → Real.log (wa a n) / n = a := fun n hn => by
      have : (0:ℝ) < n := by exact_mod_cast hn
      unfold wa
      rw [Real.log_exp, Int.cast_natCast, abs_of_pos this]; field_simp
    constructor
    · rintro ⟨n, hn, rfl⟩; exact key n hn
    · rintro rfl; exact ⟨1, Set.mem_Ici.2 le_rfl, key 1 le_rfl⟩
  rw [aw, this, csInf_singleton]

/-- [Ví dụ 5.2] Với `w = w^{(a)}`, `0 ≤ a < b`, `r = e^{a−b}`: `u` có nghịch đảo `v` với
`‖v‖_{1,w} = (1+√2r+r²)/((1−r²)√(1−2γ²))` và `‖v‖_{J,w} = ‖Jv‖_{1,w} = (1+r)/((1−r)√(1−2γ²))`. -/
theorem norms_wa {a : ℝ} (ha : 0 ≤ a) (h0 : 0 < |γ|) (h1 : |γ| < 1 / Real.sqrt 2)
    (hab : a < Resol.b γ) :
    haveI : Fact (IsW (wa a)) := ⟨wa_isW ha⟩
    haveI : Fact (∃ ρ, QuasiSym (wa a) ρ) := ⟨wa_sym a⟩
    ∃ v : A (wa a), hs (U (wa a) γ) v = E 0 ∧
      ‖v‖ = (1 + Real.sqrt 2 * Real.exp (a - Resol.b γ) + Real.exp (a - Resol.b γ) ^ 2) /
        ((1 - Real.exp (a - Resol.b γ) ^ 2) * Real.sqrt (1 - 2 * γ ^ 2)) ∧
      ‖J v‖ = (1 + Real.exp (a - Resol.b γ)) /
        ((1 - Real.exp (a - Resol.b γ)) * Real.sqrt (1 - 2 * γ ^ 2)) := by
  haveI : Fact (IsW (wa a)) := ⟨wa_isW ha⟩
  haveI : Fact (∃ ρ, QuasiSym (wa a) ρ) := ⟨wa_sym a⟩
  obtain ⟨v, ⟨hv, hn⟩, -⟩ := inverse_eq (w := wa a) h0 h1 (by rw [aw_wa]; exact hab)
  have hn' : ∀ n, v n = (ResolNorm.v (Resol.θ γ) (Resol.b γ) (Resol.s γ) n : ℂ) := hn
  refine ⟨v, hv, ?_, ?_⟩
  · refine Eq.trans ?_
      (ResolNorm.norm1_closed (a := a) (theta_cases (γ := γ)) (s_pos h1) ha hab).tsum_eq
    refine tsum_congr fun n => ?_
    show ‖v n‖ * _ = _
    rw [hn', Complex.norm_real, Real.norm_eq_abs]; rfl
  · refine Eq.trans ?_
      (ResolNorm.normJ_closed (θ := Resol.θ γ) (a := a) (s_pos h1) ha hab).tsum_eq
    refine tsum_congr fun n => ?_
    have : J v n = ResolNorm.Jv (Resol.θ γ) (Resol.b γ) (Resol.s γ) n := by
      show α * v n + β * v (-n) = _
      rw [hn', hn']; rfl
    rw [this]; rfl

end S5Resol

#print axioms S5Resol.invertible_iff_aw
#print axioms S5Resol.inverse_eq
#print axioms S5Resol.norms_wa
