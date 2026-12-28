import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# hằng số 19/8 trong chứng chỉ của β_{1/2,2}

Với `s = 1/2`, `κ = 2`, `m = 0`: `A_2(λ)_j = K_λ(x_j) = λ^{-1/2}(cos(λx_j) - 1)`.
Ta chứng minh đầy đủ:
`|∂²_λ (z·A_2(λ))| ≤ (19/8) λ^{-1/2} Σ_j |z_j| x_j²` với mọi `λ > 0`,
gồm cả việc tính đạo hàm cấp một và cấp hai (qua `HasDerivAt`).
-/

open Real Finset

namespace S6Const

/-- `f(λ) = λ^{-1/2}(cos(λx) - 1)`. -/
noncomputable def f (x l : ℝ) : ℝ := l ^ (-(1:ℝ) / 2) * (Real.cos (l * x) - 1)
/-- đạo hàm cấp một. -/
noncomputable def f1 (x l : ℝ) : ℝ :=
  -(1:ℝ) / 2 * (l ^ (-(1:ℝ) / 2) / l) * (Real.cos (l * x) - 1) -
    l ^ (-(1:ℝ) / 2) * x * Real.sin (l * x)
/-- đạo hàm cấp hai. -/
noncomputable def f2 (x l : ℝ) : ℝ :=
  3 / 4 * (l ^ (-(1:ℝ) / 2) / l ^ 2) * (Real.cos (l * x) - 1) +
    l ^ (-(1:ℝ) / 2) / l * x * Real.sin (l * x) - l ^ (-(1:ℝ) / 2) * x ^ 2 * Real.cos (l * x)

theorem hasDerivAt_r {l : ℝ} (hl : 0 < l) :
    HasDerivAt (fun l : ℝ => l ^ (-(1:ℝ) / 2)) (-(1:ℝ) / 2 * (l ^ (-(1:ℝ) / 2) / l)) l := by
  have := Real.hasDerivAt_rpow_const (x := l) (p := -(1:ℝ) / 2) (Or.inl hl.ne')
  convert this using 1
  rw [Real.rpow_sub_one hl.ne']

theorem hasDerivAt_f (x : ℝ) {l : ℝ} (hl : 0 < l) : HasDerivAt (f x) (f1 x l) l := by
  have hr := hasDerivAt_r hl
  have hc : HasDerivAt (fun l : ℝ => Real.cos (l * x) - 1) (-Real.sin (l * x) * x) l := by
    have := ((hasDerivAt_id l).mul_const x).cos
    simpa using this.sub_const 1
  have := hr.mul hc
  unfold f f1
  convert this using 1
  ring

theorem hasDerivAt_f1 (x : ℝ) {l : ℝ} (hl : 0 < l) : HasDerivAt (f1 x) (f2 x l) l := by
  have hr := hasDerivAt_r hl
  have hrl : HasDerivAt (fun l : ℝ => l ^ (-(1:ℝ) / 2) / l)
      (-(3:ℝ) / 2 * (l ^ (-(1:ℝ) / 2) / l ^ 2)) l := by
    have this : HasDerivAt (fun l : ℝ => l ^ (-(1:ℝ) / 2) / l) _ l :=
      hr.div (hasDerivAt_id l) hl.ne'
    refine this.congr_deriv ?_
    field_simp
    ring
  have hc : HasDerivAt (fun l : ℝ => Real.cos (l * x) - 1) (-Real.sin (l * x) * x) l := by
    have := ((hasDerivAt_id l).mul_const x).cos
    simpa using this.sub_const 1
  have hs : HasDerivAt (fun l : ℝ => Real.sin (l * x)) (Real.cos (l * x) * x) l := by
    have := ((hasDerivAt_id l).mul_const x).sin
    simpa using this
  have h1 := (hrl.mul hc).const_mul (-(1:ℝ) / 2)
  have h2 := (hr.mul_const x).mul hs
  have e : f1 x = fun l => -(1:ℝ) / 2 * (l ^ (-(1:ℝ) / 2) / l * (Real.cos (l * x) - 1)) -
      l ^ (-(1:ℝ) / 2) * x * Real.sin (l * x) := by
    funext l; simp only [f1]; ring
  rw [e]
  refine (h1.sub h2).congr_deriv ?_
  simp only [f2]
  field_simp
  ring

/-- [chứng chỉ β_{1/2,2}] `|f''(λ)| ≤ (19/8) λ^{-1/2} x²` với `λ > 0`. -/
theorem f2_bound (x : ℝ) {l : ℝ} (hl : 0 < l) :
    |f2 x l| ≤ 19 / 8 * l ^ (-(1:ℝ) / 2) * x ^ 2 := by
  set r := l ^ (-(1:ℝ) / 2) with hrdef
  have hr : 0 < r := Real.rpow_pos_of_pos hl _
  have hcos1 : |Real.cos (l * x) - 1| ≤ (l * x) ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := l * x)
    have := Real.cos_le_one (l * x)
    rw [abs_le]; constructor <;> nlinarith
  have hsin : |Real.sin (l * x)| ≤ l * |x| := by
    refine Real.abs_sin_le_abs.trans ?_; rw [abs_mul, abs_of_pos hl]
  have hcos : |Real.cos (l * x)| ≤ 1 := Real.abs_cos_le_one _
  have t1 : |3 / 4 * (r / l ^ 2) * (Real.cos (l * x) - 1)| ≤ 3 / 8 * r * x ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 3 / 4 * (r / l ^ 2) * |Real.cos (l * x) - 1| ≤ 3 / 4 * (r / l ^ 2) * ((l * x) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hcos1 (by positivity)
      _ = 3 / 8 * r * x ^ 2 := by field_simp; ring
  have t2 : |r / l * x * Real.sin (l * x)| ≤ r * x ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < r / l)]
    calc r / l * |x| * |Real.sin (l * x)| ≤ r / l * |x| * (l * |x|) :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = r * x ^ 2 := by rw [← sq_abs x]; field_simp
  have t3 : |r * x ^ 2 * Real.cos (l * x)| ≤ r * x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hcos
  unfold f2
  rw [← hrdef]
  calc |3 / 4 * (r / l ^ 2) * (Real.cos (l * x) - 1) + r / l * x * Real.sin (l * x) -
          r * x ^ 2 * Real.cos (l * x)|
      ≤ |3 / 4 * (r / l ^ 2) * (Real.cos (l * x) - 1)| + |r / l * x * Real.sin (l * x)| +
          |r * x ^ 2 * Real.cos (l * x)| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 3 / 8 * r * x ^ 2 + r * x ^ 2 + r * x ^ 2 := by linarith
    _ = 19 / 8 * r * x ^ 2 := by ring

/-- [chứng chỉ β_{1/2,2}, hằng số 19/8] Với `G(λ) = z·A_2(λ) = Σ_j z_j λ^{-1/2}(cos(λx_j)-1)`:
`G' = Σ z_j f1`, `G'' = Σ z_j f2` và `|G''(λ)| ≤ (19/8) λ^{-1/2} Σ_j |z_j| x_j²`. -/
theorem second_deriv_bound {n : ℕ} (z xs : Fin n → ℝ) {l : ℝ} (hl : 0 < l) :
    HasDerivAt (fun l => ∑ j, z j * f (xs j) l) (∑ j, z j * f1 (xs j) l) l ∧
    HasDerivAt (fun l => ∑ j, z j * f1 (xs j) l) (∑ j, z j * f2 (xs j) l) l ∧
    |∑ j, z j * f2 (xs j) l| ≤ 19 / 8 * l ^ (-(1:ℝ) / 2) * ∑ j, |z j| * xs j ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := HasDerivAt.sum (u := Finset.univ) (fun j _ => (hasDerivAt_f (xs j) hl).const_mul (z j))
    convert this using 1; funext l; simp
  · have := HasDerivAt.sum (u := Finset.univ) (fun j _ => (hasDerivAt_f1 (xs j) hl).const_mul (z j))
    convert this using 1; funext l; simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    calc |z j| * |f2 (xs j) l| ≤ |z j| * (19 / 8 * l ^ (-(1:ℝ) / 2) * xs j ^ 2) :=
          mul_le_mul_of_nonneg_left (f2_bound _ hl) (abs_nonneg _)
      _ = _ := by ring

end S6Const

#print axioms S6Const.hasDerivAt_f
#print axioms S6Const.hasDerivAt_f1
#print axioms S6Const.f2_bound
#print axioms S6Const.second_deriv_bound

