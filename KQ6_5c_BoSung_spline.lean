import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval

/-!
# các đồng nhất mômen của B-spline `φ_r` và đa thức `q` trong (jet:hatk)

Bài báo: `Σ_j j^i φ_r(u-j) = E(u+Z)^i` với `i ≤ r+1`, `Z` có mật độ `φ_r`.
Ta kiểm chứng chính xác với `r = 1` (B-spline bậc hai, `Var Z = 3/12 = 1/4`) từ định nghĩa
từng khúc, và với `r = 2` (B-spline bậc ba, `Var Z = 4/12 = 1/3`, `E Z³ = 0`) qua các khúc
đa thức trên `[0,1]`. Đồng thời kiểm chứng `q = p` khi `κ = 2`, và `q = x³/6 - h²x/6`
khi `κ = 3`, `s = 1/2` (`m = 0`, `r = 2`).
-/

open Finset

namespace S6Spline

/-- B-spline bậc hai `φ_1 = 1_{[-1/2,1/2]} * 1_{[-1/2,1/2]} * 1_{[-1/2,1/2]}`. -/
noncomputable def N (t : ℝ) : ℝ :=
  if |t| ≤ 1 / 2 then 3 / 4 - t ^ 2 else if |t| ≤ 3 / 2 then (3 / 2 - |t|) ^ 2 / 2 else 0

theorem N_left {u : ℝ} (h0 : -1 / 2 ≤ u) (h1 : u ≤ 1 / 2) : N (u + 1) = (1 / 2 - u) ^ 2 / 2 := by
  unfold N
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ u + 1)]
  split_ifs with h h' <;> first | nlinarith | (exfalso; linarith)

theorem N_mid {u : ℝ} (h0 : -1 / 2 ≤ u) (h1 : u ≤ 1 / 2) : N u = 3 / 4 - u ^ 2 := by
  unfold N; rw [if_pos (abs_le.mpr ⟨by linarith, h1⟩)]

theorem N_right {u : ℝ} (h0 : -1 / 2 ≤ u) (h1 : u ≤ 1 / 2) : N (u - 1) = (1 / 2 + u) ^ 2 / 2 := by
  unfold N
  rw [abs_of_nonpos (by linarith : u - 1 ≤ 0)]
  split_ifs with h h' <;> first | nlinarith | (exfalso; linarith)

theorem N_far {u : ℝ} (h0 : -1 / 2 ≤ u) (h1 : u ≤ 1 / 2) (j : ℤ) (hj : 2 ≤ |j|) : N (u - j) = 0 := by
  unfold N
  have hj' : (2:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast hj
  have h3 : 3 / 2 ≤ |u - j| := by
    have := abs_sub_abs_le_abs_sub (j:ℝ) u
    rw [abs_sub_comm] at this
    have h2 : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, h1⟩
    linarith
  rw [if_neg (by linarith)]
  split_ifs with h
  · rw [le_antisymm h h3]; norm_num
  · rfl

/-- [(jet:hatk), r = 1] với `u ∈ [-1/2,1/2]`, chỉ `j ∈ {-1,0,1}` đóng góp và
`Σ_j N(u-j) = 1`, `Σ_j j N(u-j) = u`, `Σ_j j² N(u-j) = u² + 1/4 = E(u+Z)²`. -/
theorem moments_r1 {u : ℝ} (h0 : -1 / 2 ≤ u) (h1 : u ≤ 1 / 2) :
    ∑ j ∈ Finset.Icc (-1:ℤ) 1, N (u - j) = 1 ∧
    ∑ j ∈ Finset.Icc (-1:ℤ) 1, (j:ℝ) * N (u - j) = u ∧
    ∑ j ∈ Finset.Icc (-1:ℤ) 1, (j:ℝ) ^ 2 * N (u - j) = u ^ 2 + 1 / 4 := by
  have hI : Finset.Icc (-1:ℤ) 1 = {-1, 0, 1} := by decide
  have a := N_left h0 h1; have b := N_mid h0 h1; have c := N_right h0 h1
  have a' : N (u - ((-1:ℤ):ℝ)) = (1 / 2 - u) ^ 2 / 2 := by rw [← a]; congr 1; push_cast; ring
  have b' : N (u - ((0:ℤ):ℝ)) = 3 / 4 - u ^ 2 := by rw [← b]; congr 1; push_cast; ring
  have c' : N (u - ((1:ℤ):ℝ)) = (1 / 2 + u) ^ 2 / 2 := by rw [← c]; push_cast; rfl
  rw [hI]
  simp only [Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0:ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton, a', b', c']
  push_cast
  refine ⟨by ring, by ring, by ring⟩

/-- [(jet:hatk), r = 2] B-spline bậc ba trên `u ∈ [0,1]`: các khúc
`φ_2(u+1)=(1-u)³/6`, `φ_2(u)=2/3-u²+u³/2`, `φ_2(u-1)=2/3-(1-u)²+(1-u)³/2`, `φ_2(u-2)=u³/6`
cho `Σ j^i φ_2(u-j) = E(u+Z)^i`, `i ≤ 3`, với `E Z = 0`, `E Z² = 1/3`, `E Z³ = 0`. -/
theorem moments_r2 (u : ℝ) :
    let w : ℤ → ℝ := fun j =>
      if j = -1 then (1 - u) ^ 3 / 6 else if j = 0 then 2 / 3 - u ^ 2 + u ^ 3 / 2
      else if j = 1 then 2 / 3 - (1 - u) ^ 2 + (1 - u) ^ 3 / 2 else u ^ 3 / 6
    (∑ j ∈ Finset.Icc (-1:ℤ) 2, w j = 1) ∧
    (∑ j ∈ Finset.Icc (-1:ℤ) 2, (j:ℝ) * w j = u) ∧
    (∑ j ∈ Finset.Icc (-1:ℤ) 2, (j:ℝ) ^ 2 * w j = u ^ 2 + 1 / 3) ∧
    (∑ j ∈ Finset.Icc (-1:ℤ) 2, (j:ℝ) ^ 3 * w j = u ^ 3 + 3 * u * (1 / 3)) := by
  intro w
  have hI : Finset.Icc (-1:ℤ) 2 = {-1, 0, 1, 2} := by decide
  rw [hI]
  simp only [w, Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (0:ℤ) ∉ ({1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (1:ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton]
  norm_num
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- [(jet:hatk), κ = 2] `E[(x+hZ)²/2] - x²/2 = h² E Z²/2` (bậc 0 ≤ m) khi `E Z = 0`, nên `q = p`. -/
theorem q_kappa2 (x h μ2 : ℝ) :
    (x ^ 2 + 2 * x * h * 0 + h ^ 2 * μ2) / 2 - x ^ 2 / 2 = h ^ 2 * μ2 / 2 := by ring

/-- [(jet:hatk), κ = 3, s = 1/2] với `q(x) = x³/6 - h²x/6`, `E Z = E Z³ = 0`, `E Z² = 1/3`:
`E q(x+hZ) = x³/6 = p(x)`. -/
theorem q_kappa3 (x h : ℝ) :
    let μ1 : ℝ := 0; let μ2 : ℝ := 1 / 3; let μ3 : ℝ := 0
    (x ^ 3 + 3 * x ^ 2 * h * μ1 + 3 * x * h ^ 2 * μ2 + h ^ 3 * μ3) / 6
      - h ^ 2 / 6 * (x + h * μ1) = x ^ 3 / 6 := by
  intro μ1 μ2 μ3; simp only [μ1, μ2, μ3]; ring

/-- [(jet:hatk), κ = 3, s > 1 (m = 1)] `E[(x+hZ)³/6] - x³/6 = x h² E Z²/2` có bậc `1 ≤ m`, nên `q = p`. -/
theorem q_kappa3_s_gt_one (x h μ2 : ℝ) :
    (x ^ 3 + 3 * x ^ 2 * h * 0 + 3 * x * h ^ 2 * μ2 + h ^ 3 * 0) / 6 - x ^ 3 / 6 =
      (h ^ 2 * μ2 / 2) * x := by ring

end S6Spline

#print axioms S6Spline.moments_r1
#print axioms S6Spline.N_far
#print axioms S6Spline.moments_r2
#print axioms S6Spline.q_kappa2
#print axioms S6Spline.q_kappa3
#print axioms S6Spline.q_kappa3_s_gt_one

