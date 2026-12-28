import KQ3_8_DinhLy_threshold

/-!
# Ví dụ 3.9 (explicit), dạng đầy đủ

`c = 2`, `ε = 1/20`, `A = 2400`, `θ = 27/10`: `C_w = 2`, `ν₃ = 57/20`, `K_w = (57/20)^{1/3} > √2`.
Với `θ = 1/20`: `K_w = √2`. Suy ra từ `S3bRange.Cw_eq`, `S3bRange.K_eq` của Định lý 3.8.
Giá trị `ν₃` được phát biểu như cận trên đúng, đạt được, của tỉ số chuẩn trên tích ba nguyên tử.
(File `KQ3_9_ViDu_explicit` là phép kiểm chéo độc lập bằng số nguyên.)
-/

namespace S3bExplicit

open S2S3a.Bilin S2S3a.Sign

theorem H1 : S3b.Hyp 2 (1 / 20) 2400 (27 / 10) := by constructor <;> norm_num
theorem H2 : S3b.Hyp 2 (1 / 20) 2400 (1 / 20) := by constructor <;> norm_num

theorem sqrt2_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  rw [pow_succ, Real.sq_sqrt (by norm_num)]

theorem sqrt2_lt : Real.sqrt 2 < 1.42 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `√2 < (57/20)^{1/3}`. -/
theorem root_gt : Real.sqrt 2 < ((57 : ℝ) / 20) ^ ((1 : ℝ) / 3) := by
  by_contra h
  have h' := (S2S3a.OddUniv.root_le_iff (k := 3) (by norm_num : (0:ℝ) ≤ 57 / 20)
    (Real.sqrt_nonneg 2) (by norm_num)).1 (by exact_mod_cast not_lt.1 h)
  rw [sqrt2_cube] at h'
  linarith [sqrt2_lt]

theorem Cw : IsLeast (bilinBounds (S3b.w 2 (1 / 20) 2400 (27 / 10))) 2 := S3bRange.Cw_eq H1

theorem nu3 : IsGreatest {r | ∃ x y z : ℤ, r = S3b.nrm (S3b.w 2 (1 / 20) 2400 (27 / 10))
    (S3b.trip x y z) / (S3b.w 2 (1 / 20) 2400 (27 / 10) x * S3b.w 2 (1 / 20) 2400 (27 / 10) y *
      S3b.w 2 (1 / 20) 2400 (27 / 10) z)} (57 / 20) := by
  have h := S3b.nu3_eq H1
  have e : S3b.nu3 2 (27 / 10) = 57 / 20 := by unfold S3b.nu3; norm_num
  rwa [e] at h

/-- [Ví dụ 3.9, (witness)] `K_w = (57/20)^{1/3} > √2`. -/
theorem Kw : IsLeast (KBounds (S3b.w 2 (1 / 20) 2400 (27 / 10)))
    (((57 : ℝ) / 20) ^ ((1 : ℝ) / 3)) := by
  have h := S3bRange.K_eq H1
  rw [show ((27 / 10 : ℝ) + 3 * (2 - 1)) / 2 = 57 / 20 by norm_num, max_eq_right root_gt.le] at h
  exact h

/-- [Ví dụ 3.9] Với `θ = 1/20`: `K_w = √2`. -/
theorem Kw' : IsLeast (KBounds (S3b.w 2 (1 / 20) 2400 (1 / 20))) (Real.sqrt 2) := by
  have h := S3bRange.K_eq H2
  have h1 : (((1 / 20 : ℝ) + 3 * (2 - 1)) / 2) ^ ((1 : ℝ) / 3) ≤ Real.sqrt 2 := by
    have := (S2S3a.OddUniv.root_le_iff (k := 3)
      (by norm_num : (0:ℝ) ≤ ((1 / 20 : ℝ) + 3 * (2 - 1)) / 2) (Real.sqrt_nonneg 2)
      (by norm_num)).2 (by rw [sqrt2_cube]; linarith [Real.one_le_sqrt.2 one_le_two])
    exact_mod_cast this
  rwa [max_eq_left h1] at h

end S3bExplicit

#print axioms S3bExplicit.root_gt
#print axioms S3bExplicit.Cw
#print axioms S3bExplicit.nu3
#print axioms S3bExplicit.Kw
#print axioms S3bExplicit.Kw'
