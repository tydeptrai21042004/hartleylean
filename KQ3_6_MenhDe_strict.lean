import KQ3_5_HeQua_truncate

/-!
# Mệnh đề 3.6 (strict)

Với `C = C_w > 1`: `ν₃ < 2C − 1`; nếu `1 < C < (3+√5)/2` thì `K_w < (2C−1)^{1/3}`; do đó không có
trọng nào đạt `K_w = (32/27)^{1/6} √C_w`.
-/

namespace S2S3a.OddUniv

open S2S3a.Bilin S2S3a.Sign S2S3a.OddSharp S2S3a.Univ

variable {w : ℤ → ℝ} {C ρ : ℝ}

/-- `ν₃ ≤ max{C, C−1+Cη} < 2C − 1`. -/
theorem strict_nu3 (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hC : IsLeast (bilinBounds w) C) (hρ : IsLUB (rhoSet w) ρ) (h1 : 1 < C) :
    nu w 3 ≤ max C (C - 1 + C * (ρ / (1 + ρ))) ∧ nu w 3 < 2 * C - 1 := by
  have H := Hyp.of_least hw hw0 hsub hC
  obtain ⟨h, h'⟩ := nu3_strict hw hw0 hsub hC hρ
  have h3 : nu w 3 ≤ max C (C - 1 + C * (ρ / (1 + ρ))) := by
    refine (H.nu_least 3).2 ⟨le_max_of_le_left (by linarith), fun us hus => ?_⟩
    obtain ⟨u, v, t, rfl⟩ := List.length_eq_three.1 hus
    simp only [hpL, hp_one_right, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    rw [← hp_assoc]
    refine (h u v t).trans (le_of_eq (by ring))
  exact ⟨h3, h3.trans_lt (h' h1)⟩

/-- [Mệnh đề 3.6] `K_w < (2C−1)^{1/3}` khi `1 < C < (3+√5)/2`. -/
theorem strict_K (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hC : IsLeast (bilinBounds w) C) (hρ : IsLUB (rhoSet w) ρ) (h1 : 1 < C)
    (h2 : C < (3 + Real.sqrt 5) / 2) {K : ℝ} (hK : IsLeast (KBounds w) K) :
    K < (2 * C - 1) ^ ((1 : ℝ) / 3) := by
  have H := Hyp.of_least hw hw0 hsub hC
  have hC0 : 0 ≤ C := by linarith
  have hs : 1 ≤ Real.sqrt C := Real.one_le_sqrt.2 H.C1
  have hν := (strict_nu3 hw hw0 hsub hC hρ h1).2
  have hν0 := H.nu_nonneg 3
  obtain ⟨hG1, -, hlt⟩ := strict_constants h1 h2 hν0 hν
  set G := (2 * C - 1) / C ^ ((3 : ℝ) / 2) with hGdef
  have hGam : Gam C = G := max_eq_right hG1.le
  have hG0 : 0 ≤ G := by linarith
  set M := max (nu w 3 ^ ((1 : ℝ) / 3)) (max (Real.sqrt C * G ^ ((1 : ℝ) / 5)) (Real.sqrt C)) with hM
  have hMs : Real.sqrt C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM5 : Real.sqrt C * G ^ ((1 : ℝ) / 5) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : nu w 3 ^ ((1 : ℝ) / 3) ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := hs.trans hMs
  have hM0 : 0 ≤ M := by linarith
  refine lt_of_le_of_lt (hK.2 (mem_KBounds_of_nz H.nn hw0 hM1 fun ms hnz => ?_)) hlt
  have hP0 := prodw_nonneg H.nn ms
  rcases Nat.even_or_odd' ms.length with ⟨j, hj | hj⟩
  · refine ((H.inv_even j ms hj hnz).norm_le H.nn).trans (mul_le_mul_of_nonneg_right ?_ hP0)
    rw [hj, ← sqrt_pow_even hC0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hMs _
  · match j, hj with
    | 0, hj =>
      obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 (by omega : ms.length = 1)
      simp only [List.map_cons, List.map_nil, hpL, hp_one_right, wn_e, List.prod_cons,
        List.prod_nil, mul_one, List.length_cons, List.length_nil, Nat.zero_add, pow_one]
      exact le_mul_of_one_le_left (H.nn z) hM1
    | 1, hj =>
      have hl : (ms.map e).length = 3 := by rw [List.length_map]; omega
      have h := (H.nu_least 3).1.2 _ hl
      rw [List.map_map, show wn w ∘ e = w from funext fun n => wn_e w n] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hP0)
      rw [show ms.length = 3 by omega]
      exact (root_le_iff (k := 3) hν0 hM0 (by norm_num)).1 (by exact_mod_cast hM3)
    | j + 2, hj =>
      refine (H.atoms_Gam ms hnz).trans (mul_le_mul_of_nonneg_right ?_ hP0)
      rw [hGam]
      have h5 : (5 : ℝ) ≤ (ms.length : ℝ) := by exact_mod_cast (by omega : 5 ≤ ms.length)
      calc Real.sqrt C ^ ms.length * G
          ≤ Real.sqrt C ^ ms.length * (G ^ ((1 : ℝ) / 5)) ^ ms.length := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hG0]
            calc G = G ^ (1 : ℝ) := (Real.rpow_one G).symm
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hG1.le (by linarith)
        _ = (Real.sqrt C * G ^ ((1 : ℝ) / 5)) ^ ms.length := (mul_pow _ _ _).symm
        _ ≤ M ^ ms.length := pow_le_pow_left₀
            (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hG0 _)) hM5 _

/-- [Mệnh đề 3.6] Không có trọng tựa đối xứng nào đạt hệ số trên trong (odd:K). -/
theorem strict_not_attained (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) (hC : IsLeast (bilinBounds w) C)
    (hρ : IsLUB (rhoSet w) ρ) {K : ℝ} (hK : IsLeast (KBounds w) K) :
    K < (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C := by
  have H := Hyp.of_least hw hw0 hsub hC
  obtain ⟨-, h2, h3⟩ := odd_univ hw hw0 hsub hC hK
  refine lt_of_le_of_ne h3 fun heq => ?_
  have h4 := (univ_constants H.C1).2.1
  have h5 := (univ_constants H.C1).2.2.1 (le_antisymm h4 (heq ▸ h2))
  obtain ⟨r1, r2⟩ := three_halves_in_range
  have h6 := strict_K hw hw0 hsub hC hρ (h5 ▸ r1) (h5 ▸ r2) hK
  have h7 := (cube_root_eq_iff H.C1).2 h5
  rw [h7, ← heq] at h6
  exact lt_irrefl _ h6

end S2S3a.OddUniv

#print axioms S2S3a.OddUniv.strict_nu3
#print axioms S2S3a.OddUniv.strict_K
#print axioms S2S3a.OddUniv.strict_not_attained
