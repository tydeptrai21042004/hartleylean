import KQ4_1_MenhDe_mix
import KQ5_1_DinhLy_spec

/-!
# Mệnh đề 4.1, câu cuối: với `0 < s < 1`, `2^{1-s}` không đạt trên cặp dãy khác không nào

Ở đây `u, v` là hai phần tử tùy ý, khác không, của `ℓ¹_w(ℤ)`, `w = w_s` (giá có thể vô hạn), và
`hs u v = u ⋆ v`.
-/

open S5Spec L1w

namespace MixStrict

variable {s : ℝ}

/-- `w_s(n) = (1+|n|)^s`. -/
noncomputable def ws (s : ℝ) : ℤ → ℝ := S4.Mix.w s 0

theorem ws_isW (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : IsW (ws s) where
  one_le n := S4Link.w_nonneg' hs0 le_rfl n
  zero := S4Link.w_zero' s 0
  submul m n := by
    unfold ws S4.Mix.w S4.Mix.W
    simp only [zero_mul, Real.exp_zero, mul_one]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hs0
    push_cast
    nlinarith [abs_add_le (m : ℝ) n, abs_nonneg (m : ℝ), abs_nonneg (n : ℝ),
      mul_nonneg (abs_nonneg (m : ℝ)) (abs_nonneg (n : ℝ))]

theorem ws_sym : DCP2.S5.QuasiSym (ws s) 1 := fun n => by
  rw [one_mul]; exact (S4Link.w_neg' s 0 n).le

section general
variable {w : ℤ → ℝ} [hw : Fact (IsW w)] [hq : Fact (∃ ρ, DCP2.S5.QuasiSym w ρ)]

theorem R_E (x : ℤ) : R (E x : A w) = E (-x) := A.ext fun n => by
  rw [S5Spec.R_apply, E_apply, E_apply]; congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem hs_E (x y : ℤ) : hs (E x : A w) (E y) =
    (1 / 2 : ℂ) • (E (x + y) + E (-x + y) + E (x + -y) - E (-x + -y)) := by
  unfold hs; rw [R_E, R_E, E_mul, E_mul, E_mul, E_mul]

theorem hs_E_norm (x y : ℤ) : ‖hs (E x : A w) (E y)‖ ≤
    (w (x + y) + w (-x + y) + w (x + -y) + w (-x + -y)) / 2 := by
  rw [hs_E, norm_smul]
  have h1 := norm_sub_le (E (x + y) + E (-x + y) + E (x + -y) : A w) (E (-x + -y))
  have h2 := norm_add_le (E (x + y) + E (-x + y) : A w) (E (x + -y))
  have h3 := norm_add_le (E (x + y) : A w) (E (-x + y))
  simp only [norm_E] at h1 h2 h3
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h4]; linarith

theorem hs_zero_left (y : ℤ) : hs (E 0 : A w) (E y) = E y := by
  apply J.injective; rw [J_hs, J_one, one_mul]
theorem hs_zero_right (x : ℤ) : hs (E x : A w) (E 0) = E x := by
  apply J.injective; rw [J_hs, J_one, mul_one]

theorem hs_smul_left (c : ℂ) (u v : A w) : hs (c • u) v = c • hs u v := by
  apply J.injective; rw [J_hs, map_smul, map_smul, J_hs, L1w.smul_mul']
theorem hs_comm (u v : A w) : hs u v = hs v u := by
  apply J.injective; rw [J_hs, J_hs, mul_comm]
theorem hs_add_left (u u' v : A w) : hs (u + u') v = hs u v + hs u' v := by
  apply J.injective; rw [J_hs, map_add, map_add, J_hs, J_hs, add_mul]

theorem R_bdd : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ u : A w, ‖R u‖ ≤ ρ * ‖u‖ := by
  obtain ⟨ρ, hρ⟩ := hq.out
  have h0 : 0 ≤ ρ := by
    have := hρ 0; rw [neg_zero, hw.out.zero] at this; linarith
  refine ⟨ρ, h0, fun u => ?_⟩
  rw [norm_def, norm_def, ← tsum_mul_left]
  have h : Summable fun n : ℤ => ‖u (-n)‖ * w (-n) := (Equiv.neg ℤ).summable_iff.2 u.summ
  rw [← (Equiv.neg ℤ).tsum_eq fun n => ρ * (‖u n‖ * w n)]
  refine Summable.tsum_le_tsum (fun n => ?_) (R u).summ (h.mul_left ρ)
  show ‖u (-n)‖ * w n ≤ ρ * (‖u (-n)‖ * w (-n))
  have h2 := hρ (-n)
  rw [neg_neg] at h2
  calc _ ≤ ‖u (-n)‖ * (ρ * w (-n)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

/-- `u ↦ u ⋆ v` là ánh xạ tuyến tính liên tục. -/
theorem hs_cont (v : A w) : ∃ L : A w →L[ℂ] A w, ∀ u, L u = hs u v := by
  obtain ⟨ρ, h0, hR⟩ := R_bdd (w := w)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun u => hs u v, map_add' := fun a b => hs_add_left a b v,
      map_smul' := fun c a => hs_smul_left c a v }
    ((1 + ρ) * (‖v‖ + ‖R v‖)) fun u => ?_, fun u => rfl⟩
  show ‖hs u v‖ ≤ _
  unfold hs
  rw [norm_smul]
  have h1 := norm_sub_le (u * v + R u * v + u * R v) (R u * R v)
  have h2 := norm_add_le (u * v + R u * v) (u * R v)
  have h3 := norm_add_le (u * v) (R u * v)
  have a1 := norm_mul_le u v
  have a2 := norm_mul_le (R u) v
  have a3 := norm_mul_le u (R v)
  have a4 := norm_mul_le (R u) (R v)
  have b1 := mul_le_mul_of_nonneg_right (hR u) (norm_nonneg v)
  have b2 := mul_le_mul_of_nonneg_right (hR u) (norm_nonneg (R v))
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h4]
  nlinarith [norm_nonneg (u * v + R u * v + u * R v - R u * R v)]

/-- Bước lấy tổng nghiêm: nếu `‖L(E x)‖ < M w(x)` với mọi `x` thì `‖L u‖ < M‖u‖` khi `u ≠ 0`. -/
theorem strict_sum (L : A w →L[ℂ] A w) {M : ℝ} (h : ∀ x, ‖L (E x)‖ < M * w x) {u : A w} (hu : u ≠ 0) :
    ‖L u‖ < M * ‖u‖ := by
  have h1 : HasSum (fun n => u n • L (E n)) (L u) := by
    have := (hasSum_E u).map L L.continuous
    refine this.congr_fun fun n => ?_
    show _ = L (u n • E n)
    rw [map_smul]
  have hS : Summable fun n => M * (‖u n‖ * w n) := u.summ.mul_left M
  have hle : ∀ n, ‖u n • L (E n)‖ ≤ M * (‖u n‖ * w n) := fun n => by
    rw [norm_smul]
    calc _ ≤ ‖u n‖ * (M * w n) := mul_le_mul_of_nonneg_left (h n).le (norm_nonneg _)
      _ = _ := by ring
  have hs1 : Summable fun n => ‖u n • L (E n)‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hS
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hu (A.ext fun n => by rw [hcon n, L1w.zero_apply])
  rw [← h1.tsum_eq, norm_def u, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hs1).trans_lt (Summable.tsum_lt_tsum (i := k) hle ?_ hs1 hS)
  rw [norm_smul]
  calc _ < ‖u k‖ * (M * w k) := mul_lt_mul_of_pos_left (h k) (norm_pos_iff.2 hk)
    _ = _ := by ring

theorem strict_bil {M : ℝ} (h : ∀ x y, ‖hs (E x : A w) (E y)‖ < M * w x * w y) {u v : A w}
    (hu : u ≠ 0) (hv : v ≠ 0) : ‖hs u v‖ < M * ‖u‖ * ‖v‖ := by
  have h1 : ∀ y, ‖hs u (E y)‖ < M * ‖u‖ * w y := fun y => by
    obtain ⟨L, hL⟩ := hs_cont (E y : A w)
    have := strict_sum L (M := M * w y) (fun x => by rw [hL]; linarith [h x y, mul_right_comm M (w y) (w x)]) hu
    rw [hL] at this; linarith [mul_right_comm M (w y) ‖u‖]
  obtain ⟨L, hL⟩ := hs_cont u
  have := strict_sum L (M := M * ‖u‖) (fun y => by rw [hL, hs_comm]; exact h1 y) hv
  rwa [hL, hs_comm] at this

end general

/-- [Mệnh đề 4.1] Với `0 < s < 1` và `u, v ∈ ℓ¹_{w_s}` khác không:
`‖u ⋆ v‖_{1,w} < 2^{1-s} ‖u‖_{1,w} ‖v‖_{1,w}`. -/
theorem mix_not_attained (hs0 : 0 < s) (hs1 : s < 1) :
    haveI : Fact (IsW (ws s)) := ⟨ws_isW hs0.le hs1.le⟩
    haveI : Fact (∃ ρ, DCP2.S5.QuasiSym (ws s) ρ) := ⟨1, ws_sym⟩
    ∀ u v : A (ws s), u ≠ 0 → v ≠ 0 → ‖hs u v‖ < (2 : ℝ) ^ (1 - s) * ‖u‖ * ‖v‖ := by
  haveI : Fact (IsW (ws s)) := ⟨ws_isW hs0.le hs1.le⟩
  haveI : Fact (∃ ρ, DCP2.S5.QuasiSym (ws s) ρ) := ⟨1, ws_sym⟩
  intro u v hu hv
  refine strict_bil (fun x y => ?_) hu hv
  have hM : (1 : ℝ) < 2 ^ (1 - s) := Real.one_lt_rpow (by norm_num) (by linarith)
  have wp : ∀ n, 0 < ws s n := fun n => (ws_isW hs0.le hs1.le).pos n
  have w0 : ws s 0 = 1 := (ws_isW hs0.le hs1.le).zero
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hs_zero_left, norm_E, w0, mul_one]; nlinarith [wp y]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [hs_zero_right, norm_E, w0, mul_one]; nlinarith [wp x]
  refine (hs_E_norm x y).trans_lt ?_
  have h := (S4.Mix.poly_Cw hs0 hs1).2.2 _ (Or.inr ⟨x, y, hx, hy, rfl⟩)
  unfold S4.Mix.ratio at h
  have hp : 0 < S4.Mix.w s 0 x * S4.Mix.w s 0 y := mul_pos (wp x) (wp y)
  rw [div_lt_iff₀ (by linarith)] at h
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]
  unfold ws; linarith

end MixStrict

#print axioms MixStrict.mix_not_attained
