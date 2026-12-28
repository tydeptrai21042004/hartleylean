import KQ5_5_NhanXet
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum

/-!
# Bổ sung cho 5.5: `inf |f| < 2 − √2`

File `KQ5_5` chỉ có đồng nhất thức `δ*² = 1/4 + 2b² + c²`. Ở đây:

* `exists_lt_l2`: mọi đa thức lượng giác có ít nhất hai hệ số khác 0 đều có một điểm `t` với
  `|f(t)|² < Σ |f̂(n)|²` (bất đẳng thức ngặt);
* `fc_lt`: mọi `f` có đúng bốn hệ số với môđun `1/2, b, b, c` (tần số và pha tùy ý, nên `‖f‖_A = 1`) thỏa
  `|f(t)| < 2 − √2` tại một điểm `t` nào đó.

Chứng minh: lấy trung bình trên các căn bậc `N` của đơn vị với trọng `1 + Re(w e^{-idt}) ≥ 0`.
-/

open Finset

namespace DCP2.S5

noncomputable def ek (n : ℤ) (t : ℝ) : ℂ := Complex.exp (n * t * Complex.I)

theorem ek_add (m n : ℤ) (t : ℝ) : ek (m + n) t = ek m t * ek n t := by
  unfold ek; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ek_norm (n : ℤ) (t : ℝ) : ‖ek n t‖ = 1 := by
  unfold ek; rw [show (n:ℂ) * t * Complex.I = ((n * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ek_conj (n : ℤ) (t : ℝ) : (starRingEnd ℂ) (ek n t) = ek (-n) t := by
  unfold ek; rw [← Complex.exp_conj]; congr 1; simp

/-- Trực giao rời rạc. -/
theorem ek_sum {N : ℕ} (hN : 0 < N) {k : ℤ} (hk : k ≠ 0) (hk' : |k| < N) :
    ∑ j ∈ range N, ek k (2 * Real.pi * j / N) = 0 := by
  have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set z := Complex.exp (2 * Real.pi * Complex.I * (k / N)) with hz
  have h1 : ∀ j ∈ range N, ek k (2 * Real.pi * j / N) = z ^ j := fun j _ => by
    unfold ek; rw [hz, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have hzN : z ^ N = 1 := by
    rw [hz, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]; exact ⟨k, by field_simp⟩
  have hz1 : z ≠ 1 := fun h => by
    rw [hz, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hpi := Complex.two_pi_I_ne_zero
    have h2 : (k:ℂ) / N = m := mul_left_cancel₀ hpi (by rw [hm]; ring)
    rw [div_eq_iff hNc] at h2
    have h3 : k = m * N := by exact_mod_cast h2
    have hm0 : m ≠ 0 := fun h => hk (by rw [h3, h, zero_mul])
    have h4 := Int.one_le_abs hm0
    have h5 : |k| = |m| * N := by rw [h3, abs_mul, Nat.abs_cast]
    have h6 : (0:ℤ) < N := by exact_mod_cast hN
    nlinarith
  rw [sum_congr rfl h1, geom_sum_eq hz1, hzN, sub_self, zero_div]

theorem exists_lt_l2 (S : Finset ℤ) (c : ℤ → ℂ) {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hca : c a ≠ 0) (hcb : c b ≠ 0) (hS : ∀ n ∈ S, a ≤ n ∧ n ≤ b) :
    ∃ t : ℝ, ‖∑ n ∈ S, c n * ek n t‖ ^ 2 < ∑ n ∈ S, ‖c n‖ ^ 2 := by
  by_contra hcon
  push Not at hcon
  set C := ∑ n ∈ S, ‖c n‖ ^ 2
  set d := b - a with hd
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N:ℤ) = 2 * d + 1 := ⟨(2 * d + 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hN0 : 0 < N := by omega
  let τ : ℕ → ℝ := fun j => 2 * Real.pi * j / N
  let F : ℝ → ℂ := fun t => ∑ n ∈ S, c n * ek n t
  set z := c b * (starRingEnd ℂ) (c a) with hz
  have hz0 : z ≠ 0 := mul_ne_zero hcb ((map_ne_zero _).2 hca)
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set w : ℂ := -((starRingEnd ℂ) z / (‖z‖ : ℂ)) with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_neg, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hzn.ne']
  have hwz : w * z = -(‖z‖ : ℂ) := by
    have h1 : (starRingEnd ℂ) z * z = (‖z‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have h2 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
    rw [hw, neg_mul, div_mul_eq_mul_div, h1, sq, mul_div_assoc, div_self h2, mul_one]
  -- khai triển `Σ_j e(-kτ_j)|F|²`
  have hexp : ∀ k : ℤ, ∑ j ∈ range N, ek (-k) (τ j) * (F (τ j) * (starRingEnd ℂ) (F (τ j))) =
      ∑ m ∈ S, ∑ n ∈ S, c m * (starRingEnd ℂ) (c n) * ∑ j ∈ range N, ek (m - n - k) (τ j) := fun k => by
    have h1 : ∀ j ∈ range N, ek (-k) (τ j) * (F (τ j) * (starRingEnd ℂ) (F (τ j))) =
        ∑ m ∈ S, ∑ n ∈ S, c m * (starRingEnd ℂ) (c n) * ek (m - n - k) (τ j) := fun j _ => by
      simp only [F, map_sum, map_mul, ek_conj]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [show m - n - k = -k + (m + -n) by ring, ek_add, ek_add]; ring
    rw [sum_congr rfl h1, Finset.sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
  have hone : ∑ j ∈ range N, ek 0 (τ j) = N := by simp [ek]
  have h0 : ∑ j ∈ range N, ek (-0) (τ j) * (F (τ j) * (starRingEnd ℂ) (F (τ j))) = (N:ℂ) * (C:ℂ) := by
    rw [hexp 0]
    have : ∀ m ∈ S, ∑ n ∈ S, c m * (starRingEnd ℂ) (c n) * ∑ j ∈ range N, ek (m - n - 0) (τ j) =
        (N:ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) := fun m hm => by
      rw [Finset.sum_eq_single_of_mem m hm fun n hn hne => by
        have h1 := hS m hm; have h2 := hS n hn
        rw [ek_sum hN0 (by omega) (by rw [hN, abs_lt]; constructor <;> omega), mul_zero]]
      rw [show m - m - 0 = 0 by ring, hone, Complex.mul_conj, Complex.normSq_eq_norm_sq]; ring
    rw [sum_congr rfl this, ← mul_sum, ← Complex.ofReal_sum]
  have h1 : ∑ j ∈ range N, ek (-d) (τ j) * (F (τ j) * (starRingEnd ℂ) (F (τ j))) = (N:ℂ) * z := by
    rw [hexp d, Finset.sum_eq_single_of_mem b hb fun m hm hne => ?_, Finset.sum_eq_single_of_mem a ha fun n hn hne => ?_]
    · rw [show b - a - d = 0 by omega, hone]; ring
    · have h1 := hS n hn
      rw [ek_sum hN0 (by omega) (by rw [hN, abs_lt]; constructor <;> omega), mul_zero]
    · refine Finset.sum_eq_zero fun n hn => ?_
      have h1 := hS m hm; have h2 := hS n hn
      rw [ek_sum hN0 (by omega) (by rw [hN, abs_lt]; constructor <;> omega), mul_zero]
  have h2 : ∑ j ∈ range N, ek (-d) (τ j) = 0 := ek_sum hN0 (by omega) (by rw [hN, abs_lt]; constructor <;> omega)
  have hsq : ∀ t, F t * (starRingEnd ℂ) (F t) = ((‖F t‖ ^ 2 : ℝ) : ℂ) := fun t => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hsq] at h0 h1
  let p : ℕ → ℝ := fun j => 1 + (w * ek (-d) (τ j)).re
  have hp : ∀ j, 0 ≤ p j := fun j => by
    have h3 := Complex.abs_re_le_norm (w * ek (-d) (τ j))
    rw [norm_mul, hwn, ek_norm, one_mul] at h3
    have := (abs_le.1 h3).1
    show 0 ≤ 1 + _; linarith
  have s1 : ∑ j ∈ range N, p j = N := by
    simp only [p]
    rw [sum_add_distrib, ← Complex.re_sum, ← mul_sum, h2, mul_zero]; simp
  have s2 : ∑ j ∈ range N, p j * ‖F (τ j)‖ ^ 2 = N * C - N * ‖z‖ := by
    have e1 : ∑ j ∈ range N, ‖F (τ j)‖ ^ 2 = N * C := by
      have : ((∑ j ∈ range N, ‖F (τ j)‖ ^ 2 : ℝ) : ℂ) = ((N * C : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← h0, Complex.ofReal_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [neg_zero, show ek 0 (τ j) = 1 by simp [ek], one_mul]
      exact_mod_cast this
    have e2 : ∑ j ∈ range N, (w * ek (-d) (τ j)).re * ‖F (τ j)‖ ^ 2 = -(N * ‖z‖) := by
      have : ∀ j ∈ range N, (w * ek (-d) (τ j)).re * ‖F (τ j)‖ ^ 2 =
          (w * (ek (-d) (τ j) * ((‖F (τ j)‖ ^ 2 : ℝ) : ℂ))).re := fun j _ => by
        rw [← mul_assoc, Complex.re_mul_ofReal]
      rw [sum_congr rfl this, ← Complex.re_sum, ← mul_sum, h1, mul_left_comm, hwz]
      rw [show (N:ℂ) * -(‖z‖ : ℂ) = ((-(N * ‖z‖) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    simp only [p, add_mul, one_mul]
    rw [sum_add_distrib, e1, e2]; ring
  have s3 : ∑ j ∈ range N, p j * C ≤ ∑ j ∈ range N, p j * ‖F (τ j)‖ ^ 2 :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcon (τ j)) (hp j)
  rw [← sum_mul, s1, s2] at s3
  have : (0:ℝ) < N := by exact_mod_cast hN0
  nlinarith [mul_pos this hzn]

/-- [Nhận xét 5.5] Mọi `f = Σ_{i<4} c_i e^{i n_i t}` với `n_i` phân biệt, `|c_i| = 1/2, b, b, c`
(`b = (√2−1)/2`, `c = 1/2 − 2b`), có một điểm `t` với `|f(t)| < 2 − √2`. -/
theorem fc_lt (n : Fin 4 → ℤ) (hn : Function.Injective n) (c : Fin 4 → ℂ) (h0 : ‖c 0‖ = 1 / 2) (h1 : ‖c 1‖ = bstar)
    (h2 : ‖c 2‖ = bstar) (h3 : ‖c 3‖ = cstar) : ∃ t : ℝ, ‖∑ i, c i * ek (n i) t‖ < 2 - Real.sqrt 2 := by
  classical
  have hb := fc_bounds
  have hbpos : 0 < bstar := lt_of_lt_of_le hb.2.2.1 hb.2.2.2.1
  have hc : ∀ i, c i ≠ 0 := fun i => by
    have : 0 < ‖c i‖ := by
      fin_cases i
      · show 0 < ‖c 0‖; rw [h0]; norm_num
      · show 0 < ‖c 1‖; rw [h1]; exact hbpos
      · show 0 < ‖c 2‖; rw [h2]; exact hbpos
      · show 0 < ‖c 3‖; rw [h3]; exact hb.2.2.1
    exact norm_pos_iff.1 this
  let g : ℤ → ℂ := fun m => ∑ i, if n i = m then c i else 0
  have hg : ∀ i, g (n i) = c i := fun i => by
    simp only [g, hn.eq_iff]; rw [Finset.sum_ite_eq' univ i c]; simp
  set S := univ.image n
  have hne : S.Nonempty := ⟨n 0, mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨i, -, hi⟩ := mem_image.1 (S.min'_mem hne)
  obtain ⟨j, -, hj⟩ := mem_image.1 (S.max'_mem hne)
  have hlt : S.min' hne < S.max' hne := Finset.min'_lt_max' S (mem_image_of_mem _ (mem_univ 0))
    (mem_image_of_mem _ (mem_univ 1)) (fun h => by simpa using hn h)
  obtain ⟨t, ht⟩ := exists_lt_l2 S g (S.min'_mem hne) (S.max'_mem hne) hlt (by rw [← hi, hg]; exact hc _)
    (by rw [← hj, hg]; exact hc _) fun m hm => ⟨S.min'_le m hm, S.le_max' m hm⟩
  rw [Finset.sum_image fun _ _ _ _ h => hn h, Finset.sum_image fun _ _ _ _ h => hn h] at ht
  simp only [hg] at ht
  refine ⟨t, ?_⟩
  have e : ∑ i, ‖c i‖ ^ 2 = (2 - Real.sqrt 2) ^ 2 := by
    have := fc_identity
    unfold δstar at this
    rw [Fin.sum_univ_four, h0, h1, h2, h3, this]; ring
  rw [e] at ht
  exact lt_of_pow_lt_pow_left₀ 2 (by have := sqrt2_lt; linarith) ht

end DCP2.S5

#print axioms DCP2.S5.exists_lt_l2
#print axioms DCP2.S5.fc_lt
