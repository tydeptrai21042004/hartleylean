import KQ7_0b_BoTro_l2Z
import KQ7_0c_BoTro_ZN
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Mục 7: Định lý app:optimal (sai số minimax dạng đóng, công thức (app:radius))

Mô hình hữu hạn `X = ℤ/Nℤ`, viết trong tọa độ tần số: sau phép biến đổi trực giao `H_N`
(không làm thay đổi chuẩn `ℓ²`), toán tử `T = T_f` trở thành phép nhân với `m : ι → ℝ`
(`ι` hữu hạn là miền tần số). Ở đây `v`, `η` là các vectơ phức, `R` là một ánh xạ tùy ý
(có thể phi tuyến) và sai số là `R(T²v+η) - Tv`.

`E_*` được mô tả không qua `sSup`: (cận dưới) với mọi `R` có cặp `(v, η)` chấp nhận được
với sai số bình phương `≥ E²`, và (cận trên) có quy tắc cụ thể với sai số bình phương `≤ E²`
cho mọi cặp chấp nhận được. Do đó `E_* = E`. Các điều kiện `√r < d₋` v.v. được viết
tương đương dưới dạng bình phương (`r < d₋²`) vì mọi đại lượng đều không âm.
-/

open Finset

namespace S7S8Opt

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bình phương chuẩn `ℓ²`: `‖x‖₂² = ∑ |x_i|²`. -/
noncomputable def nsq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

/-- Dữ liệu quan sát trong tọa độ tần số: `T²v + η`. -/
def data (m : ι → ℝ) (v η : ι → ℂ) : ι → ℂ := fun j => ((m j ^ 2 : ℝ) : ℂ) * v j + η j

/-- Sai số `R(T²v+η) - Tv`. -/
def err (m : ι → ℝ) (R : (ι → ℂ) → (ι → ℂ)) (v η : ι → ℂ) : ι → ℂ :=
  fun i => R (data m v η) i - (m i : ℂ) * v i

/-- Bộ lọc có nhân tử `φ`: `(x_i) ↦ (φ(m_i) x_i)`. -/
def filt (φ : ℝ → ℝ) (m : ι → ℝ) : (ι → ℂ) → (ι → ℂ) := fun x i => (φ (m i) : ℂ) * x i

lemma nsq_nonneg (x : ι → ℂ) : 0 ≤ nsq x := sum_nonneg fun _ _ => by positivity

lemma nsq_neg (x : ι → ℂ) : nsq (-x) = nsq x := by simp [nsq]

lemma nsq_diag (c : ι → ℝ) (x : ι → ℂ) :
    nsq (fun i => ((c i : ℝ) : ℂ) * x i) = ∑ i, c i ^ 2 * ‖x i‖ ^ 2 := by
  unfold nsq; refine sum_congr rfl fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Vectơ một điểm `α e_{i0}`. -/
def sv (i0 : ι) (α : ℝ) : ι → ℂ := fun j => if j = i0 then (α : ℂ) else 0

/-- Vectơ hai điểm `α e_{ia} + β e_{ib}`. -/
def tv (ia ib : ι) (α β : ℝ) : ι → ℂ :=
  fun j => if j = ia then (α : ℂ) else if j = ib then (β : ℂ) else 0

lemma wsum_sv (g : ι → ℝ) (i0 : ι) (α : ℝ) :
    ∑ j, g j * ‖sv i0 α j‖ ^ 2 = g i0 * α ^ 2 := by
  rw [Fintype.sum_eq_single i0 (fun j hj => by simp [sv, hj])]
  simp [sv, Complex.norm_real, sq_abs]

lemma wsum_tv (g : ι → ℝ) (ia ib : ι) (h : ia ≠ ib) (α β : ℝ) :
    ∑ j, g j * ‖tv ia ib α β j‖ ^ 2 = g ia * α ^ 2 + g ib * β ^ 2 := by
  rw [Fintype.sum_eq_add ia ib h (fun j ⟨h1, h2⟩ => by simp [tv, h1, h2])]
  simp [tv, h.symm, Complex.norm_real, sq_abs]

lemma nsq_eq_wsum (x : ι → ℂ) : nsq x = ∑ j, (1 : ℝ) * ‖x j‖ ^ 2 := by simp [nsq]

lemma nsq_sv1 (i0 : ι) (α : ℝ) : nsq (sv i0 α) = α ^ 2 := by
  rw [nsq_eq_wsum, wsum_sv (fun _ => (1 : ℝ)) i0 α, one_mul]

lemma nsq_T2sv (m : ι → ℝ) (i0 : ι) (α : ℝ) :
    nsq (fun i => ((m i ^ 2 : ℝ) : ℂ) * sv i0 α i) = (m i0 ^ 2) ^ 2 * α ^ 2 := by
  rw [nsq_diag]; exact wsum_sv (fun i => (m i ^ 2) ^ 2) i0 α

lemma nsq_Tsv (m : ι → ℝ) (i0 : ι) (α : ℝ) :
    nsq (fun i => ((m i : ℝ) : ℂ) * sv i0 α i) = m i0 ^ 2 * α ^ 2 := by
  rw [nsq_diag]; exact wsum_sv (fun i => m i ^ 2) i0 α

lemma nsq_tv1 (ia ib : ι) (h : ia ≠ ib) (α β : ℝ) : nsq (tv ia ib α β) = α ^ 2 + β ^ 2 := by
  rw [nsq_eq_wsum, wsum_tv (fun _ => (1 : ℝ)) ia ib h α β, one_mul, one_mul]

lemma nsq_T2tv (m : ι → ℝ) (ia ib : ι) (h : ia ≠ ib) (α β : ℝ) :
    nsq (fun i => ((m i ^ 2 : ℝ) : ℂ) * tv ia ib α β i) =
      (m ia ^ 2) ^ 2 * α ^ 2 + (m ib ^ 2) ^ 2 * β ^ 2 := by
  rw [nsq_diag]; exact wsum_tv (fun i => (m i ^ 2) ^ 2) ia ib h α β

lemma nsq_Ttv (m : ι → ℝ) (ia ib : ι) (h : ia ≠ ib) (α β : ℝ) :
    nsq (fun i => ((m i : ℝ) : ℂ) * tv ia ib α β i) = m ia ^ 2 * α ^ 2 + m ib ^ 2 * β ^ 2 := by
  rw [nsq_diag]; exact wsum_tv (fun i => m i ^ 2) ia ib h α β

/-- Bổ đề cận dưới chung: nếu `‖v‖ ≤ ρ` và `‖T²v‖ ≤ δ` thì với mọi `R`, một trong hai cặp
`(v, -T²v)`, `(-v, T²v)` (cùng dữ liệu `0`) có sai số bình phương `≥ ‖Tv‖²`. -/
theorem lower_general (m : ι → ℝ) (R : (ι → ℂ) → (ι → ℂ)) (ρ δ : ℝ) (v : ι → ℂ)
    (hv : nsq v ≤ ρ ^ 2) (hTv : nsq (fun i => ((m i ^ 2 : ℝ) : ℂ) * v i) ≤ δ ^ 2) :
    ∃ v' η' : ι → ℂ, nsq v' ≤ ρ ^ 2 ∧ nsq η' ≤ δ ^ 2 ∧
      nsq (fun i => ((m i : ℝ) : ℂ) * v i) ≤ nsq (err m R v' η') := by
  set w : ι → ℂ := fun i => ((m i ^ 2 : ℝ) : ℂ) * v i with hw
  have d1 : data m v (-w) = 0 := by funext j; simp [data, hw]
  have d2 : data m (-v) w = 0 := by funext j; simp [data, hw]
  set y : ι → ℂ := fun i => ((m i : ℝ) : ℂ) * v i with hy
  have e1 : err m R v (-w) = fun i => R 0 i - y i := by funext i; simp [err, d1, hy]
  have e2 : err m R (-v) w = fun i => R 0 i + y i := by
    funext i; simp [err, d2, hy, mul_neg]
  have par : nsq (err m R v (-w)) + nsq (err m R (-v) w) = 2 * nsq (R 0) + 2 * nsq y := by
    rw [e1, e2]; unfold nsq
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := parallelogram_law_with_norm ℂ (R 0 i) (y i)
    nlinarith [this]
  have h0 := nsq_nonneg (R 0)
  by_cases hc : nsq y ≤ nsq (err m R v (-w))
  · exact ⟨v, -w, hv, by rw [nsq_neg]; exact hTv, hc⟩
  · refine ⟨-v, w, by rw [nsq_neg]; exact hv, hTv, ?_⟩
    push Not at hc; linarith

/-- Dạng dùng được của `lower_general`. -/
theorem lower_wrap (m : ι → ℝ) (R : (ι → ℂ) → (ι → ℂ)) (ρ δ : ℝ) (v : ι → ℂ) (X : ℝ)
    (hv : nsq v ≤ ρ ^ 2) (hTv : nsq (fun i => ((m i ^ 2 : ℝ) : ℂ) * v i) ≤ δ ^ 2)
    (hX : X ≤ nsq (fun i => ((m i : ℝ) : ℂ) * v i)) :
    ∃ v' η' : ι → ℂ, nsq v' ≤ ρ ^ 2 ∧ nsq η' ≤ δ ^ 2 ∧ X ≤ nsq (err m R v' η') := by
  obtain ⟨v', η', g1, g2, g3⟩ := lower_general m R ρ δ v hv hTv
  exact ⟨v', η', g1, g2, hX.trans g3⟩

/-- [Định lý app:optimal, miền `√r < d₋`] Nếu `d₋ = min |m| > √r` (tức `r < d₋²`) thì
`E_* = ρ·r/d₋`, đạt bởi quy tắc `T⁻¹` (bộ lọc nhân tử `1/z`). -/
theorem optimal_inner (m : ι → ℝ) (ρ δ r dm : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hδ : δ = r * ρ) (i0 : ι) (hi0 : |m i0| = dm) (hmin : ∀ i, dm ≤ |m i|)
    (hlt : r < dm ^ 2) :
    (∀ R : (ι → ℂ) → (ι → ℂ), ∃ v η, nsq v ≤ ρ ^ 2 ∧ nsq η ≤ δ ^ 2 ∧
        (ρ * (r / dm)) ^ 2 ≤ nsq (err m R v η)) ∧
    (∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 →
        nsq (err m (filt (fun z => 1 / z) m) v η) ≤ (ρ * (r / dm)) ^ 2) := by
  have hdm0 : 0 ≤ dm := hi0 ▸ abs_nonneg _
  have hdm : 0 < dm := by
    rcases hdm0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hlt; nlinarith
  have hm2 : m i0 ^ 2 = dm ^ 2 := by rw [← sq_abs, hi0]
  constructor
  · intro R
    set α := δ / dm ^ 2
    apply lower_wrap m R ρ δ (sv i0 α)
    · rw [nsq_sv1]
      simp only [α, hδ, div_pow]
      rw [div_le_iff₀ (by positivity)]
      have : r ^ 2 < (dm ^ 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ρ]
    · rw [nsq_T2sv, hm2]; apply le_of_eq; simp only [α]; field_simp
    · rw [nsq_Tsv, hm2]; apply le_of_eq; simp only [α, hδ]; field_simp; try ring
  · intro v η hv hη
    have key : ∀ i, ‖err m (filt (fun z => 1 / z) m) v η i‖ ^ 2 ≤ ‖η i‖ ^ 2 / dm ^ 2 := by
      intro i
      have hmi : 0 < |m i| := lt_of_lt_of_le hdm (hmin i)
      have hne : m i ≠ 0 := abs_pos.mp hmi
      have hne' : (m i : ℂ) ≠ 0 := by exact_mod_cast hne
      have e : err m (filt (fun z => 1 / z) m) v η i = ((1 / m i : ℝ) : ℂ) * η i := by
        simp only [err, filt, data]; push_cast; field_simp; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
        one_pow]
      rw [div_mul_eq_mul_div, one_mul]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← sq_abs (m i)]; exact pow_le_pow_left₀ hdm0 (hmin i) 2
    calc nsq (err m (filt (fun z => 1 / z) m) v η) ≤ ∑ i, ‖η i‖ ^ 2 / dm ^ 2 :=
          sum_le_sum fun i _ => key i
      _ = nsq η / dm ^ 2 := by rw [nsq, sum_div]
      _ ≤ δ ^ 2 / dm ^ 2 := div_le_div_of_nonneg_right hη (by positivity)
      _ = (ρ * (r / dm)) ^ 2 := by rw [hδ]; field_simp

/-- [Định lý app:optimal, miền `√r > d₊`] Nếu `d₊ = max |m|` thỏa `d₊² < r` thì
`E_* = ρ d₊`, đạt bởi ánh xạ không. -/
theorem optimal_outer (m : ι → ℝ) (ρ δ r dM : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hδ : δ = r * ρ) (i0 : ι) (hi0 : |m i0| = dM) (hmax : ∀ i, |m i| ≤ dM)
    (hgt : dM ^ 2 < r) :
    (∀ R : (ι → ℂ) → (ι → ℂ), ∃ v η, nsq v ≤ ρ ^ 2 ∧ nsq η ≤ δ ^ 2 ∧
        (ρ * dM) ^ 2 ≤ nsq (err m R v η)) ∧
    (∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 →
        nsq (err m (fun _ => 0) v η) ≤ (ρ * dM) ^ 2) := by
  have hdM0 : 0 ≤ dM := hi0 ▸ abs_nonneg _
  have hm2 : m i0 ^ 2 = dM ^ 2 := by rw [← sq_abs, hi0]
  constructor
  · intro R
    apply lower_wrap m R ρ δ (sv i0 ρ)
    · rw [nsq_sv1]
    · rw [nsq_T2sv, hm2, hδ]
      have h1 : (dM ^ 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hgt.le 2
      nlinarith [sq_nonneg ρ]
    · rw [nsq_Tsv, hm2]; apply le_of_eq; ring
  · intro v η hv hη
    have key : ∀ i, ‖err m (fun _ => 0) v η i‖ ^ 2 ≤ dM ^ 2 * ‖v i‖ ^ 2 := by
      intro i
      simp only [err, Pi.zero_apply, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (abs_nonneg _) (hmax i) 2
    calc nsq (err m (fun _ => 0) v η) ≤ ∑ i, dM ^ 2 * ‖v i‖ ^ 2 := sum_le_sum fun i _ => key i
      _ = dM ^ 2 * nsq v := by rw [nsq, mul_sum]
      _ ≤ dM ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = (ρ * dM) ^ 2 := by ring

/-- Bất đẳng thức tại một tần số cho bộ lọc `F(z) = z³/(a²b²+z⁴)`:
`|F(z)(z²V+Y) - zV|² ≤ (a²b²|V|²+|Y|²)/(a²+b²)` khi `(z²-a²)(z²-b²) ≥ 0`. -/
theorem coordF (a b z : ℝ) (V Y : ℂ) (hS : 0 < a ^ 2 + b ^ 2)
    (hgap : 0 ≤ (z ^ 2 - a ^ 2) * (z ^ 2 - b ^ 2)) :
    ‖((z ^ 3 / (a ^ 2 * b ^ 2 + z ^ 4) : ℝ) : ℂ) * (((z ^ 2 : ℝ) : ℂ) * V + Y) - (z : ℂ) * V‖ ^ 2
      ≤ (a ^ 2 * b ^ 2 * ‖V‖ ^ 2 + ‖Y‖ ^ 2) / (a ^ 2 + b ^ 2) := by
  by_cases hz : z = 0
  · subst hz; simp; positivity
  set den := a ^ 2 * b ^ 2 + z ^ 4 with hden
  have hz4 : 0 < z ^ 4 := by positivity
  have hd : 0 < den := by rw [hden]; positivity
  have hd' : ((a : ℂ) ^ 2 * (b : ℂ) ^ 2 + (z : ℂ) ^ 4) ≠ 0 := by
    have : ((den : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simpa [hden] using this
  have e : ((z ^ 3 / den : ℝ) : ℂ) * (((z ^ 2 : ℝ) : ℂ) * V + Y) - (z : ℂ) * V =
      ((z / den : ℝ) : ℂ) * (((z ^ 2 : ℝ) : ℂ) * Y - ((a ^ 2 * b ^ 2 : ℝ) : ℂ) * V) := by
    simp only [hden]; push_cast; field_simp; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  set N := ‖((z ^ 2 : ℝ) : ℂ) * Y - ((a ^ 2 * b ^ 2 : ℝ) : ℂ) * V‖
  have hN : N ≤ z ^ 2 * ‖Y‖ + a ^ 2 * b ^ 2 * ‖V‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hN0 : 0 ≤ N := norm_nonneg _
  set W := ‖Y‖ ^ 2 + a ^ 2 * b ^ 2 * ‖V‖ ^ 2
  have hCS : (z ^ 2 * ‖Y‖ + a ^ 2 * b ^ 2 * ‖V‖) ^ 2 ≤ den * W := by
    simp only [hden, W]
    nlinarith [sq_nonneg (z ^ 2 * (a * b * ‖V‖) - a * b * ‖Y‖)]
  calc (|z / den| * N) ^ 2 = z ^ 2 / den ^ 2 * N ^ 2 := by
        rw [mul_pow, sq_abs, div_pow]
    _ ≤ z ^ 2 / den ^ 2 * (z ^ 2 * ‖Y‖ + a ^ 2 * b ^ 2 * ‖V‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 hN 2) (by positivity)
    _ ≤ z ^ 2 / den ^ 2 * (den * W) := mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = z ^ 2 * W / den := by field_simp
    _ ≤ W / (a ^ 2 + b ^ 2) := by
        rw [div_le_div_iff₀ hd hS]
        have hW : 0 ≤ W := by positivity
        have : z ^ 2 * (a ^ 2 + b ^ 2) ≤ den := by rw [hden]; nlinarith
        nlinarith
    _ = (a ^ 2 * b ^ 2 * ‖V‖ ^ 2 + ‖Y‖ ^ 2) / (a ^ 2 + b ^ 2) := by simp only [W]; ring_nf

/-- Bất đẳng thức `∑(y_i + c v_i)² ≤ (δ + cρ)²` khi `∑y² ≤ δ²`, `∑v² ≤ ρ²` (Minkowski). -/
theorem sum_sq_add_le (y w : ι → ℝ) (c δ ρ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hy : ∑ i, y i ^ 2 ≤ δ ^ 2) (hw : ∑ i, w i ^ 2 ≤ ρ ^ 2) :
    ∑ i, (y i + c * w i) ^ 2 ≤ (δ + c * ρ) ^ 2 := by
  have ex : ∑ i, (y i + c * w i) ^ 2 =
      ∑ i, y i ^ 2 + 2 * c * ∑ i, y i * w i + c ^ 2 * ∑ i, w i ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have cs := sum_mul_sq_le_sq_mul_sq univ y w
  have hyw : ∑ i, y i * w i ≤ δ * ρ := by
    have h1 : (∑ i, y i * w i) ^ 2 ≤ (δ * ρ) ^ 2 := by
      rw [mul_pow]
      exact cs.trans (mul_le_mul hy hw (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    by_contra hcon; push Not at hcon
    have : 0 ≤ δ * ρ := mul_nonneg hδ hρ
    nlinarith
  rw [ex]
  nlinarith [mul_le_mul_of_nonneg_left hyw (by positivity : (0 : ℝ) ≤ 2 * c),
    mul_le_mul_of_nonneg_left hw (sq_nonneg c)]

/-- [Định lý app:optimal, miền giữa] Giả sử `0 ≤ a ≤ b`, `a² ≤ r ≤ b²` (tức `a ≤ √r ≤ b`),
`a, b ∈ D` và không có điểm nào của `D = {|m_i|}` nằm ngặt giữa `a` và `b`. Khi đó
`E_*² = ρ²(a²b²+r²)/(a²+b²)`, đạt bởi bộ lọc `F(z) = z³/(a²b²+z⁴)` (`F(0)=0`).
Nếu thêm `√r ∈ D` thì `E_*² = δρ` và bộ lọc Tikhonov `R_r` (nhân tử `z/(z²+r)`) cũng đạt. -/
theorem optimal_middle (m : ι → ℝ) (ρ δ r a b : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hδ : δ = r * ρ) (ha : 0 ≤ a) (hab : a ≤ b) (hra : a ^ 2 ≤ r) (hrb : r ≤ b ^ 2)
    (ia ib : ι) (hia : |m ia| = a) (hib : |m ib| = b)
    (hgap : ∀ i, |m i| ≤ a ∨ b ≤ |m i|) :
    (∀ R : (ι → ℂ) → (ι → ℂ), ∃ v η, nsq v ≤ ρ ^ 2 ∧ nsq η ≤ δ ^ 2 ∧
        ρ ^ 2 * (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) ≤ nsq (err m R v η)) ∧
    (∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 →
        nsq (err m (filt (fun z => z ^ 3 / (a ^ 2 * b ^ 2 + z ^ 4)) m) v η)
          ≤ ρ ^ 2 * (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2)) ∧
    ((∃ i, m i ^ 2 = r) →
      ρ ^ 2 * (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) = δ * ρ ∧
      ∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 →
        nsq (err m (filt (fun z => z / (z ^ 2 + r)) m) v η) ≤ δ * ρ) := by
  have hb2 : 0 < b ^ 2 := lt_of_lt_of_le hr hrb
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  have hma : m ia ^ 2 = a ^ 2 := by rw [← sq_abs, hia]
  have hmb : m ib ^ 2 = b ^ 2 := by rw [← sq_abs, hib]
  have hgap2 : ∀ i, 0 ≤ (m i ^ 2 - a ^ 2) * (m i ^ 2 - b ^ 2) := by
    intro i
    rcases hgap i with h | h
    · have h1 : m i ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
      nlinarith
    · have h1 : b ^ 2 ≤ m i ^ 2 := by
        rw [← sq_abs (m i)]; exact pow_le_pow_left₀ (le_trans ha hab) h 2
      have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- cận dưới
    intro R
    rcases hab.lt_or_eq with hlt | heq
    · have hne : ia ≠ ib := by
        intro h; rw [h, hib] at hia; linarith
      have ha4 : a ^ 4 < b ^ 4 := by
        have := pow_lt_pow_left₀ hlt ha (by norm_num : (4 : ℕ) ≠ 0); exact this
      set θ := (b ^ 4 - r ^ 2) / (b ^ 4 - a ^ 4) with hθ
      have hθ0 : 0 ≤ θ := by
        apply div_nonneg _ (by linarith)
        have : r ^ 2 ≤ (b ^ 2) ^ 2 := pow_le_pow_left₀ hr.le hrb 2
        nlinarith
      have hθ1 : θ ≤ 1 := by
        rw [hθ, div_le_one (by linarith)]
        have : (a ^ 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hra 2
        nlinarith
      have s1 : (ρ * √θ) ^ 2 = ρ ^ 2 * θ := by rw [mul_pow, Real.sq_sqrt hθ0]
      have s2 : (ρ * √(1 - θ)) ^ 2 = ρ ^ 2 * (1 - θ) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hden : b ^ 4 - a ^ 4 ≠ 0 := by linarith
      apply lower_wrap m R ρ δ (tv ia ib (ρ * √θ) (ρ * √(1 - θ)))
      · rw [nsq_tv1 _ _ hne, s1, s2]; apply le_of_eq; ring
      · rw [nsq_T2tv _ _ _ hne, s1, s2, hma, hmb, hδ, hθ]
        apply le_of_eq
        field_simp
        ring
      · rw [nsq_Ttv _ _ _ hne, s1, s2, hma, hmb, hθ]
        apply le_of_eq
        have : b ^ 4 - a ^ 4 = (b ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2) := by ring
        have hba : b ^ 2 - a ^ 2 ≠ 0 := by
          have : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hlt ha (by norm_num); linarith
        rw [this]
        field_simp
        ring
    · -- a = b = √r
      subst heq
      have har : a ^ 2 = r := le_antisymm hra hrb
      apply lower_wrap m R ρ δ (sv ia ρ)
      · rw [nsq_sv1]
      · rw [nsq_T2sv, hma, hδ, har]; apply le_of_eq; ring
      · rw [nsq_Tsv, hma, har]
        apply le_of_eq; field_simp; try ring
  · -- cận trên
    intro v η hv hη
    have key : ∀ i, ‖err m (filt (fun z => z ^ 3 / (a ^ 2 * b ^ 2 + z ^ 4)) m) v η i‖ ^ 2 ≤
        (a ^ 2 * b ^ 2 * ‖v i‖ ^ 2 + ‖η i‖ ^ 2) / (a ^ 2 + b ^ 2) := by
      intro i
      exact coordF a b (m i) (v i) (η i) hS (hgap2 i)
    calc _ ≤ ∑ i, (a ^ 2 * b ^ 2 * ‖v i‖ ^ 2 + ‖η i‖ ^ 2) / (a ^ 2 + b ^ 2) :=
          sum_le_sum fun i _ => key i
      _ = (a ^ 2 * b ^ 2 * nsq v + nsq η) / (a ^ 2 + b ^ 2) := by
          rw [← sum_div, sum_add_distrib, ← mul_sum]; rfl
      _ ≤ (a ^ 2 * b ^ 2 * ρ ^ 2 + δ ^ 2) / (a ^ 2 + b ^ 2) := by
          apply div_le_div_of_nonneg_right _ hS.le
          nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ a ^ 2 * b ^ 2)]
      _ = ρ ^ 2 * (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) := by rw [hδ]; ring
  · -- Tikhonov khi √r ∈ D
    rintro ⟨i1, hi1⟩
    constructor
    · rcases hgap i1 with h | h
      · have h1 : m i1 ^ 2 ≤ a ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        have har : a ^ 2 = r := le_antisymm hra (by linarith)
        rw [hδ, ← har]; field_simp; try ring
      · have h1 : b ^ 2 ≤ m i1 ^ 2 := by
          rw [← sq_abs (m i1)]; exact pow_le_pow_left₀ (le_trans ha hab) h 2
        have hbr : b ^ 2 = r := le_antisymm (by linarith) hrb
        rw [hδ, ← hbr]; field_simp; try ring
    · intro v η hv hη
      have key : ∀ i, ‖err m (filt (fun z => z / (z ^ 2 + r)) m) v η i‖ ^ 2 ≤
          (‖η i‖ + r * ‖v i‖) ^ 2 / (4 * r) := by
        intro i
        have hd : 0 < m i ^ 2 + r := by positivity
        have hd' : ((m i : ℂ) ^ 2 + (r : ℂ)) ≠ 0 := by
          have : (((m i ^ 2 + r : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
          simpa using this
        have e : err m (filt (fun z => z / (z ^ 2 + r)) m) v η i =
            ((m i / (m i ^ 2 + r) : ℝ) : ℂ) * (η i - (r : ℂ) * v i) := by
          simp only [err, filt, data]; push_cast; field_simp; ring
        rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hN : ‖η i - (r : ℂ) * v i‖ ≤ ‖η i‖ + r * ‖v i‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        have hz : (m i / (m i ^ 2 + r)) ^ 2 ≤ 1 / (4 * r) := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (m i ^ 2 - r)]
        calc (m i / (m i ^ 2 + r)) ^ 2 * ‖η i - (r : ℂ) * v i‖ ^ 2
            ≤ 1 / (4 * r) * (‖η i‖ + r * ‖v i‖) ^ 2 :=
              mul_le_mul hz (pow_le_pow_left₀ (norm_nonneg _) hN 2) (by positivity)
                (by positivity)
          _ = (‖η i‖ + r * ‖v i‖) ^ 2 / (4 * r) := by ring
      have hsum := sum_sq_add_le (fun i => ‖η i‖) (fun i => ‖v i‖) r δ ρ hr.le
        (by rw [hδ]; positivity) hρ.le hη hv
      calc _ ≤ ∑ i, (‖η i‖ + r * ‖v i‖) ^ 2 / (4 * r) := sum_le_sum fun i _ => key i
        _ = (∑ i, (‖η i‖ + r * ‖v i‖) ^ 2) / (4 * r) := by rw [sum_div]
        _ ≤ (δ + r * ρ) ^ 2 / (4 * r) := div_le_div_of_nonneg_right hsum (by positivity)
        _ = δ * ρ := by rw [hδ]; field_simp; ring

/-- [Định lý app:optimal, nhận xét quy hoạch Foucart–Liao] Với `c₁ = a²b²/(a²+b²)`,
`c₂ = 1/(a²+b²)`: `c₁ + c₂ z⁴ - z² = (z²-a²)(z²-b²)/(a²+b²)` và
`c₁ρ² + c₂δ² = ρ²(a²b²+r²)/(a²+b²)` khi `δ = rρ`. (Định lý 8 của Foucart–Liao là trích dẫn.) -/
theorem lp_certificate (a b z ρ r : ℝ) (hS : 0 < a ^ 2 + b ^ 2) :
    a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) + 1 / (a ^ 2 + b ^ 2) * z ^ 4 - z ^ 2
      = (z ^ 2 - a ^ 2) * (z ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ∧
    a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) * ρ ^ 2 + 1 / (a ^ 2 + b ^ 2) * (r * ρ) ^ 2
      = ρ ^ 2 * (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) := by
  constructor <;> (field_simp; try ring)

end

end S7S8Opt

#print axioms S7S8Opt.lower_general
#print axioms S7S8Opt.optimal_inner
#print axioms S7S8Opt.optimal_outer
#print axioms S7S8Opt.coordF
#print axioms S7S8Opt.optimal_middle
#print axioms S7S8Opt.lp_certificate

/-! # Định lý 7.2 đầy đủ, trên cả hai mô hình `ℓ²(ℤ)` và `ℓ²(ℤ/N)`

Phần `SM` chứng minh chung; `app_optimal_Z` và `app_optimal_N` là phát biểu cho `T_f`. -/

namespace Mh

open Set
open scoped ENNReal InnerProductSpace

section general
variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- `x₀e₀ + x₁e₁`. -/
noncomputable def Vb (e : Bool → 𝓗) (x : Bool → ℂ) : 𝓗 := ∑ i, x i • e i

theorem Vb_inner {e : Bool → 𝓗} (he : Orthonormal ℂ e) (x : Bool → ℂ) (i : Bool) :
    ⟪e i, Vb e x⟫_ℂ = x i := he.inner_right_fintype x i

theorem Vb_norm {e : Bool → 𝓗} (he : Orthonormal ℂ e) (x : Bool → ℂ) :
    ‖Vb e x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have h : ⟪Vb e x, Vb e x⟫_ℂ = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => unfold Vb
    rw [he.inner_sum x x Finset.univ]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; exact RCLike.mul_conj (x i)
  have h2 : ⟪Vb e x, Vb e x⟫_ℂ = ((‖Vb e x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  exact_mod_cast h2.symm.trans h

theorem Vb_map (A : 𝓗 →L[ℂ] 𝓗) {e : Bool → 𝓗} {c : Bool → ℂ} (h : ∀ i, A (e i) = c i • e i)
    (x : Bool → ℂ) : A (Vb e x) = Vb e fun i => c i * x i := by
  unfold Vb; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h, smul_smul, mul_comm]

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] (S : SM Ω 𝓗) (m : C(Ω, ℝ))

theorem mem_Ds (ω : Ω) : |m ω| ∈ Ds m := ⟨ω, rfl⟩

/-- Miền trong: `r < d₋²`. -/
theorem opt_inner {ρ δ dm : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hdm : IsLeast (Ds m) dm)
    (h : √(δ / ρ) < dm) :
    Estar (S.T m) ρ δ = ENNReal.ofReal (ρ * (δ / ρ / dm)) ∧
    ∃ R : 𝓗 →L[ℂ] 𝓗, R ∘L S.T m = 1 ∧ S.T m ∘L R = 1 ∧ risk (S.T m) ρ δ R = Estar (S.T m) ρ δ ∧
      LipC R ≤ ENNReal.ofReal (1 / dm) := by
  have h0 : 0 < dm := (Real.sqrt_nonneg _).trans_lt h
  have h1 : δ < ρ * dm ^ 2 := by
    have := (Real.sqrt_lt' h0).1 h; rw [div_lt_iff₀ hρ] at this; linarith
  have e1 : ρ * (δ / ρ / dm) = δ / dm := by field_simp
  have hm : ∀ ω, dm ≤ |m ω| := fun ω => hdm.2 (mem_Ds m ω)
  have hm0 : ∀ ω, m ω ≠ 0 := fun ω => abs_pos.1 (h0.trans_le (hm ω))
  have hmin : min (ρ * dm) (δ / dm) = δ / dm := min_eq_right (by
    rw [div_le_iff₀ h0]; nlinarith)
  have low : ENNReal.ofReal (δ / dm) ≤ Estar (S.T m) ρ δ := le_iInf fun R => by
    rw [← hmin]; exact S.lower_d m hdm.1 h0 hρ hδ R
  let g : C(Ω, ℝ) := ⟨fun ω => (m ω)⁻¹, m.continuous.inv₀ hm0⟩
  have gb : ∀ ω, |g ω| ≤ 1 / dm := fun ω => by
    show |(m ω)⁻¹| ≤ _
    rw [abs_inv, ← one_div]; exact one_div_le_one_div_of_le h0 (hm ω)
  have up : risk (S.T m) ρ δ (S.fil g) ≤ ENNReal.ofReal (δ / dm) := by
    refine S.risk_pw m (A := 0) (B := (1 / dm) ^ 2) g hρ.le hδ.le le_rfl (by positivity) (by positivity)
      (fun ω V Y => ?_) (by rw [zero_mul, zero_add, ← mul_pow]; exact le_of_eq (by ring))
    have e : (g ω : ℂ) * (((m ω ^ 2 : ℝ) : ℂ) * V + Y) - (m ω : ℂ) * V = (g ω : ℂ) * Y := by
      have hc : (m ω : ℂ) ≠ 0 := by exact_mod_cast hm0 ω
      show (((m ω)⁻¹ : ℝ) : ℂ) * (((m ω ^ 2 : ℝ) : ℂ) * V + Y) - (m ω : ℂ) * V = (((m ω)⁻¹ : ℝ) : ℂ) * Y
      push_cast; field_simp; ring
    rw [e, norm_mul, mul_pow, zero_mul, zero_add, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (gb ω) 2) (sq_nonneg _)
  have gm : cof g * cof m = 1 := by
    ext ω; show (((m ω)⁻¹ : ℝ) : ℂ) * (m ω : ℂ) = 1
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hm0 ω)]; rfl
  have hE : Estar (S.T m) ρ δ = ENNReal.ofReal (δ / dm) := le_antisymm ((iInf_le _ _).trans up) low
  refine ⟨by rw [e1, hE], S.fil g, ?_, ?_, ?_, S.lip_fil (by positivity) gb⟩
  · show S.op (cof g) * S.op (cof m) = 1
    rw [← map_mul, gm, map_one]
  · show S.op (cof m) * S.op (cof g) = 1
    rw [← map_mul, mul_comm, gm, map_one]
  · exact le_antisymm (hE ▸ up) (iInf_le _ _)

/-- Miền ngoài: `r ≥ d₊²`. -/
theorem opt_outer {ρ δ dp : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hdp : IsGreatest (Ds m) dp)
    (h : dp ≤ √(δ / ρ)) :
    Estar (S.T m) ρ δ = ENNReal.ofReal (ρ * dp) ∧
    risk (S.T m) ρ δ (fun _ => 0) = Estar (S.T m) ρ δ := by
  have h0 : 0 ≤ dp := by obtain ⟨ω, h⟩ := hdp.1; rw [← h]; exact abs_nonneg _
  have low : ENNReal.ofReal (ρ * dp) ≤ Estar (S.T m) ρ δ := by
    rcases h0.eq_or_lt with h2 | h2
    · rw [← h2, mul_zero, ENNReal.ofReal_zero]; exact bot_le
    · refine le_iInf fun R => ?_
      have h1 : dp ^ 2 ≤ δ / ρ := (Real.le_sqrt h0 (by positivity)).1 h
      rw [le_div_iff₀ hρ] at h1
      have : min (ρ * dp) (δ / dp) = ρ * dp := min_eq_left (by rw [le_div_iff₀ h2]; nlinarith)
      rw [← this]; exact S.lower_d m hdp.1 h2 hρ hδ R
  have up : risk (S.T m) ρ δ (fun _ => 0) ≤ ENNReal.ofReal (ρ * dp) := by
    refine (risk_le (by positivity)).2 fun v η hv hη => ?_
    rw [zero_sub, norm_neg, mul_comm]
    refine (S.op_le h0 (fun ω => ?_) v).trans (mul_le_mul_of_nonneg_left hv h0)
    rw [cof_apply, Complex.norm_real]; exact hdp.2 (mem_Ds m ω)
  have hE : Estar (S.T m) ρ δ = _ := le_antisymm ((iInf_le _ _).trans up) low
  exact ⟨hE, le_antisymm (up.trans hE.ge) (iInf_le _ _)⟩

/-- `E_*/ρ` ở miền giữa. -/
noncomputable def eMid (a b r : ℝ) : ℝ := √((a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2))

/-- Miền giữa. Giả thiết `a = b` hoặc `Ω` rời rạc: trên lưới vô hạn `D` là một đoạn nên luôn có
`a = b`; trên `ℤ/N` miền tần số rời rạc. -/
theorem opt_mid {ρ δ a b : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (ha : IsGreatest (Ds m ∩ Icc 0 √(δ / ρ)) a) (hb : IsLeast (Ds m ∩ Ici √(δ / ρ)) b)
    (hc : a = b ∨ DiscreteTopology Ω) :
    Estar (S.T m) ρ δ = ENNReal.ofReal (ρ * eMid a b (δ / ρ)) ∧
    ∃ g : C(Ω, ℝ), (∀ ω, g ω = m ω ^ 3 / (a ^ 2 * b ^ 2 + m ω ^ 4)) ∧
      risk (S.T m) ρ δ (S.fil g) = Estar (S.T m) ρ δ := by
  set r := δ / ρ with hr
  have hr0 : 0 < r := by positivity
  have hsr : 0 < √r := Real.sqrt_pos.2 hr0
  have a0 : 0 ≤ a := ha.1.2.1
  have ar : a ^ 2 ≤ r := (Real.le_sqrt a0 hr0.le).1 ha.1.2.2
  have b0 : 0 < b := hsr.trans_le hb.1.2
  have br : r ≤ b ^ 2 := (Real.sqrt_le_left b0.le).1 hb.1.2
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  have hδr : δ = r * ρ := by rw [hr]; field_simp
  have hgap : ∀ ω, 0 ≤ (m ω ^ 2 - a ^ 2) * (m ω ^ 2 - b ^ 2) := fun ω => by
    rw [← sq_abs (m ω)]
    rcases le_total |m ω| √r with h | h
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (ha.2 ⟨mem_Ds m ω, abs_nonneg _, h⟩) 2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h1 := pow_le_pow_left₀ b0.le (hb.2 ⟨mem_Ds m ω, h⟩) 2
      exact mul_nonneg (by linarith) (by linarith)
  have hcont : Continuous fun ω => m ω ^ 3 / (a ^ 2 * b ^ 2 + m ω ^ 4) := by
    rcases hc with h | h
    · have : 0 < a := h ▸ b0
      exact Continuous.div (by fun_prop) (by fun_prop) fun ω => by positivity
    · exact continuous_of_discreteTopology
  have he2 : (ρ * eMid a b r) ^ 2 = ρ ^ 2 * ((a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2)) := by
    rw [mul_pow]; unfold eMid; rw [Real.sq_sqrt (by positivity)]
  have he0 : 0 ≤ ρ * eMid a b r := mul_nonneg hρ.le (Real.sqrt_nonneg _)
  let g : C(Ω, ℝ) := ⟨_, hcont⟩
  have up : risk (S.T m) ρ δ (S.fil g) ≤ ENNReal.ofReal (ρ * eMid a b r) := by
    refine S.risk_pw m (A := a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)) (B := 1 / (a ^ 2 + b ^ 2)) g hρ.le hδ.le
      (by positivity) (by positivity) he0 (fun ω V Y => ?_) (le_of_eq ?_)
    · refine (S7S8Opt.coordF a b (m ω) V Y hS (hgap ω)).trans (le_of_eq (by ring))
    · rw [he2, hδr]; ring
  have low : ENNReal.ofReal (ρ * eMid a b r) ≤ Estar (S.T m) ρ δ := by
    refine le_iInf fun R => ?_
    rcases eq_or_ne a b with hab | hab
    · -- `a = b = √r`
      have h1 : a = √r := le_antisymm ha.1.2.2 (hab ▸ hb.1.2)
      have h2 : a ^ 2 = r := by rw [h1, Real.sq_sqrt hr0.le]
      have ha0 : 0 < a := h1 ▸ hsr
      have h3 : eMid a b r = a := by
        unfold eMid; rw [← hab, h2, show (r * r + r ^ 2) / (r + r) = r by field_simp, h1]
      have h4 : min (ρ * a) (δ / a) = ρ * a := min_eq_left (by rw [le_div_iff₀ ha0, hδr, ← h2]; nlinarith)
      rw [h3, ← h4]; exact S.lower_d m ha.1.1 ha0 hρ hδ R
    · have hD : DiscreteTopology Ω := hc.resolve_left hab
      have hlt : a < b := lt_of_le_of_ne (ha.1.2.2.trans hb.1.2) hab
      obtain ⟨ia, hia⟩ := ha.1.1
      obtain ⟨ib, hib⟩ := hb.1.1
      have hia : |m ia| = a := hia
      have hib : |m ib| = b := hib
      have hne : ia ≠ ib := fun h => hab (by rw [← hia, ← hib, h])
      obtain ⟨e, he, hop⟩ := S.eig2 hne
      have hD4 : 0 < b ^ 4 - a ^ 4 := by
        have := pow_lt_pow_left₀ hlt a0 (by norm_num : (4 : ℕ) ≠ 0); linarith
      set θ := (b ^ 4 - r ^ 2) / (b ^ 4 - a ^ 4) with hθ
      have t0 : 0 ≤ θ := div_nonneg (by nlinarith) hD4.le
      have t1 : 0 ≤ 1 - θ := by
        rw [sub_nonneg, hθ, div_le_one hD4]; nlinarith [sq_nonneg a]
      let x : Bool → ℂ := fun i => if i then ((ρ * √(1 - θ) : ℝ) : ℂ) else ((ρ * √θ : ℝ) : ℂ)
      have nx : ∀ c : Bool → ℂ, ∑ i, ‖c i * x i‖ ^ 2 =
          ‖c false‖ ^ 2 * (ρ ^ 2 * θ) + ‖c true‖ ^ 2 * (ρ ^ 2 * (1 - θ)) := fun c => by
        rw [Fintype.sum_bool]
        simp only [x, if_true, Bool.false_eq_true, if_false, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, Real.sq_sqrt t0, Real.sq_sqrt t1]
        ring
      let cm : Bool → ℂ := fun i => cof m (if i then ib else ia)
      have hTe : ∀ y : Bool → ℂ, S.T m (Vb e y) = Vb e fun i => cm i * y i :=
        fun y => Vb_map _ (fun i => hop (cof m) i) y
      have ca : ‖cm false‖ = a := by
        show ‖((m ia : ℝ) : ℂ)‖ = a
        rw [Complex.norm_real]; exact hia
      have cb : ‖cm true‖ = b := by
        show ‖((m ib : ℝ) : ℂ)‖ = b
        rw [Complex.norm_real]; exact hib
      have n0 : ‖Vb e x‖ ^ 2 = ρ ^ 2 := by
        have := nx fun _ => 1
        simp only [one_mul, norm_one, one_pow] at this
        rw [Vb_norm he, this]; ring
      have n1 : ‖S.T m (Vb e x)‖ ^ 2 = (ρ * eMid a b r) ^ 2 := by
        rw [hTe, Vb_norm he, nx, ca, cb, he2, hθ]
        have : b ^ 4 - a ^ 4 = (b ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2) := by ring
        have h5 : b ^ 2 - a ^ 2 ≠ 0 := by nlinarith
        rw [this]; field_simp; ring
      have n2 : ‖S.T m (S.T m (Vb e x))‖ ^ 2 = δ ^ 2 := by
        rw [hTe, hTe, Vb_norm he]
        have := nx fun i => cm i * cm i
        simp only [mul_assoc] at this ⊢
        rw [this, norm_mul, norm_mul, ca, cb, hθ, hδr]; field_simp; ring
      have k := lower (S.T m) (ρ := ρ) (δ := δ) R (v := Vb e x)
        (le_of_eq ((pow_left_inj₀ (norm_nonneg _) hρ.le two_ne_zero).1 n0))
        (le_of_eq ((pow_left_inj₀ (norm_nonneg _) hδ.le two_ne_zero).1 n2))
      rwa [(pow_left_inj₀ (norm_nonneg _) he0 two_ne_zero).1 n1] at k
  have hE : Estar (S.T m) ρ δ = _ := le_antisymm ((iInf_le _ _).trans up) low
  exact ⟨hE, g, fun _ => rfl, le_antisymm (up.trans hE.ge) (iInf_le _ _)⟩

/-- Khi `√r ∈ D`: `E_* = √(δρ)` và Tikhonov `R_r = (T²+rI)⁻¹T` cũng tối ưu. -/
theorem opt_tik {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (h : √(δ / ρ) ∈ Ds m) :
    Estar (S.T m) ρ δ = ENNReal.ofReal √(δ * ρ) ∧
    ∃ g : C(Ω, ℝ), (∀ ω, g ω = m ω / (m ω ^ 2 + δ / ρ)) ∧
      risk (S.T m) ρ δ (S.fil g) = Estar (S.T m) ρ δ := by
  set r := δ / ρ with hr
  have hr0 : 0 < r := by positivity
  have hsr : 0 < √r := Real.sqrt_pos.2 hr0
  have hδr : δ = r * ρ := by rw [hr]; field_simp
  have e0 : √(δ * ρ) = ρ * √r := by
    rw [hδr, mul_assoc, Real.sqrt_mul hr0.le, Real.sqrt_mul_self hρ.le, mul_comm]
  have low : ENNReal.ofReal √(δ * ρ) ≤ Estar (S.T m) ρ δ := le_iInf fun R => by
    have h4 : min (ρ * √r) (δ / √r) = ρ * √r := min_eq_left (by
      rw [le_div_iff₀ hsr, mul_assoc, Real.mul_self_sqrt hr0.le, hδr]; linarith)
    rw [e0, ← h4]; exact S.lower_d m h hsr hρ hδ R
  let g : C(Ω, ℝ) := ⟨fun ω => m ω / (m ω ^ 2 + r),
    Continuous.div (by fun_prop) (by fun_prop) fun ω => by positivity⟩
  have up : risk (S.T m) ρ δ (S.fil g) ≤ ENNReal.ofReal √(δ * ρ) := by
    refine S.risk_pw m (A := r / 2) (B := 1 / (2 * r)) g hρ.le hδ.le (by positivity) (by positivity)
      (Real.sqrt_nonneg _) (fun ω V Y => ?_) (le_of_eq ?_)
    · have hd : 0 < m ω ^ 2 + r := by positivity
      have hdc : ((m ω : ℂ) ^ 2 + (r : ℂ)) ≠ 0 := by exact_mod_cast hd.ne'
      have e : (g ω : ℂ) * (((m ω ^ 2 : ℝ) : ℂ) * V + Y) - (m ω : ℂ) * V =
          (g ω : ℂ) * (Y - (r : ℂ) * V) := by
        show ((m ω / (m ω ^ 2 + r) : ℝ) : ℂ) * (((m ω ^ 2 : ℝ) : ℂ) * V + Y) - (m ω : ℂ) * V =
          ((m ω / (m ω ^ 2 + r) : ℝ) : ℂ) * (Y - (r : ℂ) * V)
        push_cast; field_simp; ring
      have gb : ‖(g ω : ℂ)‖ ^ 2 ≤ 1 / (4 * r) := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        show (m ω / (m ω ^ 2 + r)) ^ 2 ≤ _
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (m ω ^ 2 - r)]
      have nb : ‖Y - (r : ℂ) * V‖ ^ 2 ≤ 2 * ‖Y‖ ^ 2 + 2 * (r ^ 2 * ‖V‖ ^ 2) := by
        have h1 := norm_sub_le Y ((r : ℂ) * V)
        have h2 : ‖(r : ℂ) * V‖ = r * ‖V‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
        rw [h2] at h1
        have := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖Y‖ - r * ‖V‖)]
      rw [e, norm_mul, mul_pow]
      refine (mul_le_mul gb nb (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    · rw [Real.sq_sqrt (by positivity), hδr]; field_simp; ring
  have hE : Estar (S.T m) ρ δ = _ := le_antisymm ((iInf_le _ _).trans up) low
  exact ⟨hE, g, fun _ => rfl, le_antisymm (up.trans hE.ge) (iInf_le _ _)⟩

end general

/-- Trên lưới vô hạn `D = [d₋, d₊]`. -/
theorem Ds_Icc (f : l1) {dm dp : ℝ} (h1 : IsLeast (Ds (symR f)) dm) (h2 : IsGreatest (Ds (symR f)) dp) :
    Ds (symR f) = Icc dm dp := by
  refine Subset.antisymm (fun y hy => ⟨h1.2 hy, h2.2 hy⟩) ?_
  have hc : IsPreconnected (Ds (symR f)) := by
    have e : Ds (symR f) = range (fun t : ℝ => |symR f (t : Tor)|) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
    rw [e]
    exact isPreconnected_range (((symR f).continuous.comp (AddCircle.continuous_mk' _)).abs)
  exact hc.Icc_subset h1.1 h2.1

/-- [Định lý 7.2 trên `ℓ²(ℤ)`] `f ∈ ℓ¹(ℤ)` thực, `T = T_f`, `D = [d₋, d₊]`, `r = δ/ρ`. Ở miền giữa
`a = b = √r`, nên (app:radius) cho `E_* = ρ√r = √(δρ)`. Các bộ lọc ghi theo nhân tử trên `𝕋`. -/
theorem app_optimal_Z {f : l1} (hf : ∀ n, (f n).im = 0) {ρ δ dm dp : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (h1 : IsLeast (Ds (symR f)) dm) (h2 : IsGreatest (Ds (symR f)) dp) :
    (√(δ / ρ) < dm → Estar (Tf f) ρ δ = ENNReal.ofReal (ρ * (δ / ρ / dm)) ∧
      ∃ R : l2Z →L[ℂ] l2Z, R ∘L Tf f = 1 ∧ Tf f ∘L R = 1 ∧ risk (Tf f) ρ δ R = Estar (Tf f) ρ δ) ∧
    (dp < √(δ / ρ) → Estar (Tf f) ρ δ = ENNReal.ofReal (ρ * dp) ∧
      risk (Tf f) ρ δ (fun _ => 0) = Estar (Tf f) ρ δ) ∧
    (dm ≤ √(δ / ρ) → √(δ / ρ) ≤ dp →
      Estar (Tf f) ρ δ = ENNReal.ofReal (ρ * eMid √(δ / ρ) √(δ / ρ) (δ / ρ)) ∧
      Estar (Tf f) ρ δ = ENNReal.ofReal √(δ * ρ) ∧
      (∃ g : C(Tor, ℝ), (∀ x, g x = symR f x ^ 3 / (√(δ / ρ) ^ 2 * √(δ / ρ) ^ 2 + symR f x ^ 4)) ∧
        risk (Tf f) ρ δ (modZ.fil g) = Estar (Tf f) ρ δ) ∧
      ∃ g : C(Tor, ℝ), (∀ x, g x = symR f x / (symR f x ^ 2 + δ / ρ)) ∧
        risk (Tf f) ρ δ (modZ.fil g) = Estar (Tf f) ρ δ) := by
  rw [Tf_real hf]
  refine ⟨fun h => ?_, fun h => opt_outer modZ _ hρ hδ h2 h.le, fun h3 h4 => ?_⟩
  · obtain ⟨a, R, b, c, d, -⟩ := opt_inner modZ _ hρ hδ h1 h
    exact ⟨a, R, b, c, d⟩
  · have hD : √(δ / ρ) ∈ Ds (symR f) := by rw [Ds_Icc f h1 h2]; exact ⟨h3, h4⟩
    obtain ⟨a, b⟩ := opt_mid modZ (symR f) hρ hδ (a := √(δ / ρ)) (b := √(δ / ρ))
      ⟨⟨hD, Real.sqrt_nonneg _, le_rfl⟩, fun x hx => hx.2.2⟩ ⟨⟨hD, Set.mem_Ici.2 le_rfl⟩, fun x hx => hx.2⟩ (Or.inl rfl)
    obtain ⟨c, d⟩ := opt_tik modZ (symR f) hρ hδ hD
    exact ⟨a, c, b, d⟩

/-- [Định lý 7.2 trên `ℓ²(ℤ/N)`] `f : ℤ/N → ℝ`, `T = T_f`, `D = {|m(j)|}`, `m = √N H_N f`. -/
theorem app_optimal_N {N : ℕ} [NeZero N] (f : ZMod N → ℝ) {ρ δ dm dp : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (h1 : IsLeast (Ds (mR f)) dm) (h2 : IsGreatest (Ds (mR f)) dp) :
    let T := TfN fun n => (f n : ℂ)
    (√(δ / ρ) < dm → Estar T ρ δ = ENNReal.ofReal (ρ * (δ / ρ / dm)) ∧
      ∃ R : l2N N →L[ℂ] l2N N, R ∘L T = 1 ∧ T ∘L R = 1 ∧ risk T ρ δ R = Estar T ρ δ) ∧
    (dp < √(δ / ρ) → Estar T ρ δ = ENNReal.ofReal (ρ * dp) ∧
      risk T ρ δ (fun _ => 0) = Estar T ρ δ) ∧
    (∀ a b, IsGreatest (Ds (mR f) ∩ Icc 0 √(δ / ρ)) a → IsLeast (Ds (mR f) ∩ Ici √(δ / ρ)) b →
      Estar T ρ δ = ENNReal.ofReal (ρ * √((a ^ 2 * b ^ 2 + (δ / ρ) ^ 2) / (a ^ 2 + b ^ 2))) ∧
      ∃ g : C(ZMod N, ℝ), (∀ j, g j = mR f j ^ 3 / (a ^ 2 * b ^ 2 + mR f j ^ 4)) ∧
        risk T ρ δ (modN.fil g) = Estar T ρ δ) ∧
    (√(δ / ρ) ∈ Ds (mR f) → Estar T ρ δ = ENNReal.ofReal √(δ * ρ) ∧
      ∃ g : C(ZMod N, ℝ), (∀ j, g j = mR f j / (mR f j ^ 2 + δ / ρ)) ∧
        risk T ρ δ (modN.fil g) = Estar T ρ δ) := by
  intro T
  have hT : T = modN.T (mR f) := TfN_real f
  rw [hT]
  refine ⟨fun h => ?_, fun h => opt_outer modN _ hρ hδ h2 h.le,
    fun a b ha hb => opt_mid modN _ hρ hδ ha hb (Or.inr inferInstance), fun h => opt_tik modN _ hρ hδ h⟩
  obtain ⟨a, R, b, c, d, -⟩ := opt_inner modN _ hρ hδ h1 h
  exact ⟨a, R, b, c, d⟩

end Mh

#print axioms Mh.opt_inner
#print axioms Mh.opt_outer
#print axioms Mh.opt_mid
#print axioms Mh.opt_tik
#print axioms Mh.app_optimal_Z
#print axioms Mh.app_optimal_N
