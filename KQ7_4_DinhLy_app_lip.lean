import KQ7_3_MenhDe_app_tik
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Sign
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Mục 7: Định lý app:lip (hằng số Lipschitz nhỏ nhất `b/(a²+b²)` trong lớp quy tắc minimax)

Mô hình hữu hạn trong tọa độ tần số (`T = diag(m)`, chuẩn `ℓ²` phức, `δ = rρ`).
Quy tắc minimax `R` (tùy ý, có thể phi tuyến) là quy tắc có sai số bình phương
`≤ E_*² = ρ²(a²b²+r²)/(a²+b²)` cho mọi cặp chấp nhận được (Định lý app:optimal).
`Lip(R) ≤ ℓ` được viết là `‖Rx - Ry‖² ≤ ℓ²‖x-y‖²` với mọi `x, y`.

* `lip_lower`: mọi quy tắc minimax `ℓ`-Lipschitz có `ℓ ≥ b/S` (không cần giả thiết khoảng trống).
* `lip_upper`: bộ lọc `G(z) = sgn(z)·min(|F(z)|, b/S)` là minimax và `b/S`-Lipschitz.
Hai phần cùng cho `min_{𝓔(R)=E_*} Lip(R) = b/S`.
-/

open Finset

namespace S7S8Lip

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def nsq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

def data (m : ι → ℝ) (v η : ι → ℂ) : ι → ℂ := fun j => ((m j ^ 2 : ℝ) : ℂ) * v j + η j

def err (m : ι → ℝ) (R : (ι → ℂ) → (ι → ℂ)) (v η : ι → ℂ) : ι → ℂ :=
  fun i => R (data m v η) i - (m i : ℂ) * v i

def filt (φ : ℝ → ℝ) (m : ι → ℝ) : (ι → ℂ) → (ι → ℂ) := fun x i => (φ (m i) : ℂ) * x i

lemma nsq_nonneg (x : ι → ℂ) : 0 ≤ nsq x := sum_nonneg fun _ _ => by positivity

/-- Vectơ hai điểm `α e_{ia} + β e_{ib}` (hệ số phức). -/
def tv (ia ib : ι) (α β : ℂ) : ι → ℂ := fun j => if j = ia then α else if j = ib then β else 0

lemma wsum_tv (g : ι → ℝ) (ia ib : ι) (h : ia ≠ ib) (α β : ℂ) :
    ∑ j, g j * ‖tv ia ib α β j‖ ^ 2 = g ia * ‖α‖ ^ 2 + g ib * ‖β‖ ^ 2 := by
  rw [Fintype.sum_eq_add ia ib h (fun j ⟨h1, h2⟩ => by simp [tv, h1, h2])]
  simp [tv, h.symm]

/-! ## Các tính chất của `x(t)` -/

/-- Các tính chất đại số của
`x(t) = (b²t + √(a⁴t² + (b⁴-a⁴)(δ²-a⁴ρ²)))/(b⁴-a⁴)`. -/
lemma xfacts (a b ρ δ t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hρ : 0 < ρ)
    (h1 : a ^ 4 * ρ ^ 2 < δ ^ 2) (h2 : δ ^ 2 < b ^ 4 * ρ ^ 2) (ht : 0 ≤ t)
    (D K x x0 : ℝ) (hD : D = b ^ 4 - a ^ 4) (hK : K = D * (δ ^ 2 - a ^ 4 * ρ ^ 2))
    (hx : x = (b ^ 2 * t + √(a ^ 4 * t ^ 2 + K)) / D) (hx0 : x0 = √K / D) :
    a ^ 4 * (ρ ^ 2 - x ^ 2) + (b ^ 2 * x - t) ^ 2 = δ ^ 2 ∧
    x0 + b ^ 2 * t / D ≤ x ∧ x ≤ x0 + t / (b ^ 2 - a ^ 2) ∧ 0 < x0 ∧ x0 < ρ ∧
    a ^ 2 * ρ ^ 2 + (b ^ 2 - a ^ 2) * x0 ^ 2 =
      (a ^ 2 * b ^ 2 * ρ ^ 2 + δ ^ 2) / (a ^ 2 + b ^ 2) := by
  have ha2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have hD0 : 0 < D := by
    rw [hD]; have := pow_lt_pow_left₀ hab ha (by norm_num : (4 : ℕ) ≠ 0); linarith
  have hDne : D ≠ 0 := hD0.ne'
  have hK0 : 0 < K := by rw [hK]; exact mul_pos hD0 (by linarith)
  have hsK : √K ^ 2 = K := Real.sq_sqrt hK0.le
  have hDab : D = (b ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2) := by rw [hD]; ring
  have hba : 0 < b ^ 2 - a ^ 2 := by linarith
  have hS : 0 < a ^ 2 + b ^ 2 := by linarith [sq_nonneg a]
  have hbane : b ^ 2 - a ^ 2 ≠ 0 := hba.ne'
  have hSne : a ^ 2 + b ^ 2 ≠ 0 := hS.ne'
  set s := √(a ^ 4 * t ^ 2 + K) with hsdef
  have hs : s ^ 2 = a ^ 4 * t ^ 2 + K := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx]
    have key : a ^ 4 * (ρ ^ 2 - ((b ^ 2 * t + s) / D) ^ 2) + (b ^ 2 * ((b ^ 2 * t + s) / D) - t) ^ 2
        - δ ^ 2 = (s ^ 2 - a ^ 4 * t ^ 2 - K) / D := by
      rw [hK]; field_simp; rw [hD]; ring
    have h0 : (s ^ 2 - a ^ 4 * t ^ 2 - K) / D = 0 := by rw [hs]; ring
    linarith
  · rw [hx, hx0, ← add_div, div_le_div_iff_of_pos_right hD0]
    have h4 : 0 ≤ a ^ 4 * t ^ 2 := by positivity
    have : √K ≤ s := Real.sqrt_le_sqrt (by linarith)
    linarith
  · have hle : s ≤ √K + a ^ 2 * t := by
      rw [hsdef]
      have h5 : 0 ≤ a ^ 2 * t := by positivity
      calc √(a ^ 4 * t ^ 2 + K) ≤ √((√K + a ^ 2 * t) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [Real.sqrt_nonneg K, mul_nonneg (Real.sqrt_nonneg K) h5])
        _ = √K + a ^ 2 * t := Real.sqrt_sq (by positivity)
    have e : t / (b ^ 2 - a ^ 2) = (a ^ 2 + b ^ 2) * t / D := by
      rw [hDab]; field_simp
    rw [hx, hx0, e, ← add_div, div_le_div_iff_of_pos_right hD0]
    nlinarith
  · rw [hx0]; exact div_pos (Real.sqrt_pos.mpr hK0) hD0
  · rw [hx0, div_lt_iff₀ hD0, Real.sqrt_lt' (by positivity), hK]
    have e : (ρ * D) ^ 2 - D * (δ ^ 2 - a ^ 4 * ρ ^ 2) = D * (b ^ 4 * ρ ^ 2 - δ ^ 2) := by
      rw [hD]; ring
    nlinarith [mul_pos hD0 (sub_pos.mpr h2)]
  · have : x0 ^ 2 = K / D ^ 2 := by rw [hx0, div_pow, hsK]
    rw [this, hK, hDab]; field_simp; ring

set_option maxHeartbeats 3200000 in
/-- [Định lý app:lip, cận dưới] Giả sử `0 ≤ a < √r < b`, `a = |m_{ia}|`, `b = |m_{ib}|`.
Nếu `R` (tùy ý) có sai số `≤ E_*` trên mọi cặp chấp nhận được và `R` là `ℓ`-Lipschitz
thì `ℓ ≥ b/(a²+b²)`. -/
theorem lip_lower (m : ι → ℝ) (ρ δ r a b ℓ : ℝ) (hρ : 0 < ρ) (hδ : δ = r * ρ)
    (ha : 0 ≤ a) (hra : a ^ 2 < r) (hrb : r < b ^ 2)
    (ia ib : ι) (hia : |m ia| = a) (hib : |m ib| = b)
    (R : (ι → ℂ) → (ι → ℂ))
    (hmin : ∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 →
      nsq (err m R v η) ≤ ρ ^ 2 * (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2))
    (hℓ : 0 ≤ ℓ) (hlip : ∀ x y, nsq (R x - R y) ≤ ℓ ^ 2 * nsq (x - y)) :
    b / (a ^ 2 + b ^ 2) ≤ ℓ := by
  have hr : 0 < r := lt_of_le_of_lt (by positivity) hra
  have hb0 : 0 ≤ b := hib ▸ abs_nonneg _
  have hab : a < b := by
    by_contra h; push Not at h
    have : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb0 h 2
    linarith
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hne : ia ≠ ib := by intro h; rw [h, hib] at hia; linarith
  have hma : m ia ^ 2 = a ^ 2 := by rw [← sq_abs, hia]
  have hmb : m ib ^ 2 = b ^ 2 := by rw [← sq_abs, hib]
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  have hba : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have h1 : a ^ 4 * ρ ^ 2 < δ ^ 2 := by
    rw [hδ]; have : (a ^ 2) ^ 2 < r ^ 2 := pow_lt_pow_left₀ hra (by positivity) (by norm_num)
    nlinarith [sq_nonneg ρ, mul_pos hρ hρ]
  have h2 : δ ^ 2 < b ^ 4 * ρ ^ 2 := by
    rw [hδ]; have : r ^ 2 < (b ^ 2) ^ 2 := pow_lt_pow_left₀ hrb hr.le (by norm_num)
    nlinarith [mul_pos hρ hρ]
  set Es2 := ρ ^ 2 * (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) with hEs2
  have hEs2' : Es2 = (a ^ 2 * b ^ 2 * ρ ^ 2 + δ ^ 2) / (a ^ 2 + b ^ 2) := by
    rw [hEs2, hδ]; ring
  -- Bước chung: với mọi t ≥ 0 và x thỏa các điều kiện, ta có bất đẳng thức cơ bản.
  have basic : ∀ t x : ℝ, 0 ≤ t → 0 ≤ x → x ≤ ρ →
      a ^ 4 * (ρ ^ 2 - x ^ 2) + (b ^ 2 * x - t) ^ 2 = δ ^ 2 →
      ∀ y : ι → ℂ, y = (fun j => if j = ib then ((t : ℝ) : ℂ) else 0) →
      b ^ 2 * x ^ 2 - 2 * b * x * ‖R y ib‖ + a ^ 2 * (ρ ^ 2 - x ^ 2) ≤ Es2 := by
    intro t x ht hx hxρ hid y hy
    set α : ℝ := √(ρ ^ 2 - x ^ 2)
    have hα : α ^ 2 = ρ ^ 2 - x ^ 2 := Real.sq_sqrt (by nlinarith)
    -- hai nguồn w± và hai nhiễu η±
    let wp : ι → ℂ := tv ia ib (α : ℂ) (x : ℂ)
    let wm : ι → ℂ := tv ia ib (-(α : ℂ)) (x : ℂ)
    let ηp : ι → ℂ := fun j => y j - ((m j ^ 2 : ℝ) : ℂ) * wp j
    let ηm : ι → ℂ := fun j => y j - ((m j ^ 2 : ℝ) : ℂ) * wm j
    have hdp : data m wp ηp = y := by funext j; simp [data, ηp]
    have hdm : data m wm ηm = y := by funext j; simp [data, ηm]
    have hyib : y ib = (t : ℂ) := by rw [hy]; simp
    have hyo : ∀ j, j ≠ ib → y j = 0 := by intro j hj; rw [hy]; simp [hj]
    have hηp : ηp = tv ia ib (-(((m ia ^ 2 : ℝ) : ℂ) * α)) ((t : ℂ) - ((m ib ^ 2 : ℝ) : ℂ) * x) := by
      funext j
      by_cases h1 : j = ia
      · subst h1; simp [ηp, wp, tv, hne, hyo _ hne]
      · by_cases h2 : j = ib
        · subst h2; simp [ηp, wp, tv, h1, hyib]
        · simp [ηp, wp, tv, h1, h2, hyo _ h2]
    have hηm : ηm = tv ia ib ((((m ia ^ 2 : ℝ) : ℂ) * α)) ((t : ℂ) - ((m ib ^ 2 : ℝ) : ℂ) * x) := by
      funext j
      by_cases h1 : j = ia
      · subst h1; simp [ηm, wm, tv, hne, hyo _ hne]
      · by_cases h2 : j = ib
        · subst h2; simp [ηm, wm, tv, h1, hyib]
        · simp [ηm, wm, tv, h1, h2, hyo _ h2]
    have hnorm_t : ‖(t : ℂ) - ((m ib ^ 2 : ℝ) : ℂ) * x‖ ^ 2 = (b ^ 2 * x - t) ^ 2 := by
      rw [hmb, show (t : ℂ) - ((b ^ 2 : ℝ) : ℂ) * (x : ℂ) = ((t - b ^ 2 * x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hnα : ‖((m ia ^ 2 : ℝ) : ℂ) * (α : ℂ)‖ ^ 2 = a ^ 4 * α ^ 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, sq_abs, sq_abs, hma]; ring
    have nv : ∀ s : ℂ, ‖s‖ = α → nsq (tv ia ib s (x : ℂ)) ≤ ρ ^ 2 := by
      intro s hs
      have := wsum_tv (fun _ => (1 : ℝ)) ia ib hne s (x : ℂ)
      simp only [one_mul] at this
      unfold nsq; rw [this, hs, Complex.norm_real, Real.norm_eq_abs, sq_abs, hα]; linarith
    have nη : ∀ s : ℂ, ‖s‖ ^ 2 = a ^ 4 * α ^ 2 →
        nsq (tv ia ib s ((t : ℂ) - ((m ib ^ 2 : ℝ) : ℂ) * x)) ≤ δ ^ 2 := by
      intro s hs
      have := wsum_tv (fun _ => (1 : ℝ)) ia ib hne s ((t : ℂ) - ((m ib ^ 2 : ℝ) : ℂ) * x)
      simp only [one_mul] at this
      unfold nsq; rw [this, hs, hnorm_t, hα, hid]
    have Ep := hmin wp ηp (nv _ (by simp [α, Complex.norm_real, Real.sqrt_nonneg]))
      (by rw [hηp]; apply nη; rw [norm_neg, hnα])
    have Em := hmin wm ηm (nv _ (by simp [α, Complex.norm_real, Real.sqrt_nonneg]))
      (by rw [hηm]; apply nη; rw [hnα])
    -- trung bình hai sai số
    have hsum : nsq (err m R wp ηp) + nsq (err m R wm ηm) ≥
        2 * ‖R y ib - (m ib : ℂ) * x‖ ^ 2 + 2 * ‖(m ia : ℂ) * α‖ ^ 2 := by
      unfold nsq
      rw [← sum_add_distrib]
      have hcoord : ∀ j, ‖err m R wp ηp j‖ ^ 2 + ‖err m R wm ηm j‖ ^ 2 ≥
          (if j = ib then 2 * ‖R y ib - (m ib : ℂ) * x‖ ^ 2 else 0) +
          (if j = ia then 2 * ‖(m ia : ℂ) * α‖ ^ 2 else 0) := by
        intro j
        simp only [err, hdp, hdm]
        by_cases h1 : j = ia
        · subst h1
          simp only [wp, wm, tv, if_true, if_neg hne]
          have := parallelogram_law_with_norm ℂ (R y j) ((m j : ℂ) * α)
          have e1 : R y j - (m j : ℂ) * (α : ℂ) = R y j - (m j : ℂ) * α := rfl
          have e2 : R y j - (m j : ℂ) * (-(α : ℂ)) = R y j + (m j : ℂ) * α := by ring
          rw [e2]
          nlinarith [sq_nonneg ‖R y j‖]
        · by_cases h2 : j = ib
          · subst h2
            simp only [wp, wm, tv, if_neg h1, if_true]
            linarith
          · simp only [wp, wm, tv, if_neg h1, if_neg h2, mul_zero, sub_zero]
            have := sq_nonneg ‖R y j‖; linarith
      calc ∑ j, (‖err m R wp ηp j‖ ^ 2 + ‖err m R wm ηm j‖ ^ 2) ≥
            ∑ j, ((if j = ib then 2 * ‖R y ib - (m ib : ℂ) * x‖ ^ 2 else 0) +
              (if j = ia then 2 * ‖(m ia : ℂ) * α‖ ^ 2 else 0)) :=
            sum_le_sum fun j _ => hcoord j
        _ = _ := by rw [sum_add_distrib]; simp
    have hβ : ‖R y ib - (m ib : ℂ) * x‖ ^ 2 ≥ b ^ 2 * x ^ 2 - 2 * b * x * ‖R y ib‖ := by
      have hn : ‖(m ib : ℂ) * x‖ = b * x := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          hib, abs_of_nonneg hx]
      have := abs_norm_sub_norm_le (R y ib) ((m ib : ℂ) * x)
      rw [hn] at this
      have h3 : |‖R y ib‖ - b * x| ^ 2 ≤ ‖R y ib - ↑(m ib) * ↑x‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at h3
      nlinarith [sq_nonneg ‖R y ib‖]
    have hα2 : ‖(m ia : ℂ) * α‖ ^ 2 = a ^ 2 * α ^ 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, sq_abs, sq_abs, hma]
    rw [hα2] at hsum
    rw [← hα]
    linarith
  set D := b ^ 4 - a ^ 4 with hD
  set K := D * (δ ^ 2 - a ^ 4 * ρ ^ 2) with hK
  set x0 := √K / D with hx0
  obtain ⟨hid0, -, -, hx0pos, hx0ρ, hE0⟩ := xfacts a b ρ δ 0 ha hab hρ h1 h2 le_rfl D K x0 x0
    hD hK (by rw [hx0]; congr 1; simp) hx0
  simp only [sub_zero] at hid0
  -- R(0) = 0
  have hR0 : R 0 = 0 := by
    set α : ℝ := √(ρ ^ 2 - x0 ^ 2)
    have hα : α ^ 2 = ρ ^ 2 - x0 ^ 2 := Real.sq_sqrt (by nlinarith)
    let w : ι → ℂ := tv ia ib (α : ℂ) (x0 : ℂ)
    let T2w : ι → ℂ := fun j => ((m j ^ 2 : ℝ) : ℂ) * w j
    have hw : nsq w ≤ ρ ^ 2 := by
      have := wsum_tv (fun _ => (1 : ℝ)) ia ib hne (α : ℂ) (x0 : ℂ)
      simp only [one_mul] at this
      unfold nsq; rw [this]; simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, hα]; linarith
    have hT2w : nsq T2w = δ ^ 2 := by
      have : T2w = tv ia ib (((m ia ^ 2 : ℝ) : ℂ) * α) (((m ib ^ 2 : ℝ) : ℂ) * x0) := by
        funext j; by_cases h1 : j = ia
        · subst h1; simp [T2w, w, tv]
        · by_cases h2 : j = ib
          · subst h2; simp [T2w, w, tv, h1]
          · simp [T2w, w, tv, h1, h2]
      rw [this]
      have := wsum_tv (fun _ => (1 : ℝ)) ia ib hne (((m ia ^ 2 : ℝ) : ℂ) * α)
        (((m ib ^ 2 : ℝ) : ℂ) * x0)
      simp only [one_mul] at this
      unfold nsq; rw [this, norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hma, hmb, hα]
      rw [← hid0]; ring
    have hd1 : data m w (-T2w) = 0 := by funext j; simp [data, T2w]
    have hd2 : data m (-w) T2w = 0 := by funext j; simp [data, T2w]
    have hT2n : nsq (-T2w) ≤ δ ^ 2 := by
      have : nsq (-T2w) = nsq T2w := by unfold nsq; simp only [Pi.neg_apply, norm_neg]
      rw [this]; exact hT2w.le
    have E1 := hmin w (-T2w) hw hT2n
    have E2 := hmin (-w) T2w (by unfold nsq; simp only [Pi.neg_apply, norm_neg]; exact hw)
      hT2w.le
    set y : ι → ℂ := fun j => (m j : ℂ) * w j
    have hy : nsq y = Es2 := by
      have : y = tv ia ib ((m ia : ℂ) * α) ((m ib : ℂ) * x0) := by
        funext j; by_cases h1 : j = ia
        · subst h1; simp [y, w, tv]
        · by_cases h2 : j = ib
          · subst h2; simp [y, w, tv, h1]
          · simp [y, w, tv, h1, h2]
      rw [this]
      have := wsum_tv (fun _ => (1 : ℝ)) ia ib hne ((m ia : ℂ) * α) ((m ib : ℂ) * x0)
      simp only [one_mul] at this
      unfold nsq; rw [this, norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hma, hmb, hα]
      rw [hEs2', ← hE0]; ring
    have par : nsq (err m R w (-T2w)) + nsq (err m R (-w) T2w) = 2 * nsq (R 0) + 2 * nsq y := by
      unfold nsq
      rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [err, hd1, hd2, Pi.neg_apply, y]
      have := parallelogram_law_with_norm ℂ (R 0 i) ((m i : ℂ) * w i)
      rw [show R 0 i - (m i : ℂ) * -w i = R 0 i + (m i : ℂ) * w i by ring]
      nlinarith [this]
    have hR0n : nsq (R 0) ≤ 0 := by linarith
    have hz : ∀ i, ‖R 0 i‖ ^ 2 = 0 := by
      intro i
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => by positivity : ∀ j ∈ (univ : Finset ι),
        0 ≤ ‖R 0 j‖ ^ 2)).mp (le_antisymm hR0n (nsq_nonneg _)) i (mem_univ i)
      exact this
    funext i
    have := hz i
    simpa using this
  -- Bất đẳng thức then chốt cho t > 0 nhỏ
  by_contra hcon
  push Not at hcon
  have hDpos : 0 < D := by
    have := pow_lt_pow_left₀ hab ha (by norm_num : (4 : ℕ) ≠ 0); rw [hD]; linarith
  set gap := b / (a ^ 2 + b ^ 2) - ℓ with hgap
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  set C := b / (2 * (a ^ 2 + b ^ 2) * x0 * (b ^ 2 - a ^ 2)) with hC
  have hC0 : 0 < C := by rw [hC]; positivity
  set t := min ((ρ - x0) * (b ^ 2 - a ^ 2)) (gap / (2 * C)) with ht
  have ht0 : 0 < t := lt_min (mul_pos (by linarith) hba) (by positivity)
  have ht1 : t ≤ (ρ - x0) * (b ^ 2 - a ^ 2) := min_le_left _ _
  have ht2 : t ≤ gap / (2 * C) := min_le_right _ _
  set x := (b ^ 2 * t + √(a ^ 4 * t ^ 2 + K)) / D with hx
  obtain ⟨hid, hxlo, hxhi, -, -, -⟩ := xfacts a b ρ δ t ha hab hρ h1 h2 ht0.le D K x x0
    hD hK hx hx0
  have hxρ : x ≤ ρ := by
    have : t / (b ^ 2 - a ^ 2) ≤ ρ - x0 := by rw [div_le_iff₀ hba]; linarith
    linarith
  have hxx0 : x0 ≤ x := by
    have : 0 ≤ b ^ 2 * t / D := by positivity
    linarith
  have hx0' : 0 ≤ x := by linarith
  set y : ι → ℂ := fun j => if j = ib then ((t : ℝ) : ℂ) else 0 with hy
  have hb1 := basic t x ht0.le hx0' hxρ hid y hy
  -- ‖R y_ib‖ ≤ ℓ t
  have hRy : ‖R y ib‖ ≤ ℓ * t := by
    have hl := hlip y 0
    rw [hR0, sub_zero, sub_zero] at hl
    have hny : nsq y = t ^ 2 := by
      unfold nsq; rw [Fintype.sum_eq_single ib (fun j hj => by simp [hy, hj])]
      simp [hy, Complex.norm_real, sq_abs]
    have hcomp : ‖R y ib‖ ^ 2 ≤ nsq (R y) := by
      unfold nsq
      exact single_le_sum (f := fun j => ‖R y j‖ ^ 2) (fun j _ => by positivity) (mem_univ ib)
    rw [hny] at hl
    have : ‖R y ib‖ ^ 2 ≤ (ℓ * t) ^ 2 := by rw [mul_pow]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp this
  -- Từ đó suy ra (b²-a²)(x² - x0²) ≤ 2 b x ℓ t
  have hmain : (b ^ 2 - a ^ 2) * (x ^ 2 - x0 ^ 2) ≤ 2 * b * x * (ℓ * t) := by
    have : 2 * b * x * ‖R y ib‖ ≤ 2 * b * x * (ℓ * t) :=
      mul_le_mul_of_nonneg_left hRy (by positivity)
    nlinarith
  -- x² - x0² ≥ (b² t / D)(x + x0)
  have hlow : b ^ 2 * t / D * (x + x0) ≤ x ^ 2 - x0 ^ 2 := by
    have : x ^ 2 - x0 ^ 2 = (x - x0) * (x + x0) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hDab : D = (b ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2) := by rw [hD]; ring
  have hstep : b ^ 2 * (x + x0) ≤ 2 * (a ^ 2 + b ^ 2) * b * x * ℓ := by
    have h3 : (b ^ 2 - a ^ 2) * (b ^ 2 * t / D * (x + x0)) ≤ 2 * b * x * (ℓ * t) :=
      le_trans (mul_le_mul_of_nonneg_left hlow hba.le) hmain
    rw [hDab] at h3
    have e : (b ^ 2 - a ^ 2) * (b ^ 2 * t / ((b ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2)) * (x + x0)) =
        t * (b ^ 2 * (x + x0)) / (a ^ 2 + b ^ 2) := by field_simp
    rw [e, div_le_iff₀ hS] at h3
    have : t * (b ^ 2 * (x + x0)) ≤ t * (2 * (a ^ 2 + b ^ 2) * b * x * ℓ) := by nlinarith
    exact le_of_mul_le_mul_left this ht0
  -- dùng x0 ≥ x - t/(b²-a²)
  have hxlo' : x - t / (b ^ 2 - a ^ 2) ≤ x0 := by linarith
  have hfinal : gap ≤ C * t := by
    -- b(2x - t/(b²-a²)) ≤ 2 S x ℓ ⇒ b/S - ℓ ≤ b t /(2 S x (b²-a²)) ≤ C t
    have hxpos : 0 < x := lt_of_lt_of_le hx0pos hxx0
    have h4 : b * (2 * x - t / (b ^ 2 - a ^ 2)) ≤ 2 * (a ^ 2 + b ^ 2) * x * ℓ := by
      have : b ^ 2 * (2 * x - t / (b ^ 2 - a ^ 2)) ≤ b ^ 2 * (x + x0) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      have h5 : b * (b * (2 * x - t / (b ^ 2 - a ^ 2))) ≤ b * (2 * (a ^ 2 + b ^ 2) * x * ℓ) := by
        nlinarith
      exact le_of_mul_le_mul_left h5 hb
    have h6 : gap * (2 * (a ^ 2 + b ^ 2) * x) ≤ b * t / (b ^ 2 - a ^ 2) := by
      rw [hgap]
      have : b / (a ^ 2 + b ^ 2) * (2 * (a ^ 2 + b ^ 2) * x) = 2 * b * x := by field_simp
      rw [sub_mul, this, mul_div_assoc]
      linarith [mul_sub b (2 * x) (t / (b ^ 2 - a ^ 2))]
    have h7 : gap ≤ b * t / (b ^ 2 - a ^ 2) / (2 * (a ^ 2 + b ^ 2) * x) := by
      rw [le_div_iff₀ (by positivity)]; exact h6
    calc gap ≤ b * t / (b ^ 2 - a ^ 2) / (2 * (a ^ 2 + b ^ 2) * x) := h7
      _ ≤ b * t / (b ^ 2 - a ^ 2) / (2 * (a ^ 2 + b ^ 2) * x0) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hxx0 (by positivity))
      _ = C * t := by rw [hC]; field_simp
  have : C * t ≤ gap / 2 := by
    calc C * t ≤ C * (gap / (2 * C)) := mul_le_mul_of_nonneg_left ht2 hC0.le
      _ = gap / 2 := by field_simp
  linarith

/-! ## Cận trên: bộ lọc cắt `G` -/

/-- `F(z) = z³/(a²b²+z⁴)`. -/
noncomputable def F (a b z : ℝ) : ℝ := z ^ 3 / (a ^ 2 * b ^ 2 + z ^ 4)

/-- `G(z) = sgn(z)·min(|F(z)|, b/S)` (viết dưới dạng: cắt khi `|F(z)| > b/S`). -/
noncomputable def G (a b z : ℝ) : ℝ :=
  if b / (a ^ 2 + b ^ 2) < |F a b z| then b / (a ^ 2 + b ^ 2) * (z / |z|) else F a b z

/-- `G` trùng với công thức trong bài báo `sgn(z)·min{|F(z)|, b/S}`, `sgn(0) = 0`. -/
theorem G_eq_paper (a b z : ℝ) (hb : 0 < b) :
    G a b z = Real.sign z * min |F a b z| (b / (a ^ 2 + b ^ 2)) := by
  have hc : 0 < b / (a ^ 2 + b ^ 2) := by positivity
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have hF : F a b z < 0 := by
      unfold F; apply div_neg_of_neg_of_pos (by nlinarith [pow_pos (neg_pos.mpr hz) 3])
      have : 0 < z ^ 4 := Even.pow_pos (by decide) hz.ne
      positivity
    rw [Real.sign_of_neg hz, abs_of_neg hF]
    unfold G; rw [abs_of_neg hF, abs_of_neg hz]
    split_ifs with h
    · rw [min_eq_right h.le, div_neg, div_self hz.ne]; ring
    · push Not at h; rw [min_eq_left h]; ring
  · subst hz; simp [G, F]
  · have hF : 0 < F a b z := by unfold F; positivity
    rw [Real.sign_of_pos hz, abs_of_pos hF]
    unfold G; rw [abs_of_pos hF, abs_of_pos hz]
    split_ifs with h
    · rw [min_eq_right h.le, div_self hz.ne']; ring
    · push Not at h; rw [min_eq_left h]; ring

lemma absF (a b z : ℝ) : |F a b z| = |z| ^ 3 / (a ^ 2 * b ^ 2 + |z| ^ 4) := by
  unfold F
  rw [abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 * b ^ 2 + z ^ 4)]
  congr 1
  rw [show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]; ring

/-- Bất đẳng thức tại một tần số cho `G`. -/
theorem coordG (a b z : ℝ) (V Y : ℂ) (ha : 0 ≤ a) (hab : a < b)
    (hgap : |z| ≤ a ∨ b ≤ |z|) :
    |G a b z| ≤ b / (a ^ 2 + b ^ 2) ∧
    ‖(G a b z : ℂ) * (((z ^ 2 : ℝ) : ℂ) * V + Y) - (z : ℂ) * V‖ ^ 2
      ≤ (a ^ 2 * b ^ 2 * ‖V‖ ^ 2 + ‖Y‖ ^ 2) / (a ^ 2 + b ^ 2) := by
  unfold G
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  set c := b / (a ^ 2 + b ^ 2) with hc
  have hc0 : 0 < c := by positivity
  set d := |z| with hd
  have hd0 : 0 ≤ d := abs_nonneg z
  have hz2 : z ^ 2 = d ^ 2 := (sq_abs z).symm
  have hgap2 : 0 ≤ (d ^ 2 - a ^ 2) * (d ^ 2 - b ^ 2) := by
    rcases hgap with h | h
    · have : d ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hd0 h 2
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab.le 2
      nlinarith
    · have : b ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hb.le h 2
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab.le 2
      nlinarith
  split_ifs with hcl
  · -- điểm bị cắt
    have hz0 : z ≠ 0 := by
      intro h
      have hF0 : F a b 0 = 0 := by simp [F]
      rw [h, hF0, abs_zero] at hcl; linarith
    have hdpos : 0 < d := abs_pos.mpr hz0
    rw [absF] at hcl
    rw [← hd] at hcl
    have hden : 0 < a ^ 2 * b ^ 2 + d ^ 4 := by positivity
    -- |F| ≤ d/S và |F| ≤ 1/d
    have hF1 : d ^ 3 / (a ^ 2 * b ^ 2 + d ^ 4) ≤ d / (a ^ 2 + b ^ 2) := by
      rw [div_le_div_iff₀ hden hS]; nlinarith
    have hF2 : d ^ 3 / (a ^ 2 * b ^ 2 + d ^ 4) ≤ 1 / d := by
      rw [div_le_div_iff₀ hden hdpos]; nlinarith [mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg b)) hd0]
    have hdb : b ≤ d := by
      have : c < d / (a ^ 2 + b ^ 2) := lt_of_lt_of_le hcl hF1
      rw [hc, div_lt_div_iff_of_pos_right hS] at this; linarith
    have hcd : c * d ≤ 1 := by
      have : c < 1 / d := lt_of_lt_of_le hcl hF2
      rw [lt_div_iff₀ hdpos] at this; linarith
    have hphi : d - c * d ^ 2 ≤ c * a ^ 2 := by
      have : c * a ^ 2 - (d - c * d ^ 2) = (d - b) * (b * (b + d) - (a ^ 2 + b ^ 2)) / (a ^ 2 + b ^ 2) := by
        rw [hc]; field_simp; ring
      have h2 : 0 ≤ (d - b) * (b * (b + d) - (a ^ 2 + b ^ 2)) / (a ^ 2 + b ^ 2) := by
        apply div_nonneg _ hS.le
        apply mul_nonneg (by linarith)
        have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab.le 2
        nlinarith
      linarith
    have hphi0 : 0 ≤ d - c * d ^ 2 := by nlinarith
    have hzd : z / d * d = z := div_mul_cancel₀ z hdpos.ne'
    constructor
    · rw [abs_mul, abs_of_pos hc0, abs_div, ← hd, abs_of_pos hdpos, div_self hdpos.ne', mul_one]
    · have e : ((c * (z / d) : ℝ) : ℂ) * (((z ^ 2 : ℝ) : ℂ) * V + Y) - (z : ℂ) * V =
          ((c * (z / d) * z ^ 2 - z : ℝ) : ℂ) * V + ((c * (z / d) : ℝ) : ℂ) * Y := by
        push_cast; ring
      rw [e]
      have hA : |c * (z / d) * z ^ 2 - z| = d - c * d ^ 2 := by
        have : c * (z / d) * z ^ 2 - z = (z / d) * (c * d ^ 2 - d) := by
          rw [hz2]; field_simp
        rw [this, abs_mul, abs_div, ← hd, abs_of_pos hdpos, div_self hdpos.ne', one_mul,
          abs_of_nonpos (by linarith)]
        ring
      have hB : |c * (z / d)| = c := by
        rw [abs_mul, abs_of_pos hc0, abs_div, ← hd, abs_of_pos hdpos, div_self hdpos.ne',
          mul_one]
      have hN : ‖((c * (z / d) * z ^ 2 - z : ℝ) : ℂ) * V + ((c * (z / d) : ℝ) : ℂ) * Y‖ ≤
          c * (a ^ 2 * ‖V‖ + ‖Y‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, hA, hB]
        nlinarith [norm_nonneg V, mul_le_mul_of_nonneg_right hphi (norm_nonneg V)]
      calc _ ≤ (c * (a ^ 2 * ‖V‖ + ‖Y‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
        _ ≤ (a ^ 2 * b ^ 2 * ‖V‖ ^ 2 + ‖Y‖ ^ 2) / (a ^ 2 + b ^ 2) := by
          rw [hc, mul_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hS]
          have : 0 ≤ a ^ 2 * (b ^ 2 * ‖V‖ - ‖Y‖) ^ 2 := by positivity
          have e2 : (a ^ 2 * b ^ 2 * ‖V‖ ^ 2 + ‖Y‖ ^ 2) * (a ^ 2 + b ^ 2) ^ 2 -
              b ^ 2 * (a ^ 2 * ‖V‖ + ‖Y‖) ^ 2 * (a ^ 2 + b ^ 2) =
              (a ^ 2 + b ^ 2) * (a ^ 2 * (b ^ 2 * ‖V‖ - ‖Y‖) ^ 2) := by ring
          nlinarith [mul_nonneg hS.le this]
  · -- điểm không bị cắt: G = F
    push Not at hcl
    refine ⟨hcl, ?_⟩
    have hgapz : 0 ≤ (z ^ 2 - a ^ 2) * (z ^ 2 - b ^ 2) := by rw [hz2]; exact hgap2
    -- bất đẳng thức của F
    by_cases hz : z = 0
    · have h0 : ((F a b z : ℝ) : ℂ) * (((z ^ 2 : ℝ) : ℂ) * V + Y) - (z : ℂ) * V = 0 := by
        rw [hz]; simp [F]
      rw [h0, norm_zero, zero_pow two_ne_zero]; positivity
    set den := a ^ 2 * b ^ 2 + z ^ 4 with hden
    have hdn : 0 < den := by rw [hden]; positivity
    have hd' : ((a : ℂ) ^ 2 * (b : ℂ) ^ 2 + (z : ℂ) ^ 4) ≠ 0 := by
      have : ((den : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdn.ne'
      simpa [hden] using this
    have e : ((F a b z : ℝ) : ℂ) * (((z ^ 2 : ℝ) : ℂ) * V + Y) - (z : ℂ) * V =
        ((z / den : ℝ) : ℂ) * (((z ^ 2 : ℝ) : ℂ) * Y - ((a ^ 2 * b ^ 2 : ℝ) : ℂ) * V) := by
      simp only [F, hden]; push_cast; field_simp; ring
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
          rw [div_le_div_iff₀ hdn hS]
          have hW : 0 ≤ W := by positivity
          have : z ^ 2 * (a ^ 2 + b ^ 2) ≤ den := by rw [hden]; nlinarith
          nlinarith
      _ = (a ^ 2 * b ^ 2 * ‖V‖ ^ 2 + ‖Y‖ ^ 2) / (a ^ 2 + b ^ 2) := by simp only [W]; ring_nf

/-- [Định lý app:lip, cận trên] Với khoảng trống `0 ≤ a < b` của `D` (không có `|m_i|` nằm
ngặt giữa `a` và `b`), bộ lọc `G` đạt `E_*` và là `b/S`-Lipschitz. -/
theorem lip_upper (m : ι → ℝ) (ρ δ r a b : ℝ) (hδ : δ = r * ρ) (ha : 0 ≤ a) (hab : a < b)
    (hgap : ∀ i, |m i| ≤ a ∨ b ≤ |m i|) :
    (∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 →
      nsq (err m (filt (G a b) m) v η) ≤ ρ ^ 2 * (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2)) ∧
    (∀ x y, nsq (filt (G a b) m x - filt (G a b) m y) ≤
      (b / (a ^ 2 + b ^ 2)) ^ 2 * nsq (x - y)) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  constructor
  · intro v η hv hη
    have key : ∀ i, ‖err m (filt (G a b) m) v η i‖ ^ 2 ≤
        (a ^ 2 * b ^ 2 * ‖v i‖ ^ 2 + ‖η i‖ ^ 2) / (a ^ 2 + b ^ 2) :=
      fun i => (coordG a b (m i) (v i) (η i) ha hab (hgap i)).2
    calc _ ≤ ∑ i, (a ^ 2 * b ^ 2 * ‖v i‖ ^ 2 + ‖η i‖ ^ 2) / (a ^ 2 + b ^ 2) :=
          sum_le_sum fun i _ => key i
      _ = (a ^ 2 * b ^ 2 * nsq v + nsq η) / (a ^ 2 + b ^ 2) := by
          rw [← sum_div, sum_add_distrib, ← mul_sum]; rfl
      _ ≤ (a ^ 2 * b ^ 2 * ρ ^ 2 + δ ^ 2) / (a ^ 2 + b ^ 2) := by
          apply div_le_div_of_nonneg_right _ hS.le
          nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ a ^ 2 * b ^ 2)]
      _ = ρ ^ 2 * (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) := by rw [hδ]; ring
  · intro x y
    unfold nsq
    rw [mul_sum]
    apply sum_le_sum; intro i _
    simp only [filt, Pi.sub_apply]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (abs_nonneg _) (coordG a b (m i) 0 0 ha hab (hgap i)).1 2

end

end S7S8Lip

#print axioms S7S8Lip.xfacts
#print axioms S7S8Lip.lip_lower
#print axioms S7S8Lip.G_eq_paper
#print axioms S7S8Lip.coordG
#print axioms S7S8Lip.lip_upper



/-!
# Mục 7: nhận xét sau Định lý app:lip (khi nào cần cắt; độ vượt `3^{3/4}/2 - 1`)

Với `x = a/b`, `y = d/b ≥ 1`: `S·F(d)/b = (1+x²)y³/(x²+y⁴)`.
* Nếu `x ≤ 1/√3` (tức `x² ≤ 1/3`) thì `sup_{y≥1} = 1`: không cần cắt.
* Nếu `1/√3 < x < 1` thì cực đại đạt tại `y = s = (3x²)^{1/4} > 1`, có giá trị
  `(3+s⁴)/(4s) = (1+x²)3^{3/4}/(4√x)`, lớn hơn `1` (phải cắt) và nhỏ hơn `3^{3/4}/2`.
* Hằng số `3^{3/4}/2` là tốt nhất khi `a/b → 1`.
Ở đây `t = 3^{1/4}` (`t⁴ = 3`), `3^{3/4} = t³`.
-/

namespace S7S8Excess

noncomputable section

/-- Hàm `φ(x,y) = (1+x²)y³/(x²+y⁴)`. -/
noncomputable def phi (x y : ℝ) : ℝ := (1 + x ^ 2) * y ^ 3 / (x ^ 2 + y ^ 4)

/-- Đổi biến: `S F(d)/b = φ(a/b, d/b)` với `F(d) = d³/(a²b²+d⁴)`, `S = a²+b²`. -/
theorem rescale (a b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    (a ^ 2 + b ^ 2) * (d ^ 3 / (a ^ 2 * b ^ 2 + d ^ 4)) / b = phi (a / b) (d / b) := by
  unfold phi
  have : 0 < a ^ 2 * b ^ 2 + d ^ 4 := by positivity
  field_simp
  ring

/-- [Hệ quả/nhận xét app:liprest] Nếu `x² ≤ 1/3` thì `φ(x,y) ≤ 1` với mọi `y ≥ 1`
(và `φ(x,1) = 1`): phép cắt không cần thiết. -/
theorem no_clip (x y : ℝ) (hx : x ^ 2 ≤ 1 / 3) (hy : 1 ≤ y) : phi x y ≤ 1 ∧ phi x 1 = 1 := by
  unfold phi
  constructor
  · rw [div_le_one (by positivity)]
    have h0 : 0 ≤ x ^ 2 := sq_nonneg x
    have key : x ^ 2 + y ^ 4 - (1 + x ^ 2) * y ^ 3 = (y - 1) * (y ^ 3 - x ^ 2 * (y ^ 2 + y + 1)) := by
      ring
    have h1 : 0 ≤ y - 1 := by linarith
    have h2 : 0 ≤ y ^ 3 - x ^ 2 * (y ^ 2 + y + 1) := by
      have : x ^ 2 * (y ^ 2 + y + 1) ≤ (1 / 3) * (y ^ 2 + y + 1) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      nlinarith [mul_nonneg h1 (by positivity : (0:ℝ) ≤ y ^ 2 + y + 1), sq_nonneg (y - 1),
        mul_nonneg (mul_nonneg h1 h1) (by linarith : (0:ℝ) ≤ y)]
    nlinarith [mul_nonneg h1 h2]
  · have : 0 < x ^ 2 + 1 := by positivity
    field_simp; ring

/-- Đánh giá trên toàn bộ `y > 0`: nếu `s > 0`, `s⁴ = 3x²` thì `φ(x,y) ≤ φ(x,s) = (3+s⁴)/(4s)`. -/
theorem phi_max (x s y : ℝ) (hs : 0 < s) (hsx : s ^ 4 = 3 * x ^ 2) (hy : 0 < y) :
    phi x y ≤ phi x s ∧ phi x s = (3 + s ^ 4) / (4 * s) := by
  have hx2 : x ^ 2 = s ^ 4 / 3 := by linarith
  unfold phi
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), hx2]
    have key : (y - s) ^ 2 * (3 * y ^ 2 + 2 * y * s + s ^ 2) = 3 * y ^ 4 - 4 * y ^ 3 * s + s ^ 4 := by
      ring
    have : 0 ≤ (y - s) ^ 2 * (3 * y ^ 2 + 2 * y * s + s ^ 2) := by positivity
    have h3 : 0 ≤ s ^ 3 * (3 * y ^ 4 - 4 * y ^ 3 * s + s ^ 4) := by
      rw [← key]; positivity
    nlinarith [h3, sq_nonneg s, sq_nonneg y]
  · rw [hx2]; field_simp; ring

/-- `t = 3^{1/4}` thỏa `t⁴ = 3`, `3^{3/4} = t³`, và `1 < t < 4/3`. -/
theorem t_facts : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 ∧
    (3 : ℝ) ^ ((3 : ℝ) / 4) = ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 ∧
    1 < (3 : ℝ) ^ ((1 : ℝ) / 4) ∧ (3 : ℝ) ^ ((1 : ℝ) / 4) < 4 / 3 := by
  set t := (3 : ℝ) ^ ((1 : ℝ) / 4) with ht
  have h4 : t ^ 4 = 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ht0 : 0 < t := by rw [ht]; positivity
  refine ⟨h4, ?_, ?_, ?_⟩
  · rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  · by_contra h; push Not at h
    have : t ^ 4 ≤ 1 := pow_le_one₀ ht0.le h
    linarith
  · by_contra h; push Not at h
    have : (4 / 3 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    rw [h4] at this; norm_num at this

/-- [Nhận xét app:liprest, `1/√3 < a/b < 1`] Với `x > 0`, `1/3 < x² < 1`, `t⁴ = 3`, `t > 0`,
đặt `s = t√x` (tức `s = (3x²)^{1/4}`). Khi đó `s > 1`, `φ(x,s) > 1` (phải cắt),
`sup_{y≥1} φ(x,y) = φ(x,s) = (1+x²)t³/(4√x) < t³/2`. -/
theorem clip_needed (x t : ℝ) (hx : 0 < x) (hx1 : 1 / 3 < x ^ 2) (hx2 : x ^ 2 < 1)
    (ht : 0 < t) (ht4 : t ^ 4 = 3) :
    let s := t * √x
    1 < s ∧ 1 < phi x s ∧ (∀ y, 1 ≤ y → phi x y ≤ phi x s) ∧
    phi x s = (1 + x ^ 2) * t ^ 3 / (4 * √x) ∧ phi x s < t ^ 3 / 2 := by
  intro s
  have hsx : √x ^ 2 = x := Real.sq_sqrt hx.le
  have hsq0 : 0 < √x := Real.sqrt_pos.mpr hx
  have hs4 : s ^ 4 = 3 * x ^ 2 := by
    simp only [s]; rw [mul_pow, show √x ^ 4 = (√x ^ 2) ^ 2 by ring, hsx, ht4]
  have hs0 : 0 < s := by positivity
  have hs1 : 1 < s := by
    by_contra h; push Not at h
    have : s ^ 4 ≤ 1 := pow_le_one₀ hs0.le h
    linarith
  have hst : s < t := by
    have : s ^ 4 < t ^ 4 := by rw [hs4, ht4]; linarith
    by_contra h; push Not at h
    have := pow_le_pow_left₀ ht.le h 4
    linarith
  have hval := (phi_max x s 1 hs0 hs4 one_pos).2
  have ht1 : 1 < t := lt_trans hs1 hst
  have ht43 : t < 4 / 3 := by
    by_contra h; push Not at h
    have : (4 / 3 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    rw [ht4] at this; norm_num at this
  refine ⟨hs1, ?_, ?_, ?_, ?_⟩
  · rw [hval, one_lt_div (by positivity)]
    nlinarith [mul_pos (mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hs1)) (by positivity : (0:ℝ) < s ^ 2 + 2 * s + 3)]
  · intro y hy
    exact (phi_max x s y hs0 hs4 (by linarith)).1
  · rw [hval, hs4]
    have ht3 : t ^ 3 = 3 / t := by field_simp; linarith [ht4]
    rw [ht3]; simp only [s]; field_simp; try ring
  · rw [hval, div_lt_div_iff₀ (by positivity) (by norm_num)]
    -- 2 t³ s - 3 - s⁴ = (t - s)(s³ + s² t + s t² - t³) > 0
    have key : t ^ 3 * (4 * s) - (3 + s ^ 4) * 2 = 2 * ((t - s) * (s ^ 3 + s ^ 2 * t + s * t ^ 2 - t ^ 3)) := by
      rw [show (3 : ℝ) = t ^ 4 by rw [ht4]]; ring
    have h1 : 0 < t - s := by linarith
    have h2 : 0 < s ^ 3 + s ^ 2 * t + s * t ^ 2 - t ^ 3 := by
      have a1 : 1 + t + t ^ 2 ≤ s ^ 3 + s ^ 2 * t + s * t ^ 2 := by
        have : 1 ≤ s ^ 3 := one_le_pow₀ hs1.le
        have : t ≤ s ^ 2 * t := by nlinarith [one_le_pow₀ (n := 2) hs1.le]
        have : t ^ 2 ≤ s * t ^ 2 := by nlinarith [sq_nonneg t]
        linarith
      nlinarith [mul_pos (mul_pos ht ht) (sub_pos.mpr ht1)]
    nlinarith [mul_pos h1 h2]

/-- [Nhận xét app:liprest] Hằng số `t³/2 = 3^{3/4}/2` là tốt nhất: với mọi `ε > 0` có `x`,
`1/3 < x² < 1`, và `y ≥ 1` với `φ(x,y) > t³/2 - ε`. -/
theorem excess_sharp (t : ℝ) (ht : 0 < t) (ht4 : t ^ 4 = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ x y : ℝ, 0 < x ∧ 1 / 3 < x ^ 2 ∧ x ^ 2 < 1 ∧ 1 ≤ y ∧ t ^ 3 / 2 - ε < phi x y := by
  have ht1 : 1 < t := by
    by_contra h; push Not at h
    have : t ^ 4 ≤ 1 := pow_le_one₀ ht.le h
    linarith
  have ht43 : t < 4 / 3 := by
    by_contra h; push Not at h
    have : (4 / 3 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    rw [ht4] at this; norm_num at this
  set η := min ((t - 1) / 2) (ε / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ (t - 1) / 2 := min_le_left _ _
  have hη2 : η ≤ ε / 4 := min_le_right _ _
  set s := t - η with hs
  have hs1 : 1 < s := by linarith
  have hst : s < t := by linarith
  have hs0 : 0 < s := by linarith
  set x := s ^ 2 / t ^ 2 with hx
  have hx0 : 0 < x := by positivity
  have hxs : s ^ 4 = 3 * x ^ 2 := by
    rw [hx, div_pow, ← ht4]; field_simp; try ring
  refine ⟨x, s, hx0, ?_, ?_, hs1.le, ?_⟩
  · have : 1 < s ^ 4 := one_lt_pow₀ hs1 (by norm_num)
    linarith
  · have : s ^ 4 < t ^ 4 := pow_lt_pow_left₀ hst hs0.le (by norm_num)
    linarith
  · rw [(phi_max x s 1 hs0 hxs one_pos).2]
    -- t³/2 - (3+s⁴)/(4s) = (t-s)(s³+s²t+st²-t³)/(2s) ≤ 2(t - s)
    have key : t ^ 3 / 2 - (3 + s ^ 4) / (4 * s) =
        (t - s) * (s ^ 3 + s ^ 2 * t + s * t ^ 2 - t ^ 3) / (4 * s) := by
      rw [show (3 : ℝ) = t ^ 4 by rw [ht4]]; field_simp; ring
    have hb : (t - s) * (s ^ 3 + s ^ 2 * t + s * t ^ 2 - t ^ 3) / (4 * s) ≤ 3 * (t - s) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 0 ≤ t - s := by linarith
      have c1 : s ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hs0.le hst.le 3
      have c2 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0.le hst.le 2
      have c3 : s ^ 2 * t ≤ t ^ 3 := by nlinarith
      have c4 : s * t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
      have c5 : t ^ 3 < (4 / 3) ^ 3 := pow_lt_pow_left₀ ht43 ht.le (by norm_num)
      have : s ^ 3 + s ^ 2 * t + s * t ^ 2 - t ^ 3 ≤ 6 * s := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this h1]
    have : t - s = η := by rw [hs]; ring
    linarith

/-- Ví dụ trong bài: `D = {4/5, 1, 11/10}`, `r = 4/5`: `a = 4/5`, `b = 1`, `a² < r < b²` và
`F(11/10) = 13310/21041 > 25/41 = b/S`, nên cần cắt. -/
theorem example_clip :
    ((4 : ℝ) / 5) ^ 2 < 4 / 5 ∧ (4 : ℝ) / 5 < 1 ^ 2 ∧
    ((11 : ℝ) / 10) ^ 3 / (((4 : ℝ) / 5) ^ 2 * 1 ^ 2 + ((11 : ℝ) / 10) ^ 4) = 13310 / 21041 ∧
    (1 : ℝ) / (((4 : ℝ) / 5) ^ 2 + 1 ^ 2) = 25 / 41 ∧
    (25 : ℝ) / 41 < 13310 / 21041 := by
  norm_num

/-- Nếu `D = {a, b}` thì `G = F` trên phổ: `F(b) = b/S` và `F(a) = a/S ≤ b/S`. -/
theorem two_point (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    b ^ 3 / (a ^ 2 * b ^ 2 + b ^ 4) = b / (a ^ 2 + b ^ 2) ∧
    a ^ 3 / (a ^ 2 * b ^ 2 + a ^ 4) = a / (a ^ 2 + b ^ 2) ∧
    a / (a ^ 2 + b ^ 2) ≤ b / (a ^ 2 + b ^ 2) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine ⟨?_, ?_, div_le_div_of_nonneg_right hab (by positivity)⟩ <;> (field_simp; try ring)

end

end S7S8Excess

#print axioms S7S8Excess.rescale
#print axioms S7S8Excess.no_clip
#print axioms S7S8Excess.phi_max
#print axioms S7S8Excess.t_facts
#print axioms S7S8Excess.clip_needed
#print axioms S7S8Excess.excess_sharp
#print axioms S7S8Excess.example_clip
#print axioms S7S8Excess.two_point

/-! # Định lý 7.4 đầy đủ trên `ℓ²(ℤ/N)`

Giả thiết `a < √r < b` đòi hỏi `D` có khoảng trống, nên chỉ xảy ra trong mô hình hữu hạn. -/

namespace Mh

open Set
open scoped ENNReal InnerProductSpace

section general
variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- Tập các giá trị `Lip(R)` với `𝓔(R) = E_*`, `R` chạy trên mọi ánh xạ. -/
def LS (T : 𝓗 →L[ℂ] 𝓗) (ρ δ : ℝ) : Set ℝ≥0∞ :=
  {L | ∃ R : 𝓗 → 𝓗, risk T ρ δ R = Estar T ρ δ ∧ LipC R = L}

theorem le_lipC {R : 𝓗 → 𝓗} {c : ℝ}
    (h : ∀ l, 0 ≤ l → LipC R ≤ ENNReal.ofReal l → c ≤ l) : ENNReal.ofReal c ≤ LipC R := by
  by_cases ht : LipC R = ⊤
  · rw [ht]; exact le_top
  · have := h (LipC R).toReal ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal ht])
    rw [← ENNReal.ofReal_toReal ht]; exact ENNReal.ofReal_le_ofReal this

theorem Vb_add (e : Bool → 𝓗) (x y : Bool → ℂ) : Vb e x + Vb e y = Vb e fun i => x i + y i := by
  unfold Vb; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm

theorem Vb_sub (e : Bool → 𝓗) (x y : Bool → ℂ) : Vb e x - Vb e y = Vb e (x - y) := by
  unfold Vb; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, sub_smul]

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] (S : SM Ω 𝓗) (m : C(Ω, ℝ))

/-- Cận dưới: nén quy tắc `R` về mặt phẳng sinh bởi hai vectơ riêng rồi dùng trường hợp hai tần số. -/
theorem lip_low [DiscreteTopology Ω] {ρ δ a b l : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (ha : a ∈ Ds m) (hb : b ∈ Ds m) (h1 : a ^ 2 < δ / ρ) (h2 : δ / ρ < b ^ 2) {R : 𝓗 → 𝓗}
    (hR : risk (S.T m) ρ δ R ≤ ENNReal.ofReal (ρ * eMid a b (δ / ρ))) (hl : 0 ≤ l)
    (hL : LipC R ≤ ENNReal.ofReal l) : b / (a ^ 2 + b ^ 2) ≤ l := by
  have a0 := Ds_nonneg m ha
  obtain ⟨ia, hia⟩ := ha
  obtain ⟨ib, hib⟩ := hb
  have hia : |m ia| = a := hia
  have hib : |m ib| = b := hib
  have hne : ia ≠ ib := fun h => by rw [← hia] at h1; rw [← hib, ← h] at h2; linarith
  obtain ⟨e, he, hop⟩ := S.eig2 hne
  have he0 : 0 ≤ ρ * eMid a b (δ / ρ) := mul_nonneg hρ.le (Real.sqrt_nonneg _)
  rw [risk_le he0] at hR
  rw [lipC_le hl] at hL
  let m' : Bool → ℝ := fun i => m (if i then ib else ia)
  let R' : (Bool → ℂ) → (Bool → ℂ) := fun x i => ⟪e i, R (Vb e x)⟫_ℂ
  have hTe : ∀ y : Bool → ℂ, S.T m (Vb e y) = Vb e fun i => (m' i : ℂ) * y i :=
    fun y => Vb_map _ (fun i => hop (cof m) i) y
  have bes : ∀ y : 𝓗, ∑ i, ‖⟪e i, y⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 := fun y => he.sum_inner_products_le y
  refine S7S8Lip.lip_lower m' ρ δ (δ / ρ) a b l hρ (by field_simp) a0 h1 h2 false true hia hib R' ?_ hl ?_
  · intro v η hv hη
    have k1 : ‖Vb e v‖ ≤ ρ := le_of_sq_le_sq ((Vb_norm he v).le.trans hv) hρ.le
    have k2 : ‖Vb e η‖ ≤ δ := le_of_sq_le_sq ((Vb_norm he η).le.trans hη) hδ.le
    have k3 := hR _ _ k1 k2
    have e1 : S.T m (S.T m (Vb e v)) + Vb e η = Vb e (S7S8Lip.data m' v η) := by
      rw [hTe, hTe, Vb_add]; congr 1; funext i
      unfold S7S8Lip.data; push_cast; ring
    have e2 : ∀ i, S7S8Lip.err m' R' v η i =
        ⟪e i, R (S.T m (S.T m (Vb e v)) + Vb e η) - S.T m (Vb e v)⟫_ℂ := fun i => by
      rw [inner_sub_right, e1, hTe, Vb_inner he]; rfl
    show ∑ i, ‖S7S8Lip.err m' R' v η i‖ ^ 2 ≤ _
    simp only [e2]
    refine (bes _).trans ((pow_le_pow_left₀ (norm_nonneg _) k3 2).trans (le_of_eq ?_))
    rw [mul_pow]; unfold eMid; rw [Real.sq_sqrt (by positivity), mul_div_assoc]
  · intro x y
    have e1 : ∀ i, (R' x - R' y) i = ⟪e i, R (Vb e x) - R (Vb e y)⟫_ℂ := fun i => by
      rw [inner_sub_right]; rfl
    show ∑ i, ‖(R' x - R' y) i‖ ^ 2 ≤ l ^ 2 * ∑ i, ‖(x - y) i‖ ^ 2
    simp only [e1]
    refine (bes _).trans ((pow_le_pow_left₀ (norm_nonneg _) (hL _ _) 2).trans (le_of_eq ?_))
    rw [mul_pow, Vb_sub, Vb_norm he]

theorem app_lip [DiscreteTopology Ω] {ρ δ a b : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (ha : IsGreatest (Ds m ∩ Icc 0 √(δ / ρ)) a) (hb : IsLeast (Ds m ∩ Ici √(δ / ρ)) b)
    (h1 : a < √(δ / ρ)) (h2 : √(δ / ρ) < b) :
    IsLeast (LS (S.T m) ρ δ) (ENNReal.ofReal (b / (a ^ 2 + b ^ 2))) ∧
    ∃ g : C(Ω, ℝ), (∀ ω, g ω = Real.sign (m ω) *
        min |m ω ^ 3 / (a ^ 2 * b ^ 2 + m ω ^ 4)| (b / (a ^ 2 + b ^ 2))) ∧
      risk (S.T m) ρ δ (S.fil g) = Estar (S.T m) ρ δ ∧
      LipC (S.fil g) = ENNReal.ofReal (b / (a ^ 2 + b ^ 2)) := by
  have a0 : 0 ≤ a := ha.1.2.1
  have b0 : 0 < b := (Real.sqrt_nonneg _).trans_lt h2
  have hab : a < b := h1.trans h2
  have hr0 : 0 < δ / ρ := by positivity
  have hra : a ^ 2 < δ / ρ := (Real.lt_sqrt a0).1 h1
  have hrb : δ / ρ < b ^ 2 := (Real.sqrt_lt' b0).1 h2
  obtain ⟨hE, -⟩ := opt_mid S m hρ hδ ha hb (Or.inr inferInstance)
  have hgap : ∀ ω, |m ω| ≤ a ∨ b ≤ |m ω| := fun ω => by
    rcases le_total |m ω| √(δ / ρ) with h | h
    · exact Or.inl (ha.2 ⟨⟨ω, rfl⟩, abs_nonneg _, h⟩)
    · exact Or.inr (hb.2 ⟨⟨ω, rfl⟩, h⟩)
  let g : C(Ω, ℝ) := ⟨fun ω => S7S8Lip.G a b (m ω), continuous_of_discreteTopology⟩
  have low : ∀ R : 𝓗 → 𝓗, risk (S.T m) ρ δ R = Estar (S.T m) ρ δ →
      ENNReal.ofReal (b / (a ^ 2 + b ^ 2)) ≤ LipC R := fun R hR =>
    le_lipC fun l hl hL => lip_low S m hρ hδ ha.1.1 hb.1.1 hra hrb (hR.trans hE).le hl hL
  have up : risk (S.T m) ρ δ (S.fil g) = Estar (S.T m) ρ δ := by
    refine le_antisymm ?_ (iInf_le _ _)
    rw [hE]
    refine S.risk_pw m (A := a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)) (B := 1 / (a ^ 2 + b ^ 2)) g hρ.le hδ.le
      (by positivity) (by positivity) (mul_nonneg hρ.le (Real.sqrt_nonneg _)) (fun ω V Y => ?_)
      (le_of_eq ?_)
    · exact (S7S8Lip.coordG a b (m ω) V Y a0 hab (hgap ω)).2.trans (le_of_eq (by ring))
    · rw [mul_pow]; unfold eMid; rw [Real.sq_sqrt (by positivity)]; field_simp
  have hL : LipC (S.fil g) = ENNReal.ofReal (b / (a ^ 2 + b ^ 2)) :=
    le_antisymm (S.lip_fil (by positivity) fun ω => (S7S8Lip.coordG a b (m ω) 0 0 a0 hab (hgap ω)).1)
      (low _ up)
  refine ⟨⟨⟨_, up, hL⟩, by rintro _ ⟨R, h, rfl⟩; exact low R h⟩, g, fun ω => ?_, up, hL⟩
  exact S7S8Lip.G_eq_paper a b (m ω) b0

end general

/-- [Định lý 7.4] `f : ℤ/N → ℝ`, `T = T_f`, `0 ≤ a < √r < b`: `min_{𝓔(R) = E_*} Lip(R) = b/S`,
`S = a² + b²`, đạt tại bộ lọc `G`. -/
theorem app_lip_N {N : ℕ} [NeZero N] (f : ZMod N → ℝ) {ρ δ a b : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (ha : IsGreatest (Ds (mR f) ∩ Icc 0 √(δ / ρ)) a) (hb : IsLeast (Ds (mR f) ∩ Ici √(δ / ρ)) b)
    (h1 : a < √(δ / ρ)) (h2 : √(δ / ρ) < b) :
    let T := TfN fun n => (f n : ℂ)
    IsLeast (LS T ρ δ) (ENNReal.ofReal (b / (a ^ 2 + b ^ 2))) ∧
    ∃ g : C(ZMod N, ℝ), (∀ j, g j = Real.sign (mR f j) *
        min |mR f j ^ 3 / (a ^ 2 * b ^ 2 + mR f j ^ 4)| (b / (a ^ 2 + b ^ 2))) ∧
      risk T ρ δ (modN.fil g) = Estar T ρ δ ∧
      LipC (modN.fil g) = ENNReal.ofReal (b / (a ^ 2 + b ^ 2)) := by
  intro T
  have hT : T = modN.T (mR f) := TfN_real f
  rw [hT]; exact app_lip modN _ hρ hδ ha hb h1 h2

end Mh

#print axioms Mh.lip_low
#print axioms Mh.app_lip
#print axioms Mh.app_lip_N
