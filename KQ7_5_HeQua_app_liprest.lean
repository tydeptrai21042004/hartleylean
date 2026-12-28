import KQ7_4_DinhLy_app_lip
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Mục 7: Hệ quả app:liprest (hằng số Lipschitz nhỏ nhất ngoài trường hợp khoảng trống)

Mô hình hữu hạn trong tọa độ tần số (`T = diag(m)`, chuẩn `ℓ²` phức, `δ = rρ`, `d = √r`).
Quy tắc minimax với giá trị `E` là quy tắc có sai số `≤ E` trên mọi cặp chấp nhận được,
`E = E_*` lấy từ (app:radius) (tệp `KQ7_2_DinhLy_app_optimal.lean`).
Trong mô hình hữu hạn, các tập "tập trung phổ" của chứng minh trở thành vectơ riêng,
nên không cần `ε`.
-/

open Finset

namespace S7S8LipRest

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def nsq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

def data (m : ι → ℝ) (v η : ι → ℂ) : ι → ℂ := fun j => ((m j ^ 2 : ℝ) : ℂ) * v j + η j

def err (m : ι → ℝ) (R : (ι → ℂ) → (ι → ℂ)) (v η : ι → ℂ) : ι → ℂ :=
  fun i => R (data m v η) i - (m i : ℂ) * v i

def filt (φ : ℝ → ℝ) (m : ι → ℝ) : (ι → ℂ) → (ι → ℂ) := fun x i => (φ (m i) : ℂ) * x i

def sv (i0 : ι) (α : ℝ) : ι → ℂ := fun j => if j = i0 then (α : ℂ) else 0

lemma nsq_nonneg (x : ι → ℂ) : 0 ≤ nsq x := sum_nonneg fun _ _ => by positivity

lemma nsq_neg (x : ι → ℂ) : nsq (-x) = nsq x := by simp [nsq]

lemma nsq_sv_mul (c : ι → ℂ) (i0 : ι) (α : ℝ) :
    nsq (fun j => c j * sv i0 α j) = ‖c i0‖ ^ 2 * α ^ 2 := by
  unfold nsq
  rw [Fintype.sum_eq_single i0 (fun j hj => by simp [sv, hj])]
  simp [sv, Complex.norm_real, sq_abs, mul_pow]

lemma sum_sq_add_le (y w : ι → ℝ) (c δ ρ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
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

/-- Bất đẳng thức tam giác dạng bình phương trong `ℓ²`. -/
lemma nsq_add_le (x y : ι → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : nsq x ≤ A ^ 2) (hy : nsq y ≤ B ^ 2) : nsq (x + y) ≤ (A + B) ^ 2 := by
  have h := sum_sq_add_le (fun i => ‖x i‖) (fun i => ‖y i‖) 1 A B zero_le_one hA hB hx hy
  simp only [one_mul] at h
  calc nsq (x + y) ≤ ∑ i, (‖x i‖ + ‖y i‖) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ (A + B) ^ 2 := h

/-- Cận dưới chung (bước đầu của chứng minh Hệ quả app:liprest): nếu `c = |m_{ic}| > √r`,
`R` có sai số `≤ E` trên mọi cặp chấp nhận được và `R` là `ℓ`-Lipschitz thì
`ρc ≤ E + ℓ(ρc² - δ)`, tức `ℓ ≥ (c - E/ρ)/(c² - r)`. -/
theorem lower_c (m : ι → ℝ) (ρ δ r c E ℓ : ℝ) (hρ : 0 < ρ) (hr : 0 < r) (hδ : δ = r * ρ)
    (ic : ι) (hic : |m ic| = c) (hc : r < c ^ 2) (hE : 0 ≤ E) (R : (ι → ℂ) → (ι → ℂ))
    (hmin : ∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 → nsq (err m R v η) ≤ E ^ 2)
    (hℓ : 0 ≤ ℓ) (hlip : ∀ x y, nsq (R x - R y) ≤ ℓ ^ 2 * nsq (x - y)) :
    ρ * c ≤ E + ℓ * (ρ * c ^ 2 - δ) := by
  have hc0 : 0 ≤ c := hic ▸ abs_nonneg _
  have hmc : m ic ^ 2 = c ^ 2 := by rw [← sq_abs, hic]
  have hgap : 0 < ρ * c ^ 2 - δ := by rw [hδ]; nlinarith
  set v := sv ic ρ
  set η := sv ic (-δ)
  set y := sv ic (ρ * c ^ 2 - δ)
  have hone : ∀ (α : ℝ), nsq (sv ic α) = α ^ 2 := by
    intro α; have := nsq_sv_mul (fun _ => (1 : ℂ)) ic α; simpa using this
  have hdy : data m v η = y := by
    funext j; simp only [data, v, η, y, sv]
    split_ifs with h
    · subst h; rw [hmc]; push_cast; ring
    · simp
  have hdy' : data m (-v) (-η) = -y := by
    funext j; simp only [data, v, η, y, sv, Pi.neg_apply]
    split_ifs with h
    · subst h; rw [hmc]; push_cast; ring
    · simp
  have hv : nsq v ≤ ρ ^ 2 := by rw [hone]
  have hη : nsq η ≤ δ ^ 2 := by rw [hone]; ring_nf; rfl
  have E1 := hmin v η hv hη
  have E2 := hmin (-v) (-η) (by rw [nsq_neg]; exact hv) (by rw [nsq_neg]; exact hη)
  have hL := hlip y (-y)
  have hy2 : nsq (y - -y) = (2 * (ρ * c ^ 2 - δ)) ^ 2 := by
    rw [sub_neg_eq_add, show y + y = fun j => (2 : ℂ) * y j by funext j; simp; ring]
    simp only [y]
    rw [nsq_sv_mul]; simp; ring
  rw [hy2] at hL
  -- 2 T v = -(err₁) + (R y - R(-y)) + err₂
  have hsplit : (fun j => (2 : ℂ) * ((m j : ℂ) * v j)) =
      (-(err m R v η) + (R y - R (-y))) + err m R (-v) (-η) := by
    funext j; simp only [err, hdy, hdy', Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
  have hTv : nsq (fun j => (2 : ℂ) * ((m j : ℂ) * v j)) = (2 * (ρ * c)) ^ 2 := by
    have : (fun j => (2 : ℂ) * ((m j : ℂ) * v j)) = fun j => ((2 : ℂ) * (m j : ℂ)) * v j := by
      funext j; ring
    rw [this]; simp only [v]; rw [nsq_sv_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hic]; norm_num; ring
  have step1 := nsq_add_le (-(err m R v η)) (R y - R (-y)) E (ℓ * (2 * (ρ * c ^ 2 - δ))) hE
    (by positivity) (by rw [nsq_neg]; exact E1) (by rw [mul_pow]; exact hL)
  have step2 := nsq_add_le _ _ _ E (by positivity) hE step1 E2
  rw [← hsplit, hTv] at step2
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp step2
  linarith

/-- [Hệ quả app:liprest (i)] `d < d₋` (tức `r < d₋²`): `L_* = 1/d₋`, đạt bởi `T⁻¹`. -/
theorem liprest_inner (m : ι → ℝ) (ρ δ r dm : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hδ : δ = r * ρ) (i0 : ι) (hi0 : |m i0| = dm) (hmin : ∀ i, dm ≤ |m i|)
    (hlt : r < dm ^ 2) :
    (∀ (R : (ι → ℂ) → (ι → ℂ)) (ℓ : ℝ),
        (∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 → nsq (err m R v η) ≤ (ρ * (r / dm)) ^ 2) →
        0 ≤ ℓ → (∀ x y, nsq (R x - R y) ≤ ℓ ^ 2 * nsq (x - y)) → 1 / dm ≤ ℓ) ∧
    (∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 →
        nsq (err m (filt (fun z => 1 / z) m) v η) ≤ (ρ * (r / dm)) ^ 2) ∧
    (∀ x y, nsq (filt (fun z => 1 / z) m x - filt (fun z => 1 / z) m y) ≤
        (1 / dm) ^ 2 * nsq (x - y)) := by
  have hdm0 : 0 ≤ dm := hi0 ▸ abs_nonneg _
  have hdm : 0 < dm := by
    rcases hdm0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hlt; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro R ℓ hR hℓ hlip
    have h := lower_c m ρ δ r dm (ρ * (r / dm)) ℓ hρ hr hδ i0 hi0 hlt (by positivity) R hR hℓ hlip
    rw [hδ] at h
    have hpos : 0 < ρ * (dm ^ 2 - r) := mul_pos hρ (by linarith)
    have : ρ * (dm ^ 2 - r) * (1 / dm) ≤ ρ * (dm ^ 2 - r) * ℓ := by
      have e : ρ * (dm ^ 2 - r) * (1 / dm) = ρ * dm - ρ * (r / dm) := by field_simp; try ring
      rw [e]; nlinarith
    exact le_of_mul_le_mul_left this hpos
  · intro v η hv hη
    have key : ∀ i, ‖err m (filt (fun z => 1 / z) m) v η i‖ ^ 2 ≤ ‖η i‖ ^ 2 / dm ^ 2 := by
      intro i
      have hmi : 0 < |m i| := lt_of_lt_of_le hdm (hmin i)
      have hne : m i ≠ 0 := abs_pos.mp hmi
      have hne' : (m i : ℂ) ≠ 0 := by exact_mod_cast hne
      have e : err m (filt (fun z => 1 / z) m) v η i = ((1 / m i : ℝ) : ℂ) * η i := by
        simp only [err, filt, data]; push_cast; field_simp; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
        one_pow, div_mul_eq_mul_div, one_mul]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← sq_abs (m i)]; exact pow_le_pow_left₀ hdm0 (hmin i) 2
    calc nsq (err m (filt (fun z => 1 / z) m) v η) ≤ ∑ i, ‖η i‖ ^ 2 / dm ^ 2 :=
          sum_le_sum fun i _ => key i
      _ = nsq η / dm ^ 2 := by rw [nsq, sum_div]
      _ ≤ δ ^ 2 / dm ^ 2 := div_le_div_of_nonneg_right hη (by positivity)
      _ = (ρ * (r / dm)) ^ 2 := by rw [hδ]; field_simp
  · intro x y
    unfold nsq; rw [mul_sum]
    apply sum_le_sum; intro i _
    simp only [filt, Pi.sub_apply]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hmi : 0 < |m i| := lt_of_lt_of_le hdm (hmin i)
    rw [sq_abs, div_pow, div_pow, one_pow]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [← sq_abs (m i)]; exact pow_le_pow_left₀ hdm0 (hmin i) 2

/-- [Hệ quả app:liprest (ii)] `d = √r ∈ D`, `d < d₊`, `q = min(D ∩ (d,∞))`:
`L_* = 1/(d+q)`, đạt bởi bộ lọc Tikhonov `R_{dq}`. Ở đây `E_* = ρd`. -/
theorem liprest_mid (m : ι → ℝ) (ρ δ d q : ℝ) (hρ : 0 < ρ) (hd : 0 < d)
    (hδ : δ = d ^ 2 * ρ) (i0 : ι) (hi0 : |m i0| = d) (iq : ι) (hiq : |m iq| = q)
    (hdq : d < q) (hgap : ∀ i, |m i| ≤ d ∨ q ≤ |m i|) :
    (∀ (R : (ι → ℂ) → (ι → ℂ)) (ℓ : ℝ),
        (∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 → nsq (err m R v η) ≤ (ρ * d) ^ 2) →
        0 ≤ ℓ → (∀ x y, nsq (R x - R y) ≤ ℓ ^ 2 * nsq (x - y)) → 1 / (d + q) ≤ ℓ) ∧
    (∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 →
        nsq (err m (filt (fun z => z / (z ^ 2 + d * q)) m) v η) ≤ (ρ * d) ^ 2) ∧
    (∀ x y, nsq (filt (fun z => z / (z ^ 2 + d * q)) m x -
        filt (fun z => z / (z ^ 2 + d * q)) m y) ≤ (1 / (d + q)) ^ 2 * nsq (x - y)) := by
  have hq : 0 < q := by linarith
  have hcoef : ∀ i, |m i / (m i ^ 2 + d * q)| ≤ 1 / (d + q) := by
    intro i
    have hden : 0 < m i ^ 2 + d * q := by positivity
    rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
    have : 0 ≤ (|m i| - d) * (|m i| - q) := by
      rcases hgap i with h | h
      · nlinarith
      · nlinarith
    nlinarith [sq_abs (m i)]
  refine ⟨?_, ?_, ?_⟩
  · intro R ℓ hR hℓ hlip
    have h := lower_c m ρ δ (d ^ 2) q (ρ * d) ℓ hρ (by positivity) hδ iq hiq
      (by nlinarith) (by positivity) R hR hℓ hlip
    rw [hδ] at h
    have hpos : 0 < ρ * (q - d) := mul_pos hρ (by linarith)
    have : ρ * (q - d) * 1 ≤ ρ * (q - d) * (ℓ * (d + q)) := by nlinarith
    have := le_of_mul_le_mul_left this hpos
    rw [div_le_iff₀ (by positivity)]; linarith
  · intro v η hv hη
    have key : ∀ i, ‖err m (filt (fun z => z / (z ^ 2 + d * q)) m) v η i‖ ^ 2 ≤
        (1 / (d + q)) ^ 2 * (‖η i‖ + d * q * ‖v i‖) ^ 2 := by
      intro i
      have hden : 0 < m i ^ 2 + d * q := by positivity
      have hd' : ((m i : ℂ) ^ 2 + (d : ℂ) * (q : ℂ)) ≠ 0 := by
        have : (((m i ^ 2 + d * q : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
        simpa using this
      have e : err m (filt (fun z => z / (z ^ 2 + d * q)) m) v η i =
          ((m i / (m i ^ 2 + d * q) : ℝ) : ℂ) * (η i - ((d * q : ℝ) : ℂ) * v i) := by
        simp only [err, filt, data]; push_cast; field_simp; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hN : ‖η i - ((d * q : ℝ) : ℂ) * v i‖ ≤ ‖η i‖ + d * q * ‖v i‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hcoef i) 2)
        (pow_le_pow_left₀ (norm_nonneg _) hN 2) (by positivity) (by positivity)
    have hsum := sum_sq_add_le (fun i => ‖η i‖) (fun i => ‖v i‖) (d * q) δ ρ (by positivity)
      (by rw [hδ]; positivity) hρ.le hη hv
    calc _ ≤ ∑ i, (1 / (d + q)) ^ 2 * (‖η i‖ + d * q * ‖v i‖) ^ 2 := sum_le_sum fun i _ => key i
      _ = (1 / (d + q)) ^ 2 * ∑ i, (‖η i‖ + d * q * ‖v i‖) ^ 2 := by rw [mul_sum]
      _ ≤ (1 / (d + q)) ^ 2 * (δ + d * q * ρ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (ρ * d) ^ 2 := by rw [hδ]; field_simp; try ring
  · intro x y
    unfold nsq; rw [mul_sum]
    apply sum_le_sum; intro i _
    simp only [filt, Pi.sub_apply]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoef i) 2

/-- [Hệ quả app:liprest (iii)] `d ≥ d₊`: `E_* = ρ d₊` đạt bởi ánh xạ không, có hằng số
Lipschitz `0`; vậy `L_* = 0`. -/
theorem liprest_outer (m : ι → ℝ) (ρ δ dM : ℝ) (hmax : ∀ i, |m i| ≤ dM) (hdM : 0 ≤ dM) :
    (∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 → nsq (err m (fun _ => 0) v η) ≤ (ρ * dM) ^ 2) ∧
    (∀ x y : ι → ℂ, nsq ((fun _ => (0 : ι → ℂ)) x - (fun _ => (0 : ι → ℂ)) y) ≤
      (0 : ℝ) ^ 2 * nsq (x - y)) := by
  constructor
  · intro v η hv hη
    have key : ∀ i, ‖err m (fun _ => 0) v η i‖ ^ 2 ≤ dM ^ 2 * ‖v i‖ ^ 2 := by
      intro i
      simp only [err, Pi.zero_apply, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hmax i) 2)
        (by positivity)
    calc nsq (err m (fun _ => 0) v η) ≤ ∑ i, dM ^ 2 * ‖v i‖ ^ 2 := sum_le_sum fun i _ => key i
      _ = dM ^ 2 * nsq v := by rw [nsq, mul_sum]
      _ ≤ dM ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = (ρ * dM) ^ 2 := by ring
  · intro x y; simp [nsq]

end

end S7S8LipRest

#print axioms S7S8LipRest.nsq_add_le
#print axioms S7S8LipRest.lower_c
#print axioms S7S8LipRest.liprest_inner
#print axioms S7S8LipRest.liprest_mid
#print axioms S7S8LipRest.liprest_outer

/-! # Hệ quả 7.5 đầy đủ, trên cả hai mô hình `ℓ²(ℤ)` và `ℓ²(ℤ/N)` -/

namespace Mh

open Set
open scoped ENNReal InnerProductSpace

section general
variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] (S : SM Ω 𝓗) (m : C(Ω, ℝ))

/-- (i) `d < d₋`: `L_* = 1/d₋`, đạt bởi `T⁻¹`. -/
theorem rest_inner {ρ δ dm : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hdm : IsLeast (Ds m) dm)
    (h : √(δ / ρ) < dm) :
    IsLeast (LS (S.T m) ρ δ) (ENNReal.ofReal (1 / dm)) ∧
    ∃ R : 𝓗 →L[ℂ] 𝓗, R ∘L S.T m = 1 ∧ S.T m ∘L R = 1 ∧ risk (S.T m) ρ δ R = Estar (S.T m) ρ δ ∧
      LipC R = ENNReal.ofReal (1 / dm) := by
  have h0 : 0 < dm := (Real.sqrt_nonneg _).trans_lt h
  have h1 : δ < ρ * dm ^ 2 := by
    have := (Real.sqrt_lt' h0).1 h; rw [div_lt_iff₀ hρ] at this; linarith
  obtain ⟨hE, R, r1, r2, r3, r4⟩ := opt_inner S m hρ hδ hdm h
  have low : ∀ R : 𝓗 → 𝓗, risk (S.T m) ρ δ R = Estar (S.T m) ρ δ →
      ENNReal.ofReal (1 / dm) ≤ LipC R := fun R hR => le_lipC fun l hl hL => by
    have k := S.lower_lip m hdm.1 hρ hδ h1 (by positivity) hl (hR.trans hE).le hL
    have h2 : 0 < ρ * dm ^ 2 - δ := by linarith
    have e : ρ * dm - ρ * (δ / ρ / dm) = 1 / dm * (ρ * dm ^ 2 - δ) := by field_simp
    exact le_of_mul_le_mul_right (by linarith) h2
  exact ⟨⟨⟨R, r3, le_antisymm r4 (low _ r3)⟩, by rintro _ ⟨R, h, rfl⟩; exact low R h⟩,
    R, r1, r2, r3, le_antisymm r4 (low _ r3)⟩

/-- (ii) `d = √r ∈ D`, `d < d₊`, `q = inf(D ∩ (d,∞))`: `L_* = 1/(d+q)`, đạt bởi `R_{dq}`. -/
theorem rest_mid [Nontrivial 𝓗] [Nonempty Ω] {ρ δ q dp : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hd : √(δ / ρ) ∈ Ds m) (hdp : IsGreatest (Ds m) dp) (h : √(δ / ρ) < dp)
    (hq : IsGLB (Ds m ∩ Ioi √(δ / ρ)) q) :
    IsLeast (LS (S.T m) ρ δ) (ENNReal.ofReal (1 / (√(δ / ρ) + q))) ∧
    risk (S.T m) ρ δ (Rl S m (√(δ / ρ) * q)) = Estar (S.T m) ρ δ ∧
    LipC (Rl S m (√(δ / ρ) * q)) = ENNReal.ofReal (1 / (√(δ / ρ) + q)) := by
  have hr0 : 0 < δ / ρ := by positivity
  have hsq : √(δ / ρ) ^ 2 = δ / ρ := Real.sq_sqrt hr0.le
  set d := √(δ / ρ) with hdd
  have d0 : 0 < d := Real.sqrt_pos.2 hr0
  have hδr : δ = d ^ 2 * ρ := by rw [hsq]; field_simp
  have dq : d ≤ q := hq.2 fun x hx => (show d < x from hx.2).le
  have q0 : 0 < q := d0.trans_le dq
  have hE : Estar (S.T m) ρ δ = ENNReal.ofReal (ρ * d) := by
    rw [(opt_tik S m hρ hδ hd).1]; congr 1
    rw [hδr, show d ^ 2 * ρ * ρ = (ρ * d) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have low : ∀ R : 𝓗 → 𝓗, risk (S.T m) ρ δ R = Estar (S.T m) ρ δ →
      ENNReal.ofReal (1 / (d + q)) ≤ LipC R := fun R hR => le_lipC fun l hl hL => by
    have k : ∀ c ∈ Ds m ∩ Ioi d, 1 ≤ l * (c + d) := fun c hc => by
      have hc2 : d < c := hc.2
      have h2 : 0 < c - d := sub_pos.2 hc2
      have h1 : δ < ρ * c ^ 2 := by rw [hδr]; nlinarith [mul_pos hρ (mul_pos h2 (add_pos d0 (d0.trans hc2)))]
      have k := S.lower_lip m hc.1 hρ hδ h1 (by positivity) hl (hR.trans hE).le hL
      have h3 : 0 < ρ * (c - d) := mul_pos hρ h2
      refine le_of_mul_le_mul_right ?_ h3
      rw [hδr] at k; linarith [show l * (c + d) * (ρ * (c - d)) = l * (ρ * c ^ 2 - d ^ 2 * ρ) by ring]
    have l0 : 0 < l := by
      rcases hl.eq_or_lt with h1 | h1
      · have := k dp ⟨hdp.1, h⟩; rw [← h1, zero_mul] at this; linarith
      · exact h1
    have h2 : 1 / l - d ≤ q := hq.2 fun c hc => by
      have := k c hc
      rw [sub_le_iff_le_add, div_le_iff₀ l0]; linarith
    rw [div_le_iff₀ (by positivity)]
    rw [sub_le_iff_le_add, div_le_iff₀ l0] at h2; linarith
  have hdq : 0 < d * q := by positivity
  have hb : ∀ x ∈ Ds m, x / (x ^ 2 + d * q) ≤ 1 / (d + q) := fun x hx => by
    have x0 := Ds_nonneg m hx
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_or_gt x d with h1 | h1
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h1.trans dq))]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 (hq.1 ⟨hx, h1⟩))]
  have nR : ‖Rl S m (d * q)‖ ≤ 1 / (d + q) := by
    obtain ⟨x, hx, h1⟩ := (Rl_norm S m hdq).1
    rw [← h1]; exact hb x hx
  have up : risk (S.T m) ρ δ (Rl S m (d * q)) = Estar (S.T m) ρ δ := by
    refine le_antisymm ?_ (iInf_le _ _)
    rw [Rl_risk S m hdq hρ.le hδ.le, hE]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left nR (by positivity)).trans (le_of_eq ?_))
    rw [hδr]; field_simp
  have hL : LipC (Rl S m (d * q)) = ENNReal.ofReal (1 / (d + q)) := by
    refine le_antisymm (S.lip_fil (by positivity) fun ω => ?_) (low _ up)
    rw [tg_apply m hdq, abs_div, abs_of_pos (by positivity : 0 < m ω ^ 2 + d * q), ← sq_abs]
    exact hb _ ⟨ω, rfl⟩
  exact ⟨⟨⟨_, up, hL⟩, by rintro _ ⟨R, h, rfl⟩; exact low R h⟩, up, hL⟩

/-- (iii) `d ≥ d₊`: `L_* = 0`, đạt bởi ánh xạ không. -/
theorem rest_outer {ρ δ dp : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hdp : IsGreatest (Ds m) dp)
    (h : dp ≤ √(δ / ρ)) :
    IsLeast (LS (S.T m) ρ δ) 0 ∧ risk (S.T m) ρ δ (fun _ => 0) = Estar (S.T m) ρ δ ∧
    LipC (fun _ : 𝓗 => (0 : 𝓗)) = 0 := by
  have h1 := (opt_outer S m hρ hδ hdp h).2
  have h2 : LipC (fun _ : 𝓗 => (0 : 𝓗)) = 0 := by simp [LipC]
  exact ⟨⟨⟨_, h1, h2⟩, fun _ _ => bot_le⟩, h1, h2⟩

end general

/-- [Hệ quả 7.5 trên `ℓ²(ℤ)`] `D = [d₋, d₊]`. Khi `d₋ ≤ d < d₊` thì `q = d` nên `L_* = 1/(2d)`. -/
theorem app_liprest_Z {f : l1} (hf : ∀ n, (f n).im = 0) {ρ δ dm dp : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (h1 : IsLeast (Ds (symR f)) dm) (h2 : IsGreatest (Ds (symR f)) dp) :
    (√(δ / ρ) < dm → IsLeast (LS (Tf f) ρ δ) (ENNReal.ofReal (1 / dm)) ∧
      ∃ R : l2Z →L[ℂ] l2Z, R ∘L Tf f = 1 ∧ Tf f ∘L R = 1 ∧ risk (Tf f) ρ δ R = Estar (Tf f) ρ δ ∧
        LipC R = ENNReal.ofReal (1 / dm)) ∧
    (dm ≤ √(δ / ρ) → √(δ / ρ) < dp →
      IsGLB (Ds (symR f) ∩ Ioi √(δ / ρ)) √(δ / ρ) ∧
      IsLeast (LS (Tf f) ρ δ) (ENNReal.ofReal (1 / (√(δ / ρ) + √(δ / ρ)))) ∧
      risk (Tf f) ρ δ (Rl modZ (symR f) (√(δ / ρ) * √(δ / ρ))) = Estar (Tf f) ρ δ ∧
      LipC (Rl modZ (symR f) (√(δ / ρ) * √(δ / ρ))) = ENNReal.ofReal (1 / (√(δ / ρ) + √(δ / ρ)))) ∧
    (dp ≤ √(δ / ρ) → IsLeast (LS (Tf f) ρ δ) 0 ∧
      risk (Tf f) ρ δ (fun _ => 0) = Estar (Tf f) ρ δ ∧ LipC (fun _ : l2Z => (0 : l2Z)) = 0) := by
  rw [Tf_real hf]
  refine ⟨fun h => rest_inner modZ _ hρ hδ h1 h, fun h3 h4 => ?_, fun h => rest_outer modZ _ hρ hδ h2 h⟩
  have hD : Ds (symR f) = Icc dm dp := Ds_Icc f h1 h2
  have hq : IsGLB (Ds (symR f) ∩ Ioi √(δ / ρ)) √(δ / ρ) := by
    have e : Ds (symR f) ∩ Ioi √(δ / ρ) = Ioc √(δ / ρ) dp := by
      rw [hD]; ext x; constructor
      · exact fun hx => ⟨hx.2, hx.1.2⟩
      · exact fun hx => ⟨⟨h3.trans hx.1.le, hx.2⟩, hx.1⟩
    rw [e]; exact isGLB_Ioc h4
  exact ⟨hq, rest_mid modZ _ hρ hδ (by rw [hD]; exact ⟨h3, h4.le⟩) h2 h4 hq⟩

/-- [Hệ quả 7.5 trên `ℓ²(ℤ/N)`]. -/
theorem app_liprest_N {N : ℕ} [NeZero N] (f : ZMod N → ℝ) {ρ δ dm dp : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (h1 : IsLeast (Ds (mR f)) dm) (h2 : IsGreatest (Ds (mR f)) dp) :
    let T := TfN fun n => (f n : ℂ)
    (√(δ / ρ) < dm → IsLeast (LS T ρ δ) (ENNReal.ofReal (1 / dm)) ∧
      ∃ R : l2N N →L[ℂ] l2N N, R ∘L T = 1 ∧ T ∘L R = 1 ∧ risk T ρ δ R = Estar T ρ δ ∧
        LipC R = ENNReal.ofReal (1 / dm)) ∧
    (√(δ / ρ) ∈ Ds (mR f) → √(δ / ρ) < dp → ∀ q, IsGLB (Ds (mR f) ∩ Ioi √(δ / ρ)) q →
      IsLeast (LS T ρ δ) (ENNReal.ofReal (1 / (√(δ / ρ) + q))) ∧
      risk T ρ δ (Rl modN (mR f) (√(δ / ρ) * q)) = Estar T ρ δ ∧
      LipC (Rl modN (mR f) (√(δ / ρ) * q)) = ENNReal.ofReal (1 / (√(δ / ρ) + q))) ∧
    (dp ≤ √(δ / ρ) → IsLeast (LS T ρ δ) 0 ∧
      risk T ρ δ (fun _ => 0) = Estar T ρ δ ∧ LipC (fun _ : l2N N => (0 : l2N N)) = 0) := by
  intro T
  have hT : T = modN.T (mR f) := TfN_real f
  rw [hT]
  exact ⟨fun h => rest_inner modN _ hρ hδ h1 h,
    fun h3 h4 q hq => rest_mid modN _ hρ hδ h3 h2 h4 hq, fun h => rest_outer modN _ hρ hδ h2 h⟩

end Mh

#print axioms Mh.rest_inner
#print axioms Mh.rest_mid
#print axioms Mh.rest_outer
#print axioms Mh.app_liprest_Z
#print axioms Mh.app_liprest_N
