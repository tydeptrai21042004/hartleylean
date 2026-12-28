import KQ7_2_DinhLy_app_optimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Mục 7: Mệnh đề app:tik (Tikhonov không tối ưu, tỉ số `< √2`, sắc)

Cùng mô hình hữu hạn trong tọa độ tần số như tệp `KQ7_2_DinhLy_app_optimal.lean`
(`T = diag(m)`, chuẩn `ℓ²`, `δ = rρ`). `‖R_λ‖ = max_i |m_i|/(m_i²+λ)` được định nghĩa bằng
`Finset.sup'`.
-/

open Finset

namespace S7S8Tik

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def nsq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

def data (m : ι → ℝ) (v η : ι → ℂ) : ι → ℂ := fun j => ((m j ^ 2 : ℝ) : ℂ) * v j + η j

def err (m : ι → ℝ) (R : (ι → ℂ) → (ι → ℂ)) (v η : ι → ℂ) : ι → ℂ :=
  fun i => R (data m v η) i - (m i : ℂ) * v i

def filt (φ : ℝ → ℝ) (m : ι → ℝ) : (ι → ℂ) → (ι → ℂ) := fun x i => (φ (m i) : ℂ) * x i

/-- Bộ lọc Tikhonov `R_λ = (T²+λI)⁻¹T`, nhân tử `z/(z²+λ)`. -/
def tik (m : ι → ℝ) (l : ℝ) : (ι → ℂ) → (ι → ℂ) := filt (fun z => z / (z ^ 2 + l)) m

/-- Phiếm hàm Tikhonov `‖Tu - g‖² + λ‖u‖²`. -/
def J (m : ι → ℝ) (l : ℝ) (g u : ι → ℂ) : ℝ :=
  nsq (fun i => (m i : ℂ) * u i - g i) + l * nsq u

lemma nsq_nonneg (x : ι → ℂ) : 0 ≤ nsq x := sum_nonneg fun _ _ => by positivity

/-- Đẳng thức hoàn thành bình phương tại một tần số. -/
lemma coord_id (z l : ℝ) (hl : 0 < l) (u g : ℂ) :
    ‖(z : ℂ) * u - g‖ ^ 2 + l * ‖u‖ ^ 2 =
      (z ^ 2 + l) * ‖u - ((z / (z ^ 2 + l) : ℝ) : ℂ) * g‖ ^ 2 + l * ‖g‖ ^ 2 / (z ^ 2 + l) := by
  have hd : 0 < z ^ 2 + l := by positivity
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- [Mệnh đề app:tik, phần (i)] Với `λ > 0`, `R_λ g` là nghiệm duy nhất cực tiểu hóa
`‖Tu - g‖² + λ‖u‖²`. -/
theorem tik_minimizer (m : ι → ℝ) (l : ℝ) (hl : 0 < l) (g : ι → ℂ) :
    (∀ u, J m l g (tik m l g) ≤ J m l g u) ∧
    (∀ u, J m l g u = J m l g (tik m l g) → u = tik m l g) := by
  have hJ : ∀ u, J m l g u = ∑ i, (m i ^ 2 + l) * ‖u i - tik m l g i‖ ^ 2 +
      ∑ i, l * ‖g i‖ ^ 2 / (m i ^ 2 + l) := by
    intro u
    unfold J nsq
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [coord_id (m i) l hl (u i) (g i)]
    rfl
  have h0 : J m l g (tik m l g) = ∑ i, l * ‖g i‖ ^ 2 / (m i ^ 2 + l) := by
    rw [hJ]; simp
  have hnn : ∀ u : ι → ℂ, 0 ≤ ∑ i, (m i ^ 2 + l) * ‖u i - tik m l g i‖ ^ 2 :=
    fun u => sum_nonneg fun i _ => by positivity
  refine ⟨fun u => ?_, fun u hu => ?_⟩
  · rw [h0, hJ]; linarith [hnn u]
  rw [h0, hJ] at hu
  have hz : ∑ i, (m i ^ 2 + l) * ‖u i - tik m l g i‖ ^ 2 = 0 := by linarith
  have hz0 : ∀ i ∈ univ, 0 ≤ (m i ^ 2 + l) * ‖u i - tik m l g i‖ ^ 2 := fun i _ => by positivity
  rw [sum_eq_zero_iff_of_nonneg hz0] at hz
  funext i
  have := hz i (mem_univ i)
  have hpos : 0 < m i ^ 2 + l := by positivity
  have : ‖u i - tik m l g i‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have : ‖u i - tik m l g i‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 this
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- `‖R_λ‖ = max_i |m_i|/(m_i²+λ)`. -/
noncomputable def Kn [Nonempty ι] (m : ι → ℝ) (l : ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => |m i| / (m i ^ 2 + l))

lemma le_Kn [Nonempty ι] (m : ι → ℝ) (l : ℝ) (i : ι) : |m i| / (m i ^ 2 + l) ≤ Kn m l :=
  le_sup' (fun i => |m i| / (m i ^ 2 + l)) (mem_univ i)

lemma Kn_le [Nonempty ι] (m : ι → ℝ) (l c : ℝ) (h : ∀ i, |m i| / (m i ^ 2 + l) ≤ c) :
    Kn m l ≤ c := sup'_le _ _ fun i _ => h i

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

/-- [Mệnh đề app:tik, công thức (app:exact)] `𝓔(R_λ) = (δ+λρ)‖R_λ‖`: mọi cặp chấp nhận được
có sai số `≤ (δ+λρ)‖R_λ‖`, và có cặp đạt đúng giá trị đó. -/
theorem tik_exact [Nonempty ι] (m : ι → ℝ) (l ρ δ : ℝ) (hl : 0 < l) (hρ : 0 ≤ ρ)
    (hδ : 0 ≤ δ) :
    (∀ v η, nsq v ≤ ρ ^ 2 → nsq η ≤ δ ^ 2 →
      nsq (err m (tik m l) v η) ≤ ((δ + l * ρ) * Kn m l) ^ 2) ∧
    (∃ v η, nsq v ≤ ρ ^ 2 ∧ nsq η ≤ δ ^ 2 ∧
      nsq (err m (tik m l) v η) = ((δ + l * ρ) * Kn m l) ^ 2) := by
  have hcoord : ∀ (v η : ι → ℂ) i, err m (tik m l) v η i =
      ((m i / (m i ^ 2 + l) : ℝ) : ℂ) * (η i - (l : ℂ) * v i) := by
    intro v η i
    have hd : 0 < m i ^ 2 + l := by positivity
    have hd' : ((m i : ℂ) ^ 2 + (l : ℂ)) ≠ 0 := by
      have : (((m i ^ 2 + l : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      simpa using this
    simp only [err, tik, filt, data]; push_cast; field_simp; ring
  have hK0 : 0 ≤ Kn m l := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact le_trans (by positivity) (le_Kn m l i)
  constructor
  · intro v η hv hη
    have key : ∀ i, ‖err m (tik m l) v η i‖ ^ 2 ≤ Kn m l ^ 2 * (‖η i‖ + l * ‖v i‖) ^ 2 := by
      intro i
      rw [hcoord, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hd : 0 < m i ^ 2 + l := by positivity
      have h1 : |m i / (m i ^ 2 + l)| ≤ Kn m l := by
        rw [abs_div, abs_of_pos hd]; exact le_Kn m l i
      have hN : ‖η i - (l : ℂ) * v i‖ ≤ ‖η i‖ + l * ‖v i‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 2)
        (pow_le_pow_left₀ (norm_nonneg _) hN 2) (by positivity) (by positivity)
    have hsum := sum_sq_add_le (fun i => ‖η i‖) (fun i => ‖v i‖) l δ ρ hl.le hδ hρ hη hv
    calc nsq (err m (tik m l) v η) ≤ ∑ i, Kn m l ^ 2 * (‖η i‖ + l * ‖v i‖) ^ 2 :=
          sum_le_sum fun i _ => key i
      _ = Kn m l ^ 2 * ∑ i, (‖η i‖ + l * ‖v i‖) ^ 2 := by rw [mul_sum]
      _ ≤ Kn m l ^ 2 * (δ + l * ρ) ^ 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((δ + l * ρ) * Kn m l) ^ 2 := by ring
  · obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |m i| / (m i ^ 2 + l))
    have hK : Kn m l = |m i0| / (m i0 ^ 2 + l) := hi0
    let e : ι → ℂ := fun j => if j = i0 then 1 else 0
    have hsum_e : ∀ (c : ℝ), nsq (fun j => (c : ℂ) * e j) = c ^ 2 := by
      intro c
      unfold nsq
      rw [Fintype.sum_eq_single i0 (fun j hj => by simp [e, hj])]
      simp [e, Complex.norm_real, sq_abs]
    refine ⟨fun j => ((-ρ : ℝ) : ℂ) * e j, fun j => ((δ : ℝ) : ℂ) * e j, ?_, ?_, ?_⟩
    · rw [hsum_e]; ring_nf; rfl
    · rw [hsum_e]
    · have : err m (tik m l) (fun j => ((-ρ : ℝ) : ℂ) * e j) (fun j => ((δ : ℝ) : ℂ) * e j) =
          fun j => (((m j / (m j ^ 2 + l)) * (δ + l * ρ) : ℝ) : ℂ) * e j := by
        funext j; rw [hcoord]; push_cast; ring
      rw [this]
      unfold nsq
      rw [Fintype.sum_eq_single i0 (fun j hj => by simp [e, hj])]
      simp only [e, if_pos rfl, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hd : 0 < m i0 ^ 2 + l := by positivity
      rw [hK, abs_mul, abs_div, abs_of_pos hd, abs_of_nonneg (by positivity : 0 ≤ δ + l * ρ)]
      ring

/-- Sai số xấu nhất của `R_λ` (theo `tik_exact`). -/
noncomputable def Etik [Nonempty ι] (m : ι → ℝ) (ρ δ l : ℝ) : ℝ := (δ + l * ρ) * Kn m l

/-- [Mệnh đề app:tik, (app:gap)] Nếu `0 < a < √r < b` là hai điểm kề nhau của `D` quanh `√r`
thì `min_{λ>0} 𝓔(R_λ) = 𝓔(R_{ab}) = ρ(ab+r)/(a+b)`. -/
theorem tik_gap_min [Nonempty ι] (m : ι → ℝ) (ρ δ r a b : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hδ : δ = r * ρ) (ha : 0 < a) (hra : a ^ 2 < r) (hrb : r < b ^ 2)
    (ia ib : ι) (hia : |m ia| = a) (hib : |m ib| = b)
    (hgap : ∀ i, |m i| ≤ a ∨ b ≤ |m i|) :
    Etik m ρ δ (a * b) = ρ * (a * b + r) / (a + b) ∧
    ∀ l, 0 < l → Etik m ρ δ (a * b) ≤ Etik m ρ δ l := by
  have hb0 : 0 ≤ b := hib ▸ abs_nonneg _
  have hab : a < b := by
    by_contra h; push Not at h
    have : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb0 h 2
    linarith
  have hb : 0 < b := by linarith
  have hma : m ia ^ 2 = a ^ 2 := by rw [← sq_abs, hia]
  have hmb : m ib ^ 2 = b ^ 2 := by rw [← sq_abs, hib]
  have hKab : Kn m (a * b) = 1 / (a + b) := by
    apply le_antisymm
    · apply Kn_le; intro i
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (|m i| - a) * (|m i| - b) := by
        rcases hgap i with h | h
        · nlinarith [abs_nonneg (m i)]
        · nlinarith
      nlinarith [sq_abs (m i)]
    · have := le_Kn m (a * b) ia
      rw [hia, hma] at this
      calc 1 / (a + b) = a / (a ^ 2 + a * b) := by field_simp; try ring
        _ ≤ _ := this
  have hE : Etik m ρ δ (a * b) = ρ * (a * b + r) / (a + b) := by
    unfold Etik; rw [hKab, hδ]; field_simp; ring
  refine ⟨hE, fun l hl => ?_⟩
  rw [hE]
  unfold Etik
  have hA := le_Kn m l ia
  have hB := le_Kn m l ib
  rw [hia, hma] at hA
  rw [hib, hmb] at hB
  have hpos : 0 ≤ δ + l * ρ := by rw [hδ]; positivity
  rcases le_total l (a * b) with hle | hle
  · calc ρ * (a * b + r) / (a + b) ≤ (δ + l * ρ) * (a / (a ^ 2 + l)) := by
          rw [hδ, div_le_iff₀ (by positivity)]
          have : (r + l) * (a * (a + b)) - (a * b + r) * (a ^ 2 + l) =
              (a * b - l) * (r - a ^ 2) := by ring
          have h2 : 0 ≤ (a * b - l) * (r - a ^ 2) :=
            mul_nonneg (by linarith) (by linarith)
          rw [show (r * ρ + l * ρ) * (a / (a ^ 2 + l)) * (a + b) =
              ρ * ((r + l) * (a * (a + b))) / (a ^ 2 + l) by field_simp]
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ (δ + l * ρ) * Kn m l := mul_le_mul_of_nonneg_left hA hpos
  · calc ρ * (a * b + r) / (a + b) ≤ (δ + l * ρ) * (b / (b ^ 2 + l)) := by
          rw [hδ, div_le_iff₀ (by positivity)]
          have : (r + l) * (b * (a + b)) - (a * b + r) * (b ^ 2 + l) =
              (l - a * b) * (b ^ 2 - r) := by ring
          have h2 : 0 ≤ (l - a * b) * (b ^ 2 - r) :=
            mul_nonneg (by linarith) (by linarith)
          rw [show (r * ρ + l * ρ) * (b / (b ^ 2 + l)) * (a + b) =
              ρ * ((r + l) * (b * (a + b))) / (b ^ 2 + l) by field_simp]
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ (δ + l * ρ) * Kn m l := mul_le_mul_of_nonneg_left hB hpos

/-- [Mệnh đề app:tik] Phân tích hiệu:
`(ab+r)²/(a+b)² - (a²b²+r²)/(a²+b²) = 2ab(r-a²)(b²-r)/((a+b)²(a²+b²))`. -/
theorem tik_diff_identity (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a * b + r) ^ 2 / (a + b) ^ 2 - (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) =
      2 * a * b * (r - a ^ 2) * (b ^ 2 - r) / ((a + b) ^ 2 * (a ^ 2 + b ^ 2)) := by
  field_simp; ring

/-- [Mệnh đề app:tik] Nếu `0 < a < √r < b` thì
`E_* < 𝓔(R_{ab}) < √2·E_*`, với `E_* = ρ√((a²b²+r²)/(a²+b²))`, `𝓔(R_{ab}) = ρ(ab+r)/(a+b)`. -/
theorem tik_ratio (ρ r a b : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b) (hra : a ^ 2 < r)
    (hrb : r < b ^ 2) :
    ρ * √((a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2)) < ρ * (a * b + r) / (a + b) ∧
    ρ * (a * b + r) / (a + b) < √2 * (ρ * √((a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2))) := by
  have hr : 0 < r := by nlinarith
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  have hX : 0 ≤ (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) := by positivity
  have hY : 0 < ρ * (a * b + r) / (a + b) := by positivity
  set X := (a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2) with hXdef
  have hdiff := tik_diff_identity a b r ha hb
  have hpos : 0 < 2 * a * b * (r - a ^ 2) * (b ^ 2 - r) / ((a + b) ^ 2 * (a ^ 2 + b ^ 2)) := by
    apply div_pos _ (by positivity)
    have : 0 < r - a ^ 2 := by linarith
    have : 0 < b ^ 2 - r := by linarith
    positivity
  constructor
  · rw [show ρ * (a * b + r) / (a + b) = ρ * ((a * b + r) / (a + b)) by ring]
    apply mul_lt_mul_of_pos_left _ hρ
    rw [Real.sqrt_lt' (by positivity), div_pow]
    linarith
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hX, div_pow, mul_pow]
    rw [div_lt_iff₀ (by positivity), hXdef]
    rw [show 2 * (ρ ^ 2 * ((a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2))) * (a + b) ^ 2 =
        ρ ^ 2 * (2 * (a ^ 2 * b ^ 2 + r ^ 2) * (a + b) ^ 2 / (a ^ 2 + b ^ 2)) by ring]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [lt_div_iff₀ hS]
    have h1 : (a * b + r) ^ 2 ≤ 2 * (a ^ 2 * b ^ 2 + r ^ 2) := by nlinarith [sq_nonneg (a * b - r)]
    have h2 : a ^ 2 + b ^ 2 < (a + b) ^ 2 := by nlinarith [mul_pos ha hb]
    have h3 : 0 < a ^ 2 * b ^ 2 + r ^ 2 := by positivity
    calc (a * b + r) ^ 2 * (a ^ 2 + b ^ 2) ≤ 2 * (a ^ 2 * b ^ 2 + r ^ 2) * (a ^ 2 + b ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hS.le
      _ < 2 * (a ^ 2 * b ^ 2 + r ^ 2) * (a + b) ^ 2 :=
          mul_lt_mul_of_pos_left h2 (by positivity)

/-- [Mệnh đề app:tik] Hằng số `√2` là tốt nhất: với mọi `ε > 0` có `0 < a < √r < b` sao cho
`𝓔(R_{ab})/E_* > √2 - ε` (ở đây `a = t, b = 1, r = t` với `t` nhỏ; tỉ số không phụ thuộc `ρ`). -/
theorem tik_sqrt2_sharp (ε : ℝ) (hε : 0 < ε) :
    ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧ a ^ 2 < r ∧ r < b ^ 2 ∧
      (√2 - ε) * √((a ^ 2 * b ^ 2 + r ^ 2) / (a ^ 2 + b ^ 2)) < (a * b + r) / (a + b) := by
  set t := min (1 / 2) (ε / 4) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ ε / 4 := min_le_right _ _
  refine ⟨t, 1, t, ht0, one_pos, by nlinarith, by nlinarith, ?_⟩
  have hR : 0 < (t * 1 + t) / (t + 1) := by positivity
  have hs2 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : √((t ^ 2 * 1 ^ 2 + t ^ 2) / (t ^ 2 + 1 ^ 2)) ≤ √2 * t := by
    have : (t ^ 2 * 1 ^ 2 + t ^ 2) / (t ^ 2 + 1 ^ 2) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
    calc _ ≤ √(2 * t ^ 2) := Real.sqrt_le_sqrt this
      _ = √2 * t := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ht0.le]
  rcases le_or_gt (√2 - ε) 0 with hneg | hposε
  · calc (√2 - ε) * _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg _)
      _ < _ := hR
  · calc (√2 - ε) * _ ≤ (√2 - ε) * (√2 * t) := mul_le_mul_of_nonneg_left hsq hposε.le
      _ = 2 * t - √2 * ε * t := by
          rw [sub_mul, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
      _ < (t * 1 + t) / (t + 1) := by
          rw [lt_div_iff₀ (by positivity)]
          have h1 : 2 * t ≤ ε / 2 := by linarith
          have h2 : ε / 2 < √2 * ε := by nlinarith
          nlinarith [mul_pos ht0 ht0, mul_pos ht0 hε]

/-- [Mệnh đề app:tik, trường hợp `a = 0 < √r < b`] `inf_{λ>0} 𝓔(R_λ) = δ/b` (bằng `E_*`
theo (app:radius) với `a = 0`) nhưng không đạt được. -/
theorem tik_a_zero [Nonempty ι] (m : ι → ℝ) (ρ δ r b : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hδ : δ = r * ρ) (hrb : r < b ^ 2) (hb : 0 < b) (ib : ι) (hib : |m ib| = b)
    (hgap : ∀ i, m i = 0 ∨ b ≤ |m i|) :
    (∀ l, 0 < l → δ / b < Etik m ρ δ l) ∧
    (∀ ε, 0 < ε → ∃ l, 0 < l ∧ Etik m ρ δ l < δ / b + ε) := by
  have hmb : m ib ^ 2 = b ^ 2 := by rw [← sq_abs, hib]
  constructor
  · intro l hl
    unfold Etik
    have hB := le_Kn m l ib
    rw [hib, hmb] at hB
    calc δ / b < (δ + l * ρ) * (b / (b ^ 2 + l)) := by
          rw [hδ, div_lt_iff₀ hb]
          rw [show (r * ρ + l * ρ) * (b / (b ^ 2 + l)) * b = ρ * ((r + l) * b ^ 2) / (b ^ 2 + l)
            by field_simp]
          rw [lt_div_iff₀ (by positivity)]
          nlinarith [mul_pos hl hρ, mul_pos (mul_pos hl hρ) (by linarith : (0 : ℝ) < b ^ 2 - r)]
      _ ≤ (δ + l * ρ) * Kn m l :=
          mul_le_mul_of_nonneg_left hB (by rw [hδ]; positivity)
  · intro ε hε
    set l := min (b ^ 2) (ε * b / (2 * ρ)) with hl
    have hl0 : 0 < l := lt_min (by positivity) (by positivity)
    have hl1 : l ≤ b ^ 2 := min_le_left _ _
    have hl2 : l ≤ ε * b / (2 * ρ) := min_le_right _ _
    refine ⟨l, hl0, ?_⟩
    have hK : Kn m l ≤ b / (b ^ 2 + l) := by
      apply Kn_le; intro i
      rcases hgap i with h | h
      · rw [h]; simp; positivity
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hd : b ≤ |m i| := h
        rw [← sq_abs (m i)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by nlinarith : (0 : ℝ) ≤ b * |m i| - l)]
    unfold Etik
    have hpos : 0 ≤ δ + l * ρ := by rw [hδ]; positivity
    calc (δ + l * ρ) * Kn m l ≤ (δ + l * ρ) * (b / (b ^ 2 + l)) :=
          mul_le_mul_of_nonneg_left hK hpos
      _ ≤ (δ + l * ρ) * (1 / b) := by
          apply mul_le_mul_of_nonneg_left _ hpos
          rw [div_le_div_iff₀ (by positivity) hb]; nlinarith
      _ = δ / b + l * ρ / b := by ring
      _ < δ / b + ε := by
          have : l * ρ / b ≤ ε / 2 := by
            rw [div_le_iff₀ hb]
            have := mul_le_mul_of_nonneg_right hl2 hρ.le
            rw [show ε * b / (2 * ρ) * ρ = ε / 2 * b by field_simp] at this
            linarith
          linarith

end

end S7S8Tik

#print axioms S7S8Tik.tik_minimizer
#print axioms S7S8Tik.tik_exact
#print axioms S7S8Tik.tik_gap_min
#print axioms S7S8Tik.tik_diff_identity
#print axioms S7S8Tik.tik_ratio
#print axioms S7S8Tik.tik_sqrt2_sharp
#print axioms S7S8Tik.tik_a_zero

/-! # Mệnh đề 7.3 đầy đủ, trên cả hai mô hình `ℓ²(ℤ)` và `ℓ²(ℤ/N)` -/

namespace Mh

open Set Filter Topology
open scoped ENNReal InnerProductSpace

section general
variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] (S : SM Ω 𝓗) (m : C(Ω, ℝ))

/-- Nhân tử `z/(z²+λ)`; với `λ ≤ 0` hàm được lấy bằng `0`. -/
noncomputable def tg (l : ℝ) : C(Ω, ℝ) :=
  if h : 0 < l then ⟨fun ω => m ω / (m ω ^ 2 + l), Continuous.div (by fun_prop) (by fun_prop)
    fun ω => by positivity⟩ else 0

theorem tg_apply {l : ℝ} (hl : 0 < l) (ω : Ω) : tg m l ω = m ω / (m ω ^ 2 + l) := by
  unfold tg; rw [dif_pos hl]; rfl

/-- `R_λ`. -/
noncomputable def Rl (l : ℝ) : 𝓗 →L[ℂ] 𝓗 := S.fil (tg m l)

/-- `(T²+λI)R_λ = R_λ(T²+λI) = T` và `T²+λI` khả nghịch, tức `R_λ = (T²+λI)⁻¹T`. -/
theorem Rl_eq {l : ℝ} (hl : 0 < l) :
    (∀ v, S.T m (S.T m (Rl S m l v)) + (l : ℂ) • Rl S m l v = S.T m v) ∧
    (∀ v, Rl S m l (S.T m (S.T m v)) + (l : ℂ) • Rl S m l v = S.T m v) ∧
    Function.Bijective fun u => S.T m (S.T m u) + (l : ℂ) • u := by
  have e : cof (tg m l) * (cof m * cof m) + (l : ℂ) • cof (tg m l) = cof m := by
    ext ω
    show ((tg m l ω : ℝ) : ℂ) * ((m ω : ℂ) * (m ω : ℂ)) + (l : ℂ) * ((tg m l ω : ℝ) : ℂ) = (m ω : ℂ)
    have : m ω ^ 2 + l ≠ 0 := by positivity
    rw [tg_apply m hl]
    generalize m ω = z at this ⊢
    norm_cast; field_simp
  have k2 : ∀ v, Rl S m l (S.T m (S.T m v)) + (l : ℂ) • Rl S m l v = S.T m v := fun v => by
    rw [S.TT]
    show S.op (cof (tg m l)) (S.op (cof m * cof m) v) + (l : ℂ) • S.op (cof (tg m l)) v = S.op (cof m) v
    rw [← S.op_mul, ← ContinuousLinearMap.smul_apply, ← map_smul, ← ContinuousLinearMap.add_apply,
      ← map_add, e]
  have k1 : ∀ v, S.T m (S.T m (Rl S m l v)) = Rl S m l (S.T m (S.T m v)) := fun v => by
    rw [S.TT, S.TT]
    show S.op _ (S.op (cof (tg m l)) v) = S.op (cof (tg m l)) (S.op _ v)
    rw [← S.op_mul, ← S.op_mul, mul_comm (cof m * cof m)]
  refine ⟨fun v => by rw [k1, k2], k2, ?_⟩
  let q : C(Ω, ℝ) := ⟨fun ω => (m ω ^ 2 + l)⁻¹, Continuous.inv₀ (by fun_prop) fun ω => by positivity⟩
  have hq : cof q * (cof m * cof m + algebraMap ℂ C(Ω, ℂ) (l : ℂ)) = 1 := by
    ext ω
    show (((m ω ^ 2 + l)⁻¹ : ℝ) : ℂ) * ((m ω : ℂ) * (m ω : ℂ) + (l : ℂ)) = 1
    have : m ω ^ 2 + l ≠ 0 := by positivity
    generalize m ω = z at this ⊢
    norm_cast; field_simp
  have hB : ∀ u, S.T m (S.T m u) + (l : ℂ) • u =
      S.op (cof m * cof m + algebraMap ℂ C(Ω, ℂ) (l : ℂ)) u := fun u => by
    rw [S.TT, map_add, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; rfl
  refine Function.bijective_iff_has_inverse.2 ⟨S.op (cof q), fun u => ?_, fun u => ?_⟩
  · show S.op (cof q) (S.T m (S.T m u) + (l : ℂ) • u) = u
    rw [hB, ← S.op_mul, hq, map_one]; rfl
  · show S.T m (S.T m (S.op (cof q) u)) + (l : ℂ) • S.op (cof q) u = u
    rw [hB, ← S.op_mul, mul_comm (cof m * cof m + _), hq, map_one]; rfl

theorem T_symm (u v : 𝓗) : ⟪S.T m u, v⟫_ℂ = ⟪u, S.T m v⟫_ℂ := by
  have h : star (cof m) = cof m := by ext ω; exact Complex.conj_ofReal _
  have := S.adj (cof m) u v
  rw [h] at this; exact this

/-- `R_λ g` là nghiệm duy nhất cực tiểu hóa `‖Tu - g‖² + λ‖u‖²`. -/
theorem tik_min {l : ℝ} (hl : 0 < l) (g u : 𝓗) :
    ‖S.T m (Rl S m l g) - g‖ ^ 2 + l * ‖Rl S m l g‖ ^ 2 ≤ ‖S.T m u - g‖ ^ 2 + l * ‖u‖ ^ 2 ∧
    (‖S.T m u - g‖ ^ 2 + l * ‖u‖ ^ 2 ≤ ‖S.T m (Rl S m l g) - g‖ ^ 2 + l * ‖Rl S m l g‖ ^ 2 →
      u = Rl S m l g) := by
  have h := tik_sq (S.T m) (T_symm S m) l g (Rl S m l g) (by
    rw [map_sub, sub_add_eq_add_sub, (Rl_eq S m hl).1, sub_self]) u
  have h1 : 0 ≤ l * ‖u - Rl S m l g‖ ^ 2 := by positivity
  have h2 := sq_nonneg ‖S.T m (u - Rl S m l g)‖
  refine ⟨by linarith, fun h3 => ?_⟩
  have h4 : ‖u - Rl S m l g‖ ^ 2 = 0 := by
    have : l * ‖u - Rl S m l g‖ ^ 2 = 0 := le_antisymm (by linarith) h1
    exact (mul_eq_zero.1 this).resolve_left hl.ne'
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))

/-- (app:exact), phần 1: `‖R_λ‖ = max_{d ∈ D} d/(d²+λ)`. -/
theorem Rl_norm [Nonempty Ω] {l : ℝ} (hl : 0 < l) :
    IsGreatest ((fun d => d / (d ^ 2 + l)) '' Ds m) ‖Rl S m l‖ := by
  have h := S.norm_op (cof (tg m l))
  have e : (fun ω => ‖cof (tg m l) ω‖) = (fun d => d / (d ^ 2 + l)) ∘ fun ω => |m ω| := by
    funext ω
    rw [cof_apply, Complex.norm_real, Real.norm_eq_abs, tg_apply m hl, abs_div,
      abs_of_pos (by positivity : 0 < m ω ^ 2 + l)]
    show _ = |m ω| / (|m ω| ^ 2 + l)
    rw [sq_abs]
  rw [e, range_comp] at h; exact h

/-- (app:exact), phần 2: `𝓔(R_λ) = (δ+λρ)‖R_λ‖`. -/
theorem Rl_risk [Nontrivial 𝓗] {l ρ δ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) :
    risk (S.T m) ρ δ (Rl S m l) = ENNReal.ofReal ((δ + l * ρ) * ‖Rl S m l‖) :=
  risk_lin _ _ hl.le hρ hδ fun v => eq_neg_of_add_eq_zero_left (by
    rw [sub_add_eq_add_sub, (Rl_eq S m hl).2.1 v, sub_self])

theorem Ds_nonneg {d : ℝ} (h : d ∈ Ds m) : 0 ≤ d := by obtain ⟨ω, rfl⟩ := h; exact abs_nonneg _

theorem gap_of {s a b : ℝ} (ha : IsGreatest (Ds m ∩ Icc 0 s) a) (hb : IsLeast (Ds m ∩ Ici s) b) {d : ℝ}
    (hd : d ∈ Ds m) : d ≤ a ∨ b ≤ d := by
  rcases le_total d s with h | h
  · exact Or.inl (ha.2 ⟨hd, Ds_nonneg m hd, h⟩)
  · exact Or.inr (hb.2 ⟨hd, h⟩)

/-- (app:gap): `0 < a < √r < b`. -/
theorem tik_gap [Nontrivial 𝓗] [Nonempty Ω] [DiscreteTopology Ω] {ρ δ a b : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (ha : IsGreatest (Ds m ∩ Icc 0 √(δ / ρ)) a) (hb : IsLeast (Ds m ∩ Ici √(δ / ρ)) b)
    (h0 : 0 < a) (h1 : a < √(δ / ρ)) (h2 : √(δ / ρ) < b) :
    risk (S.T m) ρ δ (Rl S m (a * b)) = ENNReal.ofReal (ρ * ((a * b + δ / ρ) / (a + b))) ∧
    (∀ l, 0 < l → risk (S.T m) ρ δ (Rl S m (a * b)) ≤ risk (S.T m) ρ δ (Rl S m l)) ∧
    Estar (S.T m) ρ δ < risk (S.T m) ρ δ (Rl S m (a * b)) ∧
    risk (S.T m) ρ δ (Rl S m (a * b)) < ENNReal.ofReal √2 * Estar (S.T m) ρ δ := by
  set r := δ / ρ with hr
  have hr0 : 0 < r := by positivity
  have hδr : δ = r * ρ := by rw [hr]; field_simp
  have b0 : 0 < b := (Real.sqrt_nonneg _).trans_lt h2
  have hra : a ^ 2 < r := (Real.lt_sqrt h0.le).1 h1
  have hrb : r < b ^ 2 := (Real.sqrt_lt' b0).1 h2
  have hab : 0 < a * b := by positivity
  have nle : ∀ l, 0 < l → ∀ d ∈ Ds m, d / (d ^ 2 + l) ≤ ‖Rl S m l‖ := fun l hl d hd =>
    (Rl_norm S m hl).2 ⟨d, hd, rfl⟩
  have nab : ‖Rl S m (a * b)‖ = 1 / (a + b) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨d, hd, h⟩ := (Rl_norm S m hab).1
      rw [← h]
      have hd0 := Ds_nonneg m hd
      show d / (d ^ 2 + a * b) ≤ _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rcases gap_of m ha hb hd with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (h.trans (h1.le.trans h2.le)))]
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ((h1.le.trans h2.le).trans h))]
    · have := nle _ hab a ha.1.1
      refine le_trans (le_of_eq ?_) this
      field_simp
  have e1 : (δ + a * b * ρ) * (1 / (a + b)) = ρ * ((a * b + r) / (a + b)) := by rw [hδr]; ring
  have v1 : risk (S.T m) ρ δ (Rl S m (a * b)) = ENNReal.ofReal (ρ * ((a * b + r) / (a + b))) := by
    rw [Rl_risk S m hab hρ.le hδ.le, nab, e1]
  obtain ⟨v2, -⟩ := opt_mid S m hρ hδ ha hb (Or.inr inferInstance)
  obtain ⟨t1, t2⟩ := S7S8Tik.tik_ratio ρ r a b hρ h0 b0 hra hrb
  rw [mul_div_assoc] at t1 t2
  refine ⟨v1, fun l hl => ?_, ?_, ?_⟩
  · rw [Rl_risk S m hab hρ.le hδ.le, Rl_risk S m hl hρ.le hδ.le, nab]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc : 0 < δ + l * ρ := by positivity
    rcases le_total l (a * b) with h | h
    · -- dùng điểm `a`
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (nle l hl a ha.1.1) hc.le)
      rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), hδr]
      have : (r * ρ + a * b * ρ) * (a ^ 2 + l) - (r * ρ + l * ρ) * a * (a + b) =
          -(ρ * ((a * b - l) * (r - a ^ 2))) := by ring
      nlinarith [mul_nonneg hρ.le (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hra.le))]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (nle l hl b hb.1.1) hc.le)
      rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), hδr]
      have : (r * ρ + a * b * ρ) * (b ^ 2 + l) - (r * ρ + l * ρ) * b * (a + b) =
          -(ρ * ((l - a * b) * (b ^ 2 - r))) := by ring
      nlinarith [mul_nonneg hρ.le (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hrb.le))]
  · rw [v1, v2]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 t1
  · rw [v1, v2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) t2)).2 t2

/-- `a = 0 < √r < b`: `inf_{λ>0} 𝓔(R_λ) = δ/b = E_*`, không đạt được. -/
theorem tik_zero [Nontrivial 𝓗] [Nonempty Ω] [DiscreteTopology Ω] {ρ δ b : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (ha : IsGreatest (Ds m ∩ Icc 0 √(δ / ρ)) 0) (hb : IsLeast (Ds m ∩ Ici √(δ / ρ)) b)
    (h2 : √(δ / ρ) < b) :
    Estar (S.T m) ρ δ = ENNReal.ofReal (δ / b) ∧
    (⨅ (l : ℝ) (_ : 0 < l), risk (S.T m) ρ δ (Rl S m l)) = ENNReal.ofReal (δ / b) ∧
    ∀ l, 0 < l → ENNReal.ofReal (δ / b) < risk (S.T m) ρ δ (Rl S m l) := by
  set r := δ / ρ with hr
  have hr0 : 0 < r := by positivity
  have hδr : δ = r * ρ := by rw [hr]; field_simp
  have b0 : 0 < b := (Real.sqrt_nonneg _).trans_lt h2
  have hrb : r < b ^ 2 := (Real.sqrt_lt' b0).1 h2
  have low : ∀ l, 0 < l → ENNReal.ofReal (δ / b) < risk (S.T m) ρ δ (Rl S m l) := fun l hl => by
    rw [Rl_risk S m hl hρ.le hδ.le]
    have hc : 0 < δ + l * ρ := by positivity
    have h3 : δ / b < (δ + l * ρ) * (b / (b ^ 2 + l)) := by
      rw [← mul_div_assoc, div_lt_div_iff₀ b0 (by positivity), hδr]
      have : (r * ρ + l * ρ) * b * b - r * ρ * (b ^ 2 + l) = ρ * l * (b ^ 2 - r) := by ring
      nlinarith [mul_pos (mul_pos hρ hl) (sub_pos.2 hrb)]
    have h4 := h3.trans_le (mul_le_mul_of_nonneg_left ((Rl_norm S m hl).2 ⟨b, hb.1.1, rfl⟩) hc.le)
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) h4)).2 h4
  refine ⟨?_, le_antisymm ?_ (le_iInf₂ fun l hl => (low l hl).le), low⟩
  · rw [(opt_mid S m hρ hδ ha hb (Or.inr inferInstance)).1]
    congr 1; unfold eMid
    rw [show ((0 : ℝ) ^ 2 * b ^ 2 + r ^ 2) / (0 ^ 2 + b ^ 2) = (r / b) ^ 2 by ring,
      Real.sqrt_sq (by positivity), hδr]; ring
  · have hup : ∀ l, 0 < l → l ≤ b ^ 2 →
        (⨅ (l : ℝ) (_ : 0 < l), risk (S.T m) ρ δ (Rl S m l)) ≤
          ENNReal.ofReal ((δ + l * ρ) * (b / (b ^ 2 + l))) := fun l hl hlb => by
      refine (iInf₂_le l hl).trans ?_
      rw [Rl_risk S m hl hρ.le hδ.le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      obtain ⟨d, hd, h⟩ := (Rl_norm S m hl).1
      rw [← h]
      show d / (d ^ 2 + l) ≤ _
      have hd0 := Ds_nonneg m hd
      rcases gap_of m ha hb hd with h | h
      · rw [le_antisymm h hd0, zero_div]; positivity
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : b * (d ^ 2 + l) - d * (b ^ 2 + l) = (d - b) * (b * d - l) := by ring
        nlinarith [mul_nonneg (sub_nonneg.2 h) (by nlinarith : 0 ≤ b * d - l)]
    have hlim : Tendsto (fun l : ℝ => ENNReal.ofReal ((δ + l * ρ) * (b / (b ^ 2 + l)))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (δ / b))) := by
      have hc : ContinuousAt (fun l : ℝ => ENNReal.ofReal ((δ + l * ρ) * (b / (b ^ 2 + l)))) 0 := by
        refine ENNReal.continuous_ofReal.continuousAt.comp ?_
        refine ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
        rw [add_zero]; positivity
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_mul, add_zero, add_zero, show δ * (b / b ^ 2) = δ / b by field_simp] at this
    refine ge_of_tendsto hlim ?_
    have : Iic (b ^ 2) ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by positivity))
    filter_upwards [this, self_mem_nhdsWithin] with l h3 h4
    exact hup l h4 h3

end general

instance {N : ℕ} [NeZero N] : Nontrivial (l2N N) :=
  ⟨EuclideanSpace.single 0 1, 0, fun h => by
    have := congrArg norm h; simp at this⟩

instance : Nontrivial l2Z := HZ.toLinearEquiv.toEquiv.nontrivial_congr.2 (by
  refine ⟨casL 0, 0, fun h => ?_⟩
  have := casL_on.1 0
  rw [h, norm_zero] at this; exact zero_ne_one this)

/-- [Mệnh đề 7.3 trên `ℓ²(ℤ)`] Phần có khoảng trống phổ không xảy ra vì `D` là một đoạn. -/
theorem app_tik_Z {f : l1} (hf : ∀ n, (f n).im = 0) {l ρ δ : ℝ} (hl : 0 < l) (hρ : 0 < ρ) (hδ : 0 < δ) :
    (Function.Bijective fun u => Tf f (Tf f u) + (l : ℂ) • u) ∧
    (∀ v, Tf f (Tf f (Rl modZ (symR f) l v)) + (l : ℂ) • Rl modZ (symR f) l v = Tf f v) ∧
    (∀ g u, ‖Tf f (Rl modZ (symR f) l g) - g‖ ^ 2 + l * ‖Rl modZ (symR f) l g‖ ^ 2 ≤
        ‖Tf f u - g‖ ^ 2 + l * ‖u‖ ^ 2 ∧
      (‖Tf f u - g‖ ^ 2 + l * ‖u‖ ^ 2 ≤
        ‖Tf f (Rl modZ (symR f) l g) - g‖ ^ 2 + l * ‖Rl modZ (symR f) l g‖ ^ 2 →
        u = Rl modZ (symR f) l g)) ∧
    IsGreatest ((fun d => d / (d ^ 2 + l)) '' Ds (symR f)) ‖Rl modZ (symR f) l‖ ∧
    risk (Tf f) ρ δ (Rl modZ (symR f) l) = ENNReal.ofReal ((δ + l * ρ) * ‖Rl modZ (symR f) l‖) := by
  rw [Tf_real hf]
  obtain ⟨a, -, c⟩ := Rl_eq modZ (symR f) hl
  exact ⟨c, a, fun g u => tik_min modZ _ hl g u, Rl_norm modZ _ hl, Rl_risk modZ _ hl hρ.le hδ.le⟩

/-- [Mệnh đề 7.3 trên `ℓ²(ℤ/N)`]. -/
theorem app_tik_N {N : ℕ} [NeZero N] (f : ZMod N → ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let T := TfN fun n => (f n : ℂ)
    let R := Rl modN (mR f)
    (∀ l : ℝ, 0 < l → (Function.Bijective fun u => T (T u) + (l : ℂ) • u) ∧
      (∀ v, T (T (R l v)) + (l : ℂ) • R l v = T v) ∧
      (∀ g u, ‖T (R l g) - g‖ ^ 2 + l * ‖R l g‖ ^ 2 ≤ ‖T u - g‖ ^ 2 + l * ‖u‖ ^ 2 ∧
        (‖T u - g‖ ^ 2 + l * ‖u‖ ^ 2 ≤ ‖T (R l g) - g‖ ^ 2 + l * ‖R l g‖ ^ 2 → u = R l g)) ∧
      IsGreatest ((fun d => d / (d ^ 2 + l)) '' Ds (mR f)) ‖R l‖ ∧
      risk T ρ δ (R l) = ENNReal.ofReal ((δ + l * ρ) * ‖R l‖)) ∧
    ∀ a b, IsGreatest (Ds (mR f) ∩ Icc 0 √(δ / ρ)) a → IsLeast (Ds (mR f) ∩ Ici √(δ / ρ)) b →
      a < √(δ / ρ) → √(δ / ρ) < b →
      (0 < a → risk T ρ δ (R (a * b)) = ENNReal.ofReal (ρ * ((a * b + δ / ρ) / (a + b))) ∧
        (∀ l : ℝ, 0 < l → risk T ρ δ (R (a * b)) ≤ risk T ρ δ (R l)) ∧
        Estar T ρ δ < risk T ρ δ (R (a * b)) ∧
        risk T ρ δ (R (a * b)) < ENNReal.ofReal √2 * Estar T ρ δ) ∧
      (a = 0 → Estar T ρ δ = ENNReal.ofReal (δ / b) ∧
        (⨅ (l : ℝ) (_ : 0 < l), risk T ρ δ (R l)) = ENNReal.ofReal (δ / b) ∧
        ∀ l : ℝ, 0 < l → ENNReal.ofReal (δ / b) < risk T ρ δ (R l)) := by
  intro T R
  have hT : T = modN.T (mR f) := TfN_real f
  rw [hT]
  refine ⟨fun l hl => ?_, fun a b ha hb h1 h2 => ⟨fun h0 => tik_gap modN _ hρ hδ ha hb h0 h1 h2, fun h0 => ?_⟩⟩
  · obtain ⟨a, -, c⟩ := Rl_eq modN (mR f) hl
    exact ⟨c, a, fun g u => tik_min modN _ hl g u, Rl_norm modN _ hl, Rl_risk modN _ hl hρ.le hδ.le⟩
  · subst h0; exact tik_zero modN _ hρ hδ ha hb h2

/-- Hằng số `√2` là tốt nhất, và đạt gần đúng ngay trên `ℓ²(ℤ/2)`: với mọi `ε > 0` có `f` thực trên
`ℤ/2` và `δ, ρ > 0` có khoảng trống `0 < a < √r < b` mà `𝓔(R_{ab}) > (√2 - ε) E_*`. -/
theorem tik_sharp {ε : ℝ} (hε : 0 < ε) : ∃ (f : ZMod 2 → ℝ) (ρ δ a b : ℝ), 0 < ρ ∧ 0 < δ ∧
    IsGreatest (Ds (mR f) ∩ Icc 0 √(δ / ρ)) a ∧ IsLeast (Ds (mR f) ∩ Ici √(δ / ρ)) b ∧
    0 < a ∧ a < √(δ / ρ) ∧ √(δ / ρ) < b ∧
    ENNReal.ofReal (√2 - ε) * Estar (TfN fun n => (f n : ℂ)) ρ δ <
      risk (TfN fun n => (f n : ℂ)) ρ δ (Rl modN (mR f) (a * b)) := by
  obtain ⟨a, b, r, h0, b0, h1, h2, h3⟩ := S7S8Tik.tik_sqrt2_sharp ε hε
  have hr0 : 0 < r := lt_trans (by positivity) h1
  obtain ⟨f, hf⟩ := mR_surj (N := 2) (fun j => if j = 0 then a else b)
  have hD : Ds (mR f) = {a, b} := by
    ext y; constructor
    · rintro ⟨j, rfl⟩
      show |mR f j| ∈ _
      rw [hf]; split_ifs
      · left; exact abs_of_pos h0
      · right; exact abs_of_pos b0
    · rintro (rfl | rfl)
      · exact ⟨0, by show |mR f 0| = _; rw [hf, if_pos rfl, abs_of_pos h0]⟩
      · exact ⟨1, by show |mR f 1| = _; rw [hf, if_neg (by decide), abs_of_pos b0]⟩
  have s1 : a < √r := (Real.lt_sqrt h0.le).2 h1
  have s2 : √r < b := (Real.sqrt_lt' b0).2 h2
  have ha : IsGreatest (Ds (mR f) ∩ Icc 0 √(r / 1)) a := by
    rw [hD, div_one]
    refine ⟨⟨Or.inl rfl, h0.le, s1.le⟩, ?_⟩
    rintro y ⟨rfl | rfl, -, hy⟩
    · exact le_rfl
    · exact absurd hy (not_le.2 s2)
  have hb : IsLeast (Ds (mR f) ∩ Ici √(r / 1)) b := by
    rw [hD, div_one]
    refine ⟨⟨Or.inr rfl, s2.le⟩, ?_⟩
    rintro y ⟨rfl | rfl, hy⟩
    · exact absurd hy (not_le.2 s1)
    · exact le_rfl
  refine ⟨f, 1, r, a, b, one_pos, hr0, ha, hb, h0, by rwa [div_one], by rwa [div_one], ?_⟩
  rw [TfN_real, (tik_gap modN _ one_pos hr0 ha hb h0 (by rwa [div_one]) (by rwa [div_one])).1,
    (opt_mid modN _ one_pos hr0 ha hb (Or.inr inferInstance)).1, one_mul, one_mul, div_one]
  rw [← ENNReal.ofReal_mul' (show 0 ≤ eMid a b r from Real.sqrt_nonneg _)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h3

end Mh

#print axioms Mh.tik_min
#print axioms Mh.Rl_norm
#print axioms Mh.Rl_risk
#print axioms Mh.tik_gap
#print axioms Mh.tik_zero
#print axioms Mh.app_tik_Z
#print axioms Mh.app_tik_N
#print axioms Mh.tik_sharp
