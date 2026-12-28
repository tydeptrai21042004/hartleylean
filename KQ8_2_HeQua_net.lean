import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Mục 8: Hệ quả net (cận Lipschitz cho mạng phân đoạn)

Các bước được hình thức hóa:
* `G_spectrum`: trên phổ `{a, 1}` (`0 < a < 1`), bộ lọc `G` của Định lý app:lip có
  `b/S = 1/(1+a²)`, `G = F` trên phổ và `max_{d∈{a,1}} |G(d)| = G(1) = 1/(1+a²)`.
* `diag_lip`: toán tử nhân tử (thực) có hằng số Lipschitz đúng bằng `max |φ_i|`.
* `netbound`: cận (netbound) suy từ tính Lipschitz của `Ψ` và `‖𝒢η‖ ≤ ‖η‖/(1+a²)`.
* `conv_channels`: `‖Kq‖₂ ≤ ‖M_K‖₂ ‖q‖₂` với `M_K = (‖K_ij‖₁)`.
* `conv_single`: tích chập có mở rộng bằng không rồi hạn chế về miền ảnh có chuẩn
  `≤ ‖K‖₁` (bất đẳng thức Young rời rạc).
* Quy tắc ReLU, gộp cực đại trên một ô, phóng đại lặp 4 lần, hợp thành, cộng nhánh, ghép kênh.
* `Gelu`: `1 - c ≤ f' ≤ c` với `f(x) = xΦ(x)`, `c = Φ(√2) + e^{-1}/√π`; `c` là hằng số Lipschitz đúng.
-/

open Finset

namespace S7S8Net

noncomputable section

/-! ## Bộ lọc `G` trên phổ `{a,1}` -/

/-- [Hệ quả net] Với `b = 1`: `b/(a²+b²) = 1/(1+a²)`; `F(1) = 1/(1+a²)`,
`F(a) = a/(1+a²) < 1/(1+a²)`, nên `G = F` trên phổ và `Lip(G) = max |G| = 1/(1+a²)`. -/
theorem G_spectrum (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (1 : ℝ) / (a ^ 2 + 1 ^ 2) = 1 / (1 + a ^ 2) ∧
    (1 : ℝ) ^ 3 / (a ^ 2 * 1 ^ 2 + 1 ^ 4) = 1 / (1 + a ^ 2) ∧
    a ^ 3 / (a ^ 2 * 1 ^ 2 + a ^ 4) = a / (1 + a ^ 2) ∧
    a / (1 + a ^ 2) < 1 / (1 + a ^ 2) ∧
    max |a / (1 + a ^ 2)| |1 / (1 + a ^ 2)| = 1 / (1 + a ^ 2) := by
  have h : 0 < 1 + a ^ 2 := by positivity
  have hlt : a / (1 + a ^ 2) < 1 / (1 + a ^ 2) := div_lt_div_of_pos_right ha1 h
  refine ⟨by ring_nf, by field_simp; ring, by field_simp, hlt, ?_⟩
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  exact max_eq_right hlt.le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Toán tử nhân tử thực `(x_i) ↦ (φ_i x_i)` là `K`-Lipschitz trong `ℓ²` khi `|φ_i| ≤ K`, và
hằng số `K` là đúng nếu `|φ_{i0}| = K`. -/
theorem diag_lip (φ : ι → ℝ) (K : ℝ) (hK : ∀ i, |φ i| ≤ K) (i0 : ι) (hi0 : |φ i0| = K) :
    (∀ x y : ι → ℝ, ∑ i, (φ i * x i - φ i * y i) ^ 2 ≤ K ^ 2 * ∑ i, (x i - y i) ^ 2) ∧
    (∃ x y : ι → ℝ, ∑ i, (x i - y i) ^ 2 = 1 ∧ ∑ i, (φ i * x i - φ i * y i) ^ 2 = K ^ 2) := by
  constructor
  · intro x y
    rw [mul_sum]; apply sum_le_sum; intro i _
    rw [← mul_sub, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK i) 2
  · refine ⟨fun j => if j = i0 then 1 else 0, 0, ?_, ?_⟩
    · rw [Fintype.sum_eq_single i0 (fun j hj => by simp [hj])]; simp
    · rw [Fintype.sum_eq_single i0 (fun j hj => by simp [hj])]
      simp [← hi0, sq_abs]

/-! ## Cận (netbound) -/

/-- [Hệ quả net, (netbound)] Nếu `Ψ` là `L`-Lipschitz, `𝒢` tuyến tính với
`‖𝒢η‖ ≤ ‖η‖/(1+a²)`, `‖η‖ ≤ δ` và `z = Ψ(𝒢y)`, thì `Ψ(𝒢(y+η)) = z + e` với
`‖e‖ ≤ Lδ/(1+a²)`; do đó mọi cận dưới của `D(z+e)` trên quả cầu bán kính `Lδ/(1+a²)` cũng
là cận dưới của `D(Ψ(𝒢(y+η)))`. -/
theorem netbound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (Ψ : E → F) (L : ℝ) (hL : 0 ≤ L)
    (hΨ : ∀ u v, ‖Ψ u - Ψ v‖ ≤ L * ‖u - v‖) (𝒢 : E →ₗ[ℝ] E) (a : ℝ)
    (h𝒢 : ∀ η, ‖𝒢 η‖ ≤ ‖η‖ / (1 + a ^ 2)) (y η : E) (δ : ℝ) (hη : ‖η‖ ≤ δ)
    (D : F → ℝ) (m : ℝ)
    (hm : ∀ e : F, ‖e‖ ≤ L * δ / (1 + a ^ 2) → m ≤ D (Ψ (𝒢 y) + e)) :
    m ≤ D (Ψ (𝒢 (y + η))) := by
  have hpos : 0 < 1 + a ^ 2 := by positivity
  set e := Ψ (𝒢 (y + η)) - Ψ (𝒢 y)
  have he : ‖e‖ ≤ L * δ / (1 + a ^ 2) := by
    calc ‖e‖ ≤ L * ‖𝒢 (y + η) - 𝒢 y‖ := hΨ _ _
      _ = L * ‖𝒢 η‖ := by rw [map_add, add_sub_cancel_left]
      _ ≤ L * (‖η‖ / (1 + a ^ 2)) := mul_le_mul_of_nonneg_left (h𝒢 η) hL
      _ ≤ L * (δ / (1 + a ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hη hpos.le) hL
      _ = L * δ / (1 + a ^ 2) := by ring
  have := hm e he
  rwa [add_sub_cancel] at this

/-! ## Lớp tích chập nhiều kênh -/

/-- [Hệ quả net] Với các toán tử `K_ij` thỏa `‖K_ij u‖ ≤ k_ij ‖u‖`, `k_ij ≥ 0`, và `C` là một
cận của chuẩn toán tử Euclid của ma trận `M_K = (k_ij)` (ví dụ `C = ‖M_K‖₂`), đầu ra
`(Kq)_i = ∑_j K_ij q_j` thỏa `‖Kq‖₂² ≤ C²‖q‖₂²`. -/
theorem conv_channels {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (K : Fin p → Fin p → E → E) (k : Fin p → Fin p → ℝ) (hk0 : ∀ i j, 0 ≤ k i j)
    (hK : ∀ i j u, ‖K i j u‖ ≤ k i j * ‖u‖) (C : ℝ)
    (hC : ∀ x : Fin p → ℝ, ∑ i, (∑ j, k i j * x j) ^ 2 ≤ C ^ 2 * ∑ j, x j ^ 2)
    (q : Fin p → E) :
    ∑ i, ‖∑ j, K i j (q j)‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖q j‖ ^ 2 := by
  have h1 : ∀ i, ‖∑ j, K i j (q j)‖ ≤ ∑ j, k i j * ‖q j‖ := fun i =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => hK i j (q j))
  calc ∑ i, ‖∑ j, K i j (q j)‖ ^ 2 ≤ ∑ i, (∑ j, k i j * ‖q j‖) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2
    _ ≤ C ^ 2 * ∑ j, ‖q j‖ ^ 2 := hC fun j => ‖q j‖

/-- [Hệ quả net] Tích chập một kênh với mở rộng bằng không và hạn chế về miền ảnh `P`:
nếu `u = 0` ngoài `P` thì `(∑_{x∈P} (∑_{s∈S} κ_s u(x-s))²)^{1/2} ≤ (∑_s |κ_s|)(∑_{x∈P} u(x)²)^{1/2}`
(dạng bình phương). Nhóm chỉ số là nhóm cộng tùy ý (ví dụ `ℤ × ℤ`). -/
theorem conv_single {G : Type*} [AddCommGroup G] [DecidableEq G] (P S : Finset G)
    (κ : G → ℝ) (u : G → ℝ) (hu : ∀ x, x ∉ P → u x = 0) :
    ∑ x ∈ P, (∑ s ∈ S, κ s * u (x - s)) ^ 2 ≤
      (∑ s ∈ S, |κ s|) ^ 2 * ∑ x ∈ P, u x ^ 2 := by
  -- dùng EuclideanSpace trên `P`
  let toE : (G → ℝ) → EuclideanSpace ℝ P := fun f => WithLp.toLp 2 (fun x : P => f x.1)
  have hnorm : ∀ f : G → ℝ, ‖toE f‖ ^ 2 = ∑ x ∈ P, f x ^ 2 := by
    intro f
    rw [EuclideanSpace.norm_sq_eq]
    simp only [toE, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    exact sum_coe_sort P (fun x => f x ^ 2)
  -- chuẩn của một phép dịch không vượt chuẩn của `u`
  have hshift : ∀ s, ∑ x ∈ P, u (x - s) ^ 2 ≤ ∑ x ∈ P, u x ^ 2 := by
    intro s
    have hinj : Set.InjOn (fun x => x - s) (P : Set G) := fun x _ y _ h => by
      simpa using h
    rw [← sum_image (f := fun y => u y ^ 2) hinj]
    calc ∑ y ∈ P.image (fun x => x - s), u y ^ 2
        = ∑ y ∈ (P.image (fun x => x - s)).filter (· ∈ P), u y ^ 2 := by
          rw [sum_filter_of_ne]; intro y _ hy
          by_contra h; exact hy (by rw [hu y h]; ring)
      _ ≤ ∑ y ∈ P, u y ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (fun y hy => (mem_filter.mp hy).2)
            (fun _ _ _ => sq_nonneg _)
  have hsum : toE (fun x => ∑ s ∈ S, κ s * u (x - s)) =
      ∑ s ∈ S, κ s • toE (fun x => u (x - s)) := by
    ext x
    simp [toE, PiLp.toLp_apply, Finset.sum_apply]
  have htri : ‖toE (fun x => ∑ s ∈ S, κ s * u (x - s))‖ ≤
      ∑ s ∈ S, |κ s| * ‖toE u‖ := by
    rw [hsum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 := hnorm (fun x => u (x - s))
    have h2 := hnorm u
    have : ‖toE (fun x => u (x - s))‖ ^ 2 ≤ ‖toE u‖ ^ 2 := by
      rw [h1, h2]; exact hshift s
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp this
  rw [← sum_mul] at htri
  rw [← hnorm, ← hnorm u, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-! ## Các quy tắc thành phần -/

/-- ReLU là phép co. -/
theorem relu_contr (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := abs_max_sub_max_le_abs x y 0

/-- Gộp cực đại trên một ô (khác rỗng): `(max u - max v)² ≤ ∑_{ô} (u-v)²`. -/
theorem maxpool_tile (T : Finset ι) (hT : T.Nonempty) (u v : ι → ℝ) :
    (T.sup' hT u - T.sup' hT v) ^ 2 ≤ ∑ k ∈ T, (u k - v k) ^ 2 := by
  obtain ⟨k1, hk1, h1⟩ := exists_mem_eq_sup' hT u
  obtain ⟨k2, hk2, h2⟩ := exists_mem_eq_sup' hT v
  have a1 : v k1 ≤ T.sup' hT v := le_sup' v hk1
  have a2 : u k2 ≤ T.sup' hT u := le_sup' u hk2
  have hs1 : (u k1 - v k1) ^ 2 ≤ ∑ k ∈ T, (u k - v k) ^ 2 :=
    single_le_sum (f := fun k => (u k - v k) ^ 2) (fun _ _ => sq_nonneg _) hk1
  have hs2 : (u k2 - v k2) ^ 2 ≤ ∑ k ∈ T, (u k - v k) ^ 2 :=
    single_le_sum (f := fun k => (u k - v k) ^ 2) (fun _ _ => sq_nonneg _) hk2
  rcases le_total (T.sup' hT v) (T.sup' hT u) with h | h
  · have : T.sup' hT u - T.sup' hT v ≤ u k1 - v k1 := by rw [h1]; linarith
    nlinarith
  · have : T.sup' hT v - T.sup' hT u ≤ v k2 - u k2 := by rw [h2]; linarith
    nlinarith

/-- Phóng đại gấp đôi mỗi chiều bằng láng giềng gần nhất lặp mỗi giá trị 4 lần:
chuẩn `ℓ²` nhân với `2`. -/
theorem upsample (u : ι → ℝ) :
    ∑ p : ι × Fin 4, u p.1 ^ 2 = 2 ^ 2 * ∑ i, u i ^ 2 := by
  rw [Fintype.sum_prod_type]; simp [mul_sum]; ring_nf

/-- Hợp thành nhân các hằng số, cộng nhánh cộng các hằng số. -/
theorem comp_add_rules {E F H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup H] (f : E → F) (g : F → H) (h : E → F) (L1 L2 L3 : ℝ)
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L1 * ‖x - y‖) (hg : ∀ x y, ‖g x - g y‖ ≤ L2 * ‖x - y‖)
    (hh : ∀ x y, ‖h x - h y‖ ≤ L3 * ‖x - y‖) :
    (∀ x y, ‖g (f x) - g (f y)‖ ≤ L2 * L1 * ‖x - y‖) ∧
    (∀ x y, ‖(f x + h x) - (f y + h y)‖ ≤ (L1 + L3) * ‖x - y‖) := by
  constructor
  · intro x y
    calc ‖g (f x) - g (f y)‖ ≤ L2 * ‖f x - f y‖ := hg _ _
      _ ≤ L2 * (L1 * ‖x - y‖) := mul_le_mul_of_nonneg_left (hf x y) hL2
      _ = L2 * L1 * ‖x - y‖ := by ring
  · intro x y
    calc ‖(f x + h x) - (f y + h y)‖ = ‖(f x - f y) + (h x - h y)‖ := by congr 1; abel
      _ ≤ ‖f x - f y‖ + ‖h x - h y‖ := norm_add_le _ _
      _ ≤ L1 * ‖x - y‖ + L3 * ‖x - y‖ := add_le_add (hf x y) (hh x y)
      _ = (L1 + L3) * ‖x - y‖ := by ring

/-- Ghép kênh: căn tổng bình phương (dạng bình phương). -/
theorem concat_rule (a1 a2 d L1 L2 : ℝ) (h1 : a1 ≤ L1 ^ 2 * d) (h2 : a2 ≤ L2 ^ 2 * d) :
    a1 + a2 ≤ (L1 ^ 2 + L2 ^ 2) * d := by nlinarith

end

end S7S8Net

#print axioms S7S8Net.G_spectrum
#print axioms S7S8Net.diag_lip
#print axioms S7S8Net.netbound
#print axioms S7S8Net.conv_channels
#print axioms S7S8Net.conv_single
#print axioms S7S8Net.relu_contr
#print axioms S7S8Net.maxpool_tile
#print axioms S7S8Net.upsample
#print axioms S7S8Net.comp_add_rules
#print axioms S7S8Net.concat_rule

/-! ## Hằng số Lipschitz của GELU chính xác -/

namespace Gelu

open MeasureTheory Set Real

/-- Mật độ chuẩn tắc. -/
noncomputable def ph (x : ℝ) : ℝ := (√(2 * π))⁻¹ * exp (-(1 / 2) * x ^ 2)

/-- Hàm phân phối chuẩn tắc `Φ(x) = ∫_{-∞}^x φ`. -/
noncomputable def Ph (x : ℝ) : ℝ := ∫ t in Iic x, ph t

/-- GELU chính xác `f(x) = xΦ(x)`. -/
noncomputable def gelu (x : ℝ) : ℝ := x * Ph x

/-- `Φ(√2) + e^{-1}/√π`. -/
noncomputable def cG : ℝ := Ph √2 + exp (-1) / √π

/-- `f'(x) = Φ(x) + xφ(x)`. -/
noncomputable def dg (x : ℝ) : ℝ := Ph x + x * ph x

theorem ph_cont : Continuous ph := by unfold ph; fun_prop
theorem ph_pos (x : ℝ) : 0 < ph x := by unfold ph; positivity
theorem ph_int : Integrable ph := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
theorem ph_even (x : ℝ) : ph (-x) = ph x := by unfold ph; rw [neg_sq]

theorem ph_total : ∫ t, ph t = 1 := by
  unfold ph
  rw [integral_const_mul, integral_gaussian, show π / (1 / 2) = 2 * π by ring]
  exact inv_mul_cancel₀ (by positivity)

theorem Ph_diff (x y : ℝ) : Ph y - Ph x = ∫ t in x..y, ph t :=
  intervalIntegral.integral_Iic_sub_Iic ph_int.integrableOn ph_int.integrableOn

theorem Ph_deriv (x : ℝ) : HasDerivAt Ph (ph x) x := by
  have h : Ph = fun y => Ph x + ∫ t in x..y, ph t := by
    funext y; rw [← Ph_diff]; ring
  have h2 := (intervalIntegral.integral_hasDerivAt_right (ph_cont.intervalIntegrable x x)
    (ph_cont.stronglyMeasurableAtFilter _ _) ph_cont.continuousAt).const_add (Ph x)
  rw [h]; exact h2

theorem Ph_neg (x : ℝ) : Ph (-x) = 1 - Ph x := by
  have h1 : Ph (-x) = ∫ t in Ioi x, ph t := by
    unfold Ph
    rw [← integral_comp_neg_Ioi]
    simp only [ph_even]
  have h2 := integral_add_compl (measurableSet_Iic (a := x)) ph_int
  rw [compl_Iic, ph_total] at h2
  rw [h1]; unfold Ph; linarith

theorem Ph_zero : Ph 0 = 1 / 2 := by have := Ph_neg 0; rw [neg_zero] at this; linarith

theorem ph_deriv (x : ℝ) : HasDerivAt ph (-(x * ph x)) x := by
  have h : HasDerivAt (fun x : ℝ => -(1 / 2) * x ^ 2) (-(1 / 2) * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (-(1 / 2) : ℝ)
  have h2 := h.exp.const_mul (√(2 * π))⁻¹
  refine h2.congr_deriv ?_
  unfold ph; ring

theorem gelu_deriv (x : ℝ) : HasDerivAt gelu (dg x) x := by
  refine ((hasDerivAt_id x).mul (Ph_deriv x)).congr_deriv ?_
  unfold dg; simp

/-- `f''(x) = (2 - x²)φ(x)`. -/
theorem dg_deriv (x : ℝ) : HasDerivAt dg ((2 - x ^ 2) * ph x) x := by
  refine ((Ph_deriv x).add ((hasDerivAt_id x).mul (ph_deriv x))).congr_deriv ?_
  simp only [id]; ring

theorem dg_cont : Continuous dg := continuous_iff_continuousAt.2 fun x => (dg_deriv x).continuousAt

/-- `f'(-x) = 1 - f'(x)`. -/
theorem dg_neg (x : ℝ) : dg (-x) = 1 - dg x := by unfold dg; rw [Ph_neg, ph_even]; ring

theorem dg_sqrt2 : dg √2 = cG := by
  unfold dg cG ph
  rw [Real.sq_sqrt (by norm_num), Real.sqrt_mul (by norm_num)]
  have h1 : √2 ≠ 0 := by positivity
  have h2 : √π ≠ 0 := by positivity
  rw [show -(1 / 2) * 2 = (-1 : ℝ) by norm_num]; field_simp

theorem dg_le_pos {x : ℝ} (hx : 0 ≤ x) : dg x ≤ cG := by
  rw [← dg_sqrt2]
  rcases le_total x √2 with h | h
  · have hm : MonotoneOn dg (Icc 0 √2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) dg_cont.continuousOn
        (fun y _ => (dg_deriv y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(dg_deriv y).deriv]
      have : y ^ 2 ≤ 2 := by
        have := pow_le_pow_left₀ hy.1.le hy.2.le 2; rwa [Real.sq_sqrt (by norm_num)] at this
      exact mul_nonneg (by linarith) (ph_pos y).le
    exact hm ⟨hx, h⟩ ⟨by positivity, le_rfl⟩ h
  · have hm : AntitoneOn dg (Ici √2) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _) dg_cont.continuousOn
        (fun y _ => (dg_deriv y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Ici] at hy
      rw [(dg_deriv y).deriv]
      have : 2 ≤ y ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg 2) (le_of_lt hy) 2
        rwa [Real.sq_sqrt (by norm_num)] at this
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (ph_pos y).le
    exact hm (mem_Ici.2 le_rfl) h h

theorem dg_ge_pos {x : ℝ} (hx : 0 ≤ x) : 1 / 2 ≤ dg x := by
  have h1 : 0 ≤ Ph x - Ph 0 := by
    rw [Ph_diff]; exact intervalIntegral.integral_nonneg hx fun t _ => (ph_pos t).le
  rw [Ph_zero] at h1
  have := mul_nonneg hx (ph_pos x).le
  unfold dg; linarith

theorem cG_half : 1 / 2 ≤ cG := (dg_ge_pos le_rfl).trans (dg_le_pos le_rfl)

/-- `1 - f'(√2) ≤ f' ≤ f'(√2) = Φ(√2) + e^{-1}/√π`. -/
theorem dg_bounds (x : ℝ) : 1 - cG ≤ dg x ∧ dg x ≤ cG := by
  have hc := cG_half
  rcases le_total 0 x with h | h
  · exact ⟨by linarith [dg_ge_pos h], dg_le_pos h⟩
  · have h1 := dg_le_pos (neg_nonneg.2 h)
    have h2 := dg_ge_pos (neg_nonneg.2 h)
    rw [dg_neg] at h1 h2
    exact ⟨by linarith, by linarith⟩

theorem gelu_lip (x y : ℝ) : |gelu x - gelu y| ≤ cG * |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := gelu) (f' := dg) (C := cG)
    (fun z _ => (gelu_deriv z).hasDerivWithinAt)
    (fun z _ => abs_le.2 ⟨by linarith [(dg_bounds z).1], (dg_bounds z).2⟩) (mem_univ y) (mem_univ x)
  exact h

/-- Hằng số `Φ(√2) + e^{-1}/√π` là nhỏ nhất có thể. -/
theorem gelu_sharp {L : ℝ} (hL : ∀ x y, |gelu x - gelu y| ≤ L * |x - y|) : cG ≤ L := by
  have h := (gelu_deriv √2).tendsto_slope
  rw [dg_sqrt2] at h
  refine le_of_tendsto h (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => ?_)
  have hy : y ≠ √2 := hy
  have h1 : 0 < |y - √2| := abs_pos.2 (sub_ne_zero.2 hy)
  refine (le_abs_self _).trans ?_
  rw [slope_def_field, abs_div, div_le_iff₀ h1]; exact hL _ _

/-- Áp dụng theo từng tọa độ, GELU là `cG`-Lipschitz trong chuẩn Euclid. -/
theorem gelu_layer {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ∑ i, (gelu (u i) - gelu (v i)) ^ 2 ≤ cG ^ 2 * ∑ i, (u i - v i) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs, ← sq_abs (u i - v i), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (gelu_lip _ _) 2

end Gelu

#print axioms Gelu.dg_bounds
#print axioms Gelu.gelu_lip
#print axioms Gelu.gelu_sharp
#print axioms Gelu.gelu_layer
