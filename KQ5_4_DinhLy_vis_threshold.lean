import KQ5_2_ViDu_resol
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.LinearCombination

/-!
# Định lý 5.4 (vis:threshold): `V(δ) < ∞ ⇔ δ > 1/2`

Định lý đầy đủ là `S5Vis.vis_threshold` ở cuối tệp; `S5Vis.V_infinite` cho `V(δ) = ∞` khi `δ ≤ 1/2`,
không dùng trích dẫn ở KQ5_3. Phần đầu là các bước đại số / bất đẳng thức:
* `4^{-L} C(2L,L) ≥ 1/(2L+1)` và lũy thừa `m` của nó;
* `|(1 + z̄ζ)/2|² = 1 − |ζ − z|²/4` khi `|z| = |ζ| = 1`, và cận tích `≤ (1 − ε²/4)^L`;
* tồn tại `L` với `(1 − ε²/4)^L < (2L+1)^{-m}`;
* bước chuỗi Neumann: `‖x b − 1‖ < 1/2 ⇒ x khả nghịch, ‖x⁻¹‖ ≤ 2‖b‖`;
* `|χ(a)| ≤ ‖a‖` cho đồng cấu phức (Mathlib), `|χ(e)| = 1` cho nguyên tử chuẩn một có nghịch
  đảo chuẩn một;
* bước giới hạn `δ ≤ min(A, 1 − A) ≤ 1/2`.
-/

open Filter Topology

namespace DCP2.S5.Threshold

/-- [Định lý vis:threshold, bước nhị thức] `4^{-L} C(2L,L) ≥ 1/(2L+1)`. -/
theorem central_binom_lower (L : ℕ) :
    (1 : ℝ) / (2 * L + 1) ≤ ((2 * L).choose L : ℝ) / 4 ^ L := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom L
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : (4 : ℝ) ^ L ≤ (2 * L + 1) * ((2 * L).choose L : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- [Định lý vis:threshold] `(4^{-L} C(2L,L))^m ≥ (2L+1)^{-m}`. -/
theorem central_binom_lower_pow (L m : ℕ) :
    ((1 : ℝ) / (2 * L + 1)) ^ m ≤ (((2 * L).choose L : ℝ) / 4 ^ L) ^ m :=
  pow_le_pow_left₀ (by positivity) (central_binom_lower L) m

/-- [Định lý vis:threshold] Với `|z| = |ζ| = 1`: `|(1 + z̄ζ)/2|² = 1 − |ζ − z|²/4`. -/
theorem factor_identity {z ζ : ℂ} (hz : ‖z‖ = 1) (hζ : ‖ζ‖ = 1) :
    ‖(1 + (starRingEnd ℂ) z * ζ) / 2‖ ^ 2 = 1 - ‖ζ - z‖ ^ 2 / 4 := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z; rw [hz, Complex.normSq_apply] at this; nlinarith
  have hζ2 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.sq_norm ζ; rw [hζ, Complex.normSq_apply] at this; nlinarith
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_div, h2, div_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  linear_combination (1 / 4 : ℝ) * (ζ.re ^ 2 + ζ.im ^ 2 + 1) * hz2 + (1 / 2 : ℝ) * hζ2

/-- Mỗi thừa số nằm trong `[0,1]`. -/
theorem factor_le_one {z ζ : ℂ} (hz : ‖z‖ = 1) (hζ : ‖ζ‖ = 1) :
    ‖(1 + (starRingEnd ℂ) z * ζ) / 2‖ ^ 2 ≤ 1 := by
  rw [factor_identity hz hζ]; have := sq_nonneg ‖ζ - z‖; linarith

/-- [Định lý vis:threshold] Ngoài `U_j`: nếu một chỉ số `k₀` có `|ζ_{k₀} − z_{k₀}| ≥ ε` thì
`∏_k |(1 + z̄_kζ_k)/2|^{2L} ≤ (1 − ε²/4)^L`. -/
theorem product_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (z ζ : ι → ℂ)
    (hz : ∀ k ∈ s, ‖z k‖ = 1) (hζ : ∀ k ∈ s, ‖ζ k‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    {k₀ : ι} (hk₀ : k₀ ∈ s) (hfar : ε ≤ ‖ζ k₀ - z k₀‖) (L : ℕ) :
    ∏ k ∈ s, (‖(1 + (starRingEnd ℂ) (z k) * ζ k) / 2‖ ^ 2) ^ L ≤ (1 - ε ^ 2 / 4) ^ L := by
  set f : ι → ℝ := fun k => ‖(1 + (starRingEnd ℂ) (z k) * ζ k) / 2‖ ^ 2
  have hf0 : ∀ k, 0 ≤ f k := fun k => sq_nonneg _
  have hf1 : ∀ k ∈ s, f k ≤ 1 := fun k hk => factor_le_one (hz k hk) (hζ k hk)
  have hk : f k₀ ≤ 1 - ε ^ 2 / 4 := by
    simp only [f]; rw [factor_identity (hz k₀ hk₀) (hζ k₀ hk₀)]
    have : ε ^ 2 ≤ ‖ζ k₀ - z k₀‖ ^ 2 := pow_le_pow_left₀ hε hfar 2
    linarith
  rw [← Finset.mul_prod_erase s _ hk₀]
  have hrest : ∏ k ∈ s.erase k₀, f k ^ L ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => pow_nonneg (hf0 k) _)
      (fun k hk' => pow_le_one₀ (hf0 k) (hf1 k (Finset.mem_of_mem_erase hk')))
  calc f k₀ ^ L * ∏ k ∈ s.erase k₀, f k ^ L ≤ f k₀ ^ L * 1 :=
        mul_le_mul_of_nonneg_left hrest (pow_nonneg (hf0 _) _)
    _ = f k₀ ^ L := mul_one _
    _ ≤ (1 - ε ^ 2 / 4) ^ L := pow_le_pow_left₀ (hf0 _) hk L

/-- [Định lý vis:threshold] Với `0 ≤ q < 1` và `m` cố định, có `L` để `q^L < (2L+1)^{-m}`,
tức hiệu hai cận trong chứng minh dương. -/
theorem exists_L {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∃ L : ℕ, q ^ L < ((1 : ℝ) / (2 * L + 1)) ^ m := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one m (by rwa [abs_of_nonneg hq0] : |q| < 1)
  have ht' : Tendsto (fun n : ℕ => (3 : ℝ) ^ m * ((n : ℝ) ^ m * q ^ n)) atTop (𝓝 0) := by
    simpa using ht.const_mul ((3 : ℝ) ^ m)
  obtain ⟨N, hN⟩ := (ht'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists_forall_of_atTop
  refine ⟨max N 1, ?_⟩
  set L := max N 1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_max_right N 1
  have h1 := hN L (le_max_left _ _)
  have hb : (2 * (L : ℝ) + 1) ^ m ≤ (3 : ℝ) ^ m * (L : ℝ) ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) m
  have hpos : 0 < (2 * (L : ℝ) + 1) ^ m := by positivity
  rw [div_pow, one_pow, lt_div_iff₀ hpos]
  calc q ^ L * (2 * (L : ℝ) + 1) ^ m ≤ q ^ L * ((3 : ℝ) ^ m * (L : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hq0 _)
    _ = (3 : ℝ) ^ m * ((L : ℝ) ^ m * q ^ L) := by ring
    _ < 1 := h1

/-- [Định lý vis:threshold, bước chuỗi Neumann] Trong đại số Banach giao hoán có đơn vị
(`‖1‖ = 1`), nếu `‖x b − 1‖ < 1/2` thì `x` khả nghịch với `‖x⁻¹‖ ≤ 2‖b‖`. -/
theorem neumann_step {A : Type*} [NormedCommRing A] [NormOneClass A] [CompleteSpace A]
    {x b : A} (h : ‖x * b - 1‖ < 1 / 2) :
    ∃ y : A, x * y = 1 ∧ ‖y‖ ≤ 2 * ‖b‖ := by
  set t : A := 1 - x * b
  have ht : ‖t‖ < 1 / 2 := by rw [show t = -(x * b - 1) by simp [t], norm_neg]; exact h
  have ht1 : ‖t‖ < 1 := by linarith
  let U := Units.oneSub t ht1
  have hU : (U : A) = x * b := by simp [U, t]
  refine ⟨b * ↑U⁻¹, ?_, ?_⟩
  · rw [← mul_assoc, ← hU, Units.mul_inv]
  · have hinv : ‖(↑U⁻¹ : A)‖ ≤ 2 := by
      have := tsum_geometric_le_of_norm_lt_one t ht1
      rw [norm_one, sub_self, zero_add] at this
      have h2 : (1 - ‖t‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      exact (show ‖(↑U⁻¹ : A)‖ = ‖∑' n : ℕ, t ^ n‖ from rfl) ▸ this.trans h2
    calc ‖b * ↑U⁻¹‖ ≤ ‖b‖ * ‖(↑U⁻¹ : A)‖ := norm_mul_le _ _
      _ ≤ ‖b‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
      _ = 2 * ‖b‖ := mul_comm _ _

/-- [Định lý vis:threshold] `|χ(a)| ≤ ‖a‖` cho mọi đồng cấu phức của một đại số Banach
(`‖1‖ = 1`) — bổ đề có sẵn trong Mathlib. -/
theorem char_norm_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormOneClass A] (χ : A →ₐ[ℂ] ℂ) (a : A) : ‖χ a‖ ≤ ‖a‖ :=
  AlgHom.norm_apply_le_self χ a

/-- [Định lý vis:threshold] `|z_k| = 1`: nguyên tử `e` khả nghịch với `‖e‖ = ‖e⁻¹‖ = 1`. -/
theorem char_unit_norm {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormOneClass A] (χ : A →ₐ[ℂ] ℂ) (e : Aˣ) (h1 : ‖(e : A)‖ = 1) (h2 : ‖(↑e⁻¹ : A)‖ = 1) :
    ‖χ e‖ = 1 := by
  have a1 := char_norm_le χ e
  have a2 := char_norm_le χ ↑e⁻¹
  have hm : χ e * χ ↑e⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hm' : ‖χ e‖ * ‖χ ↑e⁻¹‖ = 1 := by rw [← norm_mul, hm, norm_one]
  rw [h1] at a1; rw [h2] at a2
  have p1 : 0 ≤ ‖χ e‖ := norm_nonneg _
  have p2 : 0 ≤ ‖χ ↑e⁻¹‖ := norm_nonneg _
  nlinarith

/-- [Định lý vis:threshold] Từ `χ(v) = 0`, `‖χ‖ ≤ 1` và `v = Σ_{k≤m} a_k x_k + r`:
`|Σ a_k χ(x_k)| ≤ ‖r‖`. -/
theorem partial_sum_bound {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormOneClass A] (χ : A →ₐ[ℂ] ℂ) {m : ℕ} (a : ℕ → ℂ) (x : ℕ → A) (r v : A)
    (hv : v = ∑ k ∈ Finset.range m, a k • x k + r) (h0 : χ v = 0) :
    ‖∑ k ∈ Finset.range m, a k * χ (x k)‖ ≤ ‖r‖ := by
  have : ∑ k ∈ Finset.range m, a k * χ (x k) = -χ r := by
    have := congrArg χ hv
    rw [h0, map_add, map_sum] at this
    simp only [map_smul, smul_eq_mul] at this
    linear_combination -this
  rw [this, norm_neg]; exact char_norm_le χ r

/-- [Định lý vis:threshold] `|S| ≤ A_m` và `|S| ≤ 1 − A_m` cho `|S| ≤ min(A_m, 1 − A_m)`;
và `min(A, 1 − A) ≤ 1/2`. -/
theorem min_le_half (A : ℝ) : min A (1 - A) ≤ 1 / 2 := by
  rcases le_total A (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- [Định lý vis:threshold, bước giới hạn] Nếu với mọi `m` và mọi `ε > 0`,
`δ ≤ min(A_m, 1 − A_m) + 2ε + (A − A_m)` và `A_m → A`, thì `δ ≤ min(A, 1 − A) ≤ 1/2`. -/
theorem limit_step {δ A : ℝ} (Am : ℕ → ℝ) (hA : Tendsto Am atTop (𝓝 A))
    (h : ∀ m : ℕ, ∀ ε > 0, δ ≤ min (Am m) (1 - Am m) + 2 * ε + (A - Am m)) :
    δ ≤ min A (1 - A) ∧ δ ≤ 1 / 2 := by
  have key : ∀ ε > 0, δ ≤ min A (1 - A) + 2 * ε := by
    intro ε hε
    have hT : Tendsto (fun m => min (Am m) (1 - Am m) + 2 * ε + (A - Am m)) atTop
        (𝓝 (min A (1 - A) + 2 * ε + (A - A))) :=
      ((hA.min (tendsto_const_nhds.sub hA)).add tendsto_const_nhds).add
        (tendsto_const_nhds.sub hA)
    rw [sub_self, add_zero] at hT
    exact ge_of_tendsto hT (Eventually.of_forall fun m => h m ε hε)
  have hle : δ ≤ min A (1 - A) := by
    by_contra hc
    push Not at hc
    have := key ((δ - min A (1 - A)) / 4) (by linarith)
    linarith
  exact ⟨hle, hle.trans (min_le_half A)⟩

end DCP2.S5.Threshold

#print axioms DCP2.S5.Threshold.central_binom_lower
#print axioms DCP2.S5.Threshold.central_binom_lower_pow
#print axioms DCP2.S5.Threshold.factor_identity
#print axioms DCP2.S5.Threshold.product_bound
#print axioms DCP2.S5.Threshold.exists_L
#print axioms DCP2.S5.Threshold.neumann_step
#print axioms DCP2.S5.Threshold.char_norm_le
#print axioms DCP2.S5.Threshold.char_unit_norm
#print axioms DCP2.S5.Threshold.partial_sum_bound
#print axioms DCP2.S5.Threshold.min_le_half
#print axioms DCP2.S5.Threshold.limit_step

/-!
# Định lý 5.4 đầy đủ: `V(δ) < ∞ ⇔ δ > 1/2`

Chiều `δ > 1/2 ⇒ V(δ) < ∞` theo đúng chứng minh trong bài, với hai thay đổi kỹ thuật: thay dãy con
chéo bằng một siêu lọc trên `ℕ`, và thay lập luận độ đo bằng một bất đẳng thức điểm rồi lấy tích phân.
Chiều `δ ≤ 1/2 ⇒ V(δ) = ∞` được chứng minh trực tiếp (không dùng trích dẫn [nik]).
-/

namespace S5Vis

open L1w S5Spec S5Resol DCP2.S5 Filter Topology
open scoped ENNReal

/-- `ℓ¹(ℤ)`. -/
abbrev A1 : Type := A one1

theorem norm1 (v : A1) : ‖v‖ = ∑' n, ‖v n‖ := by
  rw [norm_def]; exact tsum_congr fun n => mul_one _

theorem summ1 (v : A1) : Summable fun n => ‖v n‖ := v.summ.congr fun n => mul_one _

theorem apply_le (v : A1) (n : ℤ) : ‖v n‖ ≤ ‖v‖ := by
  rw [norm1]; exact (summ1 v).le_tsum n fun _ _ => norm_nonneg _

/-! ### Đồng cấu triệt tiêu trên `c_0` và tại `v` -/

section Char

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- `ℓ^∞(ℕ; A)`. -/
abbrev Linf (A : Type) [NormedCommRing A] : Type := lp (fun _ : ℕ => A) ∞

theorem coord_le (x : Linf A) (j : ℕ) : ‖x j‖ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x j

/-- Dãy bị chặn như phần tử của `ℓ^∞`. -/
def mk (x : ℕ → A) (C : ℝ) (h : ∀ j, ‖x j‖ ≤ C) : Linf A :=
  ⟨x, memℓp_infty ⟨C, by rintro _ ⟨j, rfl⟩; exact h j⟩⟩

theorem mk_apply (x : ℕ → A) (C : ℝ) (h : ∀ j, ‖x j‖ ≤ C) (j : ℕ) : mk x C h j = x j := rfl

theorem mk_norm (x : ℕ → A) (C : ℝ) (h : ∀ j, ‖x j‖ ≤ C) : ‖mk x C h‖ ≤ C :=
  lp.norm_le_of_forall_le ((norm_nonneg _).trans (h 0)) h

/-- Lấy tọa độ thứ `j`. -/
def ev (j : ℕ) : Linf A →+* A where
  toFun x := x j
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_apply (j : ℕ) (x : Linf A) : ev j x = x j := rfl

/-- Iđêan các dãy hội tụ về không theo lọc `l`. -/
def C0 (l : Filter ℕ) : Ideal (Linf A) where
  carrier := {x | Tendsto (fun j => ‖x j‖) l (𝓝 0)}
  zero_mem' := by
    show Tendsto (fun j => ‖(0 : A)‖) l (𝓝 0)
    rw [norm_zero]; exact tendsto_const_nhds
  add_mem' {x y} hx hy := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => norm_add_le (x j) (y j)) ?_
    simpa using Tendsto.add hx hy
  smul_mem' c {x} hx := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa using Tendsto.const_mul ‖c‖ hx)
    exact (norm_mul_le (c j) (x j)).trans
      (mul_le_mul_of_nonneg_right (coord_le c j) (norm_nonneg _))

/-- [Định lý 5.4] Nếu `‖v_j⁻¹‖ → ∞` thì có đồng cấu phức của `ℓ^∞` triệt tiêu tại `v` và trên `c_0`. -/
theorem exists_char (l : Filter ℕ) [l.NeBot] (v : Linf A)
    (hinv : ∀ M : ℝ, ∀ᶠ j in l, ∀ y, v j * y = 1 → M < ‖y‖) :
    ∃ χ : Linf A →ₐ[ℂ] ℂ, χ v = 0 ∧ ∀ x : Linf A, Tendsto (fun j => ‖x j‖) l (𝓝 0) → χ x = 0 := by
  have hI : C0 l ⊔ Ideal.span {v} ≠ ⊤ := by
    intro h
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at h
    obtain ⟨c, hc, d, hd, hcd⟩ := h
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hd
    have hc' : Tendsto (fun j => ‖c j‖) l (𝓝 0) := hc
    obtain ⟨j, h1, h2⟩ := ((hc'.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).and
      (hinv (2 * ‖b‖))).exists
    have e : c j + b j * v j = 1 := congrArg (ev j) hcd
    obtain ⟨y, hy, hy'⟩ := Threshold.neumann_step (x := v j) (b := b j) (by
      rw [show v j * b j - 1 = -c j by linear_combination e, norm_neg]; exact h1)
    have := h2 y hy
    have := coord_le b j
    linarith
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI
  haveI := hM
  refine ⟨WeakDual.CharacterSpace.equivAlgHom M.toCharacterSpace, ?_, fun x hx => ?_⟩
  · exact M.toCharacterSpace_apply_eq_zero_of_mem
      (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self v)))
  · exact M.toCharacterSpace_apply_eq_zero_of_mem (hle (Ideal.mem_sup_left hx))

theorem char_le_of_eventually {l : Filter ℕ} (χ : Linf A →ₐ[ℂ] ℂ)
    (hχ : ∀ x : Linf A, Tendsto (fun j => ‖x j‖) l (𝓝 0) → χ x = 0) (x : Linf A) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᶠ j in l, ‖x j‖ ≤ C) : ‖χ x‖ ≤ C := by
  classical
  have hb : ∀ j, ‖(if ‖x j‖ ≤ C then x j else 0 : A)‖ ≤ C := fun j => by
    split_ifs with h
    · exact h
    · rw [norm_zero]; exact hC
  set y : Linf A := mk (fun j => if ‖x j‖ ≤ C then x j else 0) C hb
  have h0 : χ (x - y) = 0 := by
    refine hχ _ (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with j hj
    show 0 = ‖x j - (if ‖x j‖ ≤ C then x j else 0)‖
    rw [if_pos hj, sub_self, norm_zero]
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  exact (AlgHom.norm_apply_le_self χ y).trans (mk_norm _ _ hb)

end Char

/-! ### Sắp hệ số theo môđun không tăng -/

theorem exists_max (v : A1) (F : Finset ℤ) : ∃ n ∉ F, ∀ k ∉ F, ‖v k‖ ≤ ‖v n‖ := by
  obtain ⟨n0, hn0⟩ := Infinite.exists_notMem_finset F
  by_cases h : ∀ k ∉ F, ‖v k‖ = 0
  · exact ⟨n0, hn0, fun k hk => by rw [h k hk]; exact norm_nonneg _⟩
  push Not at h
  obtain ⟨k0, hk0, hk0'⟩ := h
  have hpos : 0 < ‖v k0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hk0')
  have hfin : {k : ℤ | ‖v k0‖ ≤ ‖v k‖}.Finite := by
    have := (summ1 v).tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
    rw [Filter.eventually_cofinite] at this
    simpa using this
  set G := hfin.toFinset.filter (· ∉ F)
  have hG : k0 ∈ G := by simp [G, hk0]
  obtain ⟨n, hn, hmax⟩ := G.exists_max_image (fun k => ‖v k‖) ⟨k0, hG⟩
  refine ⟨n, (Finset.mem_filter.1 hn).2, fun k hk => ?_⟩
  by_cases hkk : ‖v k0‖ ≤ ‖v k‖
  · exact hmax k (by simp [G, hk, hkk])
  · exact (not_le.1 hkk).le.trans (hmax k0 hG)

/-- Chọn lần lượt chỉ số có hệ số lớn nhất. -/
noncomputable def pk (v : A1) (F : Finset ℤ) : ℤ := (exists_max v F).choose

/-- `K` chỉ số đầu. -/
noncomputable def Fs (v : A1) : ℕ → Finset ℤ
  | 0 => ∅
  | K + 1 => insert (pk v (Fs v K)) (Fs v K)

/-- `n_k`. -/
noncomputable def en (v : A1) (k : ℕ) : ℤ := pk v (Fs v k)

theorem en_notMem (v : A1) (k : ℕ) : en v k ∉ Fs v k := (exists_max v (Fs v k)).choose_spec.1
theorem en_max (v : A1) (k : ℕ) {n : ℤ} (hn : n ∉ Fs v k) : ‖v n‖ ≤ ‖v (en v k)‖ :=
  (exists_max v (Fs v k)).choose_spec.2 n hn

theorem Fs_eq (v : A1) (K : ℕ) : Fs v K = (Finset.range K).image (en v) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Finset.range_add_one, Finset.image_insert, ← ih]; rfl

theorem en_inj (v : A1) : Function.Injective (en v) := by
  have key : ∀ i j, i < j → en v i ≠ en v j := fun i j hij h =>
    en_notMem v j (by
      rw [Fs_eq, ← h]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hij))
  intro i j h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key i j h1)
  · exact h1
  · exact absurd h.symm (key j i h1)

theorem sum_en_le (v : A1) (K : ℕ) : ∑ i ∈ Finset.range K, ‖v (en v i)‖ ≤ ‖v‖ := by
  rw [norm1, ← Finset.sum_image (f := fun n => ‖v n‖) (fun _ _ _ _ h => en_inj v h)]
  exact (summ1 v).sum_le_tsum _ fun _ _ => norm_nonneg _

theorem small_out (v : A1) (K : ℕ) {n : ℤ} (hn : n ∉ Fs v K) : (K : ℝ) * ‖v n‖ ≤ ‖v‖ := by
  refine le_trans ?_ (sum_en_le v K)
  rw [← nsmul_eq_mul, ← Finset.card_range K, ← Finset.sum_const, Finset.card_range]
  refine Finset.sum_le_sum fun i hi => en_max v i fun h => hn ?_
  rw [Fs_eq] at h ⊢
  exact Finset.image_subset_image
    (Finset.range_subset_range.2 (Finset.mem_range.1 hi).le) h

/-- Phần dư sau `K` hệ số đầu. -/
noncomputable def rem (v : A1) (K : ℕ) : A1 :=
  v - ∑ i ∈ Finset.range K, v (en v i) • (E (en v i) : A1)

theorem sum_apply' {ι : Type*} (s : Finset ι) (f : ι → A1) (n : ℤ) :
    (∑ i ∈ s, f i : A1) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, L1w.add_apply, ih]

theorem rem_apply (v : A1) (K : ℕ) (n : ℤ) : rem v K n = if n ∈ Fs v K then 0 else v n := by
  classical
  have h : ∑ i ∈ Finset.range K, (v (en v i) • (E (en v i) : A1)) n =
      ∑ m ∈ Fs v K, if m = n then v n else 0 := by
    rw [Fs_eq, Finset.sum_image (fun _ _ _ _ h => en_inj v h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L1w.smul_apply, E_apply]
    by_cases h : n = en v i
    · rw [if_pos h, if_pos h.symm, mul_one, h]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  unfold rem
  rw [L1w.sub_apply, sum_apply', h, Finset.sum_ite_eq']
  split_ifs <;> simp

theorem rem_norm (v : A1) (K : ℕ) :
    ‖rem v K‖ = ‖v‖ - ∑ i ∈ Finset.range K, ‖v (en v i)‖ := by
  classical
  have h1 : ∑ i ∈ Finset.range K, ‖v (en v i)‖ = ∑' n, if n ∈ Fs v K then ‖v n‖ else 0 := by
    rw [tsum_eq_sum (s := Fs v K) (fun n hn => if_neg hn),
      Finset.sum_congr rfl (fun n hn => if_pos hn), Fs_eq,
      Finset.sum_image (fun _ _ _ _ h => en_inj v h)]
  have h2 : Summable fun n => if n ∈ Fs v K then ‖v n‖ else 0 :=
    summable_of_ne_finset_zero (s := Fs v K) fun n hn => if_neg hn
  rw [h1, eq_sub_iff_add_eq, norm1, norm1, ← (summ1 _).tsum_add h2]
  refine tsum_congr fun n => ?_
  rw [rem_apply]; split_ifs <;> simp

theorem rem_l2 (v : A1) (hv : ‖v‖ ≤ 1) {K : ℕ} (hK : 0 < K) :
    Summable (fun n => ‖rem v K n‖ ^ 2) ∧ ∑' n, ‖rem v K n‖ ^ 2 ≤ 1 / K := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hs : ∀ n, ‖rem v K n‖ ≤ 1 / K := fun n => by
    rw [rem_apply]; split_ifs with h
    · rw [norm_zero]; positivity
    · rw [le_div_iff₀ hK', mul_comm]; exact (small_out v K h).trans hv
  have hle : ∀ n, ‖rem v K n‖ ^ 2 ≤ 1 / K * ‖rem v K n‖ := fun n => by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hs n) (norm_nonneg _)
  have h1 : Summable (fun n => ‖rem v K n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle ((summ1 _).mul_left _)
  refine ⟨h1, (h1.tsum_le_tsum hle ((summ1 _).mul_left _)).trans ?_⟩
  rw [tsum_mul_left, ← norm1]
  have : ‖rem v K‖ ≤ 1 := by
    rw [rem_norm]
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range K) => norm_nonneg (v (en v i))
    linarith
  exact mul_le_of_le_one_right (by positivity) this

/-! ### Parseval -/

/-- `ζ_t = e^{it}`. -/
noncomputable def ze (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

/-- Biến đổi Fourier như đồng cấu đại số. -/
noncomputable def ft (t : ℝ) : A1 →ₐ[ℂ] ℂ := chiHom (adm_circle (w := one1) t)

theorem ft_apply (t : ℝ) (v : A1) : ft t v = ∑' n, v n * ze t ^ n := rfl
theorem ft_E (t : ℝ) (n : ℤ) : ft t (E n) = ze t ^ n := chi_E _ _
theorem ze_norm (t : ℝ) (n : ℤ) : ‖ze t ^ n‖ = 1 := by
  rw [norm_zpow, ze, Complex.norm_exp_ofReal_mul_I, one_zpow]
theorem ft_le (t : ℝ) (v : A1) : ‖ft t v‖ ≤ ‖v‖ := chi_norm_le (adm_circle t) v

theorem ze_zpow (t : ℝ) (n : ℤ) : ze t ^ n = Complex.exp ((n : ℂ) * Complex.I * t) := by
  unfold ze; rw [← Complex.exp_int_mul]; congr 1; ring

theorem ft_cont (v : A1) : Continuous fun t => ft t v := by
  refine continuous_tsum (fun n => ?_) (summ1 v) fun n t => ?_
  · show Continuous fun t : ℝ => v n * ze t ^ n
    simp only [ze_zpow]; fun_prop
  · show ‖v n * ze t ^ n‖ ≤ _
    rw [norm_mul, ze_norm, mul_one]

theorem int_ft (v : A1) : ∫ t in (0:ℝ)..(2 * Real.pi), ft t v = 2 * Real.pi * v 0 := by
  set F : ℤ → C(ℝ, ℂ) := fun n =>
    ⟨fun t => v n * Complex.exp ((n : ℂ) * Complex.I * t), by fun_prop⟩ with hF
  have hF' : ∀ n t, F n t = v n * ze t ^ n := fun n t => by rw [ze_zpow]; rfl
  have hs : Summable fun n => ‖(F n).restrict
      (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summ1 v)
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    show ‖F n t‖ ≤ _
    rw [hF', norm_mul, ze_norm, mul_one]
  have hint := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hs
  have hz : ∀ t : ℝ, ∑' n, F n t = ft t v := fun t => tsum_congr fun n => hF' n t
  simp only [hz] at hint
  have hI : ∀ n, n ≠ 0 → ∫ t in (0:ℝ)..(2 * Real.pi), F n t = 0 := fun n hn => by
    show ∫ t in (0:ℝ)..(2 * Real.pi), v n * Complex.exp ((n : ℂ) * Complex.I * t) = 0
    have hc : ((n : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h1]; simp
  have h0 : ∫ t in (0:ℝ)..(2 * Real.pi), F 0 t = 2 * Real.pi * v 0 := by
    have e : ∀ t : ℝ, F 0 t = v 0 := fun t => by rw [hF', zpow_zero, mul_one]
    simp only [e, intervalIntegral.integral_const]; simp
  rw [← h0]; exact hint.unique (hasSum_single 0 hI)

/-- `v*(n) = conj v(-n)`. -/
noncomputable def st (v : A1) : A1 := ⟨fun n => (starRingEnd ℂ) (v (-n)), by
  have h : Summable fun n : ℤ => ‖v (-n)‖ := (Equiv.neg ℤ).summable_iff.2 (summ1 v)
  refine h.congr fun n => ?_
  rw [RCLike.norm_conj]; exact (mul_one _).symm⟩

theorem ft_st (t : ℝ) (v : A1) : ft t (st v) = (starRingEnd ℂ) (ft t v) := by
  rw [ft_apply, ft_apply, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  show (starRingEnd ℂ) (v (- -n)) * ze t ^ (-n) = _
  rw [neg_neg, map_mul]; congr 1
  rw [ze_zpow, ze_zpow, ← Complex.exp_conj]; congr 1; simp

theorem l2_summ (v : A1) : Summable fun n => ‖v n‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) ((summ1 v).mul_left ‖v‖)
  rw [sq]; exact mul_le_mul_of_nonneg_right (apply_le v n) (norm_nonneg _)

theorem parseval (v : A1) :
    ∫ t in (0:ℝ)..(2 * Real.pi), ‖ft t v‖ ^ 2 = 2 * Real.pi * ∑' n, ‖v n‖ ^ 2 := by
  have h := int_ft (v * st v)
  have e1 : ∀ t, ft t (v * st v) = ((‖ft t v‖ ^ 2 : ℝ) : ℂ) := fun t => by
    rw [map_mul, ft_st, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e2 : (v * st v : A1) 0 = ((∑' n, ‖v n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    show ∑' k, v k * (starRingEnd ℂ) (v (-(0 - k))) = _
    refine tsum_congr fun k => ?_
    rw [zero_sub, neg_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e1] at h
  rw [intervalIntegral.integral_ofReal, e2] at h
  exact_mod_cast h

/-- So sánh chuẩn `ℓ²` từ bất đẳng thức điểm. -/
theorem l2_cmp (q r : A1) {a b : ℝ} (h : ∀ t, ‖ft t q‖ ^ 2 ≤ a * ‖ft t r‖ ^ 2 + b) :
    ∑' n, ‖q n‖ ^ 2 ≤ a * ∑' n, ‖r n‖ ^ 2 + b := by
  have hq : Continuous fun t => ‖ft t q‖ ^ 2 := (ft_cont q).norm.pow 2
  have hr : Continuous fun t => ‖ft t r‖ ^ 2 := (ft_cont r).norm.pow 2
  have h1 : ∫ t in (0:ℝ)..(2 * Real.pi), ‖ft t q‖ ^ 2 ≤
      ∫ t in (0:ℝ)..(2 * Real.pi), (a * ‖ft t r‖ ^ 2 + b) :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le (hq.intervalIntegrable 0 (2 * Real.pi))
      (((hr.const_mul a).add continuous_const).intervalIntegrable 0 (2 * Real.pi)) (fun t _ => h t)
  rw [intervalIntegral.integral_add ((hr.const_mul a).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    parseval, parseval, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have hp := Real.two_pi_pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith

/-! ### Cận dưới của `∫∏|(1+z̄_kζ_k)/2|^{2L}` -/

theorem l2_low {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ p, 0 ≤ c p) (ω : ι → ℂ)
    (hω : ∀ p, ‖ω p‖ = 1) (N : ι → ℤ) (h : ∀ p ∈ s, ∀ p' ∈ s, N p = N p' → ω p = ω p') :
    ∑ p ∈ s, c p ^ 2 ≤ ∑' n, ‖(∑ p ∈ s, ((c p : ℂ) * ω p) • (E (N p) : A1) : A1) n‖ ^ 2 := by
  classical
  set q : A1 := ∑ p ∈ s, ((c p : ℂ) * ω p) • (E (N p) : A1)
  have hq : ∀ n, q n = ∑ p ∈ s with N p = n, (c p : ℂ) * ω p := fun n => by
    rw [sum_apply', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [L1w.smul_apply, E_apply]
    by_cases hn : N p = n
    · rw [if_pos hn, if_pos hn.symm, mul_one]
    · rw [if_neg hn, if_neg (Ne.symm hn), mul_zero]
  have hle : ∀ n, ∑ p ∈ s with N p = n, c p ^ 2 ≤ ‖q n‖ ^ 2 := fun n => by
    have hn : ‖q n‖ = ∑ p ∈ s with N p = n, c p := by
      rw [hq]
      rcases (s.filter fun p => N p = n).eq_empty_or_nonempty with h0 | ⟨p0, hp0⟩
      · rw [h0]; simp
      · have hp0' := Finset.mem_filter.1 hp0
        rw [Finset.sum_congr rfl (g := fun p => (c p : ℂ) * ω p0) fun p hp => by
            have hp' := Finset.mem_filter.1 hp
            rw [h p hp'.1 p0 hp0'.1 (hp'.2.trans hp0'.2.symm)],
          ← Finset.sum_mul, norm_mul, hω, mul_one, ← Complex.ofReal_sum, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun p _ => hc p)]
    rw [hn, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := c) (fun p _ => hc p) hp) (hc p)
  calc ∑ p ∈ s, c p ^ 2 = ∑ n ∈ s.image N, ∑ p ∈ s with N p = n, c p ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem N hp) _).symm
    _ ≤ ∑ n ∈ s.image N, ‖q n‖ ^ 2 := Finset.sum_le_sum fun n _ => hle n
    _ ≤ _ := (l2_summ q).sum_le_tsum _ fun _ _ => sq_nonneg _

/-- `q = ∏_k ((1 + z̄_k e_{n_k})/2)^L`. -/
noncomputable def qq {m : ℕ} (z : Fin m → ℂ) (n : Fin m → ℤ) (L : ℕ) : A1 :=
  ∏ k, ((1 / 2 : ℂ) • (1 + (starRingEnd ℂ) (z k) • (E (n k) : A1))) ^ L

theorem E_pow (n : ℤ) (s : ℕ) : (E n : A1) ^ s = E (s * n) := by
  induction s with
  | zero => rw [pow_zero, one_def]; simp
  | succ s ih => rw [pow_succ, ih, E_mul]; congr 1; push_cast; ring

theorem E_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (E (f i) : A1) = E (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, one_def]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, E_mul]

theorem qq_expand {m : ℕ} (z : Fin m → ℂ) (n : Fin m → ℤ) (L : ℕ) :
    qq z n L = ∑ p ∈ Fintype.piFinset fun _ : Fin m => Finset.range (L + 1),
      (((∏ k, (L.choose (p k) : ℝ) / 2 ^ L : ℝ) : ℂ) * ∏ k, (starRingEnd ℂ) (z k) ^ p k) •
        (E (∑ k, (p k : ℤ) * n k) : A1) := by
  have h1 : ∀ k, ((1 / 2 : ℂ) • (1 + (starRingEnd ℂ) (z k) • (E (n k) : A1))) ^ L =
      ∑ s ∈ Finset.range (L + 1), (((L.choose s : ℝ) / 2 ^ L : ℝ) * (starRingEnd ℂ) (z k) ^ s : ℂ) •
        (E ((s : ℤ) * n k) : A1) := fun k => by
    rw [smul_pow, add_comm, add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [one_pow, mul_one, smul_pow, E_pow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      smul_smul]
    congr 1; push_cast; rw [one_div, inv_pow]; ring
  unfold qq
  rw [Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_smul, Finset.prod_mul_distrib, E_prod]
  congr 2; push_cast; rfl

theorem qq_low {m : ℕ} (z : Fin m → ℂ) (hz : ∀ k, ‖z k‖ = 1) (n : Fin m → ℤ) (L : ℕ)
    (h : ∀ p ∈ Fintype.piFinset (fun _ : Fin m => Finset.range (L + 1)),
      ∀ p' ∈ Fintype.piFinset (fun _ : Fin m => Finset.range (L + 1)),
      ∑ k, (p k : ℤ) * n k = ∑ k, (p' k : ℤ) * n k → ∏ k, z k ^ p k = ∏ k, z k ^ p' k) :
    ((1 : ℝ) / (2 * L + 1)) ^ m ≤ ∑' j, ‖qq z n L j‖ ^ 2 := by
  set PP := Fintype.piFinset (fun _ : Fin m => Finset.range (L + 1))
  set c : (Fin m → ℕ) → ℝ := fun p => ∏ k, (L.choose (p k) : ℝ) / 2 ^ L
  have h1 := l2_low PP c (fun p => Finset.prod_nonneg fun k _ => by positivity)
    (fun p => ∏ k, (starRingEnd ℂ) (z k) ^ p k)
    (fun p => by
      rw [norm_prod]; refine Finset.prod_eq_one fun k _ => ?_
      rw [norm_pow, RCLike.norm_conj, hz, one_pow])
    (fun p => ∑ k, (p k : ℤ) * n k) (fun p hp p' hp' hN => by
      have := congrArg (starRingEnd ℂ) (h p hp p' hp' hN)
      simpa only [map_prod, map_pow] using this)
  rw [qq_expand]
  refine le_trans ?_ h1
  have hsum : ∑ p ∈ PP, c p = 1 := by
    rw [← Finset.prod_univ_sum (fun _ => Finset.range (L + 1))
      (fun _ s => (L.choose s : ℝ) / 2 ^ L)]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
    exact_mod_cast Nat.sum_range_choose L
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq PP (fun _ => (1:ℝ)) c
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard : (PP.card : ℝ) = (L + 1) ^ m := by
    simp [PP, Fintype.card_piFinset]
  rw [hsum, hcard, one_pow] at hcs
  have hp : (0:ℝ) < (L + 1) ^ m := by positivity
  calc ((1 : ℝ) / (2 * L + 1)) ^ m ≤ (1 / (L + 1)) ^ m := by
        refine pow_le_pow_left₀ (by positivity) ?_ m
        exact one_div_le_one_div_of_le (by positivity) (by
          have : (0:ℝ) ≤ L := Nat.cast_nonneg L
          linarith)
    _ = 1 / (L + 1) ^ m := by rw [div_pow, one_pow]
    _ ≤ _ := by rw [div_le_iff₀ hp, mul_comm]; exact hcs

theorem qq_ft {m : ℕ} (z : Fin m → ℂ) (n : Fin m → ℤ) (L : ℕ) (t : ℝ) :
    ‖ft t (qq z n L)‖ ^ 2 =
      ∏ k, (‖(1 + (starRingEnd ℂ) (z k) * ze t ^ n k) / 2‖ ^ 2) ^ L := by
  unfold qq
  rw [map_prod, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm L 2, map_smul, map_add, map_one, map_smul,
    ft_E, smul_eq_mul, smul_eq_mul]
  congr 2; ring

end S5Vis

/-! ### Chứng minh chính -/

namespace S5Vis

open L1w S5Spec S5Resol DCP2.S5 Filter Topology
open scoped ENNReal

theorem norm_E1 (n : ℤ) : ‖(E n : A1)‖ = 1 := norm_E n

theorem unit_char {B : Type} [NormedCommRing B] [NormedAlgebra ℂ B] [NormOneClass B]
    [CompleteSpace B] (χ : B →ₐ[ℂ] ℂ) {x y : B} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : x * y = 1) :
    ‖χ x‖ = 1 := by
  have a1 := (AlgHom.norm_apply_le_self χ x).trans hx
  have a2 := (AlgHom.norm_apply_le_self χ y).trans hy
  have hm : ‖χ x‖ * ‖χ y‖ = 1 := by rw [← norm_mul, ← map_mul, h, map_one, norm_one]
  have p1 := norm_nonneg (χ x)
  nlinarith

/-- [Định lý 5.4, chiều đủ] Với `δ > 1/2` có hằng số `M` sao cho `‖v‖₁ ≤ 1`, `|v̂| ≥ δ`, `v*y = e_0`
kéo theo `‖y‖₁ ≤ M`. -/
theorem bounded {δ : ℝ} (hδ : 1 / 2 < δ) :
    ∃ M : ℝ, ∀ v y : A1, ‖v‖ ≤ 1 → (∀ t, δ ≤ ‖ft t v‖) → v * y = 1 → ‖y‖ ≤ M := by
  by_contra hcon
  push Not at hcon
  choose v y hv hvδ hvy hM using fun j : ℕ => hcon j
  set U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hδ1 : δ ≤ 1 := (hvδ 0 0).trans ((ft_le _ _).trans (hv 0))
  -- hệ số và giới hạn
  set n : ℕ → ℕ → ℤ := fun j => en (v j)
  have hab : ∀ j k, ‖v j (n j k)‖ ≤ 1 := fun j k => (apply_le _ _).trans (hv j)
  have hlim : ∀ k, ∃ c : ℂ, Tendsto (fun j => v j (n j k)) U (𝓝 c) := fun k => by
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds
      (U.map fun j => v j (n j k)) (by
        rw [le_principal_iff]
        exact Filter.mem_map.2 (Filter.univ_mem' fun j => by
          show v j (n j k) ∈ Metric.closedBall (0:ℂ) 1
          rw [mem_closedBall_zero_iff]; exact hab j k))
    exact ⟨c, hc⟩
  choose α hα using hlim
  have hdiff : ∀ K, Tendsto (fun j => ∑ k ∈ Finset.range K, ‖v j (n j k) - α k‖) U (𝓝 0) := by
    intro K
    have : Tendsto (fun j => ∑ k ∈ Finset.range K, ‖v j (n j k) - α k‖) U
        (𝓝 (∑ k ∈ Finset.range K, ‖α k - α k‖)) :=
      tendsto_finset_sum _ fun k _ => ((hα k).sub tendsto_const_nhds).norm
    simpa using this
  -- đồng cấu
  set V : Linf A1 := mk v 1 hv
  obtain ⟨χ, hχv, hχ0⟩ := exists_char (U : Filter ℕ) V (fun M => by
    obtain ⟨J, hJ⟩ := exists_nat_ge M
    filter_upwards [hU (eventually_ge_atTop J)] with j hj y' hy'
    have hy'' : v j * y' = 1 := hy'
    have : y' = y j := by linear_combination y j * hy'' - y' * hvy j
    rw [this]
    exact (hJ.trans (by exact_mod_cast hj)).trans_lt (hM j))
  set e : ℕ → Linf A1 := fun k => mk (fun j => E (n j k)) 1 fun j => (norm_E1 _).le
  set z : ℕ → ℂ := fun k => χ (e k)
  have hz : ∀ k, ‖z k‖ = 1 := fun k =>
    unit_char χ (x := e k) (y := mk (fun j => E (-(n j k))) 1 fun j => (norm_E1 _).le)
      (mk_norm _ _ _) (mk_norm _ _ _) (by
        apply lp.ext; funext j
        show (E (n j k) : A1) * E (-(n j k)) = 1
        rw [E_mul, add_neg_cancel, one_def])
  -- `|Σ α_k z_k| ≤ 1 − Σ|α_k|`
  have hS : ∀ m, ‖∑ k ∈ Finset.range m, α k * z k‖ ≤ 1 - ∑ k ∈ Finset.range m, ‖α k‖ := by
    intro m
    have key : ∀ C, 1 - ∑ k ∈ Finset.range m, ‖α k‖ < C →
        ‖∑ k ∈ Finset.range m, α k * z k‖ ≤ C := by
      intro C hC
      have hx : ∀ j, (V - ∑ k ∈ Finset.range m, α k • e k : Linf A1) j =
          rem (v j) m + ∑ k ∈ Finset.range m, (v j (n j k) - α k) • (E (n j k) : A1) := by
        intro j
        have h1 : (V - ∑ k ∈ Finset.range m, α k • e k : Linf A1) j =
            v j - ∑ k ∈ Finset.range m, α k • (E (n j k) : A1) := by
          rw [← ev_apply, map_sub, map_sum]; rfl
        rw [h1]; unfold rem
        simp only [sub_smul, Finset.sum_sub_distrib]
        abel
      have hle : ∀ j, ‖(V - ∑ k ∈ Finset.range m, α k • e k : Linf A1) j‖ ≤
          1 - ∑ k ∈ Finset.range m, ‖v j (n j k)‖ + ∑ k ∈ Finset.range m, ‖v j (n j k) - α k‖ := by
        intro j
        rw [hx]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [rem_norm]; have := hv j; simp only [n]; linarith
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_smul, norm_E1, mul_one]
      have hT : Tendsto (fun j => 1 - ∑ k ∈ Finset.range m, ‖v j (n j k)‖ +
          ∑ k ∈ Finset.range m, ‖v j (n j k) - α k‖) U
          (𝓝 (1 - ∑ k ∈ Finset.range m, ‖α k‖ + 0)) :=
        (tendsto_const_nhds.sub (tendsto_finset_sum _ fun k _ => (hα k).norm)).add (hdiff m)
      rw [add_zero] at hT
      have hev : ∀ᶠ j in (U : Filter ℕ),
          ‖(V - ∑ k ∈ Finset.range m, α k • e k : Linf A1) j‖ ≤ C := by
        filter_upwards [hT.eventually (gt_mem_nhds hC)] with j hj
        exact (hle j).trans hj.le
      have hC0 : 0 ≤ C := by
        obtain ⟨j, hj⟩ := hev.exists
        exact (norm_nonneg _).trans hj
      have := char_le_of_eventually χ hχ0 _ hC0 hev
      rwa [map_sub, hχv, zero_sub, norm_neg, map_sum,
        Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]] at this
    exact le_of_forall_gt_imp_ge_of_dense key
  have hA1 : ∀ m, ∑ k ∈ Finset.range m, ‖α k‖ ≤ 1 := fun m => by
    have := (norm_nonneg _).trans (hS m); linarith
  have hsα : Summable fun k => ‖α k‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hA1
  set a := ∑' k, ‖α k‖
  have hAK : ∀ K, ∑ k ∈ Finset.range K, ‖α k‖ ≤ a := fun K =>
    hsα.sum_le_tsum _ fun _ _ => norm_nonneg _
  -- chọn `ε, m, L, K`
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (δ - 1 / 2) / 8 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 := by rw [hε]; linarith
  obtain ⟨m, hm⟩ : ∃ m, a - ∑ k ∈ Finset.range m, ‖α k‖ < ε := by
    have h1 := hsα.hasSum.tendsto_sum_nat
    obtain ⟨m, hm⟩ := (h1.eventually (lt_mem_nhds (show a - ε < a by linarith))).exists
    exact ⟨m, by linarith⟩
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hε2' : 0 < ε ^ 2 := by positivity
  obtain ⟨L, hL⟩ := Threshold.exists_L (q := 1 - ε ^ 2 / 4) (by linarith) (by linarith) m
  set θ := (1 - ε ^ 2 / 4) ^ L
  set c := ((1 : ℝ) / (2 * L + 1)) ^ m
  have hθ : 0 ≤ θ := pow_nonneg (by linarith) _
  obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / ε ^ 2 / (c - θ))
  set K := max (max m 1) K0
  have hmK : m ≤ K := (le_max_left m 1).trans (le_max_left _ _)
  have hK1 : 0 < K := lt_of_lt_of_le one_pos ((le_max_right m 1).trans (le_max_left _ _))
  have hK1' : (0:ℝ) < K := by exact_mod_cast hK1
  have hK2 : 1 / ε ^ 2 * (1 / K) < c - θ := by
    have h1 : 1 / ε ^ 2 / (c - θ) < K := hK0.trans_le (by exact_mod_cast le_max_right _ _)
    rw [div_lt_iff₀ (by linarith)] at h1
    rw [mul_one_div, div_lt_iff₀ hK1']; linarith
  -- các quan hệ
  set PP := Fintype.piFinset (fun _ : Fin m => Finset.range (L + 1))
  have hrel : ∀ᶠ j in (U : Filter ℕ), ∀ p ∈ PP, ∀ p' ∈ PP,
      ∑ k, (p k : ℤ) * n j (k : Fin m) = ∑ k, (p' k : ℤ) * n j (k : Fin m) →
        ∏ k, z (k : Fin m) ^ p k = ∏ k, z (k : Fin m) ^ p' k := by
    refine (Filter.eventually_all_finset _).2 fun p _ =>
      (Filter.eventually_all_finset _).2 fun p' _ => ?_
    by_cases hc : ∀ᶠ j in (U : Filter ℕ),
        ∑ k, (p k : ℤ) * n j (k : Fin m) = ∑ k, (p' k : ℤ) * n j (k : Fin m)
    · refine Eventually.of_forall fun j _ => ?_
      have h0 : χ (∏ k : Fin m, e k ^ p k - ∏ k : Fin m, e k ^ p' k) = 0 := by
        refine hχ0 _ (tendsto_const_nhds.congr' ?_)
        filter_upwards [hc] with j hj
        have h2 : ∀ p : Fin m → ℕ, (∏ k : Fin m, e k ^ p k : Linf A1) j =
            E (∑ k, (p k : ℤ) * n j (k : Fin m)) := fun p => by
          rw [← ev_apply, map_prod, ← E_prod]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [map_pow, ← E_pow]; rfl
        have h3 : (∏ k : Fin m, e k ^ p k - ∏ k : Fin m, e k ^ p' k : Linf A1) j = 0 := by
          rw [← ev_apply, map_sub, ev_apply, ev_apply, h2, h2, hj, sub_self]
        rw [h3, norm_zero]
      rw [map_sub, sub_eq_zero, map_prod, map_prod] at h0
      simpa only [map_pow] using h0
    · filter_upwards [Ultrafilter.eventually_not.2 hc] with j hj h
      exact absurd h hj
  obtain ⟨j, hj1, hj2⟩ := (hrel.and ((hdiff K).eventually (gt_mem_nhds hε0))).exists
  set r := rem (v j) K
  set q := qq (fun k : Fin m => z k) (fun k : Fin m => n j k) L
  have hq := qq_low (fun k : Fin m => z k) (fun k => hz k) (fun k : Fin m => n j k) L hj1
  have hpt : ∀ t, ‖ft t q‖ ^ 2 ≤ 1 / ε ^ 2 * ‖ft t r‖ ^ 2 + θ := by
    intro t
    have hnn : 0 ≤ 1 / ε ^ 2 * ‖ft t r‖ ^ 2 := by positivity
    by_cases hfar : ∃ k : Fin m, ε ≤ ‖ze t ^ n j k - z k‖
    · obtain ⟨k0, hk0⟩ := hfar
      have := Threshold.product_bound Finset.univ (fun k : Fin m => z k)
        (fun k : Fin m => ze t ^ n j k) (fun k _ => hz k) (fun k _ => ze_norm _ _) hε0.le
        (Finset.mem_univ k0) hk0 L
      rw [qq_ft]
      exact this.trans (le_add_of_nonneg_left hnn)
    · push Not at hfar
      have hq1 : ‖ft t q‖ ^ 2 ≤ 1 := by
        rw [qq_ft]
        exact Finset.prod_le_one₀ (fun k _ => by positivity) fun k _ =>
          pow_le_one₀ (sq_nonneg _) (Threshold.factor_le_one (hz k) (ze_norm _ _))
      have hr : ε ≤ ‖ft t r‖ := by
        have e1 : ft t (v j) = ∑ k ∈ Finset.range K, v j (n j k) * ze t ^ n j k + ft t r := by
          have : v j = ∑ k ∈ Finset.range K, v j (n j k) • (E (n j k) : A1) + r := by
            simp only [r, rem, n]; abel
          conv_lhs => rw [this]
          rw [map_add, map_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by rw [map_smul, ft_E, smul_eq_mul]
        have e2 : ∑ k ∈ Finset.range K, v j (n j k) * ze t ^ n j k =
            ∑ k ∈ Finset.range K, (v j (n j k) - α k) * ze t ^ n j k +
            (∑ k ∈ Finset.range m, α k * z k + ∑ k ∈ Finset.range m, α k * (ze t ^ n j k - z k)) +
            ∑ k ∈ Finset.Ico m K, α k * ze t ^ n j k := by
          rw [← Finset.sum_add_distrib, add_assoc]
          have : ∑ k ∈ Finset.range m, (α k * z k + α k * (ze t ^ n j k - z k)) =
              ∑ k ∈ Finset.range m, α k * ze t ^ n j k :=
            Finset.sum_congr rfl fun k _ => by ring
          rw [this, Finset.sum_range_add_sum_Ico _ hmK, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        have b1 : ‖∑ k ∈ Finset.range K, (v j (n j k) - α k) * ze t ^ n j k‖ ≤ ε :=
          (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun k _ => by
            rw [norm_mul, ze_norm, mul_one]) hj2.le)
        have b2 : ‖∑ k ∈ Finset.range m, α k * z k‖ ≤ 1 / 2 := by
          have h1 := hS m
          have h2 : ‖∑ k ∈ Finset.range m, α k * z k‖ ≤ ∑ k ∈ Finset.range m, ‖α k‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul, hz, mul_one])
          linarith
        have b3 : ‖∑ k ∈ Finset.range m, α k * (ze t ^ n j k - z k)‖ ≤ ε := by
          refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
            (g := fun k => ‖α k‖ * ε) fun k hk => ?_) ?_)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (hfar ⟨k, Finset.mem_range.1 hk⟩).le (norm_nonneg _)
          · rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hε0.le (hA1 m)
        have b4 : ‖∑ k ∈ Finset.Ico m K, α k * ze t ^ n j k‖ ≤ ε := by
          refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
            (g := fun k => ‖α k‖) fun k _ => by rw [norm_mul, ze_norm, mul_one]) ?_)
          have h1 := Finset.sum_range_add_sum_Ico (fun k => ‖α k‖) hmK
          have h2 := hAK K
          linarith
        have h1 := hvδ j t
        rw [e1, e2] at h1
        have h2 := norm_add_le (∑ k ∈ Finset.range K, (v j (n j k) - α k) * ze t ^ n j k +
            (∑ k ∈ Finset.range m, α k * z k + ∑ k ∈ Finset.range m, α k * (ze t ^ n j k - z k)) +
            ∑ k ∈ Finset.Ico m K, α k * ze t ^ n j k) (ft t r)
        have h3 := norm_add₃_le (a := ∑ k ∈ Finset.range K, (v j (n j k) - α k) * ze t ^ n j k)
          (b := ∑ k ∈ Finset.range m, α k * z k + ∑ k ∈ Finset.range m, α k * (ze t ^ n j k - z k))
          (c := ∑ k ∈ Finset.Ico m K, α k * ze t ^ n j k)
        have h4 := norm_add_le (∑ k ∈ Finset.range m, α k * z k)
          (∑ k ∈ Finset.range m, α k * (ze t ^ n j k - z k))
        linarith
      have h1 : ε ^ 2 ≤ ‖ft t r‖ ^ 2 := pow_le_pow_left₀ hε0.le hr 2
      have h2 : 1 ≤ 1 / ε ^ 2 * ‖ft t r‖ ^ 2 := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε2', one_mul]; exact h1
      linarith
  have h1 := l2_cmp q r hpt
  have h2 := (rem_l2 (v j) (hv j) hK1).2
  have h3 : 1 / ε ^ 2 * ∑' i, ‖r i‖ ^ 2 ≤ 1 / ε ^ 2 * (1 / K) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : c ≤ ∑' i, ‖q i‖ ^ 2 := hq
  linarith

end S5Vis

/-! ### `V(1/2) = ∞`: tích các bước ngẫu nhiên lười độc lập -/

namespace S5Vis

open L1w S5Spec S5Resol DCP2.S5 Filter Topology
open scoped ENNReal

/-- Luật của `i` bước ngẫu nhiên lười (`1/2` đứng yên, `1/4` mỗi phía). -/
noncomputable def wk : ℕ → ℤ → ℝ
  | 0, x => if x = 0 then 1 else 0
  | i + 1, x => wk i x / 2 + wk i (x - 1) / 4 + wk i (x + 1) / 4

theorem wk_nonneg : ∀ i x, 0 ≤ wk i x
  | 0, x => by unfold wk; split_ifs <;> norm_num
  | i + 1, x => by
    have h1 := wk_nonneg i x; have h2 := wk_nonneg i (x - 1); have h3 := wk_nonneg i (x + 1)
    unfold wk; linarith

theorem wk_supp : ∀ (i : ℕ) (x : ℤ), (x < -i ∨ (i:ℤ) < x) → wk i x = 0
  | 0, x, h => by unfold wk; rw [if_neg (by push_cast at h; omega)]
  | i + 1, x, h => by
    push_cast at h
    unfold wk
    rw [wk_supp i x (by omega), wk_supp i (x - 1) (by omega), wk_supp i (x + 1) (by omega)]; simp

theorem wk_top : ∀ i : ℕ, 0 < wk i i
  | 0 => by unfold wk; simp
  | i + 1 => by
    have h1 := wk_nonneg i ((i + 1 : ℕ) : ℤ); have h3 := wk_nonneg i (((i + 1 : ℕ) : ℤ) + 1)
    have h2 := wk_top i
    unfold wk
    rw [show (((i + 1 : ℕ) : ℤ) - 1) = i by push_cast; ring]
    linarith

/-- `h_n = e_0/2 + (e_n + e_{-n})/4`. -/
noncomputable def hh (n : ℤ) : A1 := (1 / 2 : ℂ) • 1 + (1 / 4 : ℂ) • E n + (1 / 4 : ℂ) • E (-n)

theorem hh_hasSum (n : ℤ) (i : ℕ) :
    HasSum (fun x : ℤ => (wk i x : ℂ) • (E (x * n) : A1)) (hh n ^ i) := by
  induction i with
  | zero =>
    have := hasSum_single (f := fun x : ℤ => (wk 0 x : ℂ) • (E (x * n) : A1)) 0 fun x hx => by
      simp [wk, hx]
    simpa [wk, one_def] using this
  | succ i ih =>
    have h1 := ih.const_smul (1 / 2 : ℂ)
    have h2 := (ih.mul_right (E n : A1)).const_smul (1 / 4 : ℂ)
    have h3 := (ih.mul_right (E (-n) : A1)).const_smul (1 / 4 : ℂ)
    rw [← (Equiv.subRight (1:ℤ)).hasSum_iff] at h2
    rw [← (Equiv.addRight (1:ℤ)).hasSum_iff] at h3
    have h := (h1.add h2).add h3
    have e : hh n ^ (i + 1) = (1 / 2 : ℂ) • hh n ^ i + (1 / 4 : ℂ) • (hh n ^ i * E n) +
        (1 / 4 : ℂ) • (hh n ^ i * E (-n)) := by
      rw [pow_succ]
      conv_lhs => rw [show hh n ^ i * hh n = hh n ^ i * ((1 / 2 : ℂ) • 1 + (1 / 4 : ℂ) • E n +
        (1 / 4 : ℂ) • E (-n)) from rfl]
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one]
    rw [e]
    convert h using 1
    funext x
    show ((wk i x / 2 + wk i (x - 1) / 4 + wk i (x + 1) / 4 : ℝ) : ℂ) • (E (x * n) : A1) =
      (1 / 2 : ℂ) • ((wk i x : ℂ) • (E (x * n) : A1)) +
      (1 / 4 : ℂ) • ((wk i (x - 1) : ℂ) • (E ((x - 1) * n) : A1) * E n) +
      (1 / 4 : ℂ) • ((wk i (x + 1) : ℂ) • (E ((x + 1) * n) : A1) * E (-n))
    rw [smul_mul_assoc, smul_mul_assoc, E_mul, E_mul, show (x - 1) * n + n = x * n by ring,
      show (x + 1) * n + -n = x * n by ring, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1; push_cast; ring

theorem hh_pow (n : ℤ) {i N : ℕ} (hi : i ≤ N) :
    hh n ^ i = ∑ x ∈ Finset.Icc (-(N:ℤ)) N, (wk i x : ℂ) • (E (x * n) : A1) :=
  (hh_hasSum n i).unique (hasSum_sum_of_ne_finset_zero fun x hx => by
    rw [wk_supp i x (by rw [Finset.mem_Icc] at hx; omega)]; simp)

theorem ft_hh (t : ℝ) (n : ℤ) : ∃ r : ℝ, 0 ≤ r ∧ ft t (hh n) = r := by
  refine ⟨(1 + Real.cos (n * t)) / 2, by have := Real.neg_one_le_cos (n * t); linarith, ?_⟩
  unfold hh
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_one, ft_E, ft_E, ze_zpow, ze_zpow]
  push_cast
  rw [Complex.cos, show -(n : ℂ) * Complex.I * t = -(n * t) * Complex.I by ring,
    show (n : ℂ) * Complex.I * t = n * t * Complex.I by ring]
  simp only [smul_eq_mul]; ring

theorem wk_sum {i N : ℕ} (hi : i ≤ N) : ∑ x ∈ Finset.Icc (-(N:ℤ)) N, wk i x = 1 := by
  have h := congrArg (ft 0) (hh_pow 0 hi)
  have h0 : ft 0 (hh 0) = 1 := by
    unfold hh; rw [neg_zero, ← one_def]; simp only [map_add, map_smul, map_one, smul_eq_mul]
    norm_num
  rw [map_pow, h0, one_pow, map_sum] at h
  simp only [mul_zero, map_smul, ← one_def, map_one, smul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

/-- `ρ_{ij} = Σ_x √(P_i(x)P_j(x))`. -/
noncomputable def rho (N i j : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc (-(N:ℤ)) N, Real.sqrt (wk i x * wk j x)

theorem rho_nonneg (N i j : ℕ) : 0 ≤ rho N i j := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem rho_lt {N i j : ℕ} (hi : i ≤ N) (hj : j < i) : rho N i j < 1 := by
  have h1 : ∑ x ∈ Finset.Icc (-(N:ℤ)) N, (wk i x + wk j x) / 2 = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, wk_sum hi, wk_sum (hj.le.trans hi)]; norm_num
  rw [← h1]
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, ?_, ?_⟩
  · have a := wk_nonneg i x; have b := wk_nonneg j x
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (wk i x - wk j x)]
  · rw [Finset.mem_Icc]; omega
  · rw [wk_supp j i (by omega), mul_zero, Real.sqrt_zero]; have := wk_top i; linarith

/-- `|Σ ±a_i| ≥ Σa_i − 2Σ_{j<i}√(a_i a_j)`. -/
theorem alt_low (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (N : ℕ) :
    ∑ i ∈ Finset.range N, a i - 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i,
      Real.sqrt (a i * a j) ≤ |∑ i ∈ Finset.range N, (-1) ^ i * a i| := by
  have hmin : ∀ b, 0 ≤ b → ∀ N, min (∑ j ∈ Finset.range N, a j) b ≤
      ∑ j ∈ Finset.range N, Real.sqrt (b * a j) := fun b hb N => by
    induction N with
    | zero => simp [hb]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : min (a N) b ≤ Real.sqrt (b * a N) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        have := mul_le_mul (min_le_right (a N) b) (min_le_left (a N) b)
          (le_min (ha N) hb) hb
        exact this
      have hT : 0 ≤ ∑ j ∈ Finset.range N, a j := Finset.sum_nonneg fun j _ => ha j
      have h2 : min (∑ j ∈ Finset.range N, a j + a N) b ≤
          min (∑ j ∈ Finset.range N, a j) b + min (a N) b := by
        have := ha N
        rcases le_total (∑ j ∈ Finset.range N, a j) b with h | h
        · rcases le_total (a N) b with h' | h'
          · rw [min_eq_left h, min_eq_left h']; exact min_le_left _ _
          · rw [min_eq_left h, min_eq_right h']; exact (min_le_right _ _).trans (by linarith)
        · rw [min_eq_right h]
          exact (min_le_right _ _).trans (by have := le_min (ha N) hb; linarith)
      linarith
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range i, _),
      Finset.sum_range_succ (fun i => (-1) ^ i * a i)]
    set X := ∑ i ∈ Finset.range N, (-1) ^ i * a i
    set T := ∑ i ∈ Finset.range N, a i
    have hX : |X| ≤ T := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (ha i)])
    have h1 := hmin (a N) (ha N) N
    have h2 : |(-1) ^ N * a N| = a N := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (ha N)]
    have h3 : |X| - a N ≤ |X + (-1) ^ N * a N| := by
      have := abs_sub_abs_le_abs_sub X (-((-1) ^ N * a N)); rw [abs_neg, h2, sub_neg_eq_add] at this
      exact this
    have h4 : a N - |X| ≤ |X + (-1) ^ N * a N| := by
      have := abs_sub_abs_le_abs_sub ((-1) ^ N * a N) (-X)
      rw [abs_neg, h2, sub_neg_eq_add, add_comm] at this
      exact this
    rcases le_total T (a N) with h | h
    · rw [min_eq_left h] at h1; linarith
    · rw [min_eq_right h] at h1; linarith

theorem digits_zero {B : ℤ} (hB : 0 < B) : ∀ (m : ℕ) (d : Fin m → ℤ), (∀ k, |d k| < B) →
    ∑ k, d k * B ^ (k : ℕ) = 0 → ∀ k, d k = 0
  | 0, _, _, _ => fun k => k.elim0
  | m + 1, d, hd, h => by
    rw [Fin.sum_univ_succ] at h
    have e : ∑ k : Fin m, d k.succ * B ^ ((k.succ : Fin (m + 1)) : ℕ) =
        B * ∑ k : Fin m, d k.succ * B ^ (k : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.val_succ, pow_succ]; ring
    rw [e, Fin.val_zero, pow_zero, mul_one] at h
    have h0 : d 0 = 0 := Int.eq_zero_of_abs_lt_dvd (m := B) ⟨-∑ k : Fin m, d k.succ * B ^ (k : ℕ),
      by linear_combination h⟩ (hd 0)
    rw [h0, zero_add] at h
    have h1 := digits_zero hB m (fun k => d k.succ) (fun k => hd _)
      ((mul_eq_zero.1 h).resolve_left hB.ne')
    exact fun k => Fin.cases h0 h1 k

/-- `f = ∏_{k<m} h_{B^k}`, `B = 2N+1`. -/
noncomputable def ff (N m : ℕ) : A1 := ∏ k : Fin m, hh ((2 * N + 1 : ℤ) ^ (k : ℕ))

theorem norm_hh (n : ℤ) : ‖hh n‖ ≤ 1 := by
  unfold hh
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, norm_smul, norm_one, norm_E1, norm_E1]; norm_num

theorem norm_ff (N m : ℕ) : ‖ff N m‖ ≤ 1 :=
  (Finset.norm_prod_le _ _).trans
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_hh _)

theorem ft_ff (t : ℝ) (N m : ℕ) : ∃ r : ℝ, 0 ≤ r ∧ ft t (ff N m) = r := by
  choose r hr hr' using fun k : Fin m => ft_hh t ((2 * N + 1 : ℤ) ^ (k : ℕ))
  refine ⟨∏ k, r k, Finset.prod_nonneg fun k _ => hr k, ?_⟩
  unfold ff
  rw [map_prod, Complex.ofReal_prod]; exact Finset.prod_congr rfl fun k _ => hr' k

theorem ff_pow (N m : ℕ) {i : ℕ} (hi : i ≤ N) :
    ff N m ^ i = ∑ x ∈ Fintype.piFinset fun _ : Fin m => Finset.Icc (-(N:ℤ)) N,
      ((∏ k, wk i (x k) : ℝ) : ℂ) • (E (∑ k, x k * (2 * N + 1 : ℤ) ^ (k : ℕ)) : A1) := by
  unfold ff
  rw [← Finset.prod_pow, Finset.prod_congr rfl fun k _ => hh_pow _ hi, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_smul, E_prod, Complex.ofReal_prod]

theorem alt_norm (N m : ℕ) : (N : ℝ) - 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i,
    rho N i j ^ m ≤ ‖∑ i ∈ Finset.range N, (-ff N m) ^ i‖ := by
  classical
  set PP := Fintype.piFinset fun _ : Fin m => Finset.Icc (-(N:ℤ)) N
  set D : (Fin m → ℤ) → ℝ := fun x => ∑ i ∈ Finset.range N, (-1) ^ i * ∏ k, wk i (x k)
  set M : (Fin m → ℤ) → ℤ := fun x => ∑ k, x k * (2 * N + 1 : ℤ) ^ (k : ℕ)
  have hinj : Set.InjOn M PP := by
    intro x hx y hy hxy
    have hx' := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hx)
    have hy' := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hy)
    have := digits_zero (B := 2 * N + 1) (by positivity) m (fun k => x k - y k) (fun k => by
      have h1 := Finset.mem_Icc.1 (hx' k); have h2 := Finset.mem_Icc.1 (hy' k)
      rw [abs_lt]; constructor <;> omega) (by
      have : ∑ k, x k * (2 * N + 1 : ℤ) ^ (k : ℕ) = ∑ k, y k * (2 * N + 1 : ℤ) ^ (k : ℕ) := hxy
      simp only [sub_mul, Finset.sum_sub_distrib]; rw [this, sub_self])
    funext k; exact sub_eq_zero.1 (this k)
  have e : ∑ i ∈ Finset.range N, (-ff N m) ^ i = ∑ x ∈ PP, (D x : ℂ) • (E (M x) : A1) := by
    have h1 : ∀ i ∈ Finset.range N, (-ff N m) ^ i =
        ∑ x ∈ PP, (((-1) ^ i * ∏ k, wk i (x k) : ℝ) : ℂ) • (E (M x) : A1) := fun i hi => by
      rw [neg_pow, ff_pow N m (Finset.mem_range.1 hi).le, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_mul, mul_smul]
      rcases neg_one_pow_eq_or ℝ i with h | h <;> rcases Nat.even_or_odd i with h' | h'
      · rw [h, h'.neg_one_pow]; simp [M]
      · rw [h'.neg_one_pow] at h; norm_num at h
      · rw [h'.neg_one_pow] at h; norm_num at h
      · rw [h, h'.neg_one_pow]; simp [M]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_smul, ← Complex.ofReal_sum]
  have hD : ∑ x ∈ PP, |D x| ≤ ‖∑ i ∈ Finset.range N, (-ff N m) ^ i‖ := by
    rw [e]
    set q : A1 := ∑ x ∈ PP, (D x : ℂ) • (E (M x) : A1)
    have hq : ∀ x ∈ PP, q (M x) = D x := fun x hx => by
      rw [sum_apply', Finset.sum_eq_single x]
      · rw [L1w.smul_apply, E_apply, if_pos rfl, mul_one]
      · intro y hy hyx
        rw [L1w.smul_apply, E_apply, if_neg fun h => hyx (hinj hx hy h).symm, mul_zero]
      · exact fun h => absurd hx h
    calc ∑ x ∈ PP, |D x| = ∑ x ∈ PP, ‖q (M x)‖ := Finset.sum_congr rfl fun x hx => by
          rw [hq x hx, Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ n ∈ PP.image M, ‖q n‖ := (Finset.sum_image (f := fun n => ‖q n‖) hinj).symm
      _ ≤ ‖q‖ := by rw [norm1]; exact (summ1 q).sum_le_tsum _ fun _ _ => norm_nonneg _
  refine le_trans ?_ hD
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ PP) =>
    alt_low (fun i => ∏ k, wk i (x k)) (fun i => Finset.prod_nonneg fun k _ => wk_nonneg _ _) N
  refine le_trans (le_of_eq ?_) h1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  · have : ∀ i ∈ Finset.range N, ∑ x ∈ PP, ∏ k, wk i (x k) = 1 := fun i hi => by
      rw [← Finset.prod_univ_sum (fun _ => Finset.Icc (-(N:ℤ)) N) (fun _ s => wk i s)]
      exact Finset.prod_eq_one fun k _ => wk_sum (Finset.mem_range.1 hi).le
    rw [Finset.sum_congr rfl this]; simp
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ x : Fin m → ℤ, Real.sqrt ((∏ k, wk i (x k)) * ∏ k, wk j (x k)) =
        ∏ k, Real.sqrt (wk i (x k) * wk j (x k)) := fun x => by
      rw [← Finset.prod_mul_distrib]
      rw [← Real.sqrt_sq (Finset.prod_nonneg (fun k _ => Real.sqrt_nonneg _) :
        0 ≤ ∏ k, Real.sqrt (wk i (x k) * wk j (x k))), ← Finset.prod_pow]
      congr 1
      exact Finset.prod_congr rfl fun k _ =>
        (Real.sq_sqrt (mul_nonneg (wk_nonneg _ _) (wk_nonneg _ _))).symm
    simp only [this]
    rw [← Finset.prod_univ_sum (fun _ => Finset.Icc (-(N:ℤ)) N)
      (fun _ s => Real.sqrt (wk i s * wk j s))]
    simp [rho]

theorem aw_one1 : aw one1 = 0 := aw_one

/-- Khả nghịch khi biến đổi Fourier không triệt tiêu. -/
theorem inv_of_ft (v : A1) (h : ∀ t, ft t v ≠ 0) : ∃ y, v * y = 1 := by
  refine isUnit_iff_exists_inv.1 ((unit_iff v).2 fun z hz => ?_)
  have h1 : ‖z‖ = 1 := by
    have := hz.1; have h2 := hz.2
    rw [aw_one1] at this h2; rw [neg_zero] at this; rw [Real.exp_zero] at this h2
    exact le_antisymm h2 this
  have h2 := h z.arg
  have h3 : ze z.arg = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [h1, Complex.ofReal_one, one_mul] at this
  rw [ft_apply, h3] at h2; exact h2

/-- [Định lý 5.4, chiều cần] Khi `δ = 1/2` chuẩn nghịch đảo không bị chặn. -/
theorem unbounded (M : ℝ) : ∃ v y : A1, ‖v‖ ≤ 1 ∧ (∀ t, 1 / 2 ≤ ‖ft t v‖) ∧ v * y = 1 ∧ M < ‖y‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M + 1)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, rho N i j ^ m < 1 := by
    have hT : Tendsto (fun m : ℕ => 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, rho N i j ^ m)
        atTop (𝓝 (2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, (0:ℝ))) :=
      (tendsto_finset_sum _ fun i hi => tendsto_finset_sum _ fun j hj =>
        tendsto_pow_atTop_nhds_zero_of_lt_one (rho_nonneg _ _ _)
          (rho_lt (Finset.mem_range.1 hi).le (Finset.mem_range.1 hj))).const_mul 2
    simp only [Finset.sum_const_zero, mul_zero] at hT
    exact (hT.eventually (gt_mem_nhds one_pos)).exists
  set f := ff N m
  set v : A1 := (1 / 2 : ℂ) • (1 + f)
  have hft : ∀ t, 1 / 2 ≤ ‖ft t v‖ := fun t => by
    obtain ⟨r, hr, hr'⟩ := ft_ff t N m
    have : ft t v = ((1 / 2 * (1 + r) : ℝ) : ℂ) := by
      rw [map_smul, map_add, map_one, hr', smul_eq_mul]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨y, hy⟩ := inv_of_ft v fun t h => by
    have := hft t; rw [h, norm_zero] at this; norm_num at this
  refine ⟨v, y, ?_, hft, hy, ?_⟩
  · rw [norm_smul]
    have := (norm_add_le (1:A1) f).trans (add_le_add norm_one.le (norm_ff N m))
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  · set p := ∑ i ∈ Finset.range N, (-f) ^ i
    have hp : (1 + f) * p = 1 - (-f) ^ N := by
      have := mul_neg_geom_sum (-f) N; rwa [sub_neg_eq_add] at this
    have h2 : (2:ℂ) • v = 1 + f := by simp only [v]; rw [smul_smul]; norm_num
    have hpy : (2:ℂ) • p = (1 - (-f) ^ N) * y := by
      rw [← hp, ← h2, smul_mul_assoc, smul_mul_assoc]
      congr 1; linear_combination (-p) * hy
    have h3 : ‖(1 : A1) - (-f) ^ N‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h4 : ‖(-f) ^ N‖ ≤ 1 := (norm_pow_le _ _).trans
        (pow_le_one₀ (norm_nonneg _) (by rw [norm_neg]; exact norm_ff N m))
      rw [norm_one]; linarith
    have h5 : 2 * ‖p‖ ≤ 2 * ‖y‖ := by
      have : ‖(2:ℂ) • p‖ = 2 * ‖p‖ := by rw [norm_smul]; norm_num
      rw [← this, hpy]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have h6 := alt_norm N m
    linarith

/-! ### `V(δ)` -/

/-- `V(δ) = sup{‖u⁻¹‖_{J,1} : ‖u‖_{J,1} ≤ 1, min|Hu| ≥ δ}`, `‖u‖_{J,1} = ‖Ju‖₁`, `Hu(t) = Σu(n)cas(nt)`. -/
noncomputable def V (δ : ℝ) : ℝ≥0∞ :=
  sSup {x | ∃ u v : A1, ‖J u‖ ≤ 1 ∧ (∀ t : ℝ, δ ≤ ‖psi (t : ℂ) u‖) ∧ hs u v = E 0 ∧
    x = ENNReal.ofReal ‖J v‖}

theorem psi_ft (t : ℝ) (u : A1) : psi (t : ℂ) u = ft (-t) (J u) := by
  rw [psi_eq (by rw [aw_one1, Complex.ofReal_im, abs_zero])]
  show chi _ _ = chi _ _
  congr 1; unfold zt; congr 1; push_cast; ring

/-- Khi `|Hu| ≥ δ > 0` nghịch đảo `u⁻¹` tồn tại và duy nhất, nên `V(δ)` xác định đúng. -/
theorem inv_exists {δ : ℝ} (hδ : 0 < δ) (u : A1) (h : ∀ t : ℝ, δ ≤ ‖psi (t : ℂ) u‖) :
    ∃! v, hs u v = E 0 := by
  obtain ⟨v, hv⟩ := (invertible_iff u).2 fun t ht h0 => by
    rw [aw_one1] at ht
    have him : t.im = 0 := abs_eq_zero.1 (le_antisymm ht (abs_nonneg _))
    have := h t.re
    rw [show ((t.re : ℝ) : ℂ) = t from Complex.ext rfl (by simp [him]), h0, norm_zero] at this
    linarith
  exact ⟨v, hv, fun v' hv' => inv_unique hv' hv⟩

theorem hs_iff (u v : A1) : hs u v = E 0 ↔ J u * J v = 1 := by
  rw [← J_hs, ← J_one]; exact J.injective.eq_iff.symm

/-- [Định lý 5.4] `V(δ) < ∞` khi và chỉ khi `δ > 1/2`. -/
theorem vis_threshold (δ : ℝ) : V δ < ⊤ ↔ 1 / 2 < δ := by
  constructor
  · intro h
    by_contra hδ
    push Not at hδ
    obtain ⟨v, y, hv, hvt, hvy, hM⟩ := unbounded (V δ).toReal
    have hle : ENNReal.ofReal ‖y‖ ≤ V δ := by
      refine le_sSup ⟨J.symm v, J.symm y, ?_, fun t => ?_, ?_, ?_⟩
      · rw [LinearEquiv.apply_symm_apply]; exact hv
      · rw [psi_ft, LinearEquiv.apply_symm_apply]; exact hδ.trans (hvt _)
      · rw [hs_iff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; exact hvy
      · rw [LinearEquiv.apply_symm_apply]
    have := ENNReal.toReal_mono h.ne hle
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at this
    linarith
  · intro hδ
    obtain ⟨M, hM⟩ := bounded hδ
    refine lt_of_le_of_lt (sSup_le ?_) (ENNReal.ofReal_lt_top (r := M))
    rintro _ ⟨u, v, hu, hut, huv, rfl⟩
    refine ENNReal.ofReal_le_ofReal (hM (J u) (J v) hu (fun t => ?_) ((hs_iff u v).1 huv))
    have := hut (-t); rwa [psi_ft, neg_neg] at this

/-- Phần cuối của Mệnh đề 5.3, không dùng trích dẫn: `V(δ) = ∞` khi `δ ≤ 1/2`. -/
theorem V_infinite {δ : ℝ} (h : δ ≤ 1 / 2) : V δ = ⊤ := by
  by_contra hc
  exact absurd ((vis_threshold δ).1 (lt_top_iff_ne_top.2 hc)) (not_lt.2 h)

end S5Vis

#print axioms S5Vis.exists_char
#print axioms S5Vis.bounded
#print axioms S5Vis.unbounded
#print axioms S5Vis.inv_exists
#print axioms S5Vis.vis_threshold
#print axioms S5Vis.V_infinite
