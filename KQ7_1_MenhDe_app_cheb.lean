import KQ7_0b_BoTro_l2Z
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.ComputeDegree

/-!
# Mục 7: Mệnh đề app:cheb (phép lặp Richardson và đa thức Chebyshev)

Phần vô hướng của Mệnh đề app:cheb: sau khi dùng biểu diễn nhân tử (app:mult) và
tính liên thông của `𝕋` (phổ của `A` là đoạn `[μ, L]`), ta có `‖p(A)‖ = max_{[μ,L]} |p|`.
Tệp này chứng minh đầy đủ các khẳng định cực trị trên đoạn `[μ, L]`.
-/

open Polynomial Real Polynomial.Chebyshev Set

namespace S7S8Cheb

noncomputable section

/-! ## Phép lặp một bước (Richardson) -/

/-- Trên đoạn `[μ, L]`, `|1 - τ x|` bị chặn bởi giá trị lớn hơn ở hai đầu mút
(hàm lồi), nên hệ số co của phép lặp là `max (|1-τμ|) (|1-τL|)`. -/
theorem richardson_factor_endpoints (μ L τ x : ℝ) (hx : x ∈ Icc μ L) :
    |1 - τ * x| ≤ max |1 - τ * μ| |1 - τ * L| := by
  obtain ⟨h1, h2⟩ := hx
  have u1 := le_abs_self (1 - τ * μ); have u2 := neg_abs_le (1 - τ * μ)
  have u3 := le_abs_self (1 - τ * L); have u4 := neg_abs_le (1 - τ * L)
  have m1 := le_max_left |1 - τ * μ| |1 - τ * L|
  have m2 := le_max_right |1 - τ * μ| |1 - τ * L|
  rcases le_total 0 τ with hτ | hτ
  · have a1 : τ * μ ≤ τ * x := mul_le_mul_of_nonneg_left h1 hτ
    have a2 : τ * x ≤ τ * L := mul_le_mul_of_nonneg_left h2 hτ
    rw [abs_le]; constructor <;> linarith
  · have a1 : τ * x ≤ τ * μ := mul_le_mul_of_nonpos_left h1 hτ
    have a2 : τ * L ≤ τ * x := mul_le_mul_of_nonpos_left h2 hτ
    rw [abs_le]; constructor <;> linarith

/-- [Mệnh đề app:cheb, phần một bước] Nếu `0 < μ < L` thì với mọi bước `τ`,
hệ số co `max_{x∈[μ,L]} |1-τx|` không nhỏ hơn `(L-μ)/(L+μ)`, và giá trị này đạt tại
`τ = 2/(L+μ)`. -/
theorem richardson_optimal (μ L : ℝ) (hμ : 0 < μ) (hL : μ < L) :
    (∀ τ : ℝ, (L - μ) / (L + μ) ≤ max |1 - τ * μ| |1 - τ * L|) ∧
    (∀ x ∈ Icc μ L, |1 - 2 / (L + μ) * x| ≤ (L - μ) / (L + μ)) ∧
    max |1 - 2 / (L + μ) * μ| |1 - 2 / (L + μ) * L| = (L - μ) / (L + μ) := by
  have hS : 0 < L + μ := by linarith
  have e1 : 1 - 2 / (L + μ) * μ = (L - μ) / (L + μ) := by field_simp; ring
  have e2 : 1 - 2 / (L + μ) * L = -((L - μ) / (L + μ)) := by field_simp; ring
  have hpos : 0 ≤ (L - μ) / (L + μ) := div_nonneg (by linarith) hS.le
  have hmax : max |1 - 2 / (L + μ) * μ| |1 - 2 / (L + μ) * L| = (L - μ) / (L + μ) := by
    rw [e1, e2, abs_neg, abs_of_nonneg hpos, max_self]
  refine ⟨?_, ?_, hmax⟩
  · intro τ
    -- (L-μ)/(L+μ) ≤ ((1-τμ) - (1-τL)·(μ/L)) ... dùng tổ hợp lồi
    have key : (L - μ) = L * (1 - τ * μ) + μ * (τ * L - 1) := by ring
    have h1 := le_abs_self (1 - τ * μ)
    have h2 := neg_abs_le (1 - τ * L)
    have m1 := le_max_left |1 - τ * μ| |1 - τ * L|
    have m2 := le_max_right |1 - τ * μ| |1 - τ * L|
    rw [div_le_iff₀ hS]
    nlinarith
  · intro x hx
    have := richardson_factor_endpoints μ L (2 / (L + μ)) x hx
    rwa [hmax] at this

/-- [Mệnh đề app:cheb, trường hợp `μ = L`] Nếu `A = μ I` với `μ ≠ 0` thì nghiệm của
`A u = g` là `u = g/μ` (trong mọi không gian vectơ). -/
theorem degenerate_case {V : Type*} [AddCommGroup V] [Module ℝ V] (μ : ℝ) (hμ : μ ≠ 0)
    (u g : V) (h : μ • u = g) : u = μ⁻¹ • g := by
  rw [← h, smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-! ## Đa thức Chebyshev dịch chuyển -/

/-- Biến đổi afin `x ↦ (L+μ-2x)/(L-μ)` đưa `[μ,L]` về `[-1,1]`. -/
noncomputable def yAff (μ L x : ℝ) : ℝ := (L + μ - 2 * x) / (L - μ)

/-- `c = (L+μ)/(L-μ)`. -/
noncomputable def cC (μ L : ℝ) : ℝ := (L + μ) / (L - μ)

/-- `q = (√L-√μ)/(√L+√μ)`. -/
noncomputable def qC (μ L : ℝ) : ℝ := (√L - √μ) / (√L + √μ)

/-- `P_k(c)` với `P_k` là đa thức Chebyshev loại một (`P_k(cos t) = cos(kt)`). -/
noncomputable def Tc (μ L : ℝ) (k : ℕ) : ℝ := (T ℝ (k : ℤ)).eval (cC μ L)

/-- Đa thức cực tiểu `p_*(x) = P_k((L+μ-2x)/(L-μ)) / P_k(c)`. -/
noncomputable def pstar (μ L : ℝ) (k : ℕ) : ℝ[X] :=
  C (1 / Tc μ L k) * (T ℝ (k : ℤ)).comp (C ((L + μ) / (L - μ)) + C (-2 / (L - μ)) * X)

lemma pstar_eval (μ L : ℝ) (hL : μ < L) (k : ℕ) (x : ℝ) :
    (pstar μ L k).eval x = (T ℝ (k : ℤ)).eval (yAff μ L x) / Tc μ L k := by
  have hne : L - μ ≠ 0 := by linarith
  have : (L + μ) / (L - μ) + -2 / (L - μ) * x = yAff μ L x := by
    unfold yAff; field_simp; ring
  simp only [pstar, eval_mul, eval_C, eval_comp, eval_add, eval_X, this]
  ring

lemma pstar_natDegree (μ L : ℝ) (k : ℕ) : (pstar μ L k).natDegree ≤ k := by
  unfold pstar
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_comp_le.trans ?_
  have h1 : (C ((L + μ) / (L - μ)) + C (-2 / (L - μ)) * X).natDegree ≤ 1 := by
    compute_degree
  rw [natDegree_T]
  simp only [Int.natAbs_natCast]
  calc k * (C ((L + μ) / (L - μ)) + C (-2 / (L - μ)) * X).natDegree ≤ k * 1 :=
        Nat.mul_le_mul_left _ h1
    _ = k := by ring

/-- Dạng đóng: `P_k(c) = (q^k + q^{-k})/2` (vì `c = cosh(log q⁻¹)`). -/
lemma Tc_closed (μ L : ℝ) (hμ : 0 < μ) (hL : μ < L) (k : ℕ) :
    Tc μ L k = (qC μ L ^ k + (qC μ L)⁻¹ ^ k) / 2 ∧ 0 < qC μ L ∧ qC μ L < 1 := by
  have hA : 0 < √L := Real.sqrt_pos.mpr (by linarith)
  have hB : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hAB : √μ < √L := Real.sqrt_lt_sqrt hμ.le hL
  have sA : √L ^ 2 = L := Real.sq_sqrt (by linarith)
  have sB : √μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hq0 : 0 < qC μ L := by unfold qC; exact div_pos (by linarith) (by linarith)
  have hq1 : qC μ L < 1 := by unfold qC; rw [div_lt_one (by linarith)]; linarith
  refine ⟨?_, hq0, hq1⟩
  have hc : cC μ L = Real.cosh (Real.log (qC μ L)⁻¹) := by
    rw [Real.cosh_eq, Real.exp_log (inv_pos.mpr hq0), Real.exp_neg,
      Real.exp_log (inv_pos.mpr hq0), inv_inv]
    unfold cC qC
    have h1 : √L + √μ ≠ 0 := by linarith
    have h2 : √L - √μ ≠ 0 := by linarith
    have h3 : L - μ ≠ 0 := by linarith
    rw [inv_div]
    have key : (√L + √μ) / (√L - √μ) + (√L - √μ) / (√L + √μ) = 2 * (L + μ) / (L - μ) := by
      rw [div_add_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) h3]
      linear_combination (-4 * μ) * sA + (4 * L) * sB
    rw [key]; field_simp
  unfold Tc
  rw [hc, T_real_cosh, Real.cosh_eq]
  have e1 : Real.exp (((k : ℤ) : ℝ) * Real.log (qC μ L)⁻¹) = (qC μ L)⁻¹ ^ k := by
    rw [show (((k : ℤ) : ℝ)) = (k : ℝ) by push_cast; rfl, Real.exp_nat_mul,
      Real.exp_log (inv_pos.mpr hq0)]
  have e2 : Real.exp (-(((k : ℤ) : ℝ) * Real.log (qC μ L)⁻¹)) = qC μ L ^ k := by
    rw [Real.exp_neg, e1, inv_pow, inv_inv]
  rw [e1, e2]; ring

lemma Tc_ge_one (μ L : ℝ) (hμ : 0 < μ) (hL : μ < L) (k : ℕ) : 1 ≤ Tc μ L k := by
  obtain ⟨h, hq0, -⟩ := Tc_closed μ L hμ hL k
  rw [h]
  have hp : 0 < qC μ L ^ k := pow_pos hq0 k
  rw [inv_pow]
  have : qC μ L ^ k + (qC μ L ^ k)⁻¹ ≥ 2 := by
    have := sq_nonneg (qC μ L ^ k - 1)
    rw [ge_iff_le, ← sub_nonneg]
    have e : qC μ L ^ k + (qC μ L ^ k)⁻¹ - 2 = (qC μ L ^ k - 1) ^ 2 / qC μ L ^ k := by
      field_simp; ring
    rw [e]; positivity
  linarith

/-- Một hàm liên tục đổi dấu ngặt ở hai đầu mút có nghiệm trong khoảng mở. -/
lemma root_of_sign_change {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : f a * f b < 0) : ∃ ξ ∈ Ioo a b, f ξ = 0 := by
  have ha : f a ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
  have hb : f b ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
  have hc : ContinuousOn f (Icc a b) := hf.continuousOn
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · have hb' : 0 < f b := by
      by_contra hh; push Not at hh; nlinarith [mul_nonneg_of_nonpos_of_nonpos ha'.le hh]
    obtain ⟨ξ, hξ, h0⟩ := intermediate_value_Icc hab hc ⟨ha'.le, hb'.le⟩
    refine ⟨ξ, ⟨lt_of_le_of_ne hξ.1 ?_, lt_of_le_of_ne hξ.2 ?_⟩, h0⟩
    · rintro rfl; exact ha h0
    · rintro rfl; exact hb h0
  · have hb' : f b < 0 := by
      by_contra hh; push Not at hh; nlinarith [mul_nonneg ha'.le hh]
    obtain ⟨ξ, hξ, h0⟩ := intermediate_value_Icc' hab hc ⟨hb'.le, ha'.le⟩
    refine ⟨ξ, ⟨lt_of_le_of_ne hξ.1 ?_, lt_of_le_of_ne hξ.2 ?_⟩, h0⟩
    · rintro rfl; exact ha h0
    · rintro rfl; exact hb h0

/-- [Mệnh đề app:cheb] Cho `0 < μ < L`, `k ≥ 1`, `c = (L+μ)/(L-μ)`,
`q = (√L-√μ)/(√L+√μ)`, `P_k` đa thức Chebyshev loại một. Khi đó
`min_{deg p ≤ k, p(0)=1} max_{[μ,L]} |p| = 1/P_k(c) = 2q^k/(1+q^{2k})`, và `p_*` đạt cực tiểu.
(Phát biểu: `p_*` chấp nhận được và đạt giá trị `1/P_k(c)`; mọi đa thức thực chấp nhận
được có chuẩn sup trên `[μ,L]` không nhỏ hơn `1/P_k(c)`.) -/
theorem cheb_minimax (μ L : ℝ) (hμ : 0 < μ) (hL : μ < L) (k : ℕ) (hk : 1 ≤ k) :
    1 / Tc μ L k = 2 * qC μ L ^ k / (1 + qC μ L ^ (2 * k)) ∧
    (pstar μ L k).natDegree ≤ k ∧ (pstar μ L k).eval 0 = 1 ∧
    (∀ x ∈ Icc μ L, |(pstar μ L k).eval x| ≤ 1 / Tc μ L k) ∧
    |(pstar μ L k).eval μ| = 1 / Tc μ L k ∧
    (∀ p : ℝ[X], p.natDegree ≤ k → p.eval 0 = 1 →
      ∀ M : ℝ, (∀ x ∈ Icc μ L, |p.eval x| ≤ M) → 1 / Tc μ L k ≤ M) := by
  have hne : L - μ ≠ 0 := by linarith
  have hT1 := Tc_ge_one μ L hμ hL k
  have hTpos : 0 < Tc μ L k := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  -- giá trị tại μ
  have hmu : (pstar μ L k).eval μ = 1 / Tc μ L k := by
    rw [pstar_eval μ L hL]
    have : yAff μ L μ = 1 := by unfold yAff; field_simp; ring
    rw [this, T_eval_one]
  -- chặn trên [μ, L]
  have hbound : ∀ x ∈ Icc μ L, |(pstar μ L k).eval x| ≤ 1 / Tc μ L k := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    rw [pstar_eval μ L hL]
    have hy1 : -1 ≤ yAff μ L x := by
      unfold yAff; rw [le_div_iff₀ (by linarith)]; linarith
    have hy2 : yAff μ L x ≤ 1 := by
      unfold yAff; rw [div_le_iff₀ (by linarith)]; linarith
    rw [← Real.cos_arccos hy1 hy2, T_real_cos, abs_div, abs_of_pos hTpos]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) hTpos.le
  refine ⟨?_, pstar_natDegree μ L k, ?_, hbound, ?_, ?_⟩
  · obtain ⟨h, hq0, -⟩ := Tc_closed μ L hμ hL k
    rw [h, inv_pow]
    have hp : 0 < qC μ L ^ k := pow_pos hq0 k
    rw [pow_mul']
    field_simp
    ring
  · rw [pstar_eval μ L hL]
    have : yAff μ L 0 = cC μ L := by unfold yAff cC; ring_nf
    rw [this]; unfold Tc; exact div_self (ne_of_gt hTpos)
  · rw [hmu, abs_of_pos (by positivity)]
  · intro p hp hp0 M hM
    by_contra hcon
    push Not at hcon
    -- các điểm luân phiên
    set xj : ℕ → ℝ := fun j => ((L + μ) - (L - μ) * Real.cos (j * π / k)) / 2 with hxj
    have hxj_mem : ∀ j, xj j ∈ Icc μ L := by
      intro j
      have c1 := Real.neg_one_le_cos (j * π / k)
      have c2 := Real.cos_le_one (j * π / k)
      have hLm : 0 < L - μ := by linarith
      constructor
      · simp only [hxj]; nlinarith
      · simp only [hxj]; nlinarith
    have hy : ∀ j, yAff μ L (xj j) = Real.cos (j * π / k) := by
      intro j; simp only [hxj, yAff]; field_simp; ring
    have hval : ∀ j : ℕ, (pstar μ L k).eval (xj j) = (-1) ^ j / Tc μ L k := by
      intro j
      rw [pstar_eval μ L hL, hy, T_real_cos]
      have : (((k : ℤ) : ℝ)) * (j * π / k) = (j : ℝ) * π := by
        push_cast; field_simp
      rw [this, Real.cos_nat_mul_pi]
    set d := pstar μ L k - p with hd
    have hsign : ∀ j : ℕ, 0 < (-1) ^ j * d.eval (xj j) := by
      intro j
      have hb := hM (xj j) (hxj_mem j)
      have e : (-1 : ℝ) ^ j * d.eval (xj j) = 1 / Tc μ L k - (-1) ^ j * p.eval (xj j) := by
        rw [hd, eval_sub, hval, mul_sub]
        have : ((-1 : ℝ) ^ j) * ((-1) ^ j / Tc μ L k) = ((-1) ^ j * (-1) ^ j) / Tc μ L k := by
          ring
        rw [this, ← pow_add, ← two_mul, pow_mul]; norm_num
      rw [e]
      have : (-1 : ℝ) ^ j * p.eval (xj j) ≤ |p.eval (xj j)| := by
        calc (-1 : ℝ) ^ j * p.eval (xj j) ≤ |(-1 : ℝ) ^ j * p.eval (xj j)| := le_abs_self _
          _ = |p.eval (xj j)| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      linarith
    -- tính đơn điệu của các điểm
    have hmono : ∀ i j : ℕ, i ≤ j → j ≤ k → xj i ≤ xj j := by
      intro i j hij hjk
      have hc : Real.cos (j * π / k) ≤ Real.cos (i * π / k) := by
        apply Real.cos_le_cos_of_nonneg_of_le_pi
        · positivity
        · rw [div_le_iff₀ hkpos]
          have : (j : ℝ) ≤ k := by exact_mod_cast hjk
          nlinarith [Real.pi_pos]
        · apply div_le_div_of_nonneg_right _ hkpos.le
          have : (i : ℝ) ≤ j := by exact_mod_cast hij
          nlinarith [Real.pi_pos]
      simp only [hxj]
      have hLm : 0 < L - μ := by linarith
      nlinarith
    have hx0 : xj 0 = μ := by simp only [hxj]; simp
    have hroot : ∀ j : ℕ, j < k → ∃ ξ, ξ ∈ Ioo (xj j) (xj (j + 1)) ∧ d.eval ξ = 0 := by
      intro j hj
      have hcont : Continuous fun x => d.eval x := d.continuous
      have hle : xj j ≤ xj (j + 1) := hmono j (j + 1) (by omega) (by omega)
      have h1 := hsign j
      have h2 := hsign (j + 1)
      have hprod : d.eval (xj j) * d.eval (xj (j + 1)) < 0 := by
        rw [pow_succ] at h2
        have hs : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith [mul_pos h1 h2]
      obtain ⟨ξ, hξ, h0⟩ := root_of_sign_change hcont hle hprod
      exact ⟨ξ, hξ, h0⟩
    choose! ξ hξ using hroot
    have hξpos : ∀ j, j < k → 0 < ξ j := by
      intro j hj
      have := (hξ j hj).1.1
      have h0 := hmono 0 j (Nat.zero_le _) hj.le
      rw [hx0] at h0
      linarith
    have hinj : Set.InjOn ξ (Finset.range k : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with h | h
      · have a1 := (hξ i hi).1.2
        have a2 := (hξ j hj).1.1
        have a3 := hmono (i + 1) j (by omega) hj.le
        linarith
      · have a1 := (hξ j hj).1.2
        have a2 := (hξ i hi).1.1
        have a3 := hmono (j + 1) i (by omega) hi.le
        linarith
    set s : Finset ℝ := insert 0 ((Finset.range k).image ξ) with hs
    have h0notin : (0 : ℝ) ∉ (Finset.range k).image ξ := by
      intro h
      obtain ⟨j, hj, hj0⟩ := Finset.mem_image.mp h
      have := hξpos j (Finset.mem_range.mp hj)
      linarith
    have hcard : s.card = k + 1 := by
      rw [hs, Finset.card_insert_of_notMem h0notin, Finset.card_image_of_injOn hinj,
        Finset.card_range]
    have hevals : ∀ x ∈ s, d.eval x = 0 := by
      intro x hx
      rw [hs, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [hd, eval_sub, hp0]
        rw [pstar_eval μ L hL]
        have : yAff μ L 0 = cC μ L := by unfold yAff cC; ring_nf
        rw [this, show (T ℝ (k : ℤ)).eval (cC μ L) = Tc μ L k from rfl,
          div_self (ne_of_gt hTpos)]; ring
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact (hξ j (Finset.mem_range.mp hj)).2
    have hdeg : d.natDegree < s.card := by
      rw [hcard, hd]
      have := natDegree_sub_le (pstar μ L k) p
      have := pstar_natDegree μ L k
      omega
    have hd0 : d = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' d s hevals hdeg
    have hpeq : p = pstar μ L k := (sub_eq_zero.mp hd0).symm
    have := hM μ ⟨le_refl _, hL.le⟩
    rw [hpeq, hmu, abs_of_pos (by positivity)] at this
    linarith

end

end S7S8Cheb

#print axioms S7S8Cheb.richardson_optimal
#print axioms S7S8Cheb.degenerate_case
#print axioms S7S8Cheb.cheb_minimax

/-! # Mệnh đề 7.1 đầy đủ: phép lặp đa thức cho `A = I + T_f` trên `ℓ²(ℤ)`

`f ∈ ℓ¹(ℤ)` thực, `μ = min(1+m) > 0`, `L = max(1+m)`, `m = Hf`. -/

namespace Mh

open Polynomial MeasureTheory
open scoped InnerProductSpace

/-- `A = I + T_f`. -/
noncomputable def Aop (f : l1) : l2Z →L[ℂ] l2Z := 1 + Tf f

/-- `1 + m`. -/
noncomputable def sA (f : l1) (x : Tor) : ℝ := 1 + symR f x

theorem sA_cont (f : l1) : Continuous (sA f) := by unfold sA; fun_prop

theorem Aop_eq (f : l1) : Aop f = modZ.op (1 + sym f) := by rw [map_add, map_one]; rfl

theorem sA_coe {f : l1} (hf : ∀ n, (f n).im = 0) (x : Tor) : (1 + sym f) x = (sA f x : ℂ) := by
  rw [sym_real hf]; unfold sA
  show (1 : ℂ) + (symR f x : ℂ) = _
  push_cast; rfl

/-- `𝕋` liên thông nên `(1+m)(𝕋) = [μ, L]`. -/
theorem range_sA {f : l1} {μ L : ℝ} (hμ : IsLeast (Set.range (sA f)) μ)
    (hL : IsGreatest (Set.range (sA f)) L) : Set.range (sA f) = Set.Icc μ L := by
  refine Set.Subset.antisymm (fun y hy => ⟨hμ.2 hy, hL.2 hy⟩) ?_
  have hc : IsPreconnected (Set.range (sA f)) := by
    have e : Set.range (sA f) = Set.range (fun t : ℝ => sA f (t : Tor)) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
    rw [e]
    exact isPreconnected_range ((sA_cont f).comp (AddCircle.continuous_mk' _))
  exact hc.Icc_subset hμ.1 hL.1

theorem aeval_A (f : l1) (p : ℂ[X]) : aeval (Aop f) p = modZ.op (aeval (1 + sym f) p) := by
  rw [Aop_eq, aeval_algHom_apply]

/-- `‖p(A)‖ = max_{μ ≤ x ≤ L} |p(x)|`. -/
theorem norm_poly {f : l1} (hf : ∀ n, (f n).im = 0) {μ L : ℝ} (hμ : IsLeast (Set.range (sA f)) μ)
    (hL : IsGreatest (Set.range (sA f)) L) (p : ℂ[X]) :
    IsGreatest ((fun x : ℝ => ‖p.eval (x : ℂ)‖) '' Set.Icc μ L) ‖aeval (Aop f) p‖ := by
  have h := modZ.norm_op (aeval (1 + sym f) p)
  have e : ∀ x, (aeval (1 + sym f) p) x = p.eval ((sA f x : ℝ) : ℂ) := fun x => by
    have := aeval_algHom_apply (ContinuousMap.evalAlgHom ℂ ℂ x) (1 + sym f) p
    rw [show ContinuousMap.evalAlgHom ℂ ℂ x (1 + sym f) = (sA f x : ℂ) from sA_coe hf x,
      coe_aeval_eq_eval] at this
    exact this.symm
  rw [aeval_A, ← range_sA hμ hL, ← Set.range_comp]
  simp only [e] at h; exact h

/-- Phần thực của đa thức phức (theo từng hệ số). -/
noncomputable def reP (p : ℂ[X]) (k : ℕ) : ℝ[X] := ∑ i ∈ Finset.range (k + 1), monomial i (p.coeff i).re

theorem reP_eval {p : ℂ[X]} {k : ℕ} (hp : p.natDegree ≤ k) (x : ℝ) :
    (reP p k).eval x = (p.eval (x : ℂ)).re := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Complex.re_sum]; unfold reP
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

theorem reP_deg (p : ℂ[X]) (k : ℕ) : (reP p k).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

/-- [Mệnh đề 7.1, phần 0] `A` khả nghịch; nghiệm duy nhất của `Au = g` thỏa
`Hu = (Hg)/(1+m)`. -/
theorem A_solve {f : l1} (hf : ∀ n, (f n).im = 0) {μ : ℝ} (hμ : IsLeast (Set.range (sA f)) μ)
    (h0 : 0 < μ) (g : l2Z) :
    (∃! u, Aop f u = g) ∧ ∀ u, Aop f u = g → HZ u =ᵐ[mu] fun t => HZ g t / (sA f t : ℂ) := by
  have hp : ∀ x, 0 < sA f x := fun x => h0.trans_le (hμ.2 ⟨x, rfl⟩)
  let k : C(Tor, ℂ) := ⟨fun x => (((sA f x)⁻¹ : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((sA_cont f).inv₀ fun x => (hp x).ne')⟩
  have hk : k * (1 + sym f) = 1 := by
    ext x
    rw [ContinuousMap.mul_apply, sA_coe hf]
    show (((sA f x)⁻¹ : ℝ) : ℂ) * (sA f x : ℂ) = 1
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hp x).ne']; rfl
  have h1 : ∀ u, modZ.op k (Aop f u) = u := fun u => by
    rw [Aop_eq, ← SM.op_mul, hk, map_one]; rfl
  have h2 : ∀ u, Aop f (modZ.op k u) = u := fun u => by
    rw [Aop_eq, ← SM.op_mul, mul_comm (1 + sym f) k, hk, map_one]; rfl
  refine ⟨⟨modZ.op k g, h2 g, fun u hu => by rw [← h1 u, hu]⟩, fun u hu => ?_⟩
  have e : HZ u = Mop k (HZ g) := by
    rw [← h1 u, hu]; unfold modZ; rw [SM.pull_op, HZ.apply_symm_apply]; rfl
  rw [e]
  filter_upwards [Mop_coe k (HZ g)] with t ht
  rw [ht]
  show (((sA f t)⁻¹ : ℝ) : ℂ) * _ = _
  rw [Complex.ofReal_inv, div_eq_inv_mul]

/-- [Mệnh đề 7.1, phần 1] Nếu `μ = L` thì `u = g/μ`. -/
theorem cheb_deg {f : l1} (hf : ∀ n, (f n).im = 0) {μ : ℝ} (hμ : IsLeast (Set.range (sA f)) μ)
    (hL : IsGreatest (Set.range (sA f)) μ) (h0 : 0 < μ) (u g : l2Z) (h : Aop f u = g) :
    u = ((μ⁻¹ : ℝ) : ℂ) • g := by
  have e : 1 + sym f = algebraMap ℂ C(Tor, ℂ) (μ : ℂ) := by
    ext x
    rw [sA_coe hf, le_antisymm (hL.2 ⟨x, rfl⟩) (hμ.2 ⟨x, rfl⟩)]; rfl
  have h1 : Aop f u = (μ : ℂ) • u := by
    rw [Aop_eq, e, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; rfl
  rw [← h, h1, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h0.ne']; simp

/-- Sai số sau mỗi bước `u_{j+1} = u_j + τ(g - Au_j)` được nhân với `I - τA`. -/
theorem rich_step (f : l1) (τ : ℂ) (u g v : l2Z) (h : Aop f u = g) :
    (v + τ • (g - Aop f v)) - u = (1 - τ • Aop f) (v - u) := by
  rw [← h, ← map_sub]
  show _ = (v - u) - τ • Aop f (v - u)
  rw [map_sub, map_sub, smul_sub, smul_sub]; abel

/-- [Mệnh đề 7.1, phần 2] Hệ số co `‖I - τA‖` nhỏ nhất trên `τ > 0` bằng `(L-μ)/(L+μ)`,
đạt tại `τ = 2/(L+μ)` và chỉ tại đó. -/
theorem cheb_rich {f : l1} (hf : ∀ n, (f n).im = 0) {μ L : ℝ} (hμ : IsLeast (Set.range (sA f)) μ)
    (hL : IsGreatest (Set.range (sA f)) L) (h0 : 0 < μ) (hlt : μ < L) :
    ‖(1 : l2Z →L[ℂ] l2Z) - ((2 / (L + μ) : ℝ) : ℂ) • Aop f‖ = (L - μ) / (L + μ) ∧
    (∀ τ : ℝ, (L - μ) / (L + μ) ≤ ‖(1 : l2Z →L[ℂ] l2Z) - (τ : ℂ) • Aop f‖) ∧
    ∀ τ : ℝ, ‖(1 : l2Z →L[ℂ] l2Z) - (τ : ℂ) • Aop f‖ = (L - μ) / (L + μ) → τ = 2 / (L + μ) := by
  have key : ∀ τ : ℝ, IsGreatest ((fun x : ℝ => |1 - τ * x|) '' Set.Icc μ L)
      ‖(1 : l2Z →L[ℂ] l2Z) - (τ : ℂ) • Aop f‖ := fun τ => by
    have h := norm_poly hf hμ hL (1 - C (τ : ℂ) * X)
    have e1 : aeval (Aop f) (1 - C (τ : ℂ) * X) = 1 - (τ : ℂ) • Aop f := by
      rw [map_sub, map_one, map_mul, Polynomial.aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
    have e2 : ∀ x : ℝ, ‖(1 - C (τ : ℂ) * X : ℂ[X]).eval (x : ℂ)‖ = |1 - τ * x| := fun x => by
      rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, ← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast; rfl
    rw [e1] at h; simpa only [e2] using h
  have hS : 0 < L + μ := by linarith
  have a1 : ∀ τ : ℝ, |1 - τ * μ| ≤ ‖(1 : l2Z →L[ℂ] l2Z) - (τ : ℂ) • Aop f‖ := fun τ =>
    (key τ).2 ⟨μ, ⟨le_rfl, hlt.le⟩, rfl⟩
  have a2 : ∀ τ : ℝ, |1 - τ * L| ≤ ‖(1 : l2Z →L[ℂ] l2Z) - (τ : ℂ) • Aop f‖ := fun τ =>
    (key τ).2 ⟨L, ⟨hlt.le, le_rfl⟩, rfl⟩
  obtain ⟨r1, r2, r3⟩ := S7S8Cheb.richardson_optimal μ L h0 hlt
  have low : ∀ τ : ℝ, (L - μ) / (L + μ) ≤ ‖(1 : l2Z →L[ℂ] l2Z) - (τ : ℂ) • Aop f‖ := fun τ =>
    (r1 τ).trans (max_le (a1 τ) (a2 τ))
  refine ⟨le_antisymm ?_ (low _), low, fun τ h => ?_⟩
  · obtain ⟨x, hx, h⟩ := (key (2 / (L + μ))).1
    rw [← h]; exact r2 x hx
  · have b1 := (le_abs_self _).trans (a1 τ)
    have b2 := (neg_abs_le _).trans' (neg_le_neg (a2 τ))
    rw [h] at b1 b2
    have c1 : 1 - (L - μ) / (L + μ) = 2 / (L + μ) * μ := by field_simp; ring
    have c2 : 1 + (L - μ) / (L + μ) = 2 / (L + μ) * L := by field_simp; ring
    have hL0 : 0 < L := h0.trans hlt
    exact le_antisymm (le_of_mul_le_mul_right (by linarith) hL0) (le_of_mul_le_mul_right (by linarith) h0)

/-- [Mệnh đề 7.1, phần 3] (app:minpoly): với `k ≥ 1`, trên các đa thức hệ số phức bậc `≤ k` mà
`p(0) = 1`, giá trị nhỏ nhất của `‖p(A)‖` là `1/P_k(c) = 2q^k/(1+q^{2k})`, đạt tại `p_*`. -/
theorem cheb_min {f : l1} (hf : ∀ n, (f n).im = 0) {μ L : ℝ} (hμ : IsLeast (Set.range (sA f)) μ)
    (hL : IsGreatest (Set.range (sA f)) L) (h0 : 0 < μ) (hlt : μ < L) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {M | ∃ p : ℂ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧ ‖aeval (Aop f) p‖ = M}
      (1 / S7S8Cheb.Tc μ L k) ∧
    1 / S7S8Cheb.Tc μ L k = 2 * S7S8Cheb.qC μ L ^ k / (1 + S7S8Cheb.qC μ L ^ (2 * k)) ∧
    ‖aeval (Aop f) ((S7S8Cheb.pstar μ L k).map Complex.ofRealHom)‖ = 1 / S7S8Cheb.Tc μ L k := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := S7S8Cheb.cheb_minimax μ L h0 hlt k hk
  set P := (S7S8Cheb.pstar μ L k).map Complex.ofRealHom with hP
  have e : ∀ x : ℝ, P.eval (x : ℂ) = (((S7S8Cheb.pstar μ L k).eval x : ℝ) : ℂ) := fun x => by
    rw [hP]; exact eval_map_apply (f := Complex.ofRealHom) x
  have hle : ∀ p : ℂ[X], p.natDegree ≤ k → p.eval 0 = 1 →
      1 / S7S8Cheb.Tc μ L k ≤ ‖aeval (Aop f) p‖ := fun p h1 h2 => by
    refine c6 (reP p k) (reP_deg p k) ?_ _ fun x hx => ?_
    · rw [reP_eval h1, Complex.ofReal_zero, h2]; rfl
    · rw [reP_eval h1]
      exact (Complex.abs_re_le_norm _).trans ((norm_poly hf hμ hL p).2 ⟨x, hx, rfl⟩)
  have d1 : P.natDegree ≤ k := natDegree_map_le.trans c2
  have d2 : P.eval 0 = 1 := by
    have := e 0; rw [c3, Complex.ofReal_zero, Complex.ofReal_one] at this; exact this
  have hP1 : ‖aeval (Aop f) P‖ = 1 / S7S8Cheb.Tc μ L k := by
    refine le_antisymm ?_ (hle P d1 d2)
    obtain ⟨x, hx, h⟩ := (norm_poly hf hμ hL P).1
    rw [← h]
    show ‖P.eval (x : ℂ)‖ ≤ _
    rw [e, Complex.norm_real]; exact c4 x hx
  exact ⟨⟨⟨P, d1, d2, hP1⟩, by rintro _ ⟨p, h1, h2, rfl⟩; exact hle p h1 h2⟩, c1, hP1⟩

end Mh

#print axioms Mh.norm_poly
#print axioms Mh.A_solve
#print axioms Mh.cheb_deg
#print axioms Mh.rich_step
#print axioms Mh.cheb_rich
#print axioms Mh.cheb_min
