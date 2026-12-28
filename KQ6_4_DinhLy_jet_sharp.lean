import KQ6_3e_BoTro_gauge
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Định lý jet:sharp và chuẩn γ_E (jet:gauge)

Định lý đầy đủ là `AS.jet_sharp`, `AS.jet_sharp_one` ở cuối tệp; phần đầu là các bước:

* các đồng nhất `cas(t+π/2)=cas(-t)`, `cas(t+π)=-cas t`, `|cas| ≤ √2`;
* `‖v‖_∞ ≤ √2 Σ|c_r|` cho mọi biểu diễn trong (jet:gauge);
* công thức một điểm dưới dạng trừu tượng: `inf{Σ|c_r| : v=Σ c_r b_r, b_r ∈ S} = |v|/sup|S|`;
* đồng nhất nửa tổng/nửa hiệu dùng cho `D_ε` ở cận dưới;
* hệ số sóng tam giác: `(8a/π²) Σ 1/(2k+1)² = a`;
* tích thành tổng với tổng môđun hệ số bằng 1;  `|B_n|_m = (1+1/|n|)^m`.
-/

open Real Finset

namespace S6Sharp

/-- hàm `cas`. -/
noncomputable def cas (x : ℝ) : ℝ := Real.cos x + Real.sin x

/-- [jet:gauge] `cas(t+π/2) = cas(-t)`. -/
theorem cas_add_pi_div_two (t : ℝ) : cas (t + π / 2) = cas (-t) := by
  simp only [cas, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_neg, Real.sin_neg]
  ring

/-- [jet:gauge] `cas(t+π) = -cas t`. -/
theorem cas_add_pi (t : ℝ) : cas (t + π) = -cas t := by
  simp only [cas, Real.cos_add_pi, Real.sin_add_pi]; ring

/-- [jet:gauge] `|cas t| ≤ √2`. -/
theorem abs_cas_le (t : ℝ) : |cas t| ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have := Real.cos_sq_add_sin_sq t
  unfold cas; nlinarith [sq_nonneg (Real.cos t - Real.sin t)]

/-- [jet:gauge] `‖v‖_∞ ≤ √2 Σ|c_r|` với mọi biểu diễn `v = Σ_r c_r b_0(θ_r)`,
`b_0(θ)_ξ = cas(θ_ξ)`. -/
theorem sup_le_gauge {E : Type*} {R : ℕ} (c : Fin R → ℂ) (θ : Fin R → E → ℝ) (ξ : E) :
    ‖∑ r, c r * (cas (θ r ξ) : ℂ)‖ ≤ Real.sqrt 2 * ∑ r, ‖c r‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_cas_le _) (norm_nonneg _)

/-- tập chi phí của các biểu diễn một chiều `v = Σ_r c_r b_r`, `b_r ∈ S`. -/
def costs (S : Set ℝ) (v : ℂ) : Set ℝ :=
  {x | ∃ (R : ℕ) (c : Fin R → ℂ) (b : Fin R → ℝ), (∀ r, b r ∈ S) ∧
      v = ∑ r, c r * (b r : ℂ) ∧ x = ∑ r, ‖c r‖}

/-- [Định lý jet:sharp, trường hợp một điểm, dạng trừu tượng]
Nếu `S ⊂ ℝ` bị chặn và `σ = sup_{b∈S}|b| > 0` thì
`γ(v) = inf{Σ|c_r| : v = Σ c_r b_r, b_r ∈ S} = |v|/σ`. Với `S = {cas θ : θ ∈ K_E}` ta được
`γ_E(v) = |v| / sup |cas|`. -/
theorem gauge_one_point (S : Set ℝ) (hS : BddAbove ((fun b => |b|) '' S))
    (hne : S.Nonempty) (hσ : 0 < sSup ((fun b => |b|) '' S)) (v : ℂ) :
    sInf (costs S v) = ‖v‖ / sSup ((fun b => |b|) '' S) := by
  set σ := sSup ((fun b => |b|) '' S)
  have hbS : ∀ b ∈ S, |b| ≤ σ := fun b hb => le_csSup hS ⟨b, hb, rfl⟩
  obtain ⟨b0, hb0⟩ := hne
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · -- không rỗng: R = 1 nếu tồn tại b ≠ 0
    obtain ⟨_, ⟨b, hb, rfl⟩, hbpos⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨b0, hb0⟩) hσ
    have hb0' : (b : ℂ) ≠ 0 := by
      exact_mod_cast (abs_pos.mp hbpos)
    exact ⟨∑ _r : Fin 1, ‖v / b‖, 1, fun _ => v / b, fun _ => b, fun _ => hb,
      by simp [div_mul_cancel₀ _ hb0'], rfl⟩
  · rintro x ⟨R, c, b, hb, rfl, rfl⟩
    rw [div_le_iff₀ hσ]
    calc ‖∑ r, c r * (b r : ℂ)‖ ≤ ∑ r, ‖c r * (b r : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ r, ‖c r‖ * σ := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hbS _ (hb r)) (norm_nonneg _)
      _ = (∑ r, ‖c r‖) * σ := by rw [Finset.sum_mul]
  · intro x hx
    rcases eq_or_ne v 0 with hv | hv
    · refine ⟨0, ⟨0, Fin.elim0, Fin.elim0, fun r => r.elim0, by simp [hv], by simp⟩, ?_⟩
      rw [hv, norm_zero, zero_div] at hx; exact hx
    · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
      have hlt : ‖v‖ / x < σ := by
        rw [div_lt_iff₀ hx0]; rw [div_lt_iff₀ hσ] at hx; linarith
      obtain ⟨_, ⟨b, hb, rfl⟩, hbig⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨b0, hb0⟩) hlt
      have hbpos : 0 < |b| := lt_of_le_of_lt (by positivity) hbig
      have hb0' : (b : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mp hbpos)
      refine ⟨‖v / b‖, ⟨1, fun _ => v / b, fun _ => b, fun _ => hb,
        by simp [div_mul_cancel₀ _ hb0'], by simp⟩, ?_⟩
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_iff₀ hbpos]
      rw [div_lt_iff₀ hx0] at hbig; linarith

/-- [Định lý jet:sharp, cận dưới, q chẵn] `(cas(x+y)+cas(x-y))/2 = cas(x)·cos(y)`. -/
theorem half_sum (x y : ℝ) : (cas (x + y) + cas (x - y)) / 2 = cas x * Real.cos y := by
  simp only [cas, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring

/-- [Định lý jet:sharp, cận dưới, q lẻ] `(cas(x+y)-cas(x-y))/2 = cas(x+π/2)·sin(y)`. -/
theorem half_diff (x y : ℝ) :
    (cas (x + y) - cas (x - y)) / 2 = cas (x + π / 2) * Real.sin y := by
  simp only [cas, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_pi_div_two,
    Real.sin_pi_div_two]; ring

/-- [Định lý jet:sharp, (jet:triangle)] `Σ_{k≥0} 1/(2k+1)² = π²/8`. -/
theorem odd_squares : HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 8) := by
  have h : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 24) := by
    have := h.mul_left (1 / 4)
    have e : (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) = fun k : ℕ => 1 / 4 * (1 / (k : ℝ) ^ 2) := by
      funext k; push_cast; rw [mul_pow]; rw [one_div, mul_inv]; norm_num
    rw [e, show π ^ 2 / 24 = 1 / 4 * (π ^ 2 / 6) by ring]; exact this
  have hsum : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    h.summable.comp_injective (i := fun k : ℕ => 2 * k + 1)
      (fun a b hab => by have : 2 * a + 1 = 2 * b + 1 := hab; omega)
  have htot := HasSum.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) he hsum.hasSum
  have := htot.unique h
  have hval : ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 8 := by linarith
  rw [← hval]; exact hsum.hasSum

/-- [Định lý jet:sharp, (jet:triangle)] tổng môđun các hệ số của chuỗi sóng tam giác
`(8a/π²) Σ (-1)^k/(2k+1)² sin((2k+1)πx/(2a))` bằng `a`. -/
theorem triangle_coeff_sum (a : ℝ) :
    HasSum (fun k : ℕ => 8 * a / π ^ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2)) a := by
  have := odd_squares.mul_left (8 * a / π ^ 2)
  convert this using 1
  have := Real.pi_pos.ne'
  field_simp

/-- [Định lý jet:sharp, (jet:triangle)] tích thành tổng: mỗi tích hai hàm lượng giác là tổ hợp
của hai hàm lượng giác với tổng môđun hệ số `1/2 + 1/2 = 1`. -/
theorem prod_to_sum (A B : ℝ) :
    Real.cos A * Real.cos B = 1 / 2 * Real.cos (A - B) + 1 / 2 * Real.cos (A + B) ∧
    Real.sin A * Real.sin B = 1 / 2 * Real.cos (A - B) + (-1 / 2) * Real.cos (A + B) ∧
    Real.sin A * Real.cos B = 1 / 2 * Real.sin (A + B) + 1 / 2 * Real.sin (A - B) ∧
    |(1:ℝ) / 2| + |(-1:ℝ) / 2| = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.cos_sub, Real.cos_add]; ring
  · rw [Real.cos_sub, Real.cos_add]; ring
  · rw [Real.sin_sub, Real.sin_add]; ring
  · norm_num [abs_of_pos, abs_of_neg]

/-- [(jet:cost)] `|B_n|_m = (1+|n|)^m · |n|^{-m} = (1+1/|n|)^m` với `B_n = n^{-m} cas(n t)`. -/
theorem Bn_norm (n : ℝ) (hn : n ≠ 0) (m : ℕ) :
    (1 + |n|) ^ m * (|n| ^ m)⁻¹ = (1 + 1 / |n|) ^ m := by
  have : 0 < |n| := abs_pos.mpr hn
  rw [← inv_pow, ← mul_pow]; congr 1; field_simp; try ring

end S6Sharp

#print axioms S6Sharp.cas_add_pi_div_two
#print axioms S6Sharp.cas_add_pi
#print axioms S6Sharp.abs_cas_le
#print axioms S6Sharp.sup_le_gauge
#print axioms S6Sharp.gauge_one_point
#print axioms S6Sharp.half_sum
#print axioms S6Sharp.half_diff
#print axioms S6Sharp.odd_squares
#print axioms S6Sharp.triangle_coeff_sum
#print axioms S6Sharp.prod_to_sum
#print axioms S6Sharp.Bn_norm

/-!
# Định lý 6.4 đầy đủ

`AS.jet_sharp`: khi `s = m` nguyên, `q = κ - m`, `lim d_ε/ε^q = γ_E(v)/(2^q q!)`.
Cận trên dùng `upper_core` với `x^κ/κ! ∈ (2^q q!)⁻¹ B`, suy từ chuỗi sóng tam giác trên đúng
`[-1/2,1/2]` (tổng hệ số `1/2`), lũy thừa `q` lần rồi tích phân `m` lần. Cận dưới theo `D_ε`.
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology ComplexConjugate

/-! ### `x^q` là giới hạn đều của tổng `Σ a_j P_q(l_j x)` với `Σ|a_j| ≤ 2^{-q}` -/

def TA (q : ℕ) (r : ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ (ι : Type) (_ : Fintype ι) (a l : ι → ℝ), ∑ j, |a j| ≤ r ∧
    ∀ x : ℝ, |x| ≤ 1 / 2 → |∑ j, a j * Pk q (l j * x) - V x| ≤ η

theorem Pk_le (q : ℕ) (u : ℝ) : |Pk q u| ≤ 1 := by
  unfold Pk; split_ifs; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]

theorem Pk_mul (q : ℕ) (A B : ℝ) : Pk q A * Pk 1 B =
    (-1) ^ q / 2 * Pk (q + 1) (A + B) + (-((-1) ^ q / 2)) * Pk (q + 1) (A - B) := by
  have h1 : Pk 1 B = Real.sin B := if_neg (by decide)
  rw [h1]
  by_cases h : Even q
  · have h2 : ¬ Even (q + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
    simp only [Pk, if_pos h, if_neg h2, h.neg_one_pow, Real.sin_add, Real.sin_sub]; ring
  · have h2 : Even (q + 1) := by rw [Nat.even_add_one]; exact h
    simp only [Pk, if_neg h, if_pos h2, (Nat.not_even_iff_odd.1 h).neg_one_pow, Real.cos_add,
      Real.cos_sub]; ring

theorem TA.mul {q : ℕ} {r r1 : ℝ} {V W : ℝ → ℝ} (h : TA q r V) (h1 : TA 1 r1 W) (hr : 0 ≤ r)
    (hr1 : r1 ≤ 1) (hV : ∀ x, |x| ≤ 1 / 2 → |V x| ≤ 1) : TA (q + 1) (r * r1) (fun x => V x * W x) := by
  intro η hη
  obtain ⟨ι, _, a, l, ha, hx⟩ := h (η / 2) (half_pos hη)
  obtain ⟨ι', _, a', l', ha', hx'⟩ := h1 (η / 2) (half_pos hη)
  have h2 : ∀ y : Bool, |(if y then (-1:ℝ) ^ q / 2 else -((-1) ^ q / 2))| = 1 / 2 := by
    intro y; cases y <;> simp [abs_div, abs_neg]
  refine ⟨ι × ι' × Bool, inferInstance, fun i => a i.1 * a' i.2.1 *
    (if i.2.2 then (-1) ^ q / 2 else -((-1) ^ q / 2)),
    fun i => if i.2.2 then l i.1 + l' i.2.1 else l i.1 - l' i.2.1, ?_, fun x hxx => ?_⟩
  · have e : ∑ i : ι × ι' × Bool, |a i.1 * a' i.2.1 *
        (if i.2.2 then (-1:ℝ) ^ q / 2 else -((-1) ^ q / 2))| = (∑ i, |a i|) * ∑ j, |a' j| := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      have h3 := h2 true
      have h4 := h2 false
      simp only [abs_mul] at h3 h4 ⊢
      rw [h3, h4]; ring
    rw [e]
    exact mul_le_mul ha ha' (Finset.sum_nonneg fun _ _ => abs_nonneg _) hr
  · have e : ∑ i : ι × ι' × Bool, a i.1 * a' i.2.1 * (if i.2.2 then (-1:ℝ) ^ q / 2 else -((-1) ^ q / 2)) *
        Pk (q + 1) ((if i.2.2 then l i.1 + l' i.2.1 else l i.1 - l' i.2.1) * x) =
        (∑ i, a i * Pk q (l i * x)) * ∑ j, a' j * Pk 1 (l' j * x) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false]
      rw [add_mul, sub_mul]
      linear_combination -(a i * a' j) * Pk_mul q (l i * x) (l' j * x)
    rw [e]
    have b1 : |∑ j, a' j * Pk 1 (l' j * x)| ≤ 1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) (ha'.trans hr1))
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Pk_le _ _)
    set A := ∑ i, a i * Pk q (l i * x)
    set B := ∑ j, a' j * Pk 1 (l' j * x)
    have e2 : A * B - V x * W x = (A - V x) * B + V x * (B - W x) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have c1 := mul_le_mul (hx x hxx) b1 (abs_nonneg _) (half_pos hη).le
    have c2 := mul_le_mul (hV x hxx) (hx' x hxx) (abs_nonneg _) zero_le_one
    linarith

/-- Sóng tam giác. -/
theorem TA_id : TA 1 (1 / 2) (fun x => x) := by
  have hpi := Real.pi_pos
  have h2pi : (0:ℝ) < Real.pi ^ 2 := by positivity
  let a : ℕ → ℝ := fun k => 4 / Real.pi ^ 2 * (Real.sin ((2 * k + 1) * (Real.pi / 2)) / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
  let b : ℕ → ℝ := fun k => 4 / Real.pi ^ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
  have hb0 : ∀ k, 0 ≤ b k := fun k => by positivity
  have hb : HasSum b (1 / 2) := by
    have := S6Sharp.odd_squares.mul_left (4 / Real.pi ^ 2)
    rwa [show 4 / Real.pi ^ 2 * (Real.pi ^ 2 / 8) = 1 / 2 by field_simp; norm_num] at this
  have hab : ∀ k, |a k| ≤ b k := fun k => by
    simp only [a, b]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 / Real.pi ^ 2), abs_div,
      abs_of_pos (by positivity : (0:ℝ) < ((2 * k + 1 : ℕ) : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)) (by positivity)
  have hB : ∀ y ∈ Set.Icc (0:ℝ) 1, HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * y))
      (Real.pi ^ 2 * (y ^ 2 - y + 1 / 6)) := by
    intro y hy
    have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hy
    have e : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval y = y ^ 2 - y + 1 / 6 := by
      rw [mul_one, Polynomial.bernoulli]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.map_add, Polynomial.map_monomial,
        Polynomial.eval_add, Polynomial.eval_monomial, zero_add, Polynomial.map_zero, Polynomial.eval_zero]
      rw [_root_.bernoulli_one, _root_.bernoulli_zero, bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
      norm_num
      ring
    rw [e] at h
    simp only [mul_one] at h
    convert h using 1
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]]; ring
  have hx : ∀ x, |x| ≤ 1 / 2 → HasSum (fun k : ℕ => a k * Pk 1 ((2 * k + 1) * Real.pi * x)) x := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    have h1 := hB (1 / 4 - x / 2) ⟨by linarith, by linarith⟩
    have h2 := (hB (1 / 2 - x) ⟨by linarith, by linarith⟩).mul_left (1 / 4)
    let f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * (1 / 4 - x / 2))
    have h3 : HasSum (fun k : ℕ => f (2 * k)) (1 / 4 * (Real.pi ^ 2 * ((1 / 2 - x) ^ 2 - (1 / 2 - x) + 1 / 6))) := by
      convert h2 using 1
      funext k
      simp only [f]
      rw [show 2 * Real.pi * ((2 * k : ℕ) : ℝ) * (1 / 4 - x / 2) = 2 * Real.pi * k * (1 / 2 - x) by
        push_cast; ring]
      push_cast; rw [mul_pow]; rw [one_div, mul_inv]; ring
    have h4 : Summable fun k : ℕ => f (2 * k + 1) :=
      h1.summable.comp_injective (i := fun k : ℕ => 2 * k + 1) fun a b hab => by
        have : 2 * a + 1 = 2 * b + 1 := hab
        omega
    have h5 := (HasSum.even_add_odd (f := f) h3 h4.hasSum).unique h1
    have h6 : HasSum (fun k : ℕ => f (2 * k + 1)) (Real.pi ^ 2 * (x / 4)) := by
      have : ∑' k : ℕ, f (2 * k + 1) = Real.pi ^ 2 * (x / 4) := by linarith
      rw [← this]; exact h4.hasSum
    have h7 := h6.mul_left (4 / Real.pi ^ 2)
    rw [show 4 / Real.pi ^ 2 * (Real.pi ^ 2 * (x / 4)) = x by field_simp] at h7
    convert h7 using 1
    funext k
    have hP : Pk 1 ((2 * k + 1) * Real.pi * x) = Real.sin ((2 * k + 1) * Real.pi * x) := if_neg (by decide)
    have hc : Real.cos ((2 * k + 1) * (Real.pi / 2)) = 0 := by
      rw [Real.cos_eq_zero_iff]; exact ⟨k, by push_cast; ring⟩
    simp only [a, f, hP]
    rw [show 2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * (1 / 4 - x / 2) =
      (2 * k + 1) * (Real.pi / 2) - (2 * k + 1) * Real.pi * x by push_cast; ring, Real.cos_sub, hc]
    ring
  intro η hη
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hb η hη)
  have hN2 := hN N le_rfl
  refine ⟨{k // k ∈ N}, inferInstance, fun k => a k, fun k => (2 * (k:ℕ) + 1) * Real.pi, ?_, fun x hxx => ?_⟩
  · rw [Finset.sum_coe_sort N fun k => |a k|]
    exact (Finset.sum_le_sum fun k _ => hab k).trans (sum_le_hasSum N (fun k _ => hb0 k) hb)
  · have h1 := hx x hxx
    rw [Finset.sum_coe_sort N fun k => a k * Pk 1 ((2 * (k:ℕ) + 1) * Real.pi * x)]
    have h2 : ‖∑' k : ((N : Set ℕ)ᶜ : Set ℕ), a k * Pk 1 ((2 * (k:ℕ) + 1) * Real.pi * x)‖ ≤
        ∑' k : ((N : Set ℕ)ᶜ : Set ℕ), b k :=
      tsum_of_norm_bounded (hb.summable.subtype _).hasSum fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Pk_le _ _)).trans (hab k)
    have h3 := h1.summable.sum_add_tsum_compl (s := N)
    have h4 := hb.summable.sum_add_tsum_compl (s := N)
    rw [h1.tsum_eq] at h3
    rw [hb.tsum_eq] at h4
    rw [Real.dist_eq, abs_sub_comm] at hN2
    have h5 := (le_abs_self _).trans hN2.le
    rw [show ∑ k ∈ N, a k * Pk 1 ((2 * (k:ℕ) + 1) * Real.pi * x) - x =
      -∑' k : ((N : Set ℕ)ᶜ : Set ℕ), a k * Pk 1 ((2 * (k:ℕ) + 1) * Real.pi * x) by linarith, abs_neg]
    rw [Real.norm_eq_abs] at h2
    linarith

theorem TA_pow (q : ℕ) : TA q ((1 / 2) ^ q) (fun x => x ^ q) := by
  induction q with
  | zero =>
    intro η hη
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, by simp, fun x _ => ?_⟩
    have : Pk 0 (0 * x) = 1 := by unfold Pk; simp
    simp only [this]; simpa using hη.le
  | succ q ih =>
    have := ih.mul TA_id (by positivity) (by norm_num) fun x hx => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
    rw [pow_succ]
    simpa only [pow_succ] using this

/-- Có thể lấy mọi tần số dương. -/
theorem TA.pos {q : ℕ} {r : ℝ} {V : ℝ → ℝ} (h : TA q r V) (hr : 0 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ (ι : Type) (_ : Fintype ι) (a l : ι → ℝ), (∀ j, 0 < l j) ∧ ∑ j, |a j| ≤ r ∧
      ∀ x : ℝ, |x| ≤ 1 / 2 → |∑ j, a j * Pk q (l j * x) - V x| ≤ η := by
  obtain ⟨ι, _, a, l, ha, hx⟩ := h (η / 2) (half_pos hη)
  set θ := η / (r + 1)
  have hθ : 0 < θ := by positivity
  let sg : ι → ℝ := fun j => if l j < 0 then (-1) ^ q else 1
  have hsg : ∀ j, |sg j| = 1 := fun j => by simp only [sg]; split_ifs <;> simp
  let l' : ι → ℝ := fun j => if l j = 0 then θ else |l j|
  have hneg : ∀ w, Pk q (-w) = (-1) ^ q * Pk q w := fun w => by
    by_cases h : Even q
    · simp only [Pk, if_pos h, h.neg_one_pow, Real.cos_neg, one_mul]
    · simp only [Pk, if_neg h, (Nat.not_even_iff_odd.1 h).neg_one_pow, Real.sin_neg]; ring
  have hlip : ∀ w, |Pk q w - Pk q 0| ≤ |w| := fun w => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := Pk q) (C := 1) (s := Set.univ) (x := 0) (y := w)
      (fun x _ => (Pk_deriv q x).differentiableAt)
      (fun x _ => by rw [(Pk_deriv q x).deriv]; exact Pk_le _ _) convex_univ (Set.mem_univ _) (Set.mem_univ _)
    simpa using this
  refine ⟨ι, inferInstance, fun j => a j * sg j, l', fun j => ?_, ?_, fun x hxx => ?_⟩
  · simp only [l']; split_ifs with h0
    · exact hθ
    · exact abs_pos.2 h0
  · simpa only [abs_mul, hsg, mul_one] using ha
  · have hd : ∀ j, |a j * sg j * Pk q (l' j * x) - a j * Pk q (l j * x)| ≤ |a j| * (θ / 2) := by
      intro j
      rw [mul_assoc, ← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases h0 : l j = 0
      · have h1 : sg j = 1 := by simp [sg, h0]
        have h2 : l' j = θ := by simp [l', h0]
        rw [h1, h2, h0, one_mul, zero_mul]
        refine (hlip _).trans ?_
        rw [abs_mul, abs_of_pos hθ]; nlinarith
      · have h2 : l' j = |l j| := if_neg h0
        have : sg j * Pk q (l' j * x) = Pk q (l j * x) := by
          rw [h2]; simp only [sg]
          split_ifs with h3
          · rw [abs_of_neg h3, ← hneg]; congr 1; ring
          · rw [abs_of_nonneg (not_lt.1 h3), one_mul]
        rw [this, sub_self, abs_zero]; positivity
    have h1 : |∑ j, a j * sg j * Pk q (l' j * x) - ∑ j, a j * Pk q (l j * x)| ≤ η / 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hd j).trans ?_)
      rw [← Finset.sum_mul]
      calc _ ≤ (r + 1) * (θ / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 2 := by simp only [θ]; field_simp
    have h2 := hx x hxx
    have := abs_add_le (∑ j, a j * sg j * Pk q (l' j * x) - ∑ j, a j * Pk q (l j * x))
      (∑ j, a j * Pk q (l j * x) - V x)
    rw [sub_add_sub_cancel] at this
    linarith

/-! ### Tích phân `m` lần -/

theorem descend {T : ℝ → ℂ} (hT : ContDiff ℝ (⊤ : ℕ∞) T) {m : ℕ} {b δ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hδ : 0 ≤ δ) (h0 : ∀ i < m, iteratedDeriv i T 0 = 0)
    (hm : ∀ x, |x| ≤ b → ‖iteratedDeriv m T x‖ ≤ δ) : ∀ x, |x| ≤ b → ‖T x‖ ≤ δ := by
  have key : ∀ d i, i + d = m → ∀ x, |x| ≤ b → ‖iteratedDeriv i T x‖ ≤ δ := by
    intro d
    induction d with
    | zero => intro i hi; rw [show i = m by omega]; exact hm
    | succ d ih =>
      intro i hi x hx
      have := (convex_Icc (-b) b).norm_image_sub_le_of_norm_deriv_le (C := δ)
        (fun y _ => (contDiff_infty_iff_deriv.1 (smi hT i)).1 y)
        (fun y hy => by rw [← iteratedDeriv_succ]; exact ih (i + 1) (by omega) y (abs_le.2 hy))
        (show (0:ℝ) ∈ Set.Icc (-b) b from ⟨by linarith, hb0⟩) (abs_le.1 hx)
      rw [h0 i (by omega), sub_zero, sub_zero, Real.norm_eq_abs] at this
      exact this.trans (mul_le_of_le_one_right hδ (hx.trans hb1))
  intro x hx
  have := key m 0 (by omega) x hx
  rwa [iteratedDeriv_zero] at this

theorem pk_iter (m q : ℕ) (x : ℝ) : iteratedDeriv m (pk (m + q)) x = pk q x := by
  induction m with
  | zero => rw [iteratedDeriv_zero, zero_add]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have : deriv (pk (m + 1 + q)) = pk (m + q) := by
      funext y
      have h1 : HasDerivAt (fun x : ℝ => x ^ (m + q + 1) / ((m + q + 1).factorial : ℝ))
          (y ^ (m + q) / ((m + q).factorial : ℝ)) y := by
        have h2 := (hasDerivAt_pow (m + q + 1) y).div_const ((m + q + 1).factorial : ℝ)
        convert h2 using 1
        rw [Nat.factorial_succ]; push_cast
        have : ((m + q).factorial : ℝ) ≠ 0 := by positivity
        have : ((m:ℝ) + q + 1) ≠ 0 := by positivity
        field_simp
      have h3 : pk (m + 1 + q) = fun x : ℝ => ((x ^ (m + q + 1) / ((m + q + 1).factorial : ℝ) : ℝ) : ℂ) := by
        rw [show m + 1 + q = m + q + 1 by ring]; rfl
      rw [h3]; exact h1.ofReal_comp.deriv
    rw [this, ih]

/-- `x^κ/κ! ∈ (2^q q!)⁻¹ B` khi `s = m`. -/
theorem InB_int (m q : ℕ) : InB (m:ℝ) (m + q) (1 / (2 ^ q * (q.factorial : ℝ))) (pk (m + q)) := by
  intro η hη
  set κ := m + q
  obtain ⟨ι, _, a, l, hl, ha, hx⟩ := (TA_pow q).pos (by positivity) hη
  have hν : ⌈(m:ℝ)⌉₊ = m := Nat.ceil_natCast m
  have hf : (1:ℝ) ≤ q.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 q.factorial_ne_zero
  have hf0 : (0:ℝ) < q.factorial := by linarith
  let U : ℂ := it κ / (Complex.I ^ m * it q)
  have hU : ‖U‖ = 1 := by
    simp only [U]; rw [norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, it_norm, it_norm]; norm_num
  let c : ι → ℂ := fun j => ((a j / (q.factorial : ℝ) : ℝ) : ℂ) * U
  have hlm : ∀ j, ((l j ^ (-(m:ℝ)) : ℝ) : ℂ) * (l j : ℂ) ^ m = 1 := fun j => by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast (l j) m, ← Real.rpow_add (hl j),
      neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
  let T : ℝ → ℂ := fun x => ∑ j, (c j * ((l j ^ (-(m:ℝ)) : ℝ) : ℂ)) * gp κ m (l j * x) - it κ * pk κ x
  have hS : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => ∑ j, (c j * ((l j ^ (-(m:ℝ)) : ℝ) : ℂ)) * gp κ m (l j * x) :=
    ContDiff.sum fun j _ => contDiff_const.mul (gp_smooth κ m _)
  have hTs : ContDiff ℝ (⊤ : ℕ∞) T := hS.sub (contDiff_const.mul (pk_smooth κ))
  have hTi : ∀ (i : ℕ) (x : ℝ), iteratedDeriv i T x = ∑ j, (c j * ((l j ^ (-(m:ℝ)) : ℝ) : ℂ)) *
      iteratedDeriv i (fun x : ℝ => gp κ m (l j * x)) x - it κ * iteratedDeriv i (pk κ) x := by
    intro i x
    show iteratedDeriv i (fun x => ∑ j, (c j * ((l j ^ (-(m:ℝ)) : ℝ) : ℂ)) * gp κ m (l j * x) -
      it κ * pk κ x) x = _
    rw [iteratedDeriv_fun_sub (smn hS i).contDiffAt
      (smn (contDiff_const.mul (pk_smooth κ)) i).contDiffAt,
      iteratedDeriv_fun_sum fun j _ => (smn (contDiff_const.mul (gp_smooth κ m _)) i).contDiffAt,
      iteratedDeriv_const_mul_field]
    congr 1
    exact Finset.sum_congr rfl fun j _ => iteratedDeriv_const_mul_field _ _
  have hσ : ((-1:ℂ) ^ κ) * (-1) ^ m = (-1) ^ q := by
    rw [← pow_add, show κ + m = 2 * m + q by simp only [κ]; ring, pow_add, pow_mul]; simp
  have hgm : ∀ j x, iteratedDeriv m (fun x : ℝ => gp κ m (l j * x)) x =
      (l j : ℂ) ^ m * Complex.I ^ m * (it q * (Pk q (l j * x) : ℂ)) := by
    intro j x
    have h1 := it_rem q 0 (l j * x)
    rw [Finset.sum_range_zero, sub_zero] at h1
    rw [gp_iter, Nat.sub_self, h1]
    unfold gp
    rw [show ((-l j : ℝ) : ℂ) = (-1) * (l j : ℂ) by push_cast; ring, mul_pow (-1:ℂ), neg_mul (l j) x]
    linear_combination ((l j : ℂ) ^ m * Complex.I ^ m * gr 0 (-(l j * x)) / 2) * hσ
  have hT0 : ∀ i < m, iteratedDeriv i T 0 = 0 := by
    intro i hi
    rw [hTi, pk_zero (show i < κ by simp only [κ]; omega), mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [gp_iter, mul_zero, mul_zero, gr_at_zero (Nat.sub_pos_of_lt hi)]; ring
  have hTm : ∀ x, |x| ≤ 1 / 2 → ‖iteratedDeriv m T x‖ ≤ η := by
    intro x hxx
    have e : iteratedDeriv m T x = it κ * (((∑ j, a j * Pk q (l j * x) - x ^ q) / (q.factorial : ℝ) : ℝ) : ℂ) := by
      rw [hTi, pk_iter, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sum, sub_div, mul_sub,
        Finset.sum_div, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hgm]
        have h2 : U * (Complex.I ^ m * it q) = it κ :=
          div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (it_ne q))
        simp only [c]
        push_cast
        have h3 := hlm j
        push_cast at h3
        linear_combination (a j / (q.factorial : ℂ) * U * Complex.I ^ m * it q * (Pk q (l j * x) : ℂ)) * h3 +
          (a j / (q.factorial : ℂ) * (Pk q (l j * x) : ℂ)) * h2
      · unfold pk; push_cast; ring
    rw [e, norm_mul, it_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hf0]
    exact (div_le_self (abs_nonneg _) hf).trans (hx x hxx)
  have hfin := descend hTs (by norm_num) (by norm_num) hη.le hT0 hTm
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, c ∘ e, l ∘ e, fun j => hl _, ?_, fun x hxx => ?_⟩
  · rw [show ∑ j, ‖(c ∘ e) j‖ = ∑ j, ‖c j‖ from e.sum_comp fun j => ‖c j‖]
    have : ∀ j, ‖c j‖ = |a j| / (q.factorial : ℝ) := fun j => by
      simp only [c]; rw [norm_mul, hU, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hf0]
    simp only [this]
    rw [← Finset.sum_div, div_le_iff₀ hf0]
    refine ha.trans (le_of_eq ?_)
    rw [one_div, inv_pow]; field_simp
  · rw [show ∑ j, (c ∘ e) j * (Kf (m:ℝ) κ ((l ∘ e) j) x : ℂ) = ∑ j, c j * (Kf (m:ℝ) κ (l j) x : ℂ) from
      e.sum_comp fun j => c j * (Kf (m:ℝ) κ (l j) x : ℂ)]
    have h1 : it κ * (∑ j, c j * (Kf (m:ℝ) κ (l j) x : ℂ) - pk κ x) = T x := by
      simp only [T]
      rw [mul_sub, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      haveI : Fact (0 ≤ (m:ℝ)) := ⟨Nat.cast_nonneg m⟩
      have := it_Kf (s := (m:ℝ)) κ (l j) x
      rw [hν] at this
      linear_combination (c j) * this
    have h2 := hfin x hxx
    rwa [← h1, norm_mul, it_norm, one_mul] at h2

/-! ### Cận dưới -/

/-- Chuỗi của `U^{(m)}(ξ+y)` theo `u`, đã đối xứng hóa. -/
theorem dj_series {m : ℕ} (u : As (m:ℝ)) (ξ y : ℝ) :
    HasSum (fun n : ℤ => u n * (β * ((n:ℂ) * Complex.I) ^ m * ze ξ ^ n * gr 0 (n * y) +
      α * (-((n:ℂ) * Complex.I)) ^ m * conj (ze ξ ^ n) * gr 0 (-(n * y)))) (Dj m (J.symm u) (ξ + y)) := by
  have h : Dj m (J.symm u) (ξ + y) = β * Dj m u (ξ + y) + α * Dj m (R u) (ξ + y) := by
    have : J.symm u = β • u + α • R u := rfl
    rw [this, Dj_add le_rfl, Dj_smul, Dj_smul]
  have h1 := (Dj_summ (s := (m:ℝ)) (j := m) le_rfl u (ξ + y)).hasSum
  have h2 := (Dj_summ (s := (m:ℝ)) (j := m) le_rfl (R u) (ξ + y)).hasSum
  have h3 := (Equiv.neg ℤ).hasSum_iff.2 h2
  rw [h]
  refine (hs_congr fun n => ?_).1 ((h1.mul_left β).add (h3.mul_left α))
  show β * (u n * ((n:ℂ) * Complex.I) ^ m * ze (ξ + y) ^ n) +
    α * (u (- -n) * (((-n : ℤ) : ℂ) * Complex.I) ^ m * ze (ξ + y) ^ (-n)) = _
  rw [neg_neg, ze_add, mul_zpow, mul_zpow, ze_neg_zpow ξ, ze_zpow y, ze_zpow y, gr_zero_eq, gr_zero_eq,
    show Complex.I * ((n * y : ℝ) : ℂ) = (n:ℂ) * Complex.I * y by push_cast; ring,
    show Complex.I * ((-(n * y) : ℝ) : ℂ) = ((-n : ℤ):ℂ) * Complex.I * y by push_cast; ring,
    show ((-n : ℤ):ℂ) * Complex.I = -((n:ℂ) * Complex.I) by push_cast; ring]
  ring

/-- `F^{(m)}(ξ+σy)/y^q → σ^q F^{(κ)}(ξ)/q!`. -/
theorem dj_taylor {m q : ℕ} (F : As ((m + q : ℕ):ℝ)) (ξ : ℝ)
    (hF : ∀ j < m + q, iteratedDeriv j (fun t => fs t F) ξ = 0) (σ : ℝ) :
    Tendsto (fun y : ℝ => ((y⁻¹ : ℝ) : ℂ) ^ q * Dj m F (ξ + σ * y)) (𝓝[>] 0)
      (𝓝 ((σ:ℂ) ^ q * iteratedDeriv (m + q) (fun t => fs t F) ξ / (q.factorial : ℂ))) := by
  have hle : ∀ j ≤ m + q, (j:ℝ) ≤ ((m + q : ℕ):ℝ) := fun j hj => by exact_mod_cast hj
  have hser : ∀ y : ℝ, Dj m F (ξ + y) = ∑' n : ℤ, F n * ((n:ℂ) * Complex.I) ^ m * ze ξ ^ n * gr q (n * y) := by
    intro y
    have h1 := (Dj_summ (s := ((m + q : ℕ):ℝ)) (hle m (by omega)) F (ξ + y)).hasSum
    have h2 : HasSum (fun n : ℤ => ∑ j ∈ Finset.range q,
        F n * ((n : ℂ) * Complex.I) ^ (m + j) * ze ξ ^ n * ((y:ℂ) ^ j / (j.factorial : ℂ)))
        (∑ j ∈ Finset.range q, Dj (m + j) F ξ * ((y:ℂ) ^ j / (j.factorial : ℂ))) :=
      hasSum_sum fun j hj => ((Dj_summ (hle _ (by have := Finset.mem_range.1 hj; omega)) F ξ).hasSum).mul_right _
    rw [Finset.sum_eq_zero fun j hj => by
      have hj' := Finset.mem_range.1 hj
      rw [← iter_fs (hle _ (by omega)), hF (m + j) (by omega), zero_mul]] at h2
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    refine ((hs_congr fun n => ?_).1 h3).tsum_eq.symm
    unfold gr
    rw [ze_add, mul_zpow, ze_zpow y, mul_sub, Finset.mul_sum]
    congr 1
    · rw [show Complex.I * ((n * y : ℝ) : ℂ) = (n:ℂ) * Complex.I * y by push_cast; ring]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Complex.I * ((n * y : ℝ) : ℂ) = ((n:ℂ) * Complex.I) * y by push_cast; ring, mul_pow _ (y:ℂ),
        pow_add]
      ring
  have hlimv : (σ:ℂ) ^ q * iteratedDeriv (m + q) (fun t => fs t F) ξ / (q.factorial : ℂ) =
      ∑' n : ℤ, F n * ((n:ℂ) * Complex.I) ^ m * ze ξ ^ n *
        ((Complex.I * ((n * σ : ℝ) : ℂ)) ^ q / (q.factorial : ℂ)) := by
    rw [iter_fs (hle _ le_rfl)]
    unfold Dj
    rw [← tsum_mul_left, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    rw [show Complex.I * ((n * σ : ℝ) : ℂ) = ((n:ℂ) * Complex.I) * σ by push_cast; ring, mul_pow _ (σ:ℂ), pow_add]
    ring
  rw [hlimv]
  have e : (fun y : ℝ => ((y⁻¹ : ℝ) : ℂ) ^ q * Dj m F (ξ + σ * y)) = fun y : ℝ =>
      ∑' n : ℤ, F n * ((n:ℂ) * Complex.I) ^ m * ze ξ ^ n * (((y⁻¹ : ℝ) : ℂ) ^ q * gr q (n * (σ * y))) := by
    funext y; rw [hser, ← tsum_mul_left]
    exact tsum_congr fun n => by ring
  rw [e]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n => ((3 + q) * |σ| ^ q) * (‖F n‖ * ws ((m + q : ℕ):ℝ) n)) (F.summ.mul_left _)
    (fun n => ?_) ?_
  · refine Tendsto.const_mul _ ?_
    have h0 : ∀ᶠ y in 𝓝[>] (0:ℝ), ‖((y⁻¹ : ℝ) : ℂ) ^ q * gr q (n * (σ * y)) -
        (Complex.I * ((n * σ : ℝ) : ℂ)) ^ q / (q.factorial : ℂ)‖ ≤ (4 + q) * |(n:ℝ) * σ| ^ (q + 1) * y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : (0:ℝ) < y := hy
      have hee : ((y⁻¹ : ℝ) : ℂ) ^ q * (y:ℂ) ^ q = 1 := by
        rw [← mul_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ hy'.ne', Complex.ofReal_one, one_pow]
      have e1 : ((y⁻¹ : ℝ) : ℂ) ^ q * gr q (n * (σ * y)) -
          (Complex.I * ((n * σ : ℝ) : ℂ)) ^ q / (q.factorial : ℂ) =
          ((y⁻¹ : ℝ) : ℂ) ^ q * gr (q + 1) (n * (σ * y)) := by
        rw [gr_succ q, show Complex.I * ((n * (σ * y) : ℝ) : ℂ) = (Complex.I * ((n * σ : ℝ) : ℂ)) * y by
          push_cast; ring, mul_pow _ (y:ℂ)]
        linear_combination ((Complex.I * ((n * σ : ℝ) : ℂ)) ^ q / (q.factorial : ℂ)) * hee
      rw [e1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hy').le]
      have h2 := gr_pow (q + 1) (n * (σ * y))
      calc _ ≤ y⁻¹ ^ q * ((3 + ((q + 1 : ℕ):ℝ)) * |(n:ℝ) * (σ * y)| ^ (q + 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by
            rw [show (n:ℝ) * (σ * y) = (n * σ) * y by ring, abs_mul _ y, abs_of_pos hy', mul_pow, pow_succ y,
              inv_pow]
            push_cast; field_simp; ring
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h0 ?_)
    have : Tendsto (fun y : ℝ => (4 + q) * |(n:ℝ) * σ| ^ (q + 1) * y) (𝓝 0)
        (𝓝 ((4 + q) * |(n:ℝ) * σ| ^ (q + 1) * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy n
    have hy' : (0:ℝ) < y := hy
    rw [norm_mul, norm_mul, norm_mul, ze_norm, mul_one, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hy').le]
    have h2 := gr_pow q (n * (σ * y))
    have h3 : |(n:ℝ)| ^ (m + q) ≤ ws ((m + q : ℕ):ℝ) n := pow_le_ws le_rfl n
    calc _ ≤ ‖F n‖ * |(n:ℝ)| ^ m * (y⁻¹ ^ q * ((3 + q) * |(n:ℝ) * (σ * y)| ^ q)) := by gcongr
      _ = ((3 + q) * |σ| ^ q) * (‖F n‖ * |(n:ℝ)| ^ (m + q)) := by
          rw [abs_mul, abs_mul, abs_of_pos hy', mul_pow, mul_pow, pow_add, inv_pow]; field_simp
      _ ≤ _ := by gcongr

theorem Dj_zero_of {m : ℕ} {E : Finset ℝ} {ε : ℝ} (hε : 0 < ε) {G : As (m:ℝ)} (hG : OnZ E ε G) {ξ : ℝ}
    (hξ : ξ ∈ E) {y : ℝ} (hy : |y| ≤ ε / 2) : Dj m G (ξ + y) = 0 := by
  have hcl : IsClosed {y : ℝ | Dj m G (ξ + y) = 0} :=
    isClosed_eq ((Dj_cont le_rfl G).comp (continuous_const.add continuous_id)) continuous_const
  have h1 : closure (Set.Ioo (-(ε / 2)) (ε / 2)) ⊆ {y : ℝ | Dj m G (ξ + y) = 0} := by
    refine closure_minimal (fun y hy => ?_) hcl
    show Dj m G (ξ + y) = 0
    rw [← iter_fs le_rfl]
    have : (fun t => fs t G) =ᶠ[𝓝 (ξ + y)] fun _ => 0 := by
      have ho : Set.Ioo (ξ - ε / 2) (ξ + ε / 2) ∈ 𝓝 (ξ + y) :=
        Ioo_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])
      filter_upwards [ho] with t ht
      have := hG ξ hξ (t - ξ) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rwa [add_sub_cancel] at this
    rw [this.iteratedDeriv_eq]
    simp
  rw [closure_Ioo (by linarith)] at h1
  exact h1 (abs_le.1 hy)

theorem Dj_incl {a b : ℝ} [Fact (0 ≤ a)] [Fact (0 ≤ b)] (h : a ≤ b) (j : ℕ) (F : As b) (t : ℝ) :
    Dj j (incl h F) t = Dj j F t := rfl

/-- `ℓ(D_ε(F)) ≤ d_ε`. -/
theorem lower_int {m q : ℕ} {E : Finset ℝ} (hle : (m:ℝ) ≤ ((m + q : ℕ):ℝ)) (F : As ((m + q : ℕ):ℝ))
    (l : (E → ℂ) →L[ℂ] ℂ) (hl : ∀ y, ‖l y‖ ≤ gam y) {ε : ℝ} (hε : 0 < ε) :
    ‖l (fun ξ : E => (Dj m F (ξ + ε / 2) + (-1) ^ q * Dj m F (ξ + -(ε / 2))) / 2)‖ ≤
      dE E ε (incl hle F) := by
  refine le_dE fun G hG => ?_
  set u : As (m:ℝ) := J (incl hle F - G) with hu
  have hU : J.symm u = incl hle F - G := J.symm_apply_apply _
  have hv : ∀ ξ ∈ E, ∀ y, |y| ≤ ε / 2 → Dj m (J.symm u) (ξ + y) = Dj m F (ξ + y) := fun ξ hξ y hy => by
    rw [hU, Dj_sub le_rfl, Dj_zero_of hε hG hξ hy, sub_zero, Dj_incl]
  have h2 : |ε / 2| ≤ ε / 2 := (abs_of_pos (half_pos hε)).le
  let w : ℤ → E → ℂ := fun n ξ => it (m + q) * bt (m + q) (ze ξ ^ n)
  have hw : ∀ n, ‖l (w n)‖ ≤ 1 := fun n =>
    (hl _).trans (gam_bt (z := fun ξ : E => ze ξ ^ n) (subset_closure ⟨n, rfl⟩))
  have hS : HasSum (fun n : ℤ => (u n * ((n:ℂ) * Complex.I) ^ m * (it (m + q))⁻¹ * gp q 0 (n * (ε / 2))) • w n)
      (fun ξ : E => (Dj m F (ξ + ε / 2) + (-1) ^ q * Dj m F (ξ + -(ε / 2))) / 2) := by
    rw [Pi.hasSum]; intro ξ
    have h3 := dj_series u (ξ:ℝ) (ε / 2)
    have h4 := dj_series u (ξ:ℝ) (-(ε / 2))
    rw [hv ξ ξ.2 _ h2] at h3
    rw [hv ξ ξ.2 _ (by rwa [abs_neg])] at h4
    refine (hs_congr fun n => ?_).1 ((h3.add (h4.mul_left ((-1) ^ q))).div_const 2)
    simp only [Pi.smul_apply, smul_eq_mul, w]
    have h5 := inv_mul_cancel₀ (it_ne (m + q))
    have h6 : ((-1:ℂ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
    rw [show (n:ℝ) * -(ε / 2) = -(n * (ε / 2)) by ring, neg_neg, neg_pow ((n:ℂ) * Complex.I)]
    have h7 : u n * ((n:ℂ) * Complex.I) ^ m * (it (m + q))⁻¹ * gp q 0 (n * (ε / 2)) *
        (it (m + q) * bt (m + q) (ze ξ ^ n)) =
        u n * ((n:ℂ) * Complex.I) ^ m * gp q 0 (n * (ε / 2)) * bt (m + q) (ze ξ ^ n) := by
      linear_combination (u n * ((n:ℂ) * Complex.I) ^ m * gp q 0 (n * (ε / 2)) * bt (m + q) (ze ξ ^ n)) * h5
    rw [h7]
    unfold bt gp
    rw [pow_add]
    linear_combination -(u n * ((n:ℂ) * Complex.I) ^ m * α * (-1) ^ m * conj (ze ξ ^ n) *
      gr 0 (-(n * (ε / 2))) / 2) * h6
  have hlS := l.hasSum hS
  rw [← hlS.tsum_eq]
  have hgn : ∀ n : ℤ, ‖gp q 0 (n * (ε / 2))‖ ≤ 1 := fun n => by
    have := it_rem q 0 (n * (ε / 2))
    rw [Finset.sum_range_zero, sub_zero] at this
    rw [← this, norm_mul, it_norm, one_mul, Complex.norm_real]; exact Pk_le _ _
  refine tsum_of_norm_bounded u.summ.hasSum fun n => ?_
  rw [map_smul, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, it_norm, inv_one, mul_one,
    norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
  have h8 := pow_le_ws (s := (m:ℝ)) le_rfl n
  have h9 := (ws_isW (Nat.cast_nonneg (α := ℝ) m)).nn n
  calc _ ≤ ‖u n‖ * ws (m:ℝ) n * 1 * 1 := by
        gcongr
        · exact hgn n
        · exact hw n
    _ = _ := by ring

/-- [Định lý 6.4, (jet:limit)], viết theo `F = Hf`, `κ = m+q`. -/
theorem jet_sharp_F {m q : ℕ} (hq : 0 < q) {E : Finset ℝ} (hE : Set.InjOn ze E)
    (hsκ : (m:ℝ) < ((m + q : ℕ):ℝ)) (F : As ((m + q : ℕ):ℝ))
    (hF : ∀ ξ ∈ E, ∀ j < m + q, iteratedDeriv j (fun t => fs t F) ξ = 0) :
    Tendsto (fun ε => dE E ε (incl hsκ.le F) / ε ^ q) (𝓝[>] 0)
      (𝓝 (gam (fun ξ : E => iteratedDeriv (m + q) (fun t => fs t F) ξ) / (2 ^ q * (q.factorial : ℝ)))) := by
  set v : E → ℂ := fun ξ => iteratedDeriv (m + q) (fun t => fs t F) ξ
  set γ := gam v
  have hg : 0 ≤ γ := gam_nonneg v
  set B : ℝ := 1 / (2 ^ q * (q.factorial : ℝ))
  have hf0 : (0:ℝ) < q.factorial := by positivity
  have hB0 : 0 < B := by positivity
  have hB1 : B ≤ 1 := by
    have h1 : (1:ℝ) ≤ q.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 q.factorial_ne_zero
    have h2 : (1:ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    exact (div_le_one (by positivity)).2 (by nlinarith)
  rw [show γ / (2 ^ q * (q.factorial : ℝ)) = B * γ by simp only [B]; ring]
  have hexp : ∀ ε : ℝ, ε ^ (((m + q : ℕ):ℝ) - (m:ℝ)) = ε ^ q := fun ε => by
    rw [← Real.rpow_natCast ε q]; congr 1; push_cast; ring
  -- cận dưới
  obtain ⟨l, hl1, hl2⟩ := gam_dual hE v
  have hlow : Tendsto (fun ε : ℝ => ‖l (fun ξ : E => (Dj m F (ξ + ε / 2) +
      (-1) ^ q * Dj m F (ξ + -(ε / 2))) / 2)‖ / ε ^ q) (𝓝[>] 0) (𝓝 (B * γ)) := by
    have hh : Tendsto (fun ε : ℝ => ε / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ => ε / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const _
        rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact half_pos (show (0:ℝ) < ε from hε)
    have hvec : Tendsto (fun y : ℝ => fun ξ : E => ((y⁻¹ : ℝ) : ℂ) ^ q *
        ((Dj m F (ξ + y) + (-1) ^ q * Dj m F (ξ + -y)) / 2)) (𝓝[>] 0)
        (𝓝 ((q.factorial : ℂ)⁻¹ • v)) := by
      rw [tendsto_pi_nhds]; intro ξ
      have h1 := dj_taylor F (ξ:ℝ) (hF ξ ξ.2) 1
      have h2 := dj_taylor F (ξ:ℝ) (hF ξ ξ.2) (-1)
      have h3 := (h1.add (h2.const_mul ((-1) ^ q))).div_const 2
      have h6 : ((-1:ℂ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
      convert h3 using 1
      · funext y; rw [one_mul, neg_one_mul]; ring
      · congr 1
        simp only [Pi.smul_apply, smul_eq_mul, v]
        push_cast; rw [one_pow]
        linear_combination -(iteratedDeriv (m + q) (fun t => fs t F) ξ / (q.factorial : ℂ) / 2) * h6
    have h4 := ((l.continuous.tendsto _).comp (hvec.comp hh)).norm
    have h5 : ‖l ((q.factorial : ℂ)⁻¹ • v)‖ = γ / (q.factorial : ℝ) := by
      rw [map_smul, hl2, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hg]; ring
    rw [h5] at h4
    have h7 := h4.const_mul ((1 / 2 : ℝ) ^ q)
    rw [show (1 / 2 : ℝ) ^ q * (γ / (q.factorial : ℝ)) = B * γ by
      simp only [B]; rw [one_div, inv_pow]; field_simp] at h7
    refine h7.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0:ℝ) < ε := hε
    simp only [Function.comp_apply]
    have e1 : (fun ξ : E => (((ε / 2)⁻¹ : ℝ) : ℂ) ^ q *
        ((Dj m F (ξ + ε / 2) + (-1) ^ q * Dj m F (ξ + -(ε / 2))) / 2)) =
        ((((ε / 2)⁻¹ : ℝ) : ℂ) ^ q) •
          (fun ξ : E => (Dj m F (ξ + ε / 2) + (-1) ^ q * Dj m F (ξ + -(ε / 2))) / 2) := rfl
    rw [e1, map_smul, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (ε / 2)⁻¹), inv_div, div_pow, div_pow, one_pow]
    generalize ‖l (fun ξ : E => (Dj m F (ξ + ε / 2) + (-1) ^ q * Dj m F (ξ + -(ε / 2))) / 2)‖ = X
    field_simp
  rw [Metric.tendsto_nhds]
  intro τ hτ
  -- cận trên
  obtain ⟨R, c, z, hz, hrep, hc⟩ := gam_rep hE (m + q) v (half_pos (half_pos hτ))
  have hup := upper_core hE hsκ F hF hB0.le (InB_int m q) c z hz hrep hc (half_pos hτ)
  filter_upwards [hup, hlow.eventually (lt_mem_nhds (show B * γ - τ < B * γ by linarith)),
    self_mem_nhdsWithin] with ε h1 h2 hε
  have hε' : (0:ℝ) < ε := hε
  have hεq : 0 < ε ^ q := by positivity
  rw [hexp] at h1
  have h3 := lower_int hsκ.le F l hl1 hε'
  have h4 : dE E ε (incl hsκ.le F) / ε ^ q ≤ B * (γ + τ / 2 / 2) + τ / 2 := (div_le_iff₀ hεq).2 h1
  have h5 := h2.trans_le (div_le_div_of_nonneg_right h3 hεq.le)
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith
  · nlinarith

/-- [Định lý 6.4, (jet:limit)] -/
theorem jet_sharp {m κ : ℕ} (hmκ : (m:ℝ) < (κ:ℝ)) {E : Finset ℝ} (hE : Set.InjOn ze E) (f : As (κ:ℝ))
    (hf : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t (J.symm f)) ξ = 0) :
    Tendsto (fun ε => dE E ε (incl hmκ.le (J.symm f)) / ε ^ (κ - m)) (𝓝[>] 0)
      (𝓝 (gam (fun ξ : E => iteratedDeriv κ (fun t => fs t (J.symm f)) ξ) /
        (2 ^ (κ - m) * ((κ - m).factorial : ℝ)))) := by
  have h : m < κ := by exact_mod_cast hmκ
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show m + q + 1 - m = q + 1 by omega]
  exact jet_sharp_F (q := q + 1) (Nat.succ_pos q) hE hmκ (J.symm f) hf

/-- [Định lý 6.4, một điểm] `γ_{ξ}(v) = |v|/sup_n |cas(nξ)|`. -/
theorem gam_one (ξ : ℝ) (v : ({ξ} : Finset ℝ) → ℂ) :
    gam v = ‖v ⟨ξ, Finset.mem_singleton_self ξ⟩‖ / ⨆ n : ℤ, |S6Sharp.cas (n * ξ)| := by
  set ξ' : ({ξ} : Finset ℝ) := ⟨ξ, Finset.mem_singleton_self ξ⟩
  have huniq : ∀ ζ : ({ξ} : Finset ℝ), ζ = ξ' := fun ζ => Subtype.ext (Finset.mem_singleton.1 ζ.2)
  let S : Set ℝ := {b | ∃ z ∈ KE ({ξ} : Finset ℝ), b = (z ξ').re + (z ξ').im}
  have hcasn : ∀ n : ℤ, (ze ξ ^ n).re + (ze ξ ^ n).im = S6Sharp.cas (n * ξ) := fun n => by
    have h := ccas_eq n ξ
    unfold casz ccas at h
    unfold S6Sharp.cas
    have h2 : ((Real.cos (n * ξ) + Real.sin (n * ξ) : ℝ) : ℂ) = (((ze ξ ^ n).re + (ze ξ ^ n).im : ℝ) : ℂ) := by
      rw [← h]; push_cast; rfl
    exact (Complex.ofReal_injective h2).symm
  have hbdd : BddAbove (Set.range fun n : ℤ => |S6Sharp.cas (n * ξ)|) :=
    ⟨Real.sqrt 2, by rintro _ ⟨n, rfl⟩; exact S6Sharp.abs_cas_le _⟩
  have h1 : ∀ b ∈ S, |b| ≤ ⨆ n : ℤ, |S6Sharp.cas (n * ξ)| := by
    rintro _ ⟨z, hz, rfl⟩
    have hcl : IsClosed {z : ({ξ} : Finset ℝ) → ℂ | |(z ξ').re + (z ξ').im| ≤ ⨆ n : ℤ, |S6Sharp.cas (n * ξ)|} :=
      isClosed_le ((Complex.continuous_re.comp (continuous_apply ξ')).add
        (Complex.continuous_im.comp (continuous_apply ξ'))).abs continuous_const
    refine closure_minimal ?_ hcl hz
    rintro _ ⟨n, rfl⟩
    show |(ze ξ ^ n).re + (ze ξ ^ n).im| ≤ _
    rw [hcasn]; exact le_ciSup hbdd n
  have hmem : ∀ n : ℤ, S6Sharp.cas (n * ξ) ∈ S := fun n =>
    ⟨fun ζ => ze ζ ^ n, subset_closure ⟨n, rfl⟩, (hcasn n).symm⟩
  have hne : ((fun b => |b|) '' S).Nonempty := ⟨_, _, hmem 0, rfl⟩
  have hsup : sSup ((fun b => |b|) '' S) = ⨆ n : ℤ, |S6Sharp.cas (n * ξ)| := by
    refine le_antisymm (csSup_le hne ?_) (ciSup_le fun n => ?_)
    · rintro _ ⟨b, hb, rfl⟩; exact h1 b hb
    · exact le_csSup ⟨_, by rintro _ ⟨b, hb, rfl⟩; exact h1 b hb⟩ ⟨_, hmem n, rfl⟩
  have hpos : 0 < ⨆ n : ℤ, |S6Sharp.cas (n * ξ)| :=
    lt_of_lt_of_le (by norm_num [S6Sharp.cas]) (le_ciSup hbdd 0)
  have hset : gset v = S6Sharp.costs S (v ξ') := by
    ext t
    constructor
    · rintro ⟨R, c, z, hz, h, rfl⟩
      exact ⟨R, c, fun l => (z l ξ').re + (z l ξ').im, fun l => ⟨z l, hz l, rfl⟩, h ξ', rfl⟩
    · rintro ⟨R, c, b, hb, h, rfl⟩
      choose z hz1 hz2 using hb
      refine ⟨R, c, z, hz1, fun ζ => ?_, rfl⟩
      rw [huniq ζ, h]
      exact Finset.sum_congr rfl fun l _ => by unfold casz; rw [hz2 l]
  unfold gam
  rw [hset, S6Sharp.gauge_one_point S ⟨_, by rintro _ ⟨b, hb, rfl⟩; exact h1 b hb⟩ ⟨_, hmem 0⟩
    (by rw [hsup]; exact hpos), hsup]

end AS

#print axioms AS.InB_int
#print axioms AS.jet_sharp
#print axioms AS.gam_one
