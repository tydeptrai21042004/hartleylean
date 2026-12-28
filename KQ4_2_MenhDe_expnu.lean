import KQ3_5_HeQua_truncate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.SymmDiff

/-!
# S4 — Công thức (expnu) cho trọng mũ `w^{(a)}(n) = e^{a|n|}`

Một bộ dấu `σ ∈ {±1}^l` được mã hóa (song ánh) bằng tập `A = {i : σ_i = +1}`.
Với `m ∈ (ℤ∖{0})^l`, đặt `Π(σ) = {i : σ_i m_i > 0}`.  Ta chứng minh hai bước của
chứng minh (expnu):
1. `w(Σ σ_i m_i)/Π w(m_i) ≤ e^{-2a min(|Π|, l-|Π|)}`, có dấu bằng khi mọi `|m_i| = 1`;
2. `2^{-l} Σ_σ e^{-2a min(|Π(σ)|, l-|Π(σ)|)} = 2^{-l} Σ_r C(l,r) e^{-2a min(r,l-r)}`
   (`|Π|` có phân bố nhị thức `B(l,1/2)`).
Phần `S4Nu` ghép hai bước này với công thức dấu 3.2 và cho (expnu) đầy đủ cho `ν_k` (`expnu`).
-/

open Finset

namespace S4.ExpNu

/-- `σ_i m_i`, với `σ_i = +1` nếu `i ∈ A`, `-1` nếu không. -/
def sgn {l : ℕ} (A : Finset (Fin l)) (m : Fin l → ℤ) (i : Fin l) : ℤ :=
  if i ∈ A then m i else -m i

def posSet {l : ℕ} (t : Fin l → ℤ) : Finset (Fin l) := univ.filter (fun i => 0 < t i)
def nonposSet {l : ℕ} (t : Fin l → ℤ) : Finset (Fin l) := univ.filter (fun i => ¬ 0 < t i)

/-- `Π(σ) = {i : σ_i m_i > 0}`. -/
def PiSet {l : ℕ} (A : Finset (Fin l)) (m : Fin l → ℤ) : Finset (Fin l) := posSet (sgn A m)

/-- Bước số học: `|Σ t_i| - Σ|t_i| ≤ -2 min(|Π|, l - |Π|)`, dấu bằng khi `|t_i| = 1`. -/
theorem core_int {l : ℕ} (t : Fin l → ℤ) (ht : ∀ i, t i ≠ 0) :
    |∑ i, t i| - ∑ i, |t i| ≤ -2 * min ((posSet t).card : ℤ) ((l:ℤ) - (posSet t).card) ∧
    ((∀ i, |t i| = 1) →
      |∑ i, t i| - ∑ i, |t i| = -2 * min ((posSet t).card : ℤ) ((l:ℤ) - (posSet t).card)) := by
  have hcard : ((posSet t).card : ℤ) + (nonposSet t).card = l := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin l))) (fun i => 0 < t i)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hs : ∑ i, t i = ∑ i ∈ posSet t, t i + ∑ i ∈ nonposSet t, t i :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have ha : ∑ i, |t i| = ∑ i ∈ posSet t, t i + ∑ i ∈ nonposSet t, (- t i) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => 0 < t i)]
    congr 1
    · apply Finset.sum_congr rfl; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact abs_of_pos hi
    · apply Finset.sum_congr rfl; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact abs_of_nonpos (not_lt.1 hi)
  have hneg : ∑ i ∈ nonposSet t, t i = - ∑ i ∈ nonposSet t, (- t i) := by
    rw [Finset.sum_neg_distrib, neg_neg]
  have hX : ((posSet t).card : ℤ) ≤ ∑ i ∈ posSet t, t i := by
    have := Finset.card_nsmul_le_sum (posSet t) t 1 (fun i hi => by
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega)
    simpa using this
  have hY : ((nonposSet t).card : ℤ) ≤ ∑ i ∈ nonposSet t, (- t i) := by
    have := Finset.card_nsmul_le_sum (nonposSet t) (fun i => - t i) 1 (fun i hi => by
      simp only [nonposSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := ht i; omega)
    simpa using this
  have hX1 : (∀ i, |t i| = 1) → ∑ i ∈ posSet t, t i = (posSet t).card := by
    intro h1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro i hi
    simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have := h1 i; rw [abs_of_pos hi] at this; simpa using this
  have hY1 : (∀ i, |t i| = 1) → ∑ i ∈ nonposSet t, (- t i) = (nonposSet t).card := by
    intro h1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro i hi
    simp only [nonposSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have := h1 i; rw [abs_of_nonpos (not_lt.1 hi)] at this; simpa using this
  rw [hs, ha, hneg]
  generalize ∑ i ∈ posSet t, t i = X at *
  generalize ∑ i ∈ nonposSet t, (- t i) = Y at *
  generalize ((posSet t).card : ℤ) = c at *
  generalize ((nonposSet t).card : ℤ) = d at *
  refine ⟨?_, fun h1 => ?_⟩
  · rcases min_cases c ((l:ℤ) - c) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    rcases abs_cases (X + -Y) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> omega
  · have e1 := hX1 h1; have e2 := hY1 h1
    rcases min_cases c ((l:ℤ) - c) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    rcases abs_cases (X + -Y) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> omega

lemma abs_sgn {l : ℕ} (A : Finset (Fin l)) (m : Fin l → ℤ) (i : Fin l) : |sgn A m i| = |m i| := by
  unfold sgn; split_ifs <;> simp

lemma abs_sgn_real {l : ℕ} (A : Finset (Fin l)) (m : Fin l → ℤ) (i : Fin l) :
    |((sgn A m i : ℤ) : ℝ)| = |((m i : ℤ) : ℝ)| := by
  rw [← Int.cast_abs, abs_sgn, Int.cast_abs]

/-- [Mệnh đề expnu, bước 1]  Với `w(n) = e^{a|n|}`, `a ≥ 0`, `m_i ≠ 0`:
`w(Σσ_i m_i)/Π w(m_i) ≤ e^{-2a min(|Π|, l-|Π|)}`, dấu bằng khi mọi `|m_i| = 1`. -/
theorem expnu_term {l : ℕ} {a : ℝ} (ha : 0 ≤ a) (m : Fin l → ℤ) (hm : ∀ i, m i ≠ 0)
    (A : Finset (Fin l)) :
    Real.exp (a * |((∑ i, sgn A m i : ℤ) : ℝ)|) / ∏ i, Real.exp (a * |((m i : ℤ) : ℝ)|) ≤
      Real.exp (-2 * a * min ((PiSet A m).card : ℝ) ((l:ℝ) - (PiSet A m).card)) ∧
    ((∀ i, |m i| = 1) →
      Real.exp (a * |((∑ i, sgn A m i : ℤ) : ℝ)|) / ∏ i, Real.exp (a * |((m i : ℤ) : ℝ)|) =
      Real.exp (-2 * a * min ((PiSet A m).card : ℝ) ((l:ℝ) - (PiSet A m).card))) := by
  have ht : ∀ i, sgn A m i ≠ 0 := by
    intro i; unfold sgn; split_ifs
    · exact hm i
    · exact neg_ne_zero.2 (hm i)
  obtain ⟨h1, h2⟩ := core_int (sgn A m) ht
  have hrat : Real.exp (a * |((∑ i, sgn A m i : ℤ) : ℝ)|) / ∏ i, Real.exp (a * |((m i : ℤ) : ℝ)|)
      = Real.exp (a * ((|∑ i, sgn A m i| - ∑ i, |sgn A m i| : ℤ) : ℝ)) := by
    rw [← Real.exp_sum, ← Real.exp_sub]
    congr 1
    push_cast
    simp only [abs_sgn_real]
    rw [← Finset.mul_sum]; ring
  have hcast : ((-2 * min ((posSet (sgn A m)).card : ℤ) ((l:ℤ) - (posSet (sgn A m)).card) : ℤ) : ℝ) =
      -2 * min ((posSet (sgn A m)).card : ℝ) ((l:ℝ) - (posSet (sgn A m)).card) := by
    push_cast; ring
  unfold PiSet
  rw [hrat]
  refine ⟨?_, fun h => ?_⟩
  · apply Real.exp_le_exp.2
    have := (Int.cast_le (R := ℝ)).2 h1
    rw [hcast] at this
    nlinarith [mul_le_mul_of_nonneg_left this ha]
  · have hh : ∀ i, |sgn A m i| = 1 := fun i => by rw [abs_sgn]; exact h i
    have := congrArg (Int.cast : ℤ → ℝ) (h2 hh)
    rw [hcast] at this
    rw [this]; congr 1; ring

/-- `Π(A) = A ∆ {i : m_i < 0}` (khi mọi `m_i ≠ 0`). -/
lemma PiSet_eq {l : ℕ} (A : Finset (Fin l)) (m : Fin l → ℤ) (hm : ∀ i, m i ≠ 0) :
    PiSet A m = symmDiff A (univ.filter (fun i => m i < 0)) := by
  ext i
  have hp : i ∈ posSet (sgn A m) ↔ 0 < sgn A m i := by unfold posSet; rw [Finset.mem_filter_univ]
  rcases lt_or_gt_of_ne (hm i) with h1 | h1
  · have h2 : ¬ 0 < m i := by omega
    by_cases h : i ∈ A <;> simp [PiSet, hp, sgn, h, Finset.mem_symmDiff, h1, h2, h1.le]
  · have h2 : ¬ m i < 0 := by omega
    by_cases h : i ∈ A <;> simp [PiSet, hp, sgn, h, Finset.mem_symmDiff, h1, h2, h1.le]

/-- [Mệnh đề expnu, bước 2]  `Σ_σ f(|Π(σ)|) = Σ_{r=0}^{l} C(l,r) f(r)`. -/
theorem sum_PiSet_card {l : ℕ} (m : Fin l → ℤ) (hm : ∀ i, m i ≠ 0) (f : ℕ → ℝ) :
    ∑ A : Finset (Fin l), f (PiSet A m).card =
      ∑ r ∈ range (l + 1), (l.choose r : ℝ) * f r := by
  set N := univ.filter (fun i : Fin l => m i < 0)
  have hbij : Function.Bijective (fun A : Finset (Fin l) => symmDiff A N) :=
    Function.Involutive.bijective (fun A => symmDiff_symmDiff_cancel_right N A)
  rw [Fintype.sum_bijective _ hbij (fun A => f (PiSet A m).card) (fun B => f B.card)
    (fun A => by rw [PiSet_eq A m hm])]
  have := Finset.sum_powerset_apply_card f (x := (univ : Finset (Fin l)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
  rw [this]
  apply Finset.sum_congr rfl; intro r _; rw [nsmul_eq_mul]

/-- [Mệnh đề expnu]  Phần cốt lõi của (expnu):
`2^{-l} Σ_σ w(Σσ_i m_i)/Π w(m_i) ≤ 2^{-l} Σ_r C(l,r) e^{-2a min(r,l-r)}`,
với dấu bằng khi `m = 1_l`. -/
theorem expnu_avg {l : ℕ} {a : ℝ} (ha : 0 ≤ a) (m : Fin l → ℤ) (hm : ∀ i, m i ≠ 0) :
    (1 / 2 ^ l : ℝ) * ∑ A : Finset (Fin l),
        Real.exp (a * |((∑ i, sgn A m i : ℤ) : ℝ)|) / ∏ i, Real.exp (a * |((m i : ℤ) : ℝ)|) ≤
      (1 / 2 ^ l : ℝ) * ∑ r ∈ range (l + 1),
        (l.choose r : ℝ) * Real.exp (-2 * a * min (r : ℝ) ((l:ℝ) - r)) ∧
    ((∀ i, |m i| = 1) →
      (1 / 2 ^ l : ℝ) * ∑ A : Finset (Fin l),
        Real.exp (a * |((∑ i, sgn A m i : ℤ) : ℝ)|) / ∏ i, Real.exp (a * |((m i : ℤ) : ℝ)|) =
      (1 / 2 ^ l : ℝ) * ∑ r ∈ range (l + 1),
        (l.choose r : ℝ) * Real.exp (-2 * a * min (r : ℝ) ((l:ℝ) - r))) := by
  have hsum := sum_PiSet_card m hm (fun r => Real.exp (-2 * a * min (r : ℝ) ((l:ℝ) - r)))
  have hp : (0:ℝ) ≤ 1 / 2 ^ l := by positivity
  refine ⟨?_, fun h => ?_⟩
  · rw [← hsum]
    apply mul_le_mul_of_nonneg_left _ hp
    apply Finset.sum_le_sum; intro A _
    exact (expnu_term ha m hm A).1
  · rw [← hsum]
    congr 1
    apply Finset.sum_congr rfl; intro A _
    exact (expnu_term ha m hm A).2 h

end S4.ExpNu

/-! ## Công thức (expnu) đầy đủ cho `ν_k` (định nghĩa trong 3.5) -/

namespace S4Nu

open S2S3a.Bilin S2S3a.Sign S2S3a.OddUniv

/-- Dấu bằng trong `pair_coef`. -/
theorem pair_coef_eq (l n : ℕ) (hl : l ≤ n) :
    |Er l n| + |Er (n - l) n| = 2 * 2 ^ (n / 2) / 2 ^ n := by
  set R := (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  set x := Real.pi * (2 * (l : ℝ) - n - 1) / 4 with hx
  have hy : Real.pi * (2 * ((n - l : ℕ) : ℝ) - n - 1) / 4 = -(x + Real.pi / 2) := by
    rw [hx]; push_cast [Nat.cast_sub hl]; ring
  have e1 : |Er l n| = R * |Real.cos x| := by
    unfold Er; rw [abs_mul, abs_of_pos hR0]
  have e2 : |Er (n - l) n| = R * |Real.sin x| := by
    unfold Er; rw [hy, Real.cos_neg, Real.cos_add_pi_div_two, abs_mul, abs_of_pos hR0, abs_neg]
  rw [e1, e2, ← mul_add]
  have hS : 0 ≤ R * (|Real.cos x| + |Real.sin x|) := by positivity
  have hT : (0:ℝ) ≤ 2 * 2 ^ (n / 2) / 2 ^ n := by positivity
  apply (pow_left_inj₀ hS hT (by norm_num : (2 : ℕ) ≠ 0)).1
  have hsq : (|Real.cos x| + |Real.sin x|) ^ 2 = 1 + |Real.sin (2 * x)| := by
    rw [add_sq, sq_abs, sq_abs, Real.sin_two_mul, abs_mul, abs_mul]
    have := Real.cos_sq_add_sin_sq x
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]; nlinarith
  rw [mul_pow, hsq, hR, R_sq]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have h2x : 2 * x = ((l : ℤ) - j : ℤ) * Real.pi - Real.pi / 2 := by
      rw [hx]; push_cast; ring
    have hs : |Real.sin (2 * x)| = 1 := by
      rw [h2x, Real.sin_sub_pi_div_two, abs_neg, Real.abs_cos_int_mul_pi]
    have hj : 2 * j / 2 = j := by omega
    rw [hs, hj]
    have h4 : (2 : ℝ) ^ (2 * j) = (2 ^ j) ^ 2 := by rw [pow_mul']
    rw [h4]
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    field_simp
    norm_num
  · have h2x : 2 * x = ((l : ℤ) - j - 1 : ℤ) * Real.pi := by
      rw [hx]; push_cast; ring
    rw [h2x, Real.sin_int_mul_pi, abs_zero, add_zero]
    have hj : (2 * j + 1) / 2 = j := by omega
    rw [hj, pow_succ, pow_mul']
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    field_simp

/-- Với trọng chẵn, tổng `Σ|Er| w` bằng `2^{⌊l/2⌋-l} Σ_σ w(Σσ_i m_i)`. -/
theorem sum_Er {w : ℤ → ℝ} (hsym : ∀ n, w (-n) = w n) (ms : List ℤ) :
    ∑ σ : Fin ms.length → Bool, |Er (lc σ) ms.length| * w (ss ms σ) =
      2 ^ (ms.length / 2) / 2 ^ ms.length * ∑ σ : Fin ms.length → Bool, w (ss ms σ) := by
  have h1 : ∑ σ : Fin ms.length → Bool, |Er (ms.length - lc σ) ms.length| * w (ss ms σ) =
      ∑ σ : Fin ms.length → Bool, |Er (lc σ) ms.length| * w (ss ms σ) := by
    rw [← S2S3a.Sign.flip.sum_comp
      (fun σ : Fin ms.length → Bool => |Er (lc σ) ms.length| * w (ss ms σ))]
    simp only [lc_flip, ss_flip, hsym]
  have h2 : ∑ σ : Fin ms.length → Bool, |Er (lc σ) ms.length| * w (ss ms σ) +
      ∑ σ : Fin ms.length → Bool, |Er (ms.length - lc σ) ms.length| * w (ss ms σ) =
      ∑ σ : Fin ms.length → Bool, 2 * 2 ^ (ms.length / 2) / 2 ^ ms.length * w (ss ms σ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [← add_mul, pair_coef_eq _ _ (lc_le σ)]
  rw [h1, ← Finset.mul_sum] at h2
  have e : (2 : ℝ) * 2 ^ (ms.length / 2) / 2 ^ ms.length =
      2 * (2 ^ (ms.length / 2) / 2 ^ ms.length) := by ring
  rw [e, mul_assoc] at h2
  linarith

/-- Cận trên cho mọi bộ. -/
theorem atoms_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (hsym : ∀ n, w (-n) = w n) (ms : List ℤ) :
    wn w (hpL (ms.map e)) ≤
      2 ^ (ms.length / 2) / 2 ^ ms.length * ∑ σ : Fin ms.length → Bool, w (ss ms σ) := by
  rw [← sum_Er hsym, signs]
  refine (wn_sum_le hw _ _).trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
  rw [wn_smul, wn_e, Complex.norm_real, Real.norm_eq_abs]; rfl

/-- Chuẩn của tổng các nguyên tử có chỉ số đôi một khác nhau. -/
theorem supp_sum (h : ℕ → ℤ) (c : ℕ → ℂ) (s : Finset ℕ) (x : ℤ) (hx : ∀ r ∈ s, x ≠ h r) :
    x ∉ (∑ r ∈ s, AddMonoidAlgebra.single (h r) (c r) : L).coeff.support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hr ih =>
    rw [Finset.sum_insert hr]
    exact notMem_supp_single_add (hx r (Finset.mem_insert_self _ _))
      (ih fun q hq => hx q (Finset.mem_insert_of_mem hq))

theorem wn_sum_inj (w : ℤ → ℝ) (h : ℕ → ℤ) (hh : Function.Injective h) (c : ℕ → ℂ)
    (s : Finset ℕ) : wn w (∑ r ∈ s, AddMonoidAlgebra.single (h r) (c r)) =
      ∑ r ∈ s, ‖c r‖ * w (h r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wn_zero]
  | insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr, wn_single_add, ih]
    exact supp_sum h c s _ fun q hq hrq => hr (hh hrq ▸ hq)

theorem ss_ones (l : ℕ) (σ : Fin (List.replicate l (1:ℤ)).length → Bool) :
    ss (List.replicate l (1:ℤ)) σ = 2 * (lc σ : ℤ) - l := by
  have h : ∀ i, (if σ i then (List.replicate l (1:ℤ)).get i else -(List.replicate l (1:ℤ)).get i) =
      2 * (((if σ i then 1 else 0 : ℕ)) : ℤ) - 1 := fun i => by
    have : (List.replicate l (1:ℤ)).get i = 1 := by simp
    rw [this]; split_ifs <;> norm_num
  unfold ss lc
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  simp

/-- Dấu bằng khi mọi chỉ số bằng một: các hệ số cùng chỉ số không triệt tiêu. -/
theorem ones_eq {w : ℤ → ℝ} (hsym : ∀ n, w (-n) = w n) (l : ℕ) :
    wn w (hpL ((List.replicate l (1:ℤ)).map e)) =
      2 ^ (l / 2) / 2 ^ l * ∑ σ : Fin (List.replicate l (1:ℤ)).length → Bool,
        w (ss (List.replicate l (1:ℤ)) σ) := by
  classical
  have hlen : (List.replicate l (1:ℤ)).length = l := List.length_replicate
  have key := sum_Er hsym (List.replicate l (1:ℤ))
  set ms := List.replicate l (1:ℤ) with hms
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Fin ms.length → Bool)),
      lc σ ∈ Finset.range (ms.length + 1) := fun σ _ =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (lc_le σ))
  set N : ℕ → ℕ := fun r => (Finset.univ.filter fun σ : Fin ms.length → Bool => lc σ = r).card
  have hE : hpL (ms.map e) = ∑ r ∈ Finset.range (ms.length + 1),
      AddMonoidAlgebra.single (2 * (r:ℤ) - l) ((N r : ℂ) * ((Er r ms.length : ℝ) : ℂ)) := by
    rw [signs, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : ∀ σ ∈ Finset.univ.filter (fun σ : Fin ms.length → Bool => lc σ = r),
        (((2 : ℝ) ^ ((1 - (ms.length : ℝ)) / 2) *
          Real.cos (Real.pi * (2 * (lc σ : ℝ) - ms.length - 1) / 4) : ℝ) : ℂ) • e (ss ms σ) =
        AddMonoidAlgebra.single (2 * (r:ℤ) - l) ((Er r ms.length : ℝ) : ℂ) := fun σ hσ => by
      have h := (Finset.mem_filter.1 hσ).2
      have hs : ss ms σ = 2 * (lc σ : ℤ) - l := ss_ones l σ
      rw [hs, h, e, AddMonoidAlgebra.smul_single', mul_one]; rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      AddMonoidAlgebra.smul_single']
  have hinj : Function.Injective fun r : ℕ => 2 * (r:ℤ) - l := fun a b h => by
    simp only at h; omega
  rw [hE, wn_sum_inj w _ hinj]
  have hR : ∑ σ : Fin ms.length → Bool, |Er (lc σ) ms.length| * w (ss ms σ) =
      ∑ r ∈ Finset.range (ms.length + 1),
        ‖(N r : ℂ) * ((Er r ms.length : ℝ) : ℂ)‖ * w (2 * (r:ℤ) - l) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : ∀ σ ∈ Finset.univ.filter (fun σ : Fin ms.length → Bool => lc σ = r),
        |Er (lc σ) ms.length| * w (ss ms σ) = |Er r ms.length| * w (2 * (r:ℤ) - l) := fun σ hσ => by
      have h := (Finset.mem_filter.1 hσ).2
      have hs : ss ms σ = 2 * (lc σ : ℤ) - l := ss_ones l σ
      rw [hs, h]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  have hc : (2 ^ (ms.length / 2) / 2 ^ ms.length : ℝ) = 2 ^ (l / 2) / 2 ^ l := by rw [hlen]
  rw [← hR, key, hc]

/-- Trọng mũ `w^{(a)}(n) = e^{a|n|}`. -/
noncomputable def we (a : ℝ) (n : ℤ) : ℝ := Real.exp (a * |(n : ℝ)|)

/-- Số hạng thứ `l` của (expnu). -/
noncomputable def T (a : ℝ) (l : ℕ) : ℝ :=
  2 ^ (l / 2) / 2 ^ l * ∑ r ∈ Finset.range (l + 1),
    (l.choose r : ℝ) * Real.exp (-2 * a * min (r : ℝ) ((l:ℝ) - r))

/-- Đổi cách mã hóa bộ dấu. -/
theorem sum_signs (a : ℝ) (ms : List ℤ) :
    ∑ σ : Fin ms.length → Bool, we a (ss ms σ) =
      ∑ A : Finset (Fin ms.length),
        Real.exp (a * |((∑ i, S4.ExpNu.sgn A ms.get i : ℤ) : ℝ)|) := by
  classical
  refine Fintype.sum_bijective (fun σ : Fin ms.length → Bool => Finset.univ.filter fun i => σ i = true)
    ⟨fun σ τ h => ?_, fun A => ⟨fun i => decide (i ∈ A), by ext i; simp⟩⟩ _ _ fun σ => ?_
  · funext i
    have := Finset.ext_iff.1 h i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Bool.eq_iff_iff.2 this
  · unfold we ss S4.ExpNu.sgn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem prod_we (a : ℝ) (ms : List ℤ) :
    ∏ i, Real.exp (a * |((ms.get i : ℤ) : ℝ)|) = (ms.map (we a)).prod := by
  rw [← Fin.prod_univ_fun_getElem ms (we a)]; rfl

theorem avg_div (a : ℝ) (ms : List ℤ) :
    ∑ A : Finset (Fin ms.length),
      Real.exp (a * |((∑ i, S4.ExpNu.sgn A ms.get i : ℤ) : ℝ)|) /
        ∏ i, Real.exp (a * |((ms.get i : ℤ) : ℝ)|) =
      (∑ σ : Fin ms.length → Bool, we a (ss ms σ)) / (ms.map (we a)).prod := by
  rw [← Finset.sum_div, prod_we, sum_signs]

theorem we_pos (a : ℝ) (n : ℤ) : 0 < we a n := Real.exp_pos _

theorem prod_we_pos (a : ℝ) (ms : List ℤ) : 0 < (ms.map (we a)).prod :=
  List.prod_pos (by simpa using fun n _ => we_pos a n)

theorem sum_le {a : ℝ} (ha : 0 ≤ a) (ms : List ℤ) (hm : ∀ m ∈ ms, m ≠ 0) :
    2 ^ (ms.length / 2) / 2 ^ ms.length * ∑ σ : Fin ms.length → Bool, we a (ss ms σ) ≤
      T a ms.length * (ms.map (we a)).prod := by
  have h := (S4.ExpNu.expnu_avg ha ms.get fun i => hm _ (List.get_mem ms i)).1
  rw [avg_div] at h
  have hP := prod_we_pos a ms
  have h' := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2 ^ (ms.length / 2) *
    (ms.map (we a)).prod)
  refine (le_of_eq ?_).trans (h'.trans (le_of_eq ?_))
  · field_simp
  · unfold T; ring

theorem sum_ones {a : ℝ} (ha : 0 ≤ a) (l : ℕ) :
    wn (we a) (hpL ((List.replicate l (1:ℤ)).map e)) =
      T a l * ((List.replicate l (1:ℤ)).map (we a)).prod := by
  have hsym : ∀ n, we a (-n) = we a n := fun n => by simp [we]
  have hlen : (List.replicate l (1:ℤ)).length = l := List.length_replicate
  have h := (S4.ExpNu.expnu_avg ha (List.replicate l (1:ℤ)).get fun i => by simp).2
    fun i => by simp
  rw [avg_div] at h
  rw [ones_eq hsym]
  have hP := prod_we_pos a (List.replicate l (1:ℤ))
  set P := ((List.replicate l (1:ℤ)).map (we a)).prod
  have hT : T a l = 2 ^ (l / 2) * ((1 / 2 ^ (List.replicate l (1:ℤ)).length : ℝ) *
      ∑ r ∈ Finset.range ((List.replicate l (1:ℤ)).length + 1),
        ((List.replicate l (1:ℤ)).length.choose r : ℝ) *
          Real.exp (-2 * a * min (r : ℝ) (((List.replicate l (1:ℤ)).length : ℝ) - r))) := by
    rw [hlen]; unfold T; ring
  have hc : (1 / 2 ^ (List.replicate l (1:ℤ)).length : ℝ) = 1 / 2 ^ l := by rw [hlen]
  rw [hT, ← h, hc]
  field_simp

/-- [Mệnh đề 4.2, (expnu)] `ν_k = max_{0≤l≤k} 2^{⌊l/2⌋-l} Σ_r C(l,r) e^{-2a min(r,l-r)}`. -/
theorem expnu {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    IsLeast (nuB (we a) k)
      ((Finset.range (k + 1)).sup' Finset.nonempty_range_add_one (T a)) := by
  have hw : ∀ n, 0 ≤ we a n := fun n => (we_pos a n).le
  have hw0 : we a 0 = 1 := by simp [we]
  have hsym : ∀ n, we a (-n) = we a n := fun n => by simp [we]
  set f : ℕ → ℝ := fun k => (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one (T a)
  have hT : ∀ l k, l ≤ k → T a l ≤ f k := fun l k h =>
    Finset.le_sup' (T a) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  have hf : Monotone f := fun i j hij =>
    Finset.sup'_le _ _ fun l hl => hT l j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans hij)
  have hT0 : T a 0 = 1 := by simp [T]
  constructor
  · refine nuB_of_atoms hw (zero_le_one.trans (hT0 ▸ hT 0 k (Nat.zero_le _))) fun ms hms => ?_
    rw [← hms]
    refine drop_zero hw hw0 f hf (fun ms hnz => ?_) ms
    refine ((atoms_le hw hsym ms).trans (sum_le ha ms hnz)).trans ?_
    exact mul_le_mul_of_nonneg_right (hT _ _ le_rfl) (prod_we_pos a ms).le
  · rintro M ⟨-, hM⟩
    refine Finset.sup'_le _ _ fun l hl => ?_
    have hl' : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have h := hM ((List.replicate l (1:ℤ) ++ List.replicate (k - l) 0).map e) (by simp; omega)
    have hfil : (List.replicate l (1:ℤ) ++ List.replicate (k - l) 0).filter (fun m => m ≠ 0) =
        List.replicate l 1 := by
      simp [List.filter_append, List.filter_replicate]
    have hP : (((List.replicate l (1:ℤ) ++ List.replicate (k - l) 0).map e).map (wn (we a))).prod =
        ((List.replicate l (1:ℤ)).map (we a)).prod := by
      rw [List.map_map, show (wn (we a) ∘ e) = we a from funext fun n => wn_e _ n,
        prod_filter hw0, hfil]
    rw [hP, hpL_filter, hfil, sum_ones ha] at h
    exact le_of_mul_le_mul_right h (prod_we_pos a _)

/-- Dạng `ν_k = …`. -/
theorem expnu_nu {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    nu (we a) k = (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one (T a) :=
  (expnu ha k).csInf_eq

end S4Nu

#print axioms S4Nu.expnu
#print axioms S4Nu.expnu_nu
#print axioms S4.ExpNu.core_int
#print axioms S4.ExpNu.expnu_term
#print axioms S4.ExpNu.sum_PiSet_card
#print axioms S4.ExpNu.expnu_avg

