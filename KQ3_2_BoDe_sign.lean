import KQ2_2_DinhLy_bilin
import KQ3_1_BoDe_normlem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Module

/-!
# Bổ đề 3.2 (sign)

* (signs) `e_{m₁} ⋆ ⋯ ⋆ e_{m_k} = Σ_{σ∈{±1}^k} 2^{(1−k)/2} cos(π(2l(σ)−k−1)/4) e_{Σσᵢmᵢ}`;
* với `w` đối xứng: `ν_k ≤ C_w^{⌊k/2⌋}` và `K_w = √C_w`.
* `KBounds_eq_Kset`: tập hằng số `KBounds w` dùng từ đây về sau đúng là tập các `K` của (norm).
-/

open Complex
open scoped Real

namespace S2S3a.Sign

open S2S3a.Bilin

/-! ### Tích `⋆`, phép đan xen trên `ℤ →₀ ℂ` -/

noncomputable def J (x : L) : L := α • x + β • refl x
noncomputable def Jinv (x : L) : L := β • x + α • refl x


theorem Jinv_J (x : L) : Jinv (J x) = x := by
  have h1 : β * α + α * β = 1 := by simp only [α, β]; ring_nf; rw [I_sq]; norm_num
  have h2 : β * β + α * α = 0 := by simp only [α, β]; ring_nf; rw [I_sq]; norm_num
  calc Jinv (J x) = (β * α + α * β) • x + (β * β + α * α) • refl x := by
        simp only [Jinv, J, map_add, map_smul, refl_refl]; module
    _ = x := by rw [h1, h2]; simp

/-- `J(u ⋆ v) = Ju * Jv`. -/
theorem J_hp (u v : L) : J (hp u v) = J u * J v := by
  have hI : (I : ℂ) ^ 2 = -1 := I_sq
  have e1 : α * α = I / 2 := by simp only [α]; ring_nf; rw [hI]; ring
  have e2 : β * β = -I / 2 := by simp only [β]; ring_nf; rw [hI]; ring
  have e3 : α * β = 1 / 2 := by simp only [α, β]; ring_nf; rw [hI]; ring
  have e4 : β * α = 1 / 2 := by rw [mul_comm, e3]
  have r : J u * J v = (α * α) • (u * v) + (α * β) • (u * refl v) + (β * α) • (refl u * v) +
      (β * β) • (refl u * refl v) := by
    simp only [J, add_mul, mul_add, smul_mul_smul_comm]; abel
  rw [r, e1, e2, e3, e4]
  simp only [J, hp, map_smul, map_add, map_sub, map_mul, refl_refl, α, β]
  module

theorem J_one : J (1 : L) = 1 := by
  simp only [J, map_one]; rw [← add_smul, show α + β = 1 by simp only [α, β]; ring, one_smul]

theorem J_e (m : ℤ) : J (e m) = α • e m + β • e (-m) := by
  simp only [J, e, refl_single]

theorem Jinv_e (m : ℤ) : Jinv (e m) = β • e m + α • e (-m) := by
  simp only [Jinv, e, refl_single]

/-! ### Tích nhiều thừa số -/

/-- `u₁ ⋆ (u₂ ⋆ (⋯ ⋆ (u_k ⋆ e₀)))`. -/
noncomputable def hpL : List L → L
  | [] => 1
  | u :: us => hp u (hpL us)

theorem J_hpL (us : List L) : J (hpL us) = (us.map J).prod := by
  induction us with
  | nil => simp [hpL, J_one]
  | cons u us ih => simp [hpL, J_hp, ih]

/-- `l(σ) = #{i : σ_i = 1}`. -/
def lc {k : ℕ} (σ : Fin k → Bool) : ℕ := ∑ i, if σ i then 1 else 0

/-- `Σ σ_i m_i`. -/
def ss (ms : List ℤ) (σ : Fin ms.length → Bool) : ℤ :=
  ∑ i, if σ i then ms.get i else -ms.get i

theorem lc_le {k : ℕ} (σ : Fin k → Bool) : lc σ ≤ k := by
  unfold lc
  calc ∑ i, (if σ i then 1 else 0) ≤ ∑ _i : Fin k, 1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = k := by simp

theorem lc_cons {k : ℕ} (b : Bool) (τ : Fin k → Bool) :
    lc (Fin.cons b τ : Fin (k + 1) → Bool) = (if b then 1 else 0) + lc τ := by
  unfold lc; rw [Fin.sum_univ_succ]; simp

theorem ss_cons (m : ℤ) (ms : List ℤ) (b : Bool) (τ : Fin ms.length → Bool) :
    ss (m :: ms) (Fin.cons b τ : Fin (ms.length + 1) → Bool) =
      (if b then m else -m) + ss ms τ := by
  unfold ss
  exact (Fin.sum_univ_succ (n := ms.length) _).trans (by
    simp [List.get_eq_getElem, Fin.val_succ])

theorem e_mul_e (a b : ℤ) : e a * e b = e (a + b) := by
  rw [e, e, e, AddMonoidAlgebra.single_mul_single, mul_one]

/-- Khai triển `∏ J e_{mᵢ} = Σ_σ α^{l(σ)} β^{k−l(σ)} e_{Σσᵢmᵢ}`. -/
theorem prod_expand (ms : List ℤ) :
    ((ms.map e).map J).prod =
      ∑ σ : Fin ms.length → Bool, (α ^ lc σ * β ^ (ms.length - lc σ)) • e (ss ms σ) := by
  induction ms with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil]
    rw [Fintype.sum_unique]
    simp [lc, ss, e_zero]
  | cons m ms ih =>
    simp only [List.map_cons, List.prod_cons, ih, J_e]
    show _ = ∑ σ : Fin (ms.length + 1) → Bool,
      (α ^ lc σ * β ^ (ms.length + 1 - lc σ)) • e (ss (m :: ms) σ)
    rw [← (Fin.consEquiv (fun _ : Fin (ms.length + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, lc_cons, ss_cons, if_true, if_false,
      Bool.false_eq_true]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [smul_mul_smul_comm, e_mul_e]
      congr 1
      rw [show ms.length + 1 - (1 + lc τ) = ms.length - lc τ by omega, pow_add]; ring
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [smul_mul_smul_comm, e_mul_e]
      have := lc_le τ
      congr 1
      rw [zero_add, show ms.length + 1 - lc τ = ms.length - lc τ + 1 by omega, pow_succ]; ring

/-- Hệ số trong (signs): `β α^l β^{k−l} + α α^{k−l} β^l`. -/
noncomputable def Ec (l k : ℕ) : ℂ := β * (α ^ l * β ^ (k - l)) + α * (α ^ (k - l) * β ^ l)

/-- Lật dấu `σ ↦ −σ`. -/
def flip {k : ℕ} : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun σ := fun i => !σ i
  invFun σ := fun i => !σ i
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

theorem lc_flip {k : ℕ} (σ : Fin k → Bool) : lc (flip σ) = k - lc σ := by
  have h : lc σ + lc (flip σ) = k := by
    unfold lc flip
    simp only [Equiv.coe_fn_mk]
    rw [← Finset.sum_add_distrib]
    calc ∑ i, ((if σ i then 1 else 0) + if !σ i then 1 else 0) = ∑ _i : Fin k, 1 :=
          Finset.sum_congr rfl fun i _ => by cases σ i <;> simp
      _ = k := by simp
  omega

theorem ss_flip (ms : List ℤ) (σ : Fin ms.length → Bool) : ss ms (flip σ) = -ss ms σ := by
  unfold ss flip
  simp only [Equiv.coe_fn_mk]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h]

/-- (signs), dạng `α, β`: `e_{m₁} ⋆ ⋯ ⋆ e_{m_k} = Σ_σ Ec(l(σ), k) e_{Σσᵢmᵢ}`. -/
theorem signs_ab (ms : List ℤ) :
    hpL (ms.map e) = ∑ σ : Fin ms.length → Bool, Ec (lc σ) ms.length • e (ss ms σ) := by
  rw [← Jinv_J (hpL (ms.map e)), J_hpL, prod_expand]
  have hJ : ∀ (c : ℂ) (s : ℤ), Jinv (c • e s) = (c * β) • e s + (c * α) • e (-s) := by
    intro c s
    simp only [Jinv, map_smul, e, refl_single, smul_smul]
    rw [mul_comm β c, mul_comm α c]
  have hsum : ∀ (f : (Fin ms.length → Bool) → L),
      Jinv (∑ σ, f σ) = ∑ σ, Jinv (f σ) := by
    intro f
    simp only [Jinv, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [hsum]
  simp only [hJ, Finset.sum_add_distrib]
  rw [← flip.sum_comp (fun σ => ((α ^ lc σ * β ^ (ms.length - lc σ)) * α) • e (-ss ms σ))]
  simp only [lc_flip, ss_flip, neg_neg, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have := lc_le σ
  congr 1
  unfold Ec
  rw [show ms.length - (ms.length - lc σ) = lc σ by omega]
  ring

/-! ### Hệ số dưới dạng côsin -/

theorem sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem alpha_eq : α = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * exp (((π / 4 : ℝ) : ℂ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  linear_combination (-(1 + I) / 4) * sqrt2_sq

theorem beta_eq : β = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * exp (-(((π / 4 : ℝ) : ℂ) * I)) := by
  rw [show -(((π / 4 : ℝ) : ℂ) * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  linear_combination (-(1 - I) / 4) * sqrt2_sq

/-- `2 (√2/2)^{k+1} = 2^{(1−k)/2}`. -/
theorem two_mul_pow (k : ℕ) : 2 * (Real.sqrt 2 / 2) ^ (k + 1) = (2 : ℝ) ^ ((1 - (k : ℝ)) / 2) := by
  have h : Real.sqrt 2 / 2 = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (-(1 : ℝ) / 2) = 1 / 2 - 1 by norm_num,
      Real.rpow_sub (by norm_num), Real.rpow_one]
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    show (1 - (k : ℝ)) / 2 = 1 + (-(1 : ℝ) / 2) * ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]

theorem ab_pow (r : ℂ) (X : ℂ) (a b : ℕ) :
    (r * exp X) ^ a * (r * exp (-X)) ^ b = r ^ (a + b) * exp (((a : ℂ) - b) * X) := by
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    show r ^ a * exp (a * X) * (r ^ b * exp (b * -X)) =
      (r ^ a * r ^ b) * (exp (a * X) * exp (b * -X)) by ring, ← Complex.exp_add, ← pow_add]
  congr 2; ring

/-- [Bổ đề sign] `Ec(l,k) = 2^{(1−k)/2} cos(π(2l − k − 1)/4)` với `l ≤ k`. -/
theorem Ec_eq (l k : ℕ) (hl : l ≤ k) :
    Ec l k = (((2 : ℝ) ^ ((1 - (k : ℝ)) / 2) *
      Real.cos (π * (2 * (l : ℝ) - k - 1) / 4) : ℝ) : ℂ) := by
  set r : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  set X : ℂ := ((π / 4 : ℝ) : ℂ) * I
  have hα : α = r * exp X := alpha_eq
  have hβ : β = r * exp (-X) := beta_eq
  have h1 : Ec l k = α ^ l * β ^ (k - l + 1) + α ^ (k - l + 1) * β ^ l := by
    unfold Ec; ring
  rw [h1, hα, hβ, ab_pow, ab_pow, show l + (k - l + 1) = k + 1 by omega,
    show k - l + 1 + l = k + 1 by omega, ← mul_add]
  have c1 : ((l : ℂ) - ((k - l + 1 : ℕ) : ℂ)) * X =
      (((π * (2 * (l : ℝ) - k - 1) / 4 : ℝ) : ℂ)) * I := by
    simp only [X]; push_cast [Nat.cast_sub hl]; ring
  have c2 : (((k - l + 1 : ℕ) : ℂ) - (l : ℂ)) * X =
      -((((π * (2 * (l : ℝ) - k - 1) / 4 : ℝ) : ℂ)) * I) := by
    simp only [X]; push_cast [Nat.cast_sub hl]; ring
  rw [c1, c2, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos, ← two_mul_pow k]
  simp only [r]
  push_cast
  ring

/-- [Bổ đề sign] Công thức (signs):
`e_{m₁} ⋆ ⋯ ⋆ e_{m_k} = Σ_{σ ∈ {±1}^k} 2^{(1−k)/2} cos(π(2l(σ) − k − 1)/4) e_{Σσᵢmᵢ}`. -/
theorem signs (ms : List ℤ) :
    hpL (ms.map e) = ∑ σ : Fin ms.length → Bool,
      (((2 : ℝ) ^ ((1 - (ms.length : ℝ)) / 2) *
        Real.cos (π * (2 * (lc σ : ℝ) - ms.length - 1) / 4) : ℝ) : ℂ) • e (ss ms σ) := by
  rw [signs_ab]
  exact Finset.sum_congr rfl fun σ _ => by rw [Ec_eq _ _ (lc_le σ)]


/-! ### Trọng đối xứng: `ν_k ≤ C^{⌊k/2⌋}` -/

/-- Hệ số thực `2^{(1−k)/2} cos(π(2l−k−1)/4)`. -/
noncomputable def Er (l k : ℕ) : ℝ := (2 : ℝ) ^ ((1 - (k : ℝ)) / 2) * Real.cos (π * (2 * (l : ℝ) - k - 1) / 4)

theorem R_sq (n : ℕ) : ((2 : ℝ) ^ ((1 - (n : ℝ)) / 2)) ^ 2 = 2 / 2 ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    show (1 - (n : ℝ)) / 2 * ((2 : ℕ) : ℝ) = 1 - n by push_cast; ring,
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one, Real.rpow_natCast]

/-- Cặp `σ, −σ`: `|c(l)| + |c(k−l)| ≤ 2 · 2^{⌊k/2⌋}/2^k`. -/
theorem pair_coef (l n : ℕ) (hl : l ≤ n) :
    |Er l n| + |Er (n - l) n| ≤ 2 * 2 ^ (n / 2) / 2 ^ n := by
  set R := (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  set x := π * (2 * (l : ℝ) - n - 1) / 4 with hx
  have hy : π * (2 * ((n - l : ℕ) : ℝ) - n - 1) / 4 = -(x + π / 2) := by
    rw [hx]; push_cast [Nat.cast_sub hl]; ring
  have e1 : |Er l n| = R * |Real.cos x| := by
    unfold Er; rw [abs_mul, abs_of_pos hR0]
  have e2 : |Er (n - l) n| = R * |Real.sin x| := by
    unfold Er; rw [hy, Real.cos_neg, Real.cos_add_pi_div_two, abs_mul, abs_of_pos hR0, abs_neg]
  rw [e1, e2, ← mul_add]
  have hS : 0 ≤ R * (|Real.cos x| + |Real.sin x|) := by positivity
  have hT : (0:ℝ) ≤ 2 * 2 ^ (n / 2) / 2 ^ n := by positivity
  apply (pow_le_pow_iff_left₀ hS hT (by norm_num : (2 : ℕ) ≠ 0)).1
  have hsq : (|Real.cos x| + |Real.sin x|) ^ 2 = 1 + |Real.sin (2 * x)| := by
    rw [add_sq, sq_abs, sq_abs, Real.sin_two_mul, abs_mul, abs_mul]
    have := Real.cos_sq_add_sin_sq x
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]; nlinarith
  rw [mul_pow, hsq, hR, R_sq]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · -- `n = 2j`: dùng `|sin| ≤ 1`
    have hs := Real.abs_sin_le_one (2 * x)
    have hj : 2 * j / 2 = j := by omega
    rw [hj]
    have h4 : (2 : ℝ) ^ (2 * j) = (2 ^ j) ^ 2 := by rw [pow_mul']
    rw [h4, div_pow, mul_pow]
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have e : (2 : ℝ) ^ 2 * (2 ^ j) ^ 2 / ((2 ^ j) ^ 2) ^ 2 = 4 / (2 ^ j) ^ 2 := by
      field_simp; norm_num
    rw [e, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · -- `n = 2j+1`: `sin(2x) = sin((l − j − 1)π) = 0`
    have h2x : 2 * x = ((l : ℤ) - j - 1 : ℤ) * π := by
      rw [hx]; push_cast; ring
    rw [h2x, Real.sin_int_mul_pi, abs_zero, add_zero]
    have hj : (2 * j + 1) / 2 = j := by omega
    rw [hj, pow_succ, pow_mul']
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    field_simp
    ring_nf
    exact le_refl _

/-- `‖Σ_σ f σ‖ ≤ Σ_σ ‖f σ‖`. -/
theorem wn_sum_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) {ι : Type*} (s : Finset ι) (f : ι → L) :
    wn w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wn w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wn_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (wn_add_le hw _ _).trans (add_le_add_right ih _)

section SgnSum

variable (w : ℤ → ℝ)

/-- Double sums: `Σ_{i,j} w(T i + Z j) ≤ (Σ_i w(T i))(Σ_j w(Z j))`. -/
theorem sum_sum_le (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → ℤ) (Z : κ → ℤ) :
    ∑ i, ∑ j, w (T i + Z j) ≤ (∑ i, w (T i)) * (∑ j, w (Z j)) := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsub _ _

/-- The four values `±p ± q`: their sum is `2(w(p+q)+w(p-q))` for symmetric `w`. -/
theorem four_values (hsym : ∀ n, w (-n) = w n) (p q : ℤ) :
    w (p + q) + w (-(p + q)) + w (p - q) + w (q - p) = 2 * (w (p + q) + w (p - q)) := by
  rw [hsym, show q - p = -(p - q) by ring, hsym]; ring

/-- `sgnSum w c [y₁,…,y_k] = Σ_{ε ∈ {±1}^k} w(c + Σ ε_i y_i)`. -/
noncomputable def sgnSum : ℤ → List ℤ → ℝ
  | c, [] => w c
  | c, y :: ys => sgnSum (c + y) ys + sgnSum (c - y) ys

/-- Faithfulness of the recursive definition: it is the sum over all sign vectors. -/
theorem sgnSum_eq_sum (c : ℤ) (ys : List ℤ) :
    sgnSum w c ys = ∑ ε : Fin ys.length → Bool,
      w (c + ∑ i, (if ε i then ys.get i else -ys.get i)) := by
  induction ys generalizing c with
  | nil => simp [sgnSum]
  | cons y ys ih =>
    rw [sgnSum, ih, ih]
    show _ = ∑ ε : Fin (ys.length + 1) → Bool,
      w (c + ∑ i, (if ε i then (y :: ys).get i else -(y :: ys).get i))
    rw [← (Fin.consEquiv (fun _ : Fin (ys.length + 1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hget : ∀ x : Fin ys.length, (y :: ys).get x.succ = ys.get x := fun x => by
      simp [List.get_eq_getElem, Fin.val_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.get_cons_zero, Bool.false_eq_true, ↓reduceIte, hget]
    congr 1
    · refine Finset.sum_congr rfl fun ε _ => ?_; congr 1; first | rfl | ring
    · refine Finset.sum_congr rfl fun ε _ => ?_; congr 1; first | rfl | ring

theorem sgnSum_nonneg (hw0 : ∀ n, 0 ≤ w n) (c : ℤ) (ys : List ℤ) : 0 ≤ sgnSum w c ys := by
  induction ys generalizing c with
  | nil => exact hw0 c
  | cons y ys ih => exact add_nonneg (ih _) (ih _)

/-- Shift: `Σ_ε w(c + d + ε·y) ≤ w(d) Σ_ε w(c + ε·y)`. -/
theorem sgnSum_shift (hw0 : ∀ n, 0 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (ys : List ℤ) : ∀ c d, sgnSum w (c + d) ys ≤ w d * sgnSum w c ys := by
  induction ys with
  | nil => intro c d; simp only [sgnSum]; rw [add_comm, mul_comm]; nlinarith [hsub d c]
  | cons y ys ih =>
    intro c d
    simp only [sgnSum]
    rw [show c + d + y = (c + y) + d by ring, show c + d - y = (c - y) + d by ring, mul_add]
    exact add_le_add (ih _ _) (ih _ _)

/-- Two-step inequality: `Σ_ε(p,q,y) ≤ (w(p+q)+w(p-q)+w(q-p)+w(-p-q)) Σ_ε(y)`. -/
theorem two_step (hw0 : ∀ n, 0 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (p q : ℤ) (ys : List ℤ) :
    sgnSum w 0 (p :: q :: ys) ≤
      (w (p + q) + w (p - q) + w (q - p) + w (-p - q)) * sgnSum w 0 ys := by
  simp only [sgnSum]
  have h := sgnSum_shift w hw0 hsub ys 0
  simp only [zero_add] at h
  rw [show (0:ℤ) + p + q = p + q by ring, show (0:ℤ) + p - q = p - q by ring,
    show (0:ℤ) - p + q = q - p by ring, show (0:ℤ) - p - q = -p - q by ring]
  have := h (p + q); have := h (p - q); have := h (q - p); have := h (-p - q)
  nlinarith

/-- Two-step inequality for symmetric weights: `Σ_ε(p,q,y) ≤ 2(w(p+q)+w(p-q)) Σ_ε(y)`. -/
theorem two_step_symm (hw0 : ∀ n, 0 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hsym : ∀ n, w (-n) = w n) (p q : ℤ) (ys : List ℤ) :
    sgnSum w 0 (p :: q :: ys) ≤ 2 * (w (p + q) + w (p - q)) * sgnSum w 0 ys := by
  have h := two_step w hw0 hsub p q ys
  have e1 : w (q - p) = w (p - q) := by rw [show q - p = -(p - q) by ring, hsym]
  have e2 : w (-p - q) = w (p + q) := by rw [show -p - q = -(p + q) by ring, hsym]
  rw [e1, e2] at h
  exact h.trans (le_of_eq (by ring))

/-- Main estimate: if `w(p+q)+w(p-q) ≤ C w(p) w(q)` for all `p,q ≠ 0`, then for every
list `y` of nonzero integers of length `k`,
`2^{⌊k/2⌋} Σ_ε w(ε·y) ≤ 2^k C^{⌊k/2⌋} ∏ w(y_i)`,
i.e. `2^{⌊k/2⌋} 𝔼_ε w(ε·y) ≤ C^{⌊k/2⌋} ∏ w(y_i)`. -/
theorem main_bound (hw0 : ∀ n, 0 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hsym : ∀ n, w (-n) = w n) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ p q : ℤ, p ≠ 0 → q ≠ 0 → w (p + q) + w (p - q) ≤ C * w p * w q) :
    ∀ ys : List ℤ, ys ≠ [] → (∀ y ∈ ys, y ≠ 0) →
      (2:ℝ) ^ (ys.length / 2) * sgnSum w 0 ys ≤
        (2:ℝ) ^ ys.length * C ^ (ys.length / 2) * (ys.map w).prod := by
  intro ys
  induction ys using List.twoStepInduction with
  | nil => intro h; exact absurd rfl h
  | singleton a =>
    intro _ _
    have e : sgnSum w 0 [a] = 2 * w a := by
      simp only [sgnSum]; rw [zero_add, zero_sub, hsym]; ring
    rw [e]
    simp only [List.length_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num
  | cons_cons a b rest ih2 _ =>
    intro _ hpos
    have ha : a ≠ 0 := hpos a (by simp)
    have hb : b ≠ 0 := hpos b (by simp)
    have hab := hC a b ha hb
    have hts := two_step_symm w hw0 hsub hsym a b rest
    have hwa := hw0 a; have hwb := hw0 b
    by_cases hr : rest = []
    · subst hr
      have e1 : w (-a + b) = w (a - b) := by rw [show -a + b = -(a - b) by ring, hsym]
      have e2 : w (-a - b) = w (a + b) := by rw [show -a - b = -(a + b) by ring, hsym]
      have e0 : sgnSum w 0 [a, b] = 2 * (w (a + b) + w (a - b)) := by
        simp only [sgnSum]; rw [zero_add, zero_sub, e1, e2]; ring
      rw [e0]
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]
      norm_num
      nlinarith
    · have ih := ih2 hr (fun y hy => hpos y (by simp [hy]))
      set k := rest.length
      have hlen : (a :: b :: rest).length = k + 2 := by simp [k]
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [hlen, hdiv]
      simp only [List.map_cons, List.prod_cons]
      have hS := sgnSum_nonneg w hw0 0 rest
      have hP : 0 ≤ (rest.map w).prod :=
        List.prod_nonneg (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact hw0 y)
      have h2k : (0:ℝ) < 2 ^ (k / 2) := by positivity
      calc (2:ℝ) ^ (k / 2 + 1) * sgnSum w 0 (a :: b :: rest)
          ≤ 2 ^ (k / 2 + 1) * (2 * (w (a + b) + w (a - b)) * sgnSum w 0 rest) :=
            mul_le_mul_of_nonneg_left hts (by positivity)
        _ ≤ 2 ^ (k / 2 + 1) * (2 * (C * w a * w b) * sgnSum w 0 rest) := by
            gcongr
        _ = (4 * C * w a * w b) * (2 ^ (k / 2) * sgnSum w 0 rest) := by ring
        _ ≤ (4 * C * w a * w b) * (2 ^ k * C ^ (k / 2) * (rest.map w).prod) :=
            mul_le_mul_of_nonneg_left ih
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) hwa) hwb)
        _ = 2 ^ (k + 2) * C ^ (k / 2 + 1) * (w a * (w b * (rest.map w).prod)) := by ring


end SgnSum

/-- [Bổ đề sign] Với `w` đối xứng và các chỉ số khác không:
`‖e_{m₁} ⋆ ⋯ ⋆ e_{m_k}‖ ≤ C^{⌊k/2⌋} ∏ w(mᵢ)` (qua (signs) và (signavg)). -/
theorem atoms_sym {w : ℤ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hsym : ∀ n, w (-n) = w n) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ p q : ℤ, p ≠ 0 → q ≠ 0 → w (p + q) + w (p - q) ≤ C * w p * w q)
    (ms : List ℤ) (hne : ms ≠ []) (hnz : ∀ m ∈ ms, m ≠ 0) :
    wn w (hpL (ms.map e)) ≤ C ^ (ms.length / 2) * (ms.map w).prod := by
  rw [signs]
  have hE : wn w (∑ σ : Fin ms.length → Bool, (((2 : ℝ) ^ ((1 - (ms.length : ℝ)) / 2) *
        Real.cos (π * (2 * (lc σ : ℝ) - ms.length - 1) / 4) : ℝ) : ℂ) • e (ss ms σ)) ≤
      ∑ σ : Fin ms.length → Bool, |Er (lc σ) ms.length| * w (ss ms σ) := by
    refine (wn_sum_le hw0 _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [wn_smul, wn_e, Complex.norm_real, Real.norm_eq_abs]; rfl
  set n := ms.length with hn
  set g : (Fin n → Bool) → ℝ := fun σ => |Er (lc σ) n| * w (ss ms σ) with hg
  have hgsum : ∑ σ, g (flip σ) = ∑ σ, g σ := flip.sum_comp g
  have hpair : ∀ σ, g σ + g (flip σ) ≤ (2 * 2 ^ (n / 2) / 2 ^ n) * w (ss ms σ) := by
    intro σ
    have h1 : g (flip σ) = |Er (n - lc σ) n| * w (ss ms σ) := by
      simp only [hg]; rw [lc_flip, ss_flip, hsym]
    rw [h1]
    simp only [hg]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (pair_coef _ _ (lc_le σ)) (hw0 _)
  have h2 : ∑ σ, g σ + ∑ σ, g (flip σ) ≤ (2 * 2 ^ (n / 2) / 2 ^ n) * ∑ σ, w (ss ms σ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => hpair σ
  have h3 := main_bound w hw0 hsub hsym C hC0 hC ms hne hnz
  rw [sgnSum_eq_sum w] at h3
  simp only [zero_add] at h3
  have h3' : (2:ℝ) ^ (n / 2) * ∑ σ, w (ss ms σ) ≤ 2 ^ n * C ^ (n / 2) * (ms.map w).prod := h3
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h4 : (2 * 2 ^ (n / 2) / 2 ^ n) * ∑ σ, w (ss ms σ) ≤ 2 * (C ^ (n / 2) * (ms.map w).prod) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith
  have hE' : wn w (∑ σ : Fin n → Bool, (((2 : ℝ) ^ ((1 - (n : ℝ)) / 2) *
        Real.cos (π * (2 * (lc σ : ℝ) - n - 1) / 4) : ℝ) : ℂ) • e (ss ms σ)) ≤ ∑ σ, g σ := hE
  rw [hgsum] at h2
  linarith

/-! ### Bỏ các thừa số đơn vị và mở rộng đa tuyến tính -/

theorem hpL_filter (ms : List ℤ) :
    hpL (ms.map e) = hpL ((ms.filter (fun m => m ≠ 0)).map e) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases hm : m = 0
    · subst hm
      rw [List.filter_cons_of_neg (by simp), List.map_cons, hpL, e_zero, hp_one_left, ih]
    · rw [List.filter_cons_of_pos (by simpa using hm), List.map_cons, List.map_cons, hpL, hpL, ih]

theorem prod_filter {w : ℤ → ℝ} (hw0 : w 0 = 1) (ms : List ℤ) :
    (ms.map w).prod = ((ms.filter (fun m => m ≠ 0)).map w).prod := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases hm : m = 0
    · subst hm
      rw [List.filter_cons_of_neg (by simp), List.map_cons, List.prod_cons, hw0, one_mul, ih]
    · rw [List.filter_cons_of_pos (by simpa using hm), List.map_cons, List.map_cons,
        List.prod_cons, List.prod_cons, ih]

theorem hpL_add (P : List L) (u u' : L) (us : List L) :
    hpL (P ++ (u + u') :: us) = hpL (P ++ u :: us) + hpL (P ++ u' :: us) := by
  induction P with
  | nil => simp only [List.nil_append, hpL, hp_add_left]
  | cons p P ih => simp only [List.cons_append, hpL, ih, hp_add_right]

theorem hpL_smul (P : List L) (c : ℂ) (u : L) (us : List L) :
    hpL (P ++ (c • u) :: us) = c • hpL (P ++ u :: us) := by
  induction P with
  | nil => simp only [List.nil_append, hpL, hp_smul_left]
  | cons p P ih => simp only [List.cons_append, hpL, ih, hp_smul_right]

/-- Mở rộng đa tuyến tính: cận trên các bộ nguyên tử độ dài `k` kéo theo cận cho mọi bộ
`k` dãy có giá hữu hạn (đẳng thức (atoms)). -/
theorem multi_of_atoms {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (k : ℕ) (M : ℝ)
    (h : ∀ ms : List ℤ, ms.length = k → wn w (hpL (ms.map e)) ≤ M * (ms.map w).prod) :
    ∀ us : List L, us.length = k → wn w (hpL us) ≤ M * (us.map (wn w)).prod := by
  have key : ∀ (us : List L) (pre : List ℤ), pre.length + us.length = k →
      wn w (hpL (pre.map e ++ us)) ≤ M * (pre.map w).prod * (us.map (wn w)).prod := by
    intro us
    induction us with
    | nil =>
      intro pre hl
      simp only [List.append_nil, List.map_nil, List.prod_nil, mul_one]
      exact h pre (by simpa using hl)
    | cons u us ih =>
      intro pre hl
      have hT := lin_bound hw (fun u => hpL (pre.map e ++ u :: us))
        (fun a b => hpL_add _ a b us) (fun c a => hpL_smul _ c a us)
        (M * (pre.map w).prod * (us.map (wn w)).prod) (fun n => by
          have := ih (pre ++ [n]) (by simp at hl ⊢; omega)
          simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.singleton_append, List.prod_append, List.prod_cons, List.prod_nil,
            mul_one] at this
          linarith [show M * ((pre.map w).prod * w n) * (us.map (wn w)).prod =
            M * (pre.map w).prod * (us.map (wn w)).prod * w n by ring]) u
      simp only [List.map_cons, List.prod_cons]
      linarith [show M * (pre.map w).prod * (us.map (wn w)).prod * wn w u =
        M * (pre.map w).prod * (wn w u * (us.map (wn w)).prod) by ring]
  intro us hl
  have := key us [] (by simpa using hl)
  simpa using this


/-! ### Kết luận của Bổ đề sign -/

/-- Với `w` đối xứng, `C_w` (phần tử nhỏ nhất của `bilinBounds`) chặn các cặp nguyên tử:
`w(p+q) + w(p−q) ≤ C w(p) w(q)` với `p, q ≠ 0`. -/
theorem pair_of_Cw {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsym : ∀ n, w (-n) = w n)
    {C : ℝ} (hC : IsLeast (bilinBounds w) C) (p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    w (p + q) + w (p - q) ≤ C * w p * w q := by
  have hr := (ratio_le_of_mem hw hw0 hC.1).2 _ ⟨p, q, hp, hq, rfl⟩
  have dp : d w p = w p := by unfold d; rw [hsym]; exact min_self _
  have dq : d w q = w q := by unfold d; rw [hsym]; exact min_self _
  have hD : D w p q = 2 * (w (p + q) + w (p - q)) := by
    unfold D
    rw [show q - p = -(p - q) by ring, show -p - q = -(p + q) by ring, hsym, hsym]; ring
  rw [dp, dq, hD] at hr
  have hpq : 0 < 2 * w p * w q := by have := hw p; have := hw q; positivity
  rw [div_le_iff₀ hpq] at hr
  linarith

theorem one_le_Cw {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    {C : ℝ} (hC : IsLeast (bilinBounds w) C) : 1 ≤ C := (ratio_le_of_mem hw hw0 hC.1).1

/-- [Bổ đề sign] Với `w` dưới nhân tựa, đối xứng, `w ≥ 1`, `w(0) = 1` và `C = C_w`:
`‖u₁ ⋆ ⋯ ⋆ u_k‖_{1,w} ≤ C^{⌊k/2⌋} ∏ ‖uᵢ‖_{1,w}` với mọi `k` và mọi dãy có giá hữu hạn,
tức `ν_k ≤ C^{⌊k/2⌋}`. -/
theorem sign_nu {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) (hsym : ∀ n, w (-n) = w n)
    {C : ℝ} (hC : IsLeast (bilinBounds w) C) (us : List L) :
    wn w (hpL us) ≤ C ^ (us.length / 2) * (us.map (wn w)).prod := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  have hC1 := one_le_Cw hw hw0 hC
  refine multi_of_atoms hw' us.length _ ?_ us rfl
  intro ms hlen
  rw [hpL_filter, prod_filter hw0]
  set ms' := ms.filter (fun m => m ≠ 0)
  have hle : ms'.length ≤ ms.length := List.length_filter_le _ _
  have hP : 0 ≤ (ms'.map w).prod :=
    List.prod_nonneg (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact hw' y)
  have hpow : C ^ (ms'.length / 2) ≤ C ^ (us.length / 2) :=
    pow_le_pow_right₀ hC1 (Nat.div_le_div_right (hlen ▸ hle))
  by_cases hne : ms' = []
  · rw [hne]
    simp only [List.map_nil, hpL, List.prod_nil, mul_one]
    rw [← e_zero, wn_e, hw0]
    exact one_le_pow₀ hC1
  · have hnz : ∀ m ∈ ms', m ≠ 0 := fun m hm => by
      simpa using (List.mem_filter.1 hm).2
    have := atoms_sym hw' hsub hsym C (by linarith) (pair_of_Cw hw hw0 hsym hC) ms' hne hnz
    exact this.trans (mul_le_mul_of_nonneg_right hpow hP)

/-- Tập các hằng số `K ≥ 0` với `‖u₁ ⋆ ⋯ ⋆ u_k‖ ≤ K^k ∏‖uᵢ‖` cho mọi `k`; `K_w` là phần tử
nhỏ nhất. -/
def KBounds (w : ℤ → ℝ) : Set ℝ :=
  {K | 0 ≤ K ∧ ∀ us : List L, wn w (hpL us) ≤ K ^ us.length * (us.map (wn w)).prod}

/-- [Bổ đề sign] Với trọng đối xứng: `K_w = √C_w`. -/
theorem sign_K {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) (hsym : ∀ n, w (-n) = w n)
    {C : ℝ} (hC : IsLeast (bilinBounds w) C) :
    IsLeast (KBounds w) (Real.sqrt C) := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  have hC1 := one_le_Cw hw hw0 hC
  have hs1 : 1 ≤ Real.sqrt C := Real.one_le_sqrt.2 hC1
  refine ⟨⟨Real.sqrt_nonneg _, fun us => ?_⟩, ?_⟩
  · have h := sign_nu hw hw0 hsub hsym hC us
    have hP : 0 ≤ (us.map (wn w)).prod :=
      List.prod_nonneg (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact wn_nonneg hw' y)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hP)
    have hk : us.length = 2 * (us.length / 2) + us.length % 2 := (Nat.div_add_mod _ 2).symm
    calc C ^ (us.length / 2) = (Real.sqrt C ^ 2) ^ (us.length / 2) := by
          rw [Real.sq_sqrt (by linarith)]
      _ = Real.sqrt C ^ (2 * (us.length / 2)) * 1 := by rw [← pow_mul, mul_one]
      _ ≤ Real.sqrt C ^ (2 * (us.length / 2)) * Real.sqrt C ^ (us.length % 2) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hs1) (by positivity)
      _ = Real.sqrt C ^ us.length := by rw [← pow_add, ← hk]
  · rintro K ⟨hK0, hK⟩
    have hmem : K ^ 2 ∈ bilinBounds w := by
      intro u v
      have := hK [u, v]
      simp only [hpL, hp_one_right, List.length_cons, List.length_nil, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
      norm_num at this
      linarith [show K ^ 2 * (wn w u * wn w v) = K ^ 2 * wn w u * wn w v by ring]
    have := hC.2 hmem
    calc Real.sqrt C ≤ Real.sqrt (K ^ 2) := Real.sqrt_le_sqrt this
      _ = K := Real.sqrt_sq hK0

#print axioms signs
#print axioms atoms_sym
#print axioms sign_nu
#print axioms sign_K

end S2S3a.Sign
