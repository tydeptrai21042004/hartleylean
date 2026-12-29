import KQ6_6_DinhLy_jet_rate
import KQ6_7g_BoSung_jet_hatk
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Luật dịch bậc `β_{s+1,κ+1} = β_{s,κ}`

* `beta_shift`: với mọi `s > 0`, `κ > s`;
* `beta_reduce`: với `m < s < m + 1`, `β_{s,κ} = β_{s−m,κ−m}`: hằng số chỉ phụ thuộc phần lẻ của `s` và `κ − m`.

Chiều `≤`: tích phân từ `0`. Chiều `≥`: sai phân đối xứng, rồi chứng minh phần đa thức bậc `< ⌈s⌉` sinh ra là nhỏ
nhờ cận đều `|K_λ(x)| ≤ C|x|^s` (`Kf_unif`) và tính tương đương chuẩn trên không gian đa thức (`PL_small`).
-/

open Real Finset Filter Topology

namespace AS

/-- `P_{κ+1}(u + π/2) = ε P_κ(u)`, `ε = ±1`. -/
theorem Pk_succ (κ : ℕ) : ∃ ε : ℝ, ε * ε = 1 ∧ |ε| = 1 ∧ ∀ u, Pk (κ + 1) (u + π / 2) = ε * Pk κ u := by
  by_cases h : Even κ
  · have h1 : ¬ Even (κ + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
    refine ⟨1, by norm_num, by norm_num, fun u => ?_⟩
    unfold Pk; rw [ite_eq_right h1, ite_eq_left h, sin_add_pi_div_two, one_mul]
  · have h1 : Even (κ + 1) := by rw [Nat.even_add_one]; exact h
    refine ⟨-1, by norm_num, by norm_num, fun u => ?_⟩
    unfold Pk; rw [ite_eq_left h1, ite_eq_right h, cos_add_pi_div_two]; ring

/-- Phần Taylor bị trừ đi. -/
noncomputable def tay (κ ν : ℕ) (u : ℝ) : ℝ := ∑ j ∈ Finset.range ν, iteratedDeriv j (Pk κ) 0 * u ^ j / (j.factorial : ℝ)

theorem tay_PL (κ ν : ℕ) (l : ℝ) : (fun x => tay κ ν (l * x)) ∈ Hat.PL ν := by
  have : (fun x => tay κ ν (l * x)) = ∑ i ∈ Finset.range ν,
      (iteratedDeriv i (Pk κ) 0 * l ^ i / (i.factorial : ℝ)) • fun u : ℝ => u ^ i := by
    funext x
    simp only [tay, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Hat.PL.pow (Finset.mem_range.1 hi))

theorem Kf_tay (s : ℝ) (κ : ℕ) (l x : ℝ) : Kf s κ l x = l ^ (-s) * (Pk κ (l * x) - tay κ ⌈s⌉₊ (l * x)) := rfl

theorem tay_deriv {κ : ℕ} {ε : ℝ} (hε : ∀ u, Pk (κ + 1) (u + π / 2) = ε * Pk κ u) (ν : ℕ) (u : ℝ) :
    HasDerivAt (tay (κ + 1) (ν + 1)) (ε * tay κ ν u) u := by
  have h1 : tay (κ + 1) (ν + 1) = fun u => (∑ j ∈ Finset.range ν,
      iteratedDeriv (j + 1) (Pk (κ + 1)) 0 * u ^ (j + 1) / ((j + 1).factorial : ℝ)) +
      iteratedDeriv 0 (Pk (κ + 1)) 0 * u ^ 0 / ((0:ℕ).factorial : ℝ) := by
    funext u; unfold tay; rw [Finset.sum_range_succ']
  rw [h1]
  have h2 : HasDerivAt (fun u : ℝ => ∑ j ∈ Finset.range ν,
      iteratedDeriv (j + 1) (Pk (κ + 1)) 0 * u ^ (j + 1) / ((j + 1).factorial : ℝ)) (ε * tay κ ν u) u := by
    unfold tay
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun j _ => ?_
    refine (((hasDerivAt_pow (j + 1) u).const_mul (iteratedDeriv (j + 1) (Pk (κ + 1)) 0)).div_const _).congr_deriv ?_
    have e : iteratedDeriv (j + 1) (Pk (κ + 1)) 0 = ε * iteratedDeriv j (Pk κ) 0 := by
      rw [Pk_iter, Pk_iter, ← hε]; congr 1; push_cast; ring
    have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    rw [e, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    field_simp
  have h3 := h2.add_const (iteratedDeriv 0 (Pk (κ + 1)) 0 * (1:ℝ) / ((0:ℕ).factorial : ℝ))
  simpa only [pow_zero] using h3

theorem ceil_succ {s : ℝ} (hs : 0 ≤ s) : ⌈s + 1⌉₊ = ⌈s⌉₊ + 1 := Nat.ceil_add_one hs

theorem rpow_neg_succ {l : ℝ} (hl : 0 < l) (s : ℝ) : l ^ (-(s + 1)) * l = l ^ (-s) := by
  rw [← rpow_add_one hl.ne']; congr 1; ring

theorem Kf_succ_deriv {s : ℝ} (hs : 0 ≤ s) {κ : ℕ} {ε : ℝ} (hε : ∀ u, Pk (κ + 1) (u + π / 2) = ε * Pk κ u)
    {l : ℝ} (hl : 0 < l) (x : ℝ) : HasDerivAt (Kf (s + 1) (κ + 1) l) (ε * Kf s κ l x) x := by
  have hx : HasDerivAt (fun x : ℝ => l * x) l x := by simpa using (hasDerivAt_id x).const_mul l
  have h1 : HasDerivAt (fun x => Pk (κ + 1) (l * x)) (ε * Pk κ (l * x) * l) x := by
    have := (Pk_deriv (κ + 1) (l * x)).comp x hx
    rwa [hε] at this
  have h2 : HasDerivAt (fun x => tay (κ + 1) (⌈s⌉₊ + 1) (l * x)) (ε * tay κ ⌈s⌉₊ (l * x) * l) x :=
    (tay_deriv hε ⌈s⌉₊ (l * x)).comp x hx
  have e : Kf (s + 1) (κ + 1) l = fun x => l ^ (-(s + 1)) * (Pk (κ + 1) (l * x) - tay (κ + 1) (⌈s⌉₊ + 1) (l * x)) := by
    funext x; rw [Kf_tay, ceil_succ hs]
  rw [e, Kf_tay]
  refine ((h1.sub h2).const_mul (l ^ (-(s + 1)))).congr_deriv ?_
  rw [← rpow_neg_succ hl s]; ring

theorem Kf_zero {s : ℝ} (hν : 0 < ⌈s⌉₊) (κ : ℕ) (l : ℝ) : Kf s κ l 0 = 0 := by
  rw [Kf_tay, mul_zero]
  have : tay κ ⌈s⌉₊ 0 = Pk κ 0 := by
    unfold tay
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hν) fun j _ hj => by rw [zero_pow hj]; ring]
    simp
  rw [this, sub_self, mul_zero]

theorem pr_deriv (κ : ℕ) (x : ℝ) : HasDerivAt (pr (κ + 1)) (pr κ x) x := by
  have h : HasDerivAt (fun x : ℝ => x ^ (κ + 1) / ((κ + 1).factorial : ℝ)) (x ^ κ / (κ.factorial : ℝ)) x := by
    refine ((hasDerivAt_pow (κ + 1) x).div_const _).congr_deriv ?_
    have hj : ((κ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (κ.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]; field_simp
  exact h

/-- Biểu diễn với hệ số thực. -/
theorem InB.real {s : ℝ} {κ : ℕ} {r : ℝ} (h : InB s κ r (pk κ)) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (a l : Fin N → ℝ), (∀ j, 0 < l j) ∧ ∑ j, |a j| ≤ r ∧
      ∀ x : ℝ, |x| ≤ 1 / 2 → |∑ j, a j * Kf s κ (l j) x - pr κ x| ≤ η := by
  obtain ⟨N, a, l, h1, h2, h3⟩ := h η hη
  refine ⟨N, fun j => (a j).re, l, h1, (Finset.sum_le_sum fun j _ => Complex.abs_re_le_norm _).trans h2, fun x hx => ?_⟩
  have h4 := (Complex.abs_re_le_norm _).trans (h3 x hx)
  have e : (∑ j, a j * (Kf s κ (l j) x : ℂ) - pk κ x).re = ∑ j, (a j).re * Kf s κ (l j) x - pr κ x := by
    rw [pr_pk, Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
    simp only [Complex.re_mul_ofReal]
  rwa [e] at h4

theorem InB.of_real {s : ℝ} {κ : ℕ} {r : ℝ} (h : ∀ η > 0, ∃ (N : ℕ) (a l : Fin N → ℝ), (∀ j, 0 < l j) ∧ ∑ j, |a j| ≤ r ∧
      ∀ x : ℝ, |x| ≤ 1 / 2 → |∑ j, a j * Kf s κ (l j) x - pr κ x| ≤ η) : InB s κ r (pk κ) := fun η hη => by
  obtain ⟨N, a, l, h1, h2, h3⟩ := h η hη
  refine ⟨N, fun j => (a j : ℂ), l, h1, by simpa only [Complex.norm_real, Real.norm_eq_abs] using h2, fun x hx => ?_⟩
  have e : ∑ j, (a j : ℂ) * (Kf s κ (l j) x : ℂ) - pk κ x = ((∑ j, a j * Kf s κ (l j) x - pr κ x : ℝ) : ℂ) := by
    rw [pr_pk]; push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs]; exact h3 x hx

/-- Tích phân: `p_κ ∈ rB_{s,κ} ⇒ p_{κ+1} ∈ rB_{s+1,κ+1}`. -/
theorem InB_up {s : ℝ} (hs : 0 ≤ s) {κ : ℕ} {r : ℝ} (h : InB s κ r (pk κ)) : InB (s + 1) (κ + 1) r (pk (κ + 1)) := by
  obtain ⟨ε, he, he1, hε⟩ := Pk_succ κ
  refine InB.of_real fun η hη => ?_
  obtain ⟨N, a, l, h1, h2, h3⟩ := h.real hη
  refine ⟨N, fun j => ε * a j, l, h1, by simpa only [abs_mul, he1, one_mul] using h2, fun x hx => ?_⟩
  let F : ℝ → ℝ := fun x => ∑ j, ε * a j * Kf (s + 1) (κ + 1) (l j) x - pr (κ + 1) x
  have hF : ∀ y : ℝ, HasDerivAt F (∑ j, a j * Kf s κ (l j) y - pr κ y) y := fun y => by
    refine HasDerivAt.sub (HasDerivAt.fun_sum fun j _ => ?_) (pr_deriv κ y)
    refine ((Kf_succ_deriv hs hε (h1 j) y).const_mul (ε * a j)).congr_deriv ?_
    linear_combination (a j * Kf s κ (l j) y) * he
  have hν : 0 < ⌈s + 1⌉₊ := by rw [ceil_succ hs]; omega
  have h0 : F 0 = 0 := by
    simp only [F, Kf_zero hν, mul_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero]
    show (0:ℝ) ^ (κ + 1) / _ = 0
    rw [zero_pow (Nat.succ_ne_zero κ), zero_div]
  have hx' := abs_le.1 hx
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (C := η) (s := Set.Icc (-(1 / 2) : ℝ) (1 / 2))
    (fun y _ => (hF y).hasDerivWithinAt) (fun y hy => h3 y (abs_le.2 hy)) (convex_Icc _ _)
    (show (0:ℝ) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) by constructor <;> norm_num) (show x ∈ _ from ⟨hx'.1, hx'.2⟩)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this.trans (by nlinarith)

/-- Cận đều theo `λ`: `|K_λ(x)| ≤ (4 + ⌈s⌉)|x|^s`. -/
theorem Kf_unif {s : ℝ} (hs : 0 ≤ s) (κ : ℕ) {l : ℝ} (hl : 0 < l) (x : ℝ) (hx : x ≠ 0) :
    |Kf s κ l x| ≤ (4 + ⌈s⌉₊) * |x| ^ s := by
  have : Fact (0 ≤ s) := ⟨hs⟩
  set ν := ⌈s⌉₊ with hνd
  have hg : ∀ w : ℝ, w ≠ 0 → ‖gr ν w‖ ≤ (4 + ν) * |w| ^ s := fun w hw => by
    have hw0 : 0 < |w| := abs_pos.2 hw
    have hν0 : (0:ℝ) ≤ ν := Nat.cast_nonneg ν
    rcases le_total |w| 1 with h | h
    · have h1 : |w| ^ ν ≤ |w| ^ s := by
        rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_ge hw0 h (Nat.le_ceil s)
      exact (gr_pow ν w).trans (mul_le_mul (by linarith) h1 (by positivity) (by positivity))
    · rcases Nat.eq_zero_or_pos ν with h0 | h0
      · rw [h0]
        have h1 := gr_pow 0 w
        rw [pow_zero, mul_one] at h1
        have h2 : 1 ≤ |w| ^ s := one_le_rpow h hs
        push_cast at h1 ⊢; nlinarith
      · obtain ⟨k, hk⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
        have hks : (k:ℝ) ≤ s := by
          have : k < ⌈s⌉₊ := by omega
          exact (Nat.lt_ceil.1 this).le
        have h1 : |w| ^ k ≤ |w| ^ s := by
          rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le h hks
        have h2 : ‖gr (k + 1) w‖ ≤ (3 + k) * |w| ^ k + |w| ^ k := by
          have e : gr (k + 1) w = gr k w - (Complex.I * w) ^ k / (k.factorial : ℂ) := by rw [gr_succ k w]; ring
          rw [e]
          refine (norm_sub_le _ _).trans (add_le_add (gr_pow k w) ?_)
          rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
          exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k))
        rw [hk]
        have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
        have hp : 0 ≤ |w| ^ s := by positivity
        calc _ ≤ (4 + (k:ℝ)) * |w| ^ k := by linarith
          _ ≤ (4 + (k:ℝ)) * |w| ^ s := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by push_cast; linarith) hp
  have h1 := congrArg norm (it_Kf (s := s) κ l x)
  rw [norm_mul, it_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hl _)] at h1
  have hlx : l * x ≠ 0 := mul_ne_zero hl.ne' hx
  have h2 := hg (l * x) hlx
  have h3 := hg (-(l * x)) (neg_ne_zero.2 hlx)
  rw [abs_neg] at h3
  have h4 : ‖gp κ ν (l * x)‖ ≤ (4 + ν) * |l * x| ^ s := by
    unfold gp
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    linarith
  rw [h1]
  refine (mul_le_mul_of_nonneg_left h4 (rpow_pos_of_pos hl _).le).trans (le_of_eq ?_)
  rw [abs_mul, abs_of_pos hl, mul_rpow hl.le (abs_nonneg _)]
  have : l ^ (-s) * l ^ s = 1 := by rw [← rpow_add hl, neg_add_cancel, rpow_zero]
  linear_combination ((4 + (ν:ℝ)) * |x| ^ s) * this

/-- Tương đương chuẩn trên các đa thức bậc `< k`. -/
theorem PL_norm (k : ℕ) : ∃ A > 0, ∀ (c : Fin k → ℝ) (M : ℝ), (∀ x : ℝ, 0 < |x| → |x| ≤ 1 → |∑ i, c i * x ^ (i:ℕ)| ≤ M) →
    ∀ i, |c i| ≤ A * M := by
  let v : Fin k → ℝ := fun j => ((j:ℕ) + 1 : ℝ) / k
  have hv : Function.Injective v := fun i j h => by
    have hk : (k:ℝ) ≠ 0 := by have := i.pos; positivity
    have : ((i:ℕ) + 1 : ℝ) = (j:ℕ) + 1 := (div_left_inj' hk).1 h
    exact Fin.ext (by exact_mod_cast add_right_cancel this)
  let T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin (Matrix.vandermonde v)
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hv)))
  obtain ⟨K, hK, hA⟩ := T.exists_antilipschitzWith hT
  refine ⟨K, by exact_mod_cast hK, fun c M h i => ?_⟩
  have hk : 0 < k := i.pos
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hTj : ∀ j, T c j = ∑ i, c i * v j ^ (i:ℕ) := fun j => by
    show (Matrix.vandermonde v).mulVec c j = _
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hvb : ∀ j, 0 < |v j| ∧ |v j| ≤ 1 := fun j => by
    have h0 : 0 < v j := by simp only [v]; positivity
    rw [abs_of_pos h0]
    refine ⟨h0, (div_le_one hk').2 ?_⟩
    exact_mod_cast j.2
  have hM : 0 ≤ M := (abs_nonneg _).trans (h _ (hvb i).1 (hvb i).2)
  have h1 : ‖T c‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).2 fun j => by
    rw [hTj, Real.norm_eq_abs]; exact h _ (hvb j).1 (hvb j).2
  have h2 := hA.le_mul_dist c 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h2
  have h3 := norm_le_pi_norm c i
  rw [Real.norm_eq_abs] at h3
  exact h3.trans (h2.trans (mul_le_mul_of_nonneg_left h1 K.2))

/-- Đa thức bậc `< ⌈s⌉` mà `≤ C|x|^s + δ` gần `0` thì nhỏ khi `δ` nhỏ. -/
theorem PL_small {s : ℝ} (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ f ∈ Hat.PL ⌈s⌉₊,
    (∀ x : ℝ, 0 < |x| → |x| ≤ 1 / 4 → |f x| ≤ C * |x| ^ s + δ) → ∀ x : ℝ, |x| ≤ 1 / 2 → |f x| ≤ η := by
  set k := ⌈s⌉₊ with hk
  rcases Nat.eq_zero_or_pos k with h0 | hkpos
  · refine ⟨1, one_pos, fun f hf _ x _ => ?_⟩
    obtain ⟨c, hc⟩ := Hat.PL.coef hf
    have : f x = 0 := by
      rw [hc]; exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
    rw [this, abs_zero]; exact hη.le
  have hsk : ∀ i : Fin k, ((i:ℕ):ℝ) < s := fun i => Nat.lt_ceil.1 i.2
  have hs : 0 < s := (Nat.cast_nonneg _).trans_lt (hsk ⟨0, hkpos⟩)
  obtain ⟨A, hA, hAb⟩ := PL_norm k
  set C' := |C| + 1
  have hC' : 0 < C' := by positivity
  have hkR : (0:ℝ) < k := by exact_mod_cast hkpos
  set τ := η / (k * (A * (2 * C'))) with hτ
  have hτ0 : 0 < τ := by positivity
  -- chọn `ρ`
  obtain ⟨ρ, hρ0, hρ4, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ∀ i : Fin k, ρ ^ (s - (i:ℕ)) ≤ τ := by
    have h1 : ∀ i : Fin k, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ ^ (s - (i:ℕ)) ≤ τ := fun i => by
      have hp : 0 < s - (i:ℕ) := sub_pos.2 (hsk i)
      have hc : ContinuousAt (fun ρ : ℝ => ρ ^ (s - (i:ℕ))) 0 := continuousAt_rpow_const _ _ (Or.inr hp.le)
      have := hc.tendsto
      rw [zero_rpow hp.ne'] at this
      exact ((this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hτ0)).mono fun _ h => h.le
    have h2 := (Filter.eventually_all.2 h1).and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 4 by norm_num))
    obtain ⟨ρ, h3, h4⟩ := h2.exists
    exact ⟨ρ, h4.1, h4.2.le, h3⟩
  refine ⟨C' * ρ ^ s, by positivity, fun f hf h x hx => ?_⟩
  obtain ⟨c, hc⟩ := Hat.PL.coef hf
  have hci : ∀ i, |c i| ≤ A * (2 * C') * τ := fun i => by
    have h1 := hAb (fun i => c i * ρ ^ (i:ℕ)) (2 * C' * ρ ^ s) (fun y hy0 hy => by
      have hyρ : |ρ * y| ≤ ρ := by rw [abs_mul, abs_of_pos hρ0]; exact mul_le_of_le_one_right hρ0.le hy
      have h2 := h (ρ * y) (by rw [abs_mul, abs_of_pos hρ0]; positivity) (hyρ.trans hρ4)
      have e : ∑ i, c i * ρ ^ (i:ℕ) * y ^ (i:ℕ) = f (ρ * y) := by
        rw [hc]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
      rw [e]
      refine h2.trans ?_
      have h3 : |ρ * y| ^ s ≤ ρ ^ s := rpow_le_rpow (abs_nonneg _) hyρ hs.le
      have h4 : C * |ρ * y| ^ s ≤ C' * ρ ^ s :=
        mul_le_mul (by simp only [C']; linarith [le_abs_self C]) h3 (by positivity) hC'.le
      linarith) i
    rw [abs_mul, abs_of_pos (pow_pos hρ0 _)] at h1
    have h5 : ρ ^ s = ρ ^ (s - (i:ℕ)) * ρ ^ (i:ℕ) := by
      rw [← rpow_natCast, ← rpow_add hρ0]; congr 1; ring
    rw [h5] at h1
    have h6 : |c i| * ρ ^ (i:ℕ) ≤ A * (2 * C') * ρ ^ (s - (i:ℕ)) * ρ ^ (i:ℕ) := by linarith
    exact (le_of_mul_le_mul_right h6 (pow_pos hρ0 _)).trans (mul_le_mul_of_nonneg_left (hρ i) (by positivity))
  rw [hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => A * (2 * C') * τ) fun i _ => ?_).trans (le_of_eq ?_))
  · rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (by linarith))).trans (hci i)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hτ]; field_simp

theorem Kf_dil {s : ℝ} (κ : ℕ) {l c : ℝ} (hl : 0 < l) (hc : 0 < c) (x : ℝ) :
    Kf s κ l (c * x) = c ^ s * Kf s κ (l * c) x := by
  rw [Kf_tay, Kf_tay, mul_rpow hl.le hc.le, mul_assoc l c x]
  have : c ^ s * c ^ (-s) = 1 := by rw [← rpow_add hc, add_neg_cancel, rpow_zero]
  linear_combination -(l ^ (-s) * (Pk κ (l * (c * x)) - tay κ ⌈s⌉₊ (l * (c * x)))) * this

/-- Sai phân: `p_{κ+1} ∈ rB_{s+1,κ+1} ⇒ p_κ ∈ r'B_{s,κ}` với mọi `r' > r`. -/
theorem InB_down {s : ℝ} (hs : 0 ≤ s) {κ : ℕ} (hsκ : s < κ) {r r' : ℝ} (hr : 0 < r) (hrr : r < r')
    (hB : InB (s + 1) (κ + 1) r (pk (κ + 1))) : InB s κ r' (pk κ) := by
  obtain ⟨ε, he, he1, hε⟩ := Pk_succ κ
  set ν := ⌈s⌉₊ with hν
  have hνκ : s ≤ κ := hsκ.le
  refine InB.of_real fun η hη => ?_
  obtain ⟨δ, hδ, hsmall⟩ := PL_small (s := s) (1 + r * (4 + ν)) (show 0 < η / 4 by positivity)
  -- chọn `h`
  obtain ⟨h, hh0, hh4, hh1, hh2, hh3⟩ : ∃ h : ℝ, 0 < h ∧ h < 1 / 4 ∧ r * (1 - 2 * h) ^ (s - κ) ≤ r' ∧
      2 * h ≤ min δ (η / 4) ∧ (1 - 2 * h) ^ (-(κ:ℝ)) ≤ 2 := by
    have c1 : ∀ a : ℝ, Tendsto (fun h : ℝ => (1 - 2 * h) ^ a) (𝓝[>] 0) (𝓝 1) := fun a => by
      have hc : ContinuousAt (fun h : ℝ => (1 - 2 * h) ^ a) 0 :=
        ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
      have := hc.tendsto
      simp only [mul_zero, sub_zero, one_rpow] at this
      exact this.mono_left nhdsWithin_le_nhds
    have e1 : ∀ᶠ h in 𝓝[>] (0:ℝ), r * (1 - 2 * h) ^ (s - κ) < r' := by
      have := (c1 (s - κ)).const_mul r
      rw [mul_one] at this
      exact this.eventually (gt_mem_nhds hrr)
    have e2 := (c1 (-(κ:ℝ))).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
    have hm : 0 < min δ (η / 4) / 2 := by positivity
    obtain ⟨h, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := (((e1.and e2).and (Ioo_mem_nhdsGT hm)).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 4 by norm_num))).exists
    exact ⟨h, a4.1, a4.2, a1.le, by linarith [a3.2], a2.le⟩
  set c := 1 - 2 * h with hcd
  have hc : 0 < c := by linarith
  have hc1 : c ≤ 1 := by linarith
  set η' := h * h with hη'
  obtain ⟨N, a, l, h1, h2, h3⟩ := hB.real (show 0 < η' by positivity)
  let S : Fin N → ℝ := fun j => sin (l j * h) / (l j * h)
  have hS : ∀ j, |S j| ≤ 1 := fun j => by
    simp only [S]; rw [abs_div]; exact div_le_one_of_le₀ abs_sin_le_abs (abs_nonneg _)
  -- phần đa thức
  let R : Fin N → ℝ → ℝ := fun j y => l j ^ (-(s + 1)) / (2 * h) *
    (2 * h * l j * ε * S j * tay κ ν (l j * y) -
      (tay (κ + 1) (ν + 1) (l j * (y + h)) - tay (κ + 1) (ν + 1) (l j * (y - h))))
  have hR : ∀ j, R j ∈ Hat.PL ν := fun j => by
    have h4 := Hat.PL.tr (-h) (Hat.PL.diff (2 * h) (tay_PL (κ + 1) (ν + 1) (l j)))
    have h5 := Submodule.smul_mem _ (l j ^ (-(s + 1)) / (2 * h)) (Submodule.sub_mem _
      (Submodule.smul_mem _ (2 * h * l j * ε * S j) (tay_PL κ ν (l j))) h4)
    convert h5 using 1
    funext y
    show l j ^ (-(s + 1)) / (2 * h) * (_ - (tay (κ + 1) (ν + 1) (l j * (y + h)) - tay (κ + 1) (ν + 1) (l j * (y - h)))) =
      l j ^ (-(s + 1)) / (2 * h) * (_ - (tay (κ + 1) (ν + 1) (l j * (y + -h + 2 * h)) - tay (κ + 1) (ν + 1) (l j * (y + -h))))
    rw [show y + -h + 2 * h = y + h by ring, show y + -h = y - h by ring]; rfl
  have hdiff : ∀ j y, (Kf (s + 1) (κ + 1) (l j) (y + h) - Kf (s + 1) (κ + 1) (l j) (y - h)) / (2 * h) =
      ε * S j * Kf s κ (l j) y + R j y := fun j y => by
    have hl := h1 j
    have hd := Pk_diff (κ + 1) (l j * y) (l j * h)
    rw [hε, ← mul_add, ← mul_sub] at hd
    have hsin : sin (l j * h) = S j * (l j * h) := by simp only [S]; field_simp
    rw [hsin] at hd
    rw [Kf_tay, Kf_tay, Kf_tay, ceil_succ hs, ← rpow_neg_succ hl s]
    simp only [R]
    have : 2 * h ≠ 0 := by positivity
    rw [div_eq_iff this]
    have e : l j ^ (-(s + 1)) / (2 * h) * (2 * h) = l j ^ (-(s + 1)) := by field_simp
    linear_combination (l j ^ (-(s + 1))) * hd - (2 * h * l j * ε * S j * tay κ ν (l j * y) -
      (tay (κ + 1) (ν + 1) (l j * (y + h)) - tay (κ + 1) (ν + 1) (l j * (y - h)))) * e
  -- sai phân của `p_{κ+1}`
  have hp : ∀ y : ℝ, |y| ≤ 1 / 2 - h → |(pr (κ + 1) (y + h) - pr (κ + 1) (y - h)) / (2 * h) - pr κ y| ≤ h := fun y hy => by
    have hy' := abs_le.1 hy
    let g : ℝ → ℝ := fun t => pr (κ + 1) (y + t) - pr (κ + 1) (y - t) - 2 * t * pr κ y
    have hg : ∀ t : ℝ, HasDerivAt g ((pr κ (y + t) - pr κ y) + (pr κ (y - t) - pr κ y)) t := fun t => by
      have a1 := (pr_deriv κ (y + t)).comp_const_add y t
      have a2 := (pr_deriv κ (y - t)).comp_const_sub y t
      have a3 : HasDerivAt (fun t : ℝ => 2 * t * pr κ y) (2 * pr κ y) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).mul_const (pr κ y)
      refine ((a1.sub a2).sub a3).congr_deriv ?_
      ring
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (C := 2 * h) (s := Set.Icc (0:ℝ) h)
      (fun t _ => (hg t).hasDerivWithinAt) (fun t ht => by
        have b0 : |y| ≤ 1 / 2 := by linarith
        have b1 := pr_lip κ b0 (x' := y + t) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have b2 := pr_lip κ b0 (x' := y - t) (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        rw [add_sub_cancel_left, abs_of_nonneg ht.1] at b1
        rw [show y - t - y = -t by ring, abs_neg, abs_of_nonneg ht.1] at b2
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (by linarith [ht.2])) (convex_Icc _ _)
      (show (0:ℝ) ∈ Set.Icc 0 h from ⟨le_rfl, hh0.le⟩) (show h ∈ Set.Icc 0 h from ⟨hh0.le, le_rfl⟩)
    have g0 : g 0 = 0 := by simp [g]
    rw [g0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh0] at this
    have e : (pr (κ + 1) (y + h) - pr (κ + 1) (y - h)) / (2 * h) - pr κ y = g h / (2 * h) := by
      simp only [g]; field_simp
    rw [e, abs_div, abs_of_pos (show 0 < 2 * h by positivity), div_le_iff₀ (by positivity)]
    linarith
  -- cộng lại
  set Rt : ℝ → ℝ := ∑ j, a j • R j
  have hRt : Rt ∈ Hat.PL ν := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hR j)
  have hRx : ∀ y, Rt y = ∑ j, a j * R j y := fun y => by simp [Rt, Finset.sum_apply]
  let G : ℝ → ℝ := fun y => ∑ j, a j * (ε * S j) * Kf s κ (l j) y
  have hmain : ∀ y : ℝ, |y| ≤ 1 / 2 - h → |G y + Rt y - pr κ y| ≤ 2 * h := fun y hy => by
    have hy' := abs_le.1 hy
    have b1 := h3 (y + h) (abs_le.2 ⟨by linarith, by linarith⟩)
    have b2 := h3 (y - h) (abs_le.2 ⟨by linarith, by linarith⟩)
    have b3 := hp y hy
    have e : G y + Rt y - pr κ y = ((∑ j, a j * Kf (s + 1) (κ + 1) (l j) (y + h) - pr (κ + 1) (y + h)) -
        (∑ j, a j * Kf (s + 1) (κ + 1) (l j) (y - h) - pr (κ + 1) (y - h))) / (2 * h) +
        ((pr (κ + 1) (y + h) - pr (κ + 1) (y - h)) / (2 * h) - pr κ y) := by
      have e1 : G y + Rt y = (∑ j, a j * Kf (s + 1) (κ + 1) (l j) (y + h) -
          ∑ j, a j * Kf (s + 1) (κ + 1) (l j) (y - h)) / (2 * h) := by
        rw [hRx, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_sub, mul_div_assoc, hdiff]; ring
      rw [e1]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have b4 : |((∑ j, a j * Kf (s + 1) (κ + 1) (l j) (y + h) - pr (κ + 1) (y + h)) -
        (∑ j, a j * Kf (s + 1) (κ + 1) (l j) (y - h) - pr (κ + 1) (y - h))) / (2 * h)| ≤ h := by
      rw [abs_div, abs_of_pos (show 0 < 2 * h by positivity), div_le_iff₀ (by positivity)]
      exact (abs_sub _ _).trans (by rw [hη'] at b1 b2; linarith)
    linarith
  have hacost : ∑ j, |a j * (ε * S j)| ≤ r := (Finset.sum_le_sum fun j _ => by
    rw [abs_mul, abs_mul, he1, one_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hS j)).trans h2
  have hRsmall := hsmall Rt hRt fun x hx0 hx => by
    have b1 := hmain x (by linarith)
    have hx1 : x ≠ 0 := abs_pos.1 hx0
    have b2 : |G x| ≤ r * ((4 + ν) * |x| ^ s) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
        ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hacost (by positivity))))
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Kf_unif hs κ (h1 j) x hx1) (abs_nonneg _)
    have b3 : |pr κ x| ≤ |x| ^ s := by
      have hfac : (1:ℝ) ≤ (κ.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero κ)
      show |x ^ κ / (κ.factorial : ℝ)| ≤ _
      rw [abs_div, abs_pow, Nat.abs_cast]
      refine (div_le_self (by positivity) hfac).trans ?_
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge hx0 (by linarith) hνκ
    have b4 : 2 * h ≤ δ := hh2.trans (min_le_left _ _)
    have e : Rt x = (G x + Rt x - pr κ x) - G x + pr κ x := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add b1 b2)) b3).trans ?_)
    linarith
  -- co biến
  have hcκ : c ^ (-(κ:ℝ)) * c ^ κ = 1 := by rw [← rpow_natCast, ← rpow_add hc, neg_add_cancel, rpow_zero]
  refine ⟨N, fun j => c ^ (s - κ) * (a j * (ε * S j)), fun j => l j * c, fun j => mul_pos (h1 j) hc, ?_, fun x hx => ?_⟩
  · simp only [abs_mul (c ^ (s - κ))]
    rw [← Finset.mul_sum, abs_of_pos (rpow_pos_of_pos hc _)]
    refine (mul_le_mul_of_nonneg_left hacost (rpow_pos_of_pos hc _).le).trans ?_
    rw [mul_comm]; exact hh1
  · have hcx : |c * x| ≤ 1 / 2 - h := by
      rw [abs_mul, abs_of_pos hc]; nlinarith
    have b1 := hmain (c * x) hcx
    have b2 := hRsmall (c * x) (by linarith)
    have e1 : ∑ j, c ^ (s - κ) * (a j * (ε * S j)) * Kf s κ (l j * c) x = c ^ (-(κ:ℝ)) * G (c * x) := by
      simp only [G]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Kf_dil κ (h1 j) hc, sub_eq_add_neg s (κ:ℝ), rpow_add hc]; ring
    have e2 : pr κ x = c ^ (-(κ:ℝ)) * pr κ (c * x) := by
      show x ^ κ / _ = _ * ((c * x) ^ κ / _)
      rw [mul_pow]; linear_combination -(x ^ κ / (κ.factorial : ℝ)) * hcκ
    show |∑ j, c ^ (s - κ) * (a j * (ε * S j)) * Kf s κ (l j * c) x - pr κ x| ≤ η
    rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos (rpow_pos_of_pos hc _)]
    have b3 : |G (c * x) - pr κ (c * x)| ≤ η / 2 := by
      have e : G (c * x) - pr κ (c * x) = (G (c * x) + Rt (c * x) - pr κ (c * x)) - Rt (c * x) := by ring
      rw [e]
      have b4 : 2 * h ≤ η / 4 := hh2.trans (min_le_right _ _)
      exact (abs_sub _ _).trans (by linarith)
    calc _ ≤ 2 * (η / 2) := mul_le_mul hh3 b3 (abs_nonneg _) zero_le_two
      _ = η := by ring

/-- [Luật dịch bậc] `β_{s+1,κ+1} = β_{s,κ}` với mọi `0 < s < κ`. -/
theorem beta_shift {s : ℝ} (hs : 0 < s) {κ : ℕ} (hsκ : s < κ) : beta (s + 1) (κ + 1) = beta s κ := by
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  have : Fact (0 ≤ s + 1) := ⟨by linarith⟩
  have hν : 0 < ⌈s⌉₊ := Nat.ceil_pos.2 hs
  refine le_antisymm (le_csInf (beta_ne hν hsκ) fun r hr => beta_le hr.1 (InB_up hs.le hr.2)) ?_
  refine le_csInf (beta_ne (Nat.ceil_pos.2 (by linarith)) (by push_cast; linarith)) ?_
  rintro r ⟨hr, hB⟩
  exact le_of_forall_gt_imp_ge_of_dense fun r' hr' => beta_le (hr.trans hr') (InB_down hs.le hsκ hr hr' hB)

theorem beta_shift_iter {s : ℝ} (hs : 0 < s) {κ : ℕ} (hsκ : s < κ) (m : ℕ) : beta (s + m) (κ + m) = beta s κ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih, ← beta_shift (s := s + m) (κ := κ + m) (by positivity) (by push_cast; linarith)]
    congr 1; push_cast; ring

/-- `m < s`, `s < κ`: `β_{s,κ} = β_{s−m,κ−m}`. -/
theorem beta_reduce {s : ℝ} {m κ : ℕ} (hm : (m:ℝ) < s) (hsκ : s < κ) : beta s κ = beta (s - m) (κ - m) := by
  have hmκ : m ≤ κ := by have : (m:ℝ) < κ := hm.trans hsκ; exact_mod_cast this.le
  have h := beta_shift_iter (s := s - m) (sub_pos.2 hm) (κ := κ - m) (by rw [Nat.cast_sub hmκ]; linarith) m
  rwa [sub_add_cancel, Nat.sub_add_cancel hmκ] at h

end AS

#print axioms AS.beta_shift
#print axioms AS.beta_reduce
