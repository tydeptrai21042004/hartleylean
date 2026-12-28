import KQ6_5b_BoTro_hieu_chinh
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Định lý 6.6 (jet:rate)

Định lý đầy đủ là `AS.jet_dualbound` và `AS.jet_rate` ở cuối tệp (bước Fourier ở KQ6_5b).
Phần đầu là một số bước lẻ viết ở dạng độc lập.
-/

open Real MeasureTheory Finset

namespace S6Frac

/-- [Định lý jet:rate, (jet:dualbound), dạng trừu tượng]
Cho `z, p` trên tập nút hữu hạn `X` và họ hạt nhân `k`. Nếu `|⟨z,k_i⟩| ≤ Q` với mọi `i`
và với mọi `η > 0` có tổ hợp hữu hạn `S = Σ c_r k_{i_r}`, `Σ|c_r| ≤ β`, `|⟨z,p-S⟩| ≤ η`
(tức `p ∈ βB`, `B` đóng), thì `|⟨z,p⟩| ≤ β Q`. -/
theorem dual_bound {X ι : Type*} [Fintype X] (z p : X → ℝ) (k : ι → X → ℝ) {Q β : ℝ} (hQn : 0 ≤ Q)
    (hQ : ∀ i, |∑ x, z x * k i x| ≤ Q)
    (happrox : ∀ η > 0, ∃ (R : ℕ) (c : Fin R → ℝ) (idx : Fin R → ι),
      ∑ r, |c r| ≤ β ∧ |∑ x, z x * (p x - ∑ r, c r * k (idx r) x)| ≤ η) :
    |∑ x, z x * p x| ≤ β * Q := by
  have hQ0 : ∀ i, 0 ≤ Q := fun i => (abs_nonneg _).trans (hQ i)
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨R, c, idx, hc, he⟩ := happrox η hη
  have hsplit : ∑ x, z x * p x = ∑ x, z x * (p x - ∑ r, c r * k (idx r) x) +
      ∑ r, c r * ∑ x, z x * k (idx r) x := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    simp_rw [mul_sub, sub_sub_cancel, Finset.mul_sum]
    rw [Finset.sum_comm]; congr 1; funext x; congr 1; funext r; ring
  have hS : |∑ r, c r * ∑ x, z x * k (idx r) x| ≤ β * Q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    by_cases hR : R = 0
    · subst hR; simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hb : (0:ℝ) ≤ β := by simpa using hc
      simpa using mul_nonneg hb hQn
    · have hQ' : 0 ≤ Q := hQ0 (idx ⟨0, Nat.pos_of_ne_zero hR⟩)
      calc ∑ r, |c r * ∑ x, z x * k (idx r) x| ≤ ∑ r, |c r| * Q := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hQ _) (abs_nonneg _)
        _ = (∑ r, |c r|) * Q := by rw [Finset.sum_mul]
        _ ≤ β * Q := mul_le_mul_of_nonneg_right hc hQ'
  rw [hsplit]
  calc _ ≤ |∑ x, z x * (p x - ∑ r, c r * k (idx r) x)| + |∑ r, c r * ∑ x, z x * k (idx r) x| :=
        abs_add_le _ _
    _ ≤ η + β * Q := add_le_add he hS
    _ = β * Q + η := by ring

/-- [Định lý jet:rate, làm tròn tần số] nếu mỗi hạt nhân `k_i` cách đều một hạt nhân `k'_i`
của họ hữu hạn không quá `ε₀` trên các nút, thì `|⟨z,k_i⟩| ≤ max|⟨z,k'⟩| + ε₀‖z‖₁`. -/
theorem round_bound {X : Type*} [Fintype X] (z k k' : X → ℝ) {M ε₀ : ℝ}
    (hM : |∑ x, z x * k' x| ≤ M) (hk : ∀ x, |k x - k' x| ≤ ε₀) :
    |∑ x, z x * k x| ≤ M + ε₀ * ∑ x, |z x| := by
  have : ∑ x, z x * k x = ∑ x, z x * k' x + ∑ x, z x * (k x - k' x) := by
    rw [← Finset.sum_add_distrib]; congr 1; funext x; ring
  rw [this]
  refine (abs_add_le _ _).trans (add_le_add hM ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul, mul_comm ε₀]
  exact mul_le_mul_of_nonneg_left (hk x) (abs_nonneg _)

/-- [Định lý jet:rate, làm tròn tần số, m = 0, κ = 1] với `0<λ≤1`, `|x| ≤ 1/2`, `0≤s≤1`:
`|λ^{-s} sin(λx)| ≤ λ^{1-s}`. -/
theorem kernel_small_sin {s l x : ℝ} (hl : 0 < l) (hx : |x| ≤ 1 / 2) :
    |l ^ (-s) * Real.sin (l * x)| ≤ l ^ (1 - s) := by
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl _)]
  have h1 : |Real.sin (l * x)| ≤ l := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_pos hl]; nlinarith [abs_nonneg x]
  calc l ^ (-s) * |Real.sin (l * x)| ≤ l ^ (-s) * l :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hl _).le
    _ = l ^ (1 - s) := by rw [sub_eq_neg_add, Real.rpow_add hl, Real.rpow_one]

/-- [Định lý jet:rate, m = 0, κ = 2] với `λ>0`, `|x| ≤ 1/2`:
`|λ^{-s}(cos(λx)-1)| ≤ λ^{2-s}/8`, nên `≤ λ^{1-s}` khi `λ ≤ 1`. -/
theorem kernel_small_cos {s l x : ℝ} (hl : 0 < l) (hx : |x| ≤ 1 / 2) :
    |l ^ (-s) * (Real.cos (l * x) - 1)| ≤ l ^ (2 - s) / 8 := by
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl _)]
  have h1 : |Real.cos (l * x) - 1| ≤ l ^ 2 / 8 := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := l * x)
    have hc1 := Real.cos_le_one (l * x)
    rw [abs_of_nonpos (by linarith)]
    have : (l * x) ^ 2 ≤ l ^ 2 / 4 := by
      rw [mul_pow]; have : x ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg x]
      nlinarith [sq_nonneg l]
    linarith
  calc l ^ (-s) * |Real.cos (l * x) - 1| ≤ l ^ (-s) * (l ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hl _).le
    _ = l ^ (2 - s) / 8 := by
        rw [sub_eq_neg_add, Real.rpow_add hl, Real.rpow_two]; ring

/-- [Định lý jet:rate, m = 0] với `λ ≥ 1`: `|λ^{-s}P(λx)-λ^{-s}P(0)| ≤ 2λ^{-s} = (m+2)λ^{m-s}`. -/
theorem kernel_large {s l x : ℝ} (hl : 0 < l) :
    |l ^ (-s) * Real.sin (l * x)| ≤ 2 * l ^ (-s) ∧
      |l ^ (-s) * (Real.cos (l * x) - 1)| ≤ 2 * l ^ (-s) := by
  have hp := (Real.rpow_pos_of_pos hl (-s))
  constructor
  · rw [abs_mul, abs_of_pos hp]
    nlinarith [Real.abs_sin_le_one (l * x)]
  · rw [abs_mul, abs_of_pos hp]
    have : |Real.cos (l * x) - 1| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (l * x), Real.cos_le_one (l * x)]
    nlinarith

/-- [Định lý jet:rate, bước cuối của (jet:ratebound)] Đặt `t = d^{1/(s+3/2)}` với `0<d≤1`.
Nếu `β ≤ (1+At)β_N + C(t² + d t^{-s-1/2})` và `0 ≤ β_N ≤ β` thì
`0 ≤ β - β_N ≤ (Aβ+2C) d^{1/(s+3/2)}`. -/
theorem rate_final {s d A C β βN : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (hd1 : d ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hβN : 0 ≤ βN) (hle : βN ≤ β)
    (hmain : β ≤ (1 + A * d ^ (1 / (s + 3 / 2))) * βN +
      C * ((d ^ (1 / (s + 3 / 2))) ^ 2 + d * (d ^ (1 / (s + 3 / 2))) ^ (-s - 1 / 2))) :
    0 ≤ β - βN ∧ β - βN ≤ (A * β + 2 * C) * d ^ (1 / (s + 3 / 2)) := by
  set t := d ^ (1 / (s + 3 / 2)) with ht
  have hq : 0 < s + 3 / 2 := by linarith
  have ht0 : 0 < t := Real.rpow_pos_of_pos hd _
  have ht1 : t ≤ 1 := Real.rpow_le_one hd.le hd1 (by positivity)
  have hdt : d * t ^ (-s - 1 / 2) = t := by
    rw [ht, ← Real.rpow_mul hd.le]
    conv_lhs => arg 1; rw [← Real.rpow_one d]
    rw [← Real.rpow_add hd]
    congr 1; field_simp; ring
  have ht2 : t ^ 2 ≤ t := by nlinarith
  refine ⟨by linarith, ?_⟩
  rw [hdt] at hmain
  have h1 : A * t * βN ≤ A * t * β := mul_le_mul_of_nonneg_left hle (by positivity)
  nlinarith

end S6Frac

#print axioms S6Frac.dual_bound
#print axioms S6Frac.round_bound
#print axioms S6Frac.kernel_small_sin
#print axioms S6Frac.kernel_small_cos
#print axioms S6Frac.kernel_large
#print axioms S6Frac.rate_final

/-!
# Định lý 6.6 đầy đủ

`h_N = hh N = 2^{-N}`; các nút là `i h`, `i ∈ XN N` (`mem_XN`: đúng là `I ∩ hℤ`); tần số `j h`, `j ∈ LN N`.
`Feas` là tập khả thi và `betaN` là giá trị của (jet:lp).

* `AS.jet_dualbound`: (jet:dualbound) với đúng `D = 4(m+2)²`;
* `AS.jet_rate`: (jet:lp) có nghiệm từ một chỉ số trở đi và (jet:ratebound), hằng số chỉ phụ thuộc `s, κ`.
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology MeasureTheory

variable {s : ℝ} [hs : Fact (0 ≤ s)]

noncomputable def hh (N : ℕ) : ℝ := ((2:ℝ) ^ N)⁻¹
def XN (N : ℕ) : Finset ℤ := Finset.Icc (-(2 ^ (N - 1))) (2 ^ (N - 1))
def LN (N : ℕ) : Finset ℕ := Finset.Icc 1 (2 ^ (2 * N))
noncomputable def al (m : ℕ) (s : ℝ) : ℝ := min (m + 1 - s) (s - m)
noncomputable def pr (κ : ℕ) (x : ℝ) : ℝ := x ^ κ / (κ.factorial : ℝ)

theorem hh_pos (N : ℕ) : 0 < hh N := by unfold hh; positivity
theorem hh_le (N : ℕ) : hh N ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem XN_ne (N : ℕ) : (XN N).Nonempty := ⟨0, by unfold XN; rw [Finset.mem_Icc]; constructor <;> simp⟩
theorem LN_ne (N : ℕ) : (LN N).Nonempty := ⟨1, by unfold LN; rw [Finset.mem_Icc]; exact ⟨le_rfl, Nat.one_le_two_pow⟩⟩

theorem half_div {N : ℕ} (hN : 1 ≤ N) : (1 / 2 : ℝ) = (2:ℝ) ^ (N - 1) * hh N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  unfold hh; rw [Nat.add_sub_cancel, pow_succ]; field_simp

/-- `{ih : i ∈ XN N} = I ∩ hℤ`. -/
theorem mem_XN {N : ℕ} (hN : 1 ≤ N) (i : ℤ) : i ∈ XN N ↔ |(i:ℝ) * hh N| ≤ 1 / 2 := by
  have h := hh_pos N
  unfold XN
  rw [Finset.mem_Icc, ← abs_le, abs_mul, abs_of_pos h, half_div hN, mul_le_mul_iff_left₀ h]
  exact_mod_cast Iff.rfl

theorem al_facts {m : ℕ} (hm : (m:ℝ) < s) (hm1 : s < m + 1) : 0 < al m s ∧ al m s ≤ 1 ∧
    al m s ≤ m + 1 - s ∧ al m s ≤ s - m :=
  ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith), min_le_left _ _, min_le_right _ _⟩

theorem Kf_norm (κ : ℕ) {l : ℝ} (hl : 0 < l) (x : ℝ) : |Kf s κ l x| = l ^ (-s) * ‖gp κ ⌈s⌉₊ (l * x)‖ := by
  have h : ‖it κ * (Kf s κ l x : ℂ)‖ = |Kf s κ l x| := by
    rw [norm_mul, it_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← h, it_Kf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hl.le _)]

theorem gp_bd {κ k : ℕ} {w M : ℝ} (h1 : ‖gr k w‖ ≤ M) (h2 : ‖gr k (-w)‖ ≤ M) : ‖gp κ k w‖ ≤ M := by
  unfold gp
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; linarith

/-- Đạo hàm của `gp`. -/
noncomputable def gd (κ k : ℕ) (w : ℝ) : ℂ := (Complex.I * gr (k - 1) w - (-1) ^ κ * (Complex.I * gr (k - 1) (-w))) / 2

theorem gp_hasDeriv (κ k : ℕ) (w : ℝ) : HasDerivAt (gp κ k) (gd κ k w) w := by
  have h1 := gr_deriv k w
  have h2 := (gr_deriv k (-w)).scomp w (hasDerivAt_neg w)
  have h3 := (h1.add (h2.const_mul ((-1) ^ κ))).div_const 2
  refine h3.congr_deriv ?_
  unfold gd; simp only [neg_smul, one_smul]; ring

theorem gd_bd {κ k : ℕ} {w M : ℝ} (h1 : ‖gr (k - 1) w‖ ≤ M) (h2 : ‖gr (k - 1) (-w)‖ ≤ M) : ‖gd κ k w‖ ≤ M := by
  unfold gd
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_I, one_mul, one_mul]
  linarith

theorem gr_lo (k : ℕ) {l w : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hw : |w| ≤ l / 2) :
    ‖gr k w‖ ≤ 2 * (1 / 2) ^ k * l ^ k := by
  refine (gr_norm k w).trans ?_
  have h1 : Real.exp |w| ≤ 2 := by
    have h2 : Real.exp |w| ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 := Real.exp_one_lt_d9
    have h5 := Real.exp_pos (1 / 2)
    nlinarith
  calc _ ≤ (l / 2) ^ k * 2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw k) h1 (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [div_eq_mul_one_div, mul_pow]; ring

theorem gr_hi {k q : ℕ} (hk : k ≤ q + 1) {l w : ℝ} (hl : 1 ≤ l) (hw : |w| ≤ l) : ‖gr k w‖ ≤ 1 + k * l ^ q := by
  unfold gr
  refine (norm_sub_le _ _).trans ?_
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  refine add_le_add le_rfl ((norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (l ^ q) fun j hj => ?_).trans
    (le_of_eq (by rw [Finset.card_range, nsmul_eq_mul]))))
  rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
  have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
  exact (div_le_self (by positivity) hf).trans ((pow_le_pow_left₀ (abs_nonneg _) hw j).trans
    (pow_le_pow_right₀ hl (by have := Finset.mem_range.1 hj; omega)))

theorem abs_lx {l x : ℝ} (hl : 0 < l) (hx : |x| ≤ 1 / 2) : |l * x| ≤ l / 2 := by
  rw [abs_mul, abs_of_pos hl]; nlinarith

section fixed
variable {m κ : ℕ} (hm : (m:ℝ) < s) (hm1 : s < m + 1)
include hm hm1

theorem ceil_m : ⌈s⌉₊ = m + 1 :=
  (Nat.ceil_eq_iff (Nat.succ_ne_zero m)).2 ⟨by simpa using hm, by push_cast; exact hm1.le⟩

theorem K_lo {l x : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hx : |x| ≤ 1 / 2) : |Kf s κ l x| ≤ l ^ ((m:ℝ) + 1 - s) := by
  rw [Kf_norm κ hl, ceil_m hm hm1]
  have h := abs_lx hl hx
  have e : 2 * (1 / 2 : ℝ) ^ (m + 1) * l ^ (m + 1) ≤ l ^ (m + 1) := by
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [pow_succ]; have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
  have h1 := gp_bd (κ := κ) (gr_lo (m + 1) hl hl1 h) (gr_lo (m + 1) hl hl1 (by rwa [abs_neg]))
  calc _ ≤ l ^ (-s) * l ^ (m + 1) := mul_le_mul_of_nonneg_left (h1.trans e) (Real.rpow_nonneg hl.le _)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add hl]; congr 1; push_cast; ring

theorem K_hi {l x : ℝ} (hl : 1 ≤ l) (hx : |x| ≤ 1 / 2) : |Kf s κ l x| ≤ (m + 2) * l ^ ((m:ℝ) - s) := by
  have hl0 : 0 < l := by linarith
  rw [Kf_norm κ hl0, ceil_m hm hm1]
  have h : |l * x| ≤ l := (abs_lx hl0 hx).trans (by linarith)
  have h1 := gp_bd (κ := κ) (gr_hi (k := m + 1) (q := m) le_rfl hl h) (gr_hi (k := m + 1) (q := m) le_rfl hl (by rwa [abs_neg]))
  have h2 : (1:ℝ) ≤ l ^ m := one_le_pow₀ hl
  calc _ ≤ l ^ (-s) * ((m + 2) * l ^ m) := mul_le_mul_of_nonneg_left (h1.trans (by push_cast; nlinarith)) (Real.rpow_nonneg hl0.le _)
    _ = (m + 2) * (l ^ (-s) * l ^ m) := by ring
    _ = _ := by rw [← Real.rpow_natCast l m, ← Real.rpow_add hl0]; congr 2; ring

/-- `‖∂_λ K_λ‖ ≤ (m+1)(m+3) h^{m-s}` trên `[h,∞)`. -/
theorem K_dl {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {x : ℝ} (hx : |x| ≤ 1 / 2) {l : ℝ} (hl : h ≤ l) :
    ∃ d : ℂ, HasDerivAt (fun l : ℝ => ((l ^ (-s) : ℝ) : ℂ) * gp κ ⌈s⌉₊ (l * x)) d l ∧
      ‖d‖ ≤ (m + 1) * (m + 3) * h ^ ((m:ℝ) - s) := by
  have hl0 : 0 < l := hh0.trans_le hl
  have hs0 := hs.out
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rw [ceil_m hm hm1]
  have d1 : HasDerivAt (fun l : ℝ => ((l ^ (-s) : ℝ) : ℂ)) (((-s * l ^ (-s - 1) : ℝ)) : ℂ) l :=
    (Real.hasDerivAt_rpow_const (Or.inl hl0.ne')).ofReal_comp
  have d2 : HasDerivAt (fun l : ℝ => gp κ (m + 1) (l * x)) (x • gd κ (m + 1) (l * x)) l := by
    have := (gp_hasDeriv κ (m + 1) (l * x)).scomp l ((hasDerivAt_id l).mul_const x)
    rw [one_mul] at this; exact this
  refine ⟨_, d1.mul d2, (norm_add_le _ _).trans ?_⟩
  rw [norm_mul, norm_mul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs0, abs_of_pos (Real.rpow_pos_of_pos hl0 _),
    abs_of_pos (Real.rpow_pos_of_pos hl0 _)]
  have hr1 : l ^ (-s - 1) * l ^ (m + 1) = l ^ ((m:ℝ) - s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hl0]; congr 1; push_cast; ring
  have hr2 : l ^ (-s) * l ^ m = l ^ ((m:ℝ) - s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hl0]; congr 1; ring
  have p1 : 0 < l ^ (-s - 1) := Real.rpow_pos_of_pos hl0 _
  have p2 : 0 < l ^ (-s) := Real.rpow_pos_of_pos hl0 _
  have p3 : 0 < l ^ ((m:ℝ) - s) := Real.rpow_pos_of_pos hl0 _
  have hy := abs_lx hl0 hx
  rcases le_total l 1 with h1 | h1
  · have a1 := gp_bd (κ := κ) (gr_lo (m + 1) hl0 h1 hy) (gr_lo (m + 1) hl0 h1 (by rwa [abs_neg]))
    have a2 := gd_bd (κ := κ) (k := m + 1) (gr_lo m hl0 h1 hy) (gr_lo m hl0 h1 (by rwa [abs_neg]))
    have hq : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have a1' : ‖gp κ (m + 1) (l * x)‖ ≤ l ^ (m + 1) := a1.trans
      (mul_le_of_le_one_left (by positivity) (by rw [pow_succ]; linarith))
    have a2' : ‖gd κ (m + 1) (l * x)‖ ≤ 2 * l ^ m := a2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hmono : l ^ ((m:ℝ) - s) ≤ h ^ ((m:ℝ) - s) := Real.rpow_le_rpow_of_nonpos hh0 hl (by linarith)
    calc _ ≤ s * l ^ (-s - 1) * l ^ (m + 1) + l ^ (-s) * (1 / 2 * (2 * l ^ m)) := by gcongr
      _ = s * (l ^ (-s - 1) * l ^ (m + 1)) + l ^ (-s) * l ^ m := by ring
      _ = (s + 1) * l ^ ((m:ℝ) - s) := by rw [hr1, hr2]; ring
      _ ≤ _ := mul_le_mul (by nlinarith) hmono p3.le (by positivity)
  · have a1 := gp_bd (κ := κ) (gr_hi (k := m + 1) (q := m) le_rfl h1 (hy.trans (by linarith)))
      (gr_hi (k := m + 1) (q := m) le_rfl h1 (by rw [abs_neg]; exact hy.trans (by linarith)))
    have a2 := gd_bd (κ := κ) (k := m + 1) (gr_hi (k := m) (q := m) (Nat.le_succ m) h1 (hy.trans (by linarith)))
      (gr_hi (k := m) (q := m) (Nat.le_succ m) h1 (by rw [abs_neg]; exact hy.trans (by linarith)))
    have h2 : (1:ℝ) ≤ l ^ m := one_le_pow₀ h1
    have a1' : ‖gp κ (m + 1) (l * x)‖ ≤ (m + 2) * l ^ (m + 1) := a1.trans (by
      have : l ^ m ≤ l ^ (m + 1) := pow_le_pow_right₀ h1 (Nat.le_succ m)
      push_cast; nlinarith)
    have a2' : ‖gd κ (m + 1) (l * x)‖ ≤ (m + 1) * l ^ m := a2.trans (by nlinarith)
    have b1 : l ^ ((m:ℝ) - s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have b2 : 1 ≤ h ^ ((m:ℝ) - s) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh0 hh1 (by linarith)
    calc _ ≤ s * l ^ (-s - 1) * ((m + 2) * l ^ (m + 1)) + l ^ (-s) * (1 / 2 * ((m + 1) * l ^ m)) := by gcongr
      _ = s * (m + 2) * (l ^ (-s - 1) * l ^ (m + 1)) + (m + 1) / 2 * (l ^ (-s) * l ^ m) := by ring
      _ = (s * (m + 2) + (m + 1) / 2) * l ^ ((m:ℝ) - s) := by rw [hr1, hr2]; ring
      _ ≤ ((m + 1) * (m + 3)) * 1 := mul_le_mul (by nlinarith) b1 p3.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)

theorem K_diff {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {x : ℝ} (hx : |x| ≤ 1 / 2) {l l' : ℝ} (hl : h ≤ l) (hl' : h ≤ l') :
    |Kf s κ l' x - Kf s κ l x| ≤ (m + 1) * (m + 3) * h ^ ((m:ℝ) - s) * |l' - l| := by
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun l : ℝ => ((l ^ (-s) : ℝ) : ℂ) * gp κ ⌈s⌉₊ (l * x)) (C := (m + 1) * (m + 3) * h ^ ((m:ℝ) - s))
    (s := Set.Ici h) (x := l) (y := l')
    (fun y hy => by obtain ⟨d, hd, _⟩ := K_dl (κ := κ) hm hm1 hh0 hh1 hx hy; exact hd.differentiableAt)
    (fun y hy => by obtain ⟨d, hd, hb⟩ := K_dl (κ := κ) hm hm1 hh0 hh1 hx hy; rw [hd.deriv]; exact hb)
    (convex_Ici h) hl hl'
  beta_reduce at h1
  rw [← it_Kf, ← it_Kf, ← mul_sub, norm_mul, it_norm, one_mul, ← Complex.ofReal_sub, Complex.norm_real] at h1
  exact h1

/-- Làm tròn tần số, `D = 4(m+2)²`. -/
theorem K_round (κ N : ℕ) {l : ℝ} (hl : 0 < l) :
    (∀ x, |x| ≤ 1 / 2 → |Kf s κ l x| ≤ 4 * (m + 2) ^ 2 * hh N ^ al m s) ∨
    ∃ j ∈ LN N, ∀ x, |x| ≤ 1 / 2 → |Kf s κ l x - Kf s κ (j * hh N) x| ≤ 4 * (m + 2) ^ 2 * hh N ^ al m s := by
  obtain ⟨a0, a1, a2, a3⟩ := al_facts hm hm1
  have h0 := hh_pos N
  have h1 := hh_le N
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  set h := hh N
  have hp : 0 < h ^ al m s := Real.rpow_pos_of_pos h0 _
  rcases lt_or_ge l h with c1 | c1
  · refine Or.inl fun x hx => (K_lo hm hm1 hl (c1.le.trans h1) hx).trans ?_
    calc _ ≤ h ^ ((m:ℝ) + 1 - s) := Real.rpow_le_rpow hl.le c1.le (by linarith)
      _ ≤ h ^ al m s := Real.rpow_le_rpow_of_exponent_ge h0 h1 a2
      _ ≤ _ := le_mul_of_one_le_left hp.le (by nlinarith)
  rcases lt_or_ge h⁻¹ l with c2 | c2
  · have hl1 : 1 ≤ l := (one_le_inv₀ h0).2 h1 |>.trans c2.le
    refine Or.inl fun x hx => (K_hi hm hm1 hl1 hx).trans ?_
    have : l ^ ((m:ℝ) - s) ≤ h ^ al m s := by
      calc _ ≤ h⁻¹ ^ ((m:ℝ) - s) := Real.rpow_le_rpow_of_nonpos (inv_pos.2 h0) c2.le (by linarith)
        _ = h ^ (s - m) := by rw [Real.inv_rpow h0.le, ← Real.rpow_neg h0.le]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 h1 a3
    exact mul_le_mul (by nlinarith) this (Real.rpow_nonneg hl.le _) (by positivity)
  refine Or.inr ?_
  set n := round (l / h)
  have r1 : (1:ℤ) ≤ n := by
    have : round (1:ℝ) ≤ round (l / h) := by
      rw [round_eq, round_eq]; exact Int.floor_le_floor (by linarith [(one_le_div h0).2 c1])
    simpa using this
  have r2 : n ≤ (2:ℤ) ^ (2 * N) := by
    have h3 : l / h ≤ (2:ℝ) ^ (2 * N) := by
      rw [div_le_iff₀ h0]; refine c2.trans (le_of_eq ?_)
      simp only [h, hh]; rw [inv_inv, two_mul, pow_add]; field_simp
    have : round (l / h) ≤ round (((2:ℤ) ^ (2 * N) : ℤ) : ℝ) := by
      rw [round_eq, round_eq]; exact Int.floor_le_floor (by push_cast; linarith)
    rwa [round_intCast] at this
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by linarith : 0 ≤ n)
  have hj1 : 1 ≤ j := by omega
  have hj2 : j ≤ 2 ^ (2 * N) := by rw [hj] at r2; exact_mod_cast r2
  refine ⟨j, Finset.mem_Icc.2 ⟨hj1, hj2⟩, fun x hx => ?_⟩
  have hnj : (n:ℝ) = j := by rw [hj]; simp
  have r3 : |l - j * h| ≤ h := by
    have h4 := abs_sub_round (l / h)
    have e : l - j * h = (l / h - (n:ℝ)) * h := by rw [hnj]; field_simp
    rw [e, abs_mul, abs_of_pos h0]
    have : |l / h - (n:ℝ)| ≤ 1 / 2 := h4
    nlinarith
  have r4 : h ≤ j * h := le_mul_of_one_le_left h0.le (by exact_mod_cast hj1)
  refine (K_diff hm hm1 h0 h1 hx r4 c1).trans ?_
  have hq : 0 < h ^ ((m:ℝ) - s) := Real.rpow_pos_of_pos h0 _
  calc _ ≤ (m + 1) * (m + 3) * h ^ ((m:ℝ) - s) * h := mul_le_mul_of_nonneg_left r3 (by positivity)
    _ = (m + 1) * (m + 3) * h ^ ((m:ℝ) + 1 - s) := by
        rw [mul_assoc]; congr 1
        conv_lhs => arg 2; rw [← Real.rpow_one h]
        rw [← Real.rpow_add h0]; congr 1; ring
    _ ≤ _ := mul_le_mul (by nlinarith) (Real.rpow_le_rpow_of_exponent_ge h0 h1 a2) (Real.rpow_nonneg h0.le _) (by positivity)

/-- [Định lý 6.6, (jet:dualbound)] -/
theorem jet_dualbound (hsκ : s < κ) {N : ℕ} (hN : 1 ≤ N) (z : ℤ → ℝ) (hz : ∃ i ∈ XN N, z i ≠ 0) :
    |∑ i ∈ XN N, z i * pr κ (i * hh N)| /
      ((LN N).sup' (LN_ne N) (fun j => |∑ i ∈ XN N, z i * Kf s κ (j * hh N) (i * hh N)|) +
        4 * (m + 2) ^ 2 * hh N ^ al m s * ∑ i ∈ XN N, |z i|) ≤ beta s κ := by
  have h0 := hh_pos N
  have hz1 : 0 < ∑ i ∈ XN N, |z i| := by
    obtain ⟨i, hi, hzi⟩ := hz
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, hi, abs_pos.2 hzi⟩
  set Z := ∑ i ∈ XN N, |z i|
  set E := 4 * ((m:ℝ) + 2) ^ 2 * hh N ^ al m s
  have hE : 0 < E := by have := Real.rpow_pos_of_pos h0 (al m s); positivity
  set Mx := (LN N).sup' (LN_ne N) (fun j => |∑ i ∈ XN N, z i * Kf s κ (j * hh N) (i * hh N)|)
  have hMx : 0 ≤ Mx := by
    obtain ⟨j, hj⟩ := LN_ne N
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j : ℕ => |∑ i ∈ XN N, z i * Kf s κ (j * hh N) (i * hh N)|) hj)
  have hQ : 0 < Mx + E * Z := by positivity
  have hνpos : 0 < ⌈s⌉₊ := by rw [ceil_m hm hm1]; exact Nat.succ_pos m
  have hnode : ∀ i ∈ XN N, |(i:ℝ) * hh N| ≤ 1 / 2 := fun i hi => (mem_XN hN i).1 hi
  have hker : ∀ l > 0, |∑ i ∈ XN N, z i * Kf s κ l (i * hh N)| ≤ Mx + E * Z := by
    intro l hl
    have hsum : ∀ g : ℤ → ℝ, (∀ i ∈ XN N, |g i| ≤ E) → |∑ i ∈ XN N, z i * g i| ≤ E * Z := fun g hg => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hg i hi) (abs_nonneg _)
    rcases K_round hm hm1 κ N hl with h | ⟨j, hj, h⟩
    · linarith [hsum (fun i => Kf s κ l (i * hh N)) fun i hi => h _ (hnode i hi)]
    · have h1 := hsum (fun i => Kf s κ l (i * hh N) - Kf s κ (j * hh N) (i * hh N)) fun i hi => h _ (hnode i hi)
      have h2 : |∑ i ∈ XN N, z i * Kf s κ (j * hh N) (i * hh N)| ≤ Mx :=
        Finset.le_sup' (fun j : ℕ => |∑ i ∈ XN N, z i * Kf s κ (j * hh N) (i * hh N)|) hj
      have h3 : ∑ i ∈ XN N, z i * Kf s κ l (i * hh N) = ∑ i ∈ XN N, z i * Kf s κ (j * hh N) (i * hh N) +
          ∑ i ∈ XN N, z i * (Kf s κ l (i * hh N) - Kf s κ (j * hh N) (i * hh N)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h3]; exact (abs_add_le _ _).trans (add_le_add h2 h1)
  refine le_csInf (beta_ne hνpos hsκ) ?_
  rintro r ⟨hr, hB⟩
  rw [div_le_iff₀ hQ]
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨n, a, l, k1, k2, k3⟩ := hB (η / Z) (by positivity)
  have e1 : ((∑ i ∈ XN N, z i * pr κ (i * hh N) : ℝ) : ℂ) =
      ∑ j, a j * ((∑ i ∈ XN N, z i * Kf s κ (l j) (i * hh N) : ℝ) : ℂ) -
      ∑ i ∈ XN N, (z i : ℂ) * (∑ j, a j * (Kf s κ (l j) (i * hh N) : ℂ) - pk κ (i * hh N)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_comm (s := XN N)]
    have : ∑ j, ∑ i ∈ XN N, a j * ((z i : ℂ) * (Kf s κ (l j) (i * hh N) : ℂ)) =
        ∑ j, ∑ i ∈ XN N, (z i : ℂ) * (a j * (Kf s κ (l j) (i * hh N) : ℂ)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [this, sub_sub_cancel]; rfl
  have e2 : |∑ i ∈ XN N, z i * pr κ (i * hh N)| = ‖((∑ i ∈ XN N, z i * pr κ (i * hh N) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [e2, e1]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j, ‖a j‖ * (Mx + E * Z) := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hker _ (k1 j)) (norm_nonneg _)
      _ = (∑ j, ‖a j‖) * (Mx + E * Z) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right k2 hQ.le
  · refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ XN N, |z i| * (η / Z) := Finset.sum_le_sum fun i hi => by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (k3 _ (hnode i hi)) (abs_nonneg _)
      _ = Z * (η / Z) := (Finset.sum_mul _ _ _).symm
      _ = η := by field_simp

/-! ### Bài toán (jet:lp) -/

omit hm hm1 hs in
theorem pr_pk (κ : ℕ) (x : ℝ) : pk κ x = (pr κ x : ℂ) := rfl

/-- Đưa về hệ số thực và tần số trên lưới. -/
theorem grid_approx {r : ℝ} (hB : InB s κ r (pk κ)) (hr : 0 ≤ r) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ c : LN N → ℝ, ∑ j, |c j| ≤ r ∧ ∀ x : ℝ, |x| ≤ 1 / 2 →
      |∑ j, c j * Kf s κ ((j:ℕ) * hh N) x - pr κ x| ≤ η + r * (4 * (m + 2) ^ 2 * hh N ^ al m s) := by
  classical
  obtain ⟨n, a, l, k1, k2, k3⟩ := hB η hη
  set E := 4 * ((m:ℝ) + 2) ^ 2 * hh N ^ al m s
  have hE : 0 ≤ E := by have := Real.rpow_pos_of_pos (hh_pos N) (al m s); positivity
  have hg : ∀ i : Fin n, ∃ g : Option (LN N), ∀ x, |x| ≤ 1 / 2 →
      |Kf s κ (l i) x - g.elim 0 (fun j => Kf s κ ((j:ℕ) * hh N) x)| ≤ E := fun i => by
    rcases K_round hm hm1 κ N (k1 i) with h | ⟨j, hj, h⟩
    · exact ⟨none, fun x hx => by simpa using h x hx⟩
    · exact ⟨some ⟨j, hj⟩, fun x hx => h x hx⟩
  choose g hg using hg
  let c : LN N → ℝ := fun j => ∑ i, if g i = some j then (a i).re else 0
  have hc : ∀ F : LN N → ℝ, ∑ j, c j * F j = ∑ i, (a i).re * (g i).elim 0 F := fun F => by
    simp only [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : g i with
    | none => simp
    | some k =>
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [if_neg (fun h' => hj (Option.some.inj h').symm), zero_mul])
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      rfl
  refine ⟨c, ?_, fun x hx => ?_⟩
  · have h1 : ∑ j, |c j| ≤ ∑ j, ∑ i, if g i = some j then |(a i).re| else 0 :=
      Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => by split_ifs <;> simp)
    refine h1.trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => ?_).trans k2
    cases h : g i with
    | none => simp
    | some k =>
      rw [Finset.sum_eq_single k (fun j _ hj => if_neg fun h' => hj (Option.some.inj h').symm)
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact Complex.abs_re_le_norm _
  · rw [hc fun j => Kf s κ ((j:ℕ) * hh N) x]
    have h1 : |∑ i, (a i).re * Kf s κ (l i) x - pr κ x| ≤ η := by
      have h2 := (Complex.abs_re_le_norm _).trans (k3 x hx)
      have e : (∑ i, a i * (Kf s κ (l i) x : ℂ) - pk κ x).re = ∑ i, (a i).re * Kf s κ (l i) x - pr κ x := by
        rw [Complex.sub_re, Complex.re_sum, pr_pk, Complex.ofReal_re]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_mul_ofReal]
      rwa [e] at h2
    have h2 : |∑ i, (a i).re * (Kf s κ (l i) x - (g i).elim 0 fun j => Kf s κ ((j:ℕ) * hh N) x)| ≤ r * E := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i, ‖a i‖ * E := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]; exact mul_le_mul (Complex.abs_re_le_norm _) (hg i x hx) (abs_nonneg _) (norm_nonneg _)
        _ = (∑ i, ‖a i‖) * E := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right k2 hE
    have e : ∑ i, (a i).re * ((g i).elim 0 fun j => Kf s κ ((j:ℕ) * hh N) x) - pr κ x =
        (∑ i, (a i).re * Kf s κ (l i) x - pr κ x) -
        ∑ i, (a i).re * (Kf s κ (l i) x - (g i).elim 0 fun j => Kf s κ ((j:ℕ) * hh N) x) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    have := abs_sub (∑ i, (a i).re * Kf s κ (l i) x - pr κ x)
      (∑ i, (a i).re * (Kf s κ (l i) x - (g i).elim 0 fun j => Kf s κ ((j:ℕ) * hh N) x))
    linarith

/-- `p ∈ βB` trên lưới, sai số `≤ D β h^α`. -/
theorem grid_best (hsκ : s < κ) (N : ℕ) : ∃ c : LN N → ℝ, ∑ j, |c j| ≤ beta s κ ∧ ∀ x : ℝ, |x| ≤ 1 / 2 →
    |∑ j, c j * Kf s κ ((j:ℕ) * hh N) x - pr κ x| ≤ beta s κ * (4 * (m + 2) ^ 2 * hh N ^ al m s) := by
  set E := 4 * ((m:ℝ) + 2) ^ 2 * hh N ^ al m s
  have hνpos : 0 < ⌈s⌉₊ := by rw [ceil_m hm hm1]; exact Nat.succ_pos m
  have hβ : 0 ≤ beta s κ := beta_nonneg κ
  set u : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hu : ∀ n, 0 < u n := fun n => by positivity
  have hu1 : ∀ n, u n ≤ 1 := fun n => (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hut : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hin : ∀ n, InB s κ (beta s κ + u n) (pk κ) := fun n => by
    obtain ⟨r, ⟨_, h2⟩, h3⟩ := exists_lt_of_csInf_lt (beta_ne hνpos hsκ) (lt_add_of_pos_right (beta s κ) (hu n))
    exact h2.mono h3.le
  choose c hc1 hc2 using fun n => grid_approx hm hm1 (hin n) (add_nonneg hβ (hu n).le) N (hu n)
  have hmem : ∀ n, c n ∈ Metric.closedBall (0 : LN N → ℝ) (beta s κ + 1) := fun n => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
    intro j
    exact (Finset.single_le_sum (f := fun j => |c n j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      ((hc1 n).trans (by linarith [hu1 n]))
  obtain ⟨c0, _, ψ, hψ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hmem
  have huψ := hut.comp hψ.tendsto_atTop
  refine ⟨c0, ?_, fun x hx => ?_⟩
  · have hcont : Continuous fun c : LN N → ℝ => ∑ j, |c j| := by fun_prop
    have h1 := (hcont.tendsto c0).comp hlim
    have h2 : Tendsto (fun n => beta s κ + (u ∘ ψ) n) atTop (𝓝 (beta s κ + 0)) := huψ.const_add _
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hc1 (ψ n)
  · have hcont : Continuous fun c : LN N → ℝ => |∑ j, c j * Kf s κ ((j:ℕ) * hh N) x - pr κ x| := by fun_prop
    have h1 := (hcont.tendsto c0).comp hlim
    have h2 : Tendsto (fun n => (u ∘ ψ) n + (beta s κ + (u ∘ ψ) n) * E) atTop (𝓝 (0 + (beta s κ + 0) * E)) :=
      huψ.add ((huψ.const_add _).mul_const _)
    rw [zero_add, add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hc2 (ψ n) x hx

omit hm hm1 hs in
variable (s κ) in
/-- Tập khả thi của (jet:lp). -/
def Feas (N : ℕ) (τ : ℝ) (y : ℤ → ℝ) (c : LN N → ℝ) : Prop :=
  ∀ i ∈ XN N, |∑ j, c j * Kf s κ ((j:ℕ) * hh N) (i * hh N) - y i| ≤ τ

omit hm hm1 hs in
variable (s κ) in
/-- Giá trị của (jet:lp). -/
noncomputable def betaN (N : ℕ) (τ : ℝ) (y : ℤ → ℝ) : ℝ :=
  sInf {r | ∃ c : LN N → ℝ, Feas s κ N τ y c ∧ r = ∑ j, |c j|}

omit hm hm1 hs in
/-- `e_N`. -/
noncomputable def eN (κ N : ℕ) (y : ℤ → ℝ) : ℝ := (XN N).sup' (XN_ne N) fun i => |y i - pr κ (i * hh N)|

omit hm hm1 hs in
theorem eN_le (κ N : ℕ) (y : ℤ → ℝ) {i : ℤ} (hi : i ∈ XN N) : |y i - pr κ (i * hh N)| ≤ eN κ N y :=
  Finset.le_sup' (fun i : ℤ => |y i - pr κ (i * hh N)|) hi

omit hm hm1 hs in
theorem eN_nonneg (κ N : ℕ) (y : ℤ → ℝ) : 0 ≤ eN κ N y := by
  obtain ⟨i, hi⟩ := XN_ne N
  exact (abs_nonneg _).trans (eN_le κ N y hi)

/-- (jet:lp) có nghiệm và `β_N ≤ β`. -/
theorem lp_solve (hsκ : s < κ) {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} {y : ℤ → ℝ}
    (hτ : eN κ N y + beta s κ * (4 * (m + 2) ^ 2 * hh N ^ al m s) ≤ τ) :
    ∃ c : LN N → ℝ, Feas s κ N τ y c ∧ ∑ j, |c j| = betaN s κ N τ y ∧
      (∀ c', Feas s κ N τ y c' → ∑ j, |c j| ≤ ∑ j, |c' j|) ∧ betaN s κ N τ y ≤ beta s κ := by
  obtain ⟨c0, h1, h2⟩ := grid_best hm hm1 (κ := κ) hsκ N
  have hf0 : Feas s κ N τ y c0 := fun i hi => by
    have a1 := h2 _ ((mem_XN hN i).1 hi)
    have a2 := eN_le κ N y hi
    have := abs_sub_le (∑ j, c0 j * Kf s κ ((j:ℕ) * hh N) (i * hh N)) (pr κ (i * hh N)) (y i)
    rw [abs_sub_comm (pr κ _)] at this
    linarith
  have hcost : Continuous fun c : LN N → ℝ => ∑ j, |c j| := by fun_prop
  set T : Set (LN N → ℝ) := {c | Feas s κ N τ y c} ∩ {c | ∑ j, |c j| ≤ beta s κ}
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine IsClosed.inter ?_ (isClosed_le hcost continuous_const)
      have : {c : LN N → ℝ | Feas s κ N τ y c} = ⋂ i ∈ XN N,
          {c : LN N → ℝ | |∑ j, c j * Kf s κ ((j:ℕ) * hh N) (i * hh N) - y i| ≤ τ} := by
        ext c; simp only [Set.mem_iInter]; rfl
      rw [this]
      exact isClosed_biInter fun i _ => isClosed_le (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : LN N → ℝ)) (r := beta s κ)).subset fun c hc => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (beta_nonneg κ)]
      exact fun j => (Finset.single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans hc.2
  obtain ⟨c, hcT, hmin⟩ := hTc.exists_isMinOn ⟨c0, hf0, h1⟩ hcost.continuousOn
  have hall : ∀ c', Feas s κ N τ y c' → ∑ j, |c j| ≤ ∑ j, |c' j| := fun c' hc' => by
    by_cases h : ∑ j, |c' j| ≤ beta s κ
    · exact hmin ⟨hc', h⟩
    · exact le_trans hcT.2 (not_le.1 h).le
  have hle : IsLeast {r | ∃ c : LN N → ℝ, Feas s κ N τ y c ∧ r = ∑ j, |c j|} (∑ j, |c j|) :=
    ⟨⟨c, hcT.1, rfl⟩, by rintro _ ⟨c', hc', rfl⟩; exact hall c' hc'⟩
  refine ⟨c, hcT.1, hle.csInf_eq.symm, hall, ?_⟩
  unfold betaN; rw [hle.csInf_eq]; exact hcT.2

/-- `h‖∂_x K_λ‖ ≤ (m+2)h^α` với `h ≤ λ ≤ 1/h`. -/
theorem K_dx {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {l : ℝ} (hl : h ≤ l) (hl2 : l ≤ h⁻¹) {x x' : ℝ}
    (hx : |x| ≤ 1 / 2) (hx' : |x'| ≤ 1 / 2) (hxx : |x' - x| ≤ h) :
    |Kf s κ l x' - Kf s κ l x| ≤ (m + 2) * h ^ al m s := by
  obtain ⟨a0, a1, a2, a3⟩ := al_facts hm hm1
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hl0 : 0 < l := hh0.trans_le hl
  have hhα : h ≤ h ^ al m s := by
    conv_lhs => rw [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge hh0 hh1 a1
  have p2 : 0 < l ^ (-s) := Real.rpow_pos_of_pos hl0 _
  -- cận đạo hàm
  have key : ∃ M, 0 ≤ M ∧ (∀ x, |x| ≤ 1 / 2 → ‖gd κ (m + 1) (l * x)‖ ≤ M) ∧
      l ^ (-s) * (l * M) * h ≤ (m + 2) * h ^ al m s := by
    rcases le_total l 1 with h1 | h1
    · refine ⟨2 * l ^ m, by positivity, fun x hx => ?_, ?_⟩
      · have hy := abs_lx hl0 hx
        refine (gd_bd (κ := κ) (k := m + 1) (gr_lo m hl0 h1 hy) (gr_lo m hl0 h1 (by rwa [abs_neg]))).trans ?_
        have hq : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · have e : l ^ (-s) * (l * (2 * l ^ m)) = 2 * l ^ ((m:ℝ) + 1 - s) := by
          have : l ^ ((m:ℝ) + 1 - s) = l ^ (-s) * l ^ (m + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hl0]; congr 1; push_cast; ring
          rw [this, pow_succ]; ring
        rw [e]
        have : l ^ ((m:ℝ) + 1 - s) ≤ 1 := Real.rpow_le_one hl0.le h1 (by linarith)
        have : 0 < h ^ al m s := Real.rpow_pos_of_pos hh0 _
        nlinarith
    · have hb : h * l ^ (1 - s) ≤ h ^ al m s := by
        rcases Nat.eq_zero_or_pos m with h2 | h2
        · subst h2
          simp only [Nat.cast_zero, zero_add, sub_zero] at *
          calc _ ≤ h * h⁻¹ ^ (1 - s) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hl0.le hl2 (by linarith)) hh0.le
            _ = h ^ s := by
                rw [Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le]
                nth_rewrite 1 [← Real.rpow_one h]
                rw [← Real.rpow_add hh0]; congr 1; ring
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hh0 hh1 a3
        · have : (1:ℝ) ≤ m := by exact_mod_cast h2
          have h3 : l ^ (1 - s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
          exact (mul_le_of_le_one_right hh0.le h3).trans hhα
      refine ⟨1 + m * l ^ (m - 1), by positivity, fun x hx => ?_, ?_⟩
      · have hy : |l * x| ≤ l := (abs_lx hl0 hx).trans (by linarith)
        exact gd_bd (κ := κ) (k := m + 1) (gr_hi (k := m) (q := m - 1) (by omega) h1 hy)
          (gr_hi (k := m) (q := m - 1) (by omega) h1 (by rwa [abs_neg]))
      · have e1 : l ^ (-s) * l = l ^ (1 - s) := by
          nth_rewrite 2 [← Real.rpow_one l]
          rw [← Real.rpow_add hl0]; congr 1; ring
        have e2 : l ^ (-s) * (l * (m * l ^ (m - 1))) ≤ m := by
          rcases Nat.eq_zero_or_pos m with h2 | h2
          · subst h2; simp
          · have h3 : l * l ^ (m - 1) = l ^ m := by rw [← pow_succ']; congr 1; omega
            have h4 : l ^ (-s) * l ^ m ≤ 1 := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hl0]
              exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
            calc _ = m * (l ^ (-s) * (l * l ^ (m - 1))) := by ring
              _ ≤ m * 1 := by rw [h3]; exact mul_le_mul_of_nonneg_left h4 hm0
              _ = m := mul_one _
        have e3 : 0 < h ^ al m s := Real.rpow_pos_of_pos hh0 _
        calc _ = h * (l ^ (-s) * l) + l ^ (-s) * (l * (m * l ^ (m - 1))) * h := by ring
          _ ≤ h ^ al m s + m * h ^ al m s := by
              rw [e1]; exact add_le_add hb (mul_le_mul e2 hhα hh0.le hm0)
          _ ≤ _ := by linarith
  obtain ⟨M, hM0, hM1, hM2⟩ := key
  have hν := ceil_m hm hm1
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => ((l ^ (-s) : ℝ) : ℂ) * gp κ ⌈s⌉₊ (l * x))
    (f' := fun x => ((l ^ (-s) : ℝ) : ℂ) * (l • gd κ ⌈s⌉₊ (l * x))) (C := l ^ (-s) * (l * M))
    (s := Set.Icc (-(1 / 2)) (1 / 2)) (x := x) (y := x')
    (fun y _ => by
      have := (gp_hasDeriv κ ⌈s⌉₊ (l * y)).scomp y ((hasDerivAt_id y).const_mul l)
      rw [mul_one] at this
      exact (this.const_mul _).hasDerivWithinAt)
    (fun y hy => by
      rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg p2.le, Real.norm_of_nonneg hl0.le, hν]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM1 y (abs_le.2 hy)) hl0.le) p2.le)
    (convex_Icc _ _) (abs_le.1 hx) (abs_le.1 hx')
  beta_reduce at h1
  rw [← it_Kf, ← it_Kf, ← mul_sub, norm_mul, it_norm, one_mul, ← Complex.ofReal_sub, Complex.norm_real] at h1
  exact (h1.trans (mul_le_mul_of_nonneg_left hxx (by positivity))).trans hM2

omit hm hm1 hs in
theorem pr_lip (κ : ℕ) {x x' : ℝ} (hx : |x| ≤ 1 / 2) (hx' : |x'| ≤ 1 / 2) : |pr κ x' - pr κ x| ≤ |x' - x| := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := pr κ)
    (f' := fun x => (κ * x ^ (κ - 1)) / (κ.factorial : ℝ)) (C := 1)
    (s := Set.Icc (-(1 / 2)) (1 / 2)) (x := x) (y := x')
    (fun y _ => ((hasDerivAt_pow κ y).div_const _).hasDerivWithinAt)
    (fun y hy => by
      have hy' : |y| ≤ 1 := (abs_le.2 hy).trans (by norm_num)
      have h2 : (κ:ℝ) ≤ κ.factorial := by exact_mod_cast Nat.self_le_factorial κ
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, div_le_one (by positivity)]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg _) hy')).trans h2)
    (convex_Icc _ _) (abs_le.1 hx) (abs_le.1 hx')
  rwa [one_mul] at h1

/-- Sai số giữa các nút. -/
theorem node_error {N : ℕ} (hN : 1 ≤ N) {τ b : ℝ} {y : ℤ → ℝ} {c : LN N → ℝ} (hc : Feas s κ N τ y c)
    (hb : ∑ j, |c j| ≤ b) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |∑ j, c j * Kf s κ ((j:ℕ) * hh N) x - pr κ x| ≤ τ + eN κ N y + (1 + (m + 2) * b) * hh N ^ al m s := by
  obtain ⟨a0, a1, a2, a3⟩ := al_facts hm hm1
  have h0 := hh_pos N
  have h1 := hh_le N
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  set h := hh N with hhd
  have hhα : h ≤ h ^ al m s := by
    conv_lhs => rw [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1 a1
  have hp : 0 < h ^ al m s := Real.rpow_pos_of_pos h0 _
  set i := round (x / h)
  have hi : i ∈ XN N := by
    have h3 := half_div hN
    rw [← hhd] at h3
    have h4 := abs_le.1 hx
    unfold XN; rw [Finset.mem_Icc]
    constructor
    · have : round (((-(2 ^ (N - 1)) : ℤ)) : ℝ) ≤ round (x / h) := by
        rw [round_eq, round_eq]
        refine Int.floor_le_floor (add_le_add ?_ le_rfl)
        rw [le_div_iff₀ h0]; push_cast; linarith
      rwa [round_intCast] at this
    · have : round (x / h) ≤ round (((2 ^ (N - 1) : ℤ)) : ℝ) := by
        rw [round_eq, round_eq]
        refine Int.floor_le_floor (add_le_add ?_ le_rfl)
        rw [div_le_iff₀ h0]; push_cast; linarith
      rwa [round_intCast] at this
  have hix := (mem_XN hN i).1 hi
  have hd : |x - i * h| ≤ h := by
    have h4 : |x / h - (i:ℝ)| ≤ 1 / 2 := abs_sub_round (x / h)
    have e : x - i * h = (x / h - (i:ℝ)) * h := by field_simp
    rw [e, abs_mul, abs_of_pos h0]; nlinarith
  have b1 : |∑ j, c j * Kf s κ ((j:ℕ) * h) x - ∑ j, c j * Kf s κ ((j:ℕ) * h) (i * h)| ≤
      b * ((m + 2) * h ^ al m s) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j, |c j| * ((m + 2) * h ^ al m s) := Finset.sum_le_sum fun j _ => by
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hj := Finset.mem_Icc.1 j.2
          refine K_dx hm hm1 h0 h1 ?_ ?_ hix hx hd
          · exact le_mul_of_one_le_left h0.le (by exact_mod_cast hj.1)
          · have hj2 : (((j : LN N) : ℕ) : ℝ) ≤ 2 ^ (2 * N) := by exact_mod_cast hj.2
            refine (mul_le_mul_of_nonneg_right hj2 h0.le).trans (le_of_eq ?_)
            simp only [h, hh]; rw [inv_inv, two_mul, pow_add]; field_simp
      _ = (∑ j, |c j|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  have b2 := hc i hi
  have b3 := eN_le κ N y hi
  have b4 := (pr_lip κ hix hx).trans hd
  rw [abs_le] at *
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

omit hm hm1 hs in
theorem one_add_pow_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : (1 + x) ^ k ≤ 1 + 3 ^ k * x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h1 : (1:ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    calc _ ≤ (1 + 3 ^ k * x) * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 3 ^ k) (mul_nonneg hx (sub_nonneg.2 hx1)),
          mul_nonneg hx (sub_nonneg.2 h1)]

/-- [Định lý 6.6, (jet:ratebound)] `C` chỉ phụ thuộc `s, κ`. -/
theorem jet_rate (hsκ : s < κ) : ∃ C > 0, ∀ (τ : ℕ → ℝ) (y : ℕ → ℤ → ℝ), (∀ N, 0 < τ N) →
    Tendsto τ atTop (𝓝 0) → Tendsto (fun N => hh N ^ al m s / τ N) atTop (𝓝 0) →
    Tendsto (fun N => eN κ N (y N) / τ N) atTop (𝓝 0) → ∀ᶠ N in atTop,
      (∃ c : LN N → ℝ, Feas s κ N (τ N) (y N) c ∧ ∑ j, |c j| = betaN s κ N (τ N) (y N) ∧
        ∀ c', Feas s κ N (τ N) (y N) c' → ∑ j, |c j| ≤ ∑ j, |c' j|) ∧
      0 ≤ beta s κ - betaN s κ N (τ N) (y N) ∧
      beta s κ - betaN s κ N (τ N) (y N) ≤
        C * (τ N + eN κ N (y N) + hh N ^ al m s) ^ (1 / (s + 3 / 2)) := by
  have hs0 := hs.out
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hνs : s < (⌈s⌉₊ : ℕ) := by rw [ceil_m hm hm1]; push_cast; exact hm1
  obtain ⟨C, hC, hcor⟩ := correct (s := s) (κ := κ) hνs hsκ
  set β0 := beta s κ
  have hβ : 0 ≤ β0 := beta_nonneg κ
  set C1 := 1 + ((m:ℝ) + 2) * β0
  have hC1 : 1 ≤ C1 := by have : 0 ≤ ((m:ℝ) + 2) * β0 := by positivity
                          linarith
  set D := 4 * ((m:ℝ) + 2) ^ 2
  have hq : 0 < 1 / (s + 3 / 2) := by positivity
  refine ⟨2 * 3 ^ κ * β0 + 2 * (C * C1), by positivity, fun τ y hτ0 hτ hhτ heτ => ?_⟩
  have hhα : ∀ N, 0 < hh N ^ al m s := fun N => Real.rpow_pos_of_pos (hh_pos N) _
  have t1 : Tendsto (fun N => hh N ^ al m s) atTop (𝓝 0) := by
    have := hhτ.mul hτ
    rw [mul_zero] at this
    exact this.congr fun N => div_mul_cancel₀ _ (hτ0 N).ne'
  have t2 : Tendsto (fun N => eN κ N (y N)) atTop (𝓝 0) := by
    have := heτ.mul hτ
    rw [mul_zero] at this
    exact this.congr fun N => div_mul_cancel₀ _ (hτ0 N).ne'
  have t3 : Tendsto (fun N => τ N + eN κ N (y N) + hh N ^ al m s) atTop (𝓝 0) := by
    simpa using (hτ.add t2).add t1
  have t4 : Tendsto (fun N => (τ N + eN κ N (y N) + hh N ^ al m s) ^ (1 / (s + 3 / 2))) atTop (𝓝 0) := by
    have := t3.rpow_const (p := 1 / (s + 3 / 2)) (Or.inr hq.le)
    rwa [Real.zero_rpow hq.ne'] at this
  have t5 : Tendsto (fun N => eN κ N (y N) / τ N + β0 * D * (hh N ^ al m s / τ N)) atTop (𝓝 0) := by
    simpa using heτ.add (hhτ.const_mul (β0 * D))
  filter_upwards [t5.eventually (ge_mem_nhds one_pos), t4.eventually (ge_mem_nhds (show (0:ℝ) < 1 / 4 by norm_num)),
    t3.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1] with N h1 h2 h3 hN
  have hfe : eN κ N (y N) + β0 * (D * hh N ^ al m s) ≤ τ N := by
    have e : eN κ N (y N) / τ N + β0 * D * (hh N ^ al m s / τ N) =
        (eN κ N (y N) + β0 * (D * hh N ^ al m s)) / τ N := by ring
    rw [e, div_le_one (hτ0 N)] at h1; exact h1
  obtain ⟨c, c1, c2, c3, c4⟩ := lp_solve hm hm1 hsκ hN hfe
  refine ⟨⟨c, c1, c2, c3⟩, ?_⟩
  set d := τ N + eN κ N (y N) + hh N ^ al m s
  set bN := betaN s κ N (τ N) (y N)
  have hd : 0 < d := by have := hτ0 N; have := eN_nonneg κ N (y N); have := hhα N; positivity
  have hbN : 0 ≤ bN := by rw [← c2]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  set t := d ^ (1 / (s + 3 / 2)) with htd
  have ht0 : 0 < t := Real.rpow_pos_of_pos hd _
  -- tổng `S_N` dưới dạng phức
  let e := (Fintype.equivFin (LN N)).symm
  have hS : ∀ x : ℝ, |x| ≤ 1 / 2 → ‖∑ j, (((c (e j) : ℝ)) : ℂ) * (Kf s κ (((e j : LN N) : ℕ) * hh N) x : ℂ) - pk κ x‖ ≤ C1 * d := by
    intro x hx
    rw [e.sum_comp fun j : LN N => ((c j : ℝ) : ℂ) * (Kf s κ ((j:ℕ) * hh N) x : ℂ), pr_pk]
    have h4 := node_error hm hm1 hN c1 (c2.le.trans c4) hx
    have h5 : ‖((∑ j, c j * Kf s κ ((j:ℕ) * hh N) x - pr κ x : ℝ) : ℂ)‖ ≤ C1 * d := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine h4.trans ?_
      have a1 := hτ0 N
      have a2 := eN_nonneg κ N (y N)
      simp only [d]
      nlinarith [mul_nonneg (sub_nonneg.2 hC1) (add_nonneg a1.le a2)]
    push_cast at h5
    exact h5
  have h6 := hcor t ht0 h2 (C1 * d) (by positivity) _ (fun j => ((c (e j) : ℝ) : ℂ))
    (fun j => ((e j : LN N) : ℕ) * hh N)
    (fun j => mul_pos (by exact_mod_cast (Finset.mem_Icc.1 (e j).2).1) (hh_pos N)) hS
  have h7 : ∑ j, ‖((c (e j) : ℝ) : ℂ)‖ = bN := by
    rw [← c2, ← e.sum_comp fun j => |c j|]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h7] at h6
  have h8 : (1 + 2 * t) ^ ((κ:ℝ) - s) ≤ 1 + 2 * 3 ^ κ * t := by
    calc _ ≤ (1 + 2 * t) ^ (κ:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (1 + 2 * t) ^ κ := Real.rpow_natCast _ _
      _ ≤ 1 + 3 ^ κ * (2 * t) := one_add_pow_le κ (by linarith) (by linarith)
      _ = _ := by ring
  have hw : 0 < t ^ (-s - 1 / 2) := Real.rpow_pos_of_pos ht0 _
  refine S6Frac.rate_final (A := 2 * 3 ^ κ) (C := C * C1) hs0 hd h3 (by positivity) (by positivity) hbN c4 ?_
  refine h6.trans (add_le_add (mul_le_mul_of_nonneg_right h8 hbN) ?_)
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h9 : t ^ 2 ≤ C1 * t ^ 2 := le_mul_of_one_le_left (by positivity) hC1
  calc _ ≤ C1 * t ^ 2 + C1 * d * t ^ (-s - 1 / 2) := by linarith
    _ = _ := by ring

end fixed

end AS

#print axioms AS.jet_dualbound
#print axioms AS.jet_rate
