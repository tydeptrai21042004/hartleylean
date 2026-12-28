import KQ6_3e_BoTro_gauge
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Bổ trợ cho Định lý 6.6: bước "Hiệu chỉnh phần dư"

`AS.correct`: nếu một tổng hữu hạn chi phí `b` cách `p = x^κ/κ!` không quá `δ` trên `I` thì
`β ≤ (1+2t)^{κ-s} b + C (t² + δ t^{-s-1/2})` với mọi `0 < t ≤ 1/4`.
Chứng minh như trong bài: co giãn, tích chập với `η_t`, khai triển Fourier, Bessel, Cauchy–Schwarz.
(Dùng chu kỳ `2π` thay cho chu kỳ `2`; `ρ ≤ 3/2` nên giá vẫn nằm trong một chu kỳ.)
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology MeasureTheory
open scoped FourierTransform

variable {s : ℝ} [hs : Fact (0 ≤ s)]

/-! ### Các phép toán trên `rB` -/

omit hs in
theorem InB.of {κ : ℕ} {r : ℝ} {V : ℝ → ℂ} (h : ∀ η > 0, ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (l : ι → ℝ),
    (∀ j, 0 < l j) ∧ ∑ j, ‖a j‖ ≤ r ∧
    ∀ x : ℝ, |x| ≤ 1 / 2 → ‖∑ j, a j * (Kf s κ (l j) x : ℂ) - V x‖ ≤ η) : InB s κ r V := by
  intro η hη
  obtain ⟨ι, _, a, l, h1, h2, h3⟩ := h η hη
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, a ∘ e, l ∘ e, fun j => h1 _, ?_, fun x hx => ?_⟩
  · rw [show ∑ j, ‖(a ∘ e) j‖ = ∑ j, ‖a j‖ from e.sum_comp fun j => ‖a j‖]; exact h2
  · rw [show ∑ j, (a ∘ e) j * (Kf s κ ((l ∘ e) j) x : ℂ) = ∑ j, a j * (Kf s κ (l j) x : ℂ) from
      e.sum_comp fun j => a j * (Kf s κ (l j) x : ℂ)]
    exact h3 x hx

omit hs in
theorem InB.mono {κ : ℕ} {r r' : ℝ} {V : ℝ → ℂ} (h : InB s κ r V) (hr : r ≤ r') : InB s κ r' V :=
  fun η hη => by
    obtain ⟨N, a, l, h1, h2, h3⟩ := h η hη
    exact ⟨N, a, l, h1, h2.trans hr, h3⟩

omit hs in
theorem InB.congr {κ : ℕ} {r : ℝ} {V W : ℝ → ℂ} (h : InB s κ r V) (hV : ∀ x, |x| ≤ 1 / 2 → V x = W x) :
    InB s κ r W := fun η hη => by
  obtain ⟨N, a, l, h1, h2, h3⟩ := h η hη
  exact ⟨N, a, l, h1, h2, fun x hx => by rw [← hV x hx]; exact h3 x hx⟩

omit hs in
theorem InB.add {κ : ℕ} {r r' : ℝ} {V W : ℝ → ℂ} (h : InB s κ r V) (h' : InB s κ r' W) :
    InB s κ (r + r') (fun x => V x + W x) := InB.of fun η hη => by
  obtain ⟨N, a, l, h1, h2, h3⟩ := h (η / 2) (half_pos hη)
  obtain ⟨N', a', l', h1', h2', h3'⟩ := h' (η / 2) (half_pos hη)
  refine ⟨Fin N ⊕ Fin N', inferInstance, Sum.elim a a', Sum.elim l l', ?_, ?_, fun x hx => ?_⟩
  · rintro (j | j); exacts [h1 j, h1' j]
  · rw [Fintype.sum_sum_type]; exact add_le_add h2 h2'
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    linarith [h3 x hx, h3' x hx]

omit hs in
theorem InB.zero (κ : ℕ) : InB s κ 0 (fun _ => 0) := InB.of fun η hη =>
  ⟨Empty, inferInstance, fun x => x.elim, fun x => x.elim, fun x => x.elim, by simp,
    fun x _ => by simpa using hη.le⟩

omit hs in
theorem InB.sum {κ : ℕ} {ι : Type*} (T : Finset ι) {r : ι → ℝ} {V : ι → ℝ → ℂ}
    (h : ∀ i ∈ T, InB s κ (r i) (V i)) : InB s κ (∑ i ∈ T, r i) (fun x => ∑ i ∈ T, V i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using InB.zero κ
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit hs in
theorem InB.smul {κ : ℕ} {r : ℝ} {V : ℝ → ℂ} (h : InB s κ r V) (c : ℂ) :
    InB s κ (‖c‖ * r) (fun x => c * V x) := fun η hη => by
  obtain ⟨N, a, l, h1, h2, h3⟩ := h (η / (‖c‖ + 1)) (by positivity)
  refine ⟨N, fun j => c * a j, l, h1, ?_, fun x hx => ?_⟩
  · simp only [norm_mul]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  · have : ∑ j, c * a j * (Kf s κ (l j) x : ℂ) - c * V x =
        c * (∑ j, a j * (Kf s κ (l j) x : ℂ) - V x) := by
      rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, norm_mul]
    calc _ ≤ (‖c‖ + 1) * (η / (‖c‖ + 1)) :=
          mul_le_mul (by linarith) (h3 x hx) (norm_nonneg _) (by positivity)
      _ = η := by field_simp

omit hs in
theorem InB.fin {κ : ℕ} {ι : Type} [Fintype ι] (a : ι → ℂ) (l : ι → ℝ) (hl : ∀ j, 0 < l j) :
    InB s κ (∑ j, ‖a j‖) (fun x => ∑ j, a j * (Kf s κ (l j) x : ℂ)) := InB.of fun η hη =>
  ⟨ι, inferInstance, a, l, hl, le_rfl, fun x _ => by rw [sub_self, norm_zero]; exact hη.le⟩

omit hs in
theorem InB.parity {κ i : ℕ} (h : Even κ ↔ Even i) {r : ℝ} {V : ℝ → ℂ} (hV : InB s i r V) :
    InB s κ r V := by
  have h1 : Pk κ = Pk i := by
    funext u; unfold Pk
    by_cases hi : Even i
    · rw [if_pos hi, if_pos (h.2 hi)]
    · rw [if_neg hi, if_neg fun hk => hi (h.1 hk)]
  have h2 : ∀ l x, Kf s κ l x = Kf s i l x := fun l x => by unfold Kf; rw [h1]
  intro η hη
  obtain ⟨N, a, l, k1, k2, k3⟩ := hV η hη
  exact ⟨N, a, l, k1, k2, fun x hx => by simp only [h2]; exact k3 x hx⟩

omit hs in
theorem Kf_scale (κ : ℕ) {ρ l : ℝ} (hρ : 0 < ρ) (hl : 0 < l) (y : ℝ) :
    Kf s κ (l / ρ) y = ρ ^ s * Kf s κ l (y / ρ) := by
  unfold Kf
  rw [show l / ρ * y = l * (y / ρ) by ring, Real.div_rpow hl.le hρ.le, Real.rpow_neg hρ.le, div_inv_eq_mul]
  ring

/-! ### Đa thức bậc `< ν` -/

def PolyLt (ν : ℕ) (f : ℝ → ℂ) : Prop := ∃ a : ℕ → ℂ, ∀ x : ℝ, f x = ∑ j ∈ Finset.range ν, a j * (x:ℂ) ^ j

theorem PolyLt.add {ν : ℕ} {f g : ℝ → ℂ} (hf : PolyLt ν f) (hg : PolyLt ν g) :
    PolyLt ν (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨fun j => a j + b j, fun x => by
    beta_reduce; rw [ha, hb, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring⟩

theorem PolyLt.smul {ν : ℕ} {f : ℝ → ℂ} (hf : PolyLt ν f) (c : ℂ) : PolyLt ν (fun x => c * f x) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨fun j => c * a j, fun x => by
    beta_reduce; rw [ha, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring⟩

theorem PolyLt.sub {ν : ℕ} {f g : ℝ → ℂ} (hf : PolyLt ν f) (hg : PolyLt ν g) :
    PolyLt ν (fun x => f x - g x) := by
  have := hf.add (hg.smul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this

theorem PolyLt.zero (ν : ℕ) : PolyLt ν (fun _ => 0) := ⟨fun _ => 0, fun x => by simp⟩

theorem PolyLt.sum {ν : ℕ} {ι : Type*} (T : Finset ι) {f : ι → ℝ → ℂ} (h : ∀ i ∈ T, PolyLt ν (f i)) :
    PolyLt ν (fun x => ∑ i ∈ T, f i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using PolyLt.zero ν
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem PolyLt.mon {ν j : ℕ} (h : j < ν) : PolyLt ν (fun x => (x:ℂ) ^ j) :=
  ⟨fun i => if i = j then 1 else 0, fun x => by
    rw [Finset.sum_eq_single j (fun i _ hi => by beta_reduce; rw [if_neg hi, zero_mul])
      (fun hj => absurd (Finset.mem_range.2 h) hj)]
    beta_reduce; rw [if_pos rfl, one_mul]⟩

theorem poly_small {ν : ℕ} {C : ℝ} : ∀ a : ℕ → ℂ, (∀ x : ℝ, 0 < |x| → |x| ≤ 1 / 2 →
    ‖∑ j ∈ Finset.range ν, a j * (x:ℂ) ^ j‖ ≤ C * |x| ^ ν) → ∀ j < ν, a j = 0 := by
  induction ν with
  | zero => intro a _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ ν ih =>
    intro a h
    have h0 : a 0 = 0 := by
      have hc : Continuous fun x : ℝ => ∑ j ∈ Finset.range (ν + 1), a j * (x:ℂ) ^ j := by fun_prop
      have h1 := (hc.norm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have e : ∑ j ∈ Finset.range (ν + 1), a j * (((0:ℝ)):ℂ) ^ j = a 0 := by
        rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by simp]; simp
      rw [e] at h1
      have hc2 : Continuous fun x : ℝ => C * |x| ^ (ν + 1) := by fun_prop
      have h2 := (hc2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [abs_zero, zero_pow (Nat.succ_ne_zero ν), mul_zero] at h2
      have h3 : ‖a 0‖ ≤ 0 := by
        refine le_of_tendsto_of_tendsto h1 h2 ?_
        filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num)] with x hx
        have : |x| = x := abs_of_pos hx.1
        exact h x (by rw [this]; exact hx.1) (by rw [this]; exact hx.2)
      exact norm_le_zero_iff.1 h3
    have h1 := ih (fun j => a (j + 1)) fun x hx hx1 => by
      have := h x hx hx1
      rw [Finset.sum_range_succ', h0, zero_mul, add_zero] at this
      have e : ∑ j ∈ Finset.range ν, a (j + 1) * (x:ℂ) ^ (j + 1) =
          (∑ j ∈ Finset.range ν, a (j + 1) * (x:ℂ) ^ j) * x := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_succ, ← mul_assoc] at this
      exact le_of_mul_le_mul_right this hx
    intro j hj
    cases j with
    | zero => exact h0
    | succ j => exact h1 j (by omega)

theorem PolyLt.eq_zero {ν : ℕ} {f g : ℝ → ℂ} (hf : PolyLt ν f) {C : ℝ}
    (hfg : ∀ x, |x| ≤ 1 / 2 → g x = f x) (hg : ∀ x, |x| ≤ 1 / 2 → ‖g x‖ ≤ C * |x| ^ ν) :
    ∀ x, |x| ≤ 1 / 2 → g x = 0 := by
  obtain ⟨a, ha⟩ := hf
  have h := poly_small a (C := C) fun x _ hx => by rw [← ha, ← hfg x hx]; exact hg x hx
  intro x hx
  rw [hfg x hx, ha]
  exact Finset.sum_eq_zero fun j hj => by rw [h j (Finset.mem_range.1 hj), zero_mul]

/-! ### Tích chập -/

section conv
variable {φ : ℝ → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
include hφ hc

theorem int_mul {G : ℝ → ℂ} (hG : Continuous G) : Integrable fun y => φ y * G y :=
  (hφ.mul hG).integrable_of_hasCompactSupport (hc.mul_right (f' := G))

theorem conv_poly {ν : ℕ} {f : ℝ → ℂ} (hf : PolyLt ν f) : PolyLt ν (fun x => ∫ y, φ y * f (x - y)) := by
  obtain ⟨a, ha⟩ := hf
  have h1 : ∀ x : ℝ, ∫ y, φ y * f (x - y) = ∑ j ∈ Finset.range ν, ∑ m ∈ Finset.range (j + 1),
      (a j * (j.choose m : ℂ) * ∫ y, φ y * (((-y : ℝ)) : ℂ) ^ (j - m)) * (x:ℂ) ^ m := by
    intro x
    have hint : ∀ j m, Integrable fun y : ℝ => (a j * (j.choose m : ℂ) * (x:ℂ) ^ m) *
        (φ y * (((-y : ℝ)) : ℂ) ^ (j - m)) := fun j m =>
      (int_mul hφ hc (G := fun y : ℝ => (((-y : ℝ)) : ℂ) ^ (j - m)) (by fun_prop)).const_mul _
    have e : (fun y => φ y * f (x - y)) = fun y => ∑ j ∈ Finset.range ν, ∑ m ∈ Finset.range (j + 1),
        (a j * (j.choose m : ℂ) * (x:ℂ) ^ m) * (φ y * (((-y : ℝ)) : ℂ) ^ (j - m)) := by
      funext y
      rw [ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((x - y : ℝ) : ℂ) = (x:ℂ) + ((-y : ℝ) : ℂ) by push_cast; ring, add_pow, Finset.mul_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e, integral_finset_sum _ fun j _ => integrable_finset_sum _ fun m _ => hint j m]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun m _ => hint j m]
    exact Finset.sum_congr rfl fun m _ => by rw [integral_const_mul]; ring
  have h2 : PolyLt ν (fun x : ℝ => ∑ j ∈ Finset.range ν, ∑ m ∈ Finset.range (j + 1),
      (a j * (j.choose m : ℂ) * ∫ y, φ y * (((-y : ℝ)) : ℂ) ^ (j - m)) * (x:ℂ) ^ m) :=
    PolyLt.sum _ fun j hj => PolyLt.sum _ fun m hm => (PolyLt.mon (by
      have := Finset.mem_range.1 hj; have := Finset.mem_range.1 hm; omega)).smul _
  obtain ⟨b, hb⟩ := h2
  exact ⟨b, fun x => by rw [← hb x]; exact h1 x⟩

omit hφ hc in
theorem gr_poly (k : ℕ) (l : ℝ) : PolyLt k (fun x => gr 0 (l * x) - gr k (l * x)) := by
  refine ⟨fun j => (Complex.I * l) ^ j / (j.factorial : ℂ), fun x => ?_⟩
  beta_reduce; unfold gr
  rw [Finset.sum_range_zero, sub_zero, sub_sub_cancel]
  exact Finset.sum_congr rfl fun j _ => by push_cast; rw [← mul_assoc, mul_pow]; ring

omit hφ hc in
theorem gp_poly (κ k : ℕ) (l : ℝ) : PolyLt k (fun x => gp κ 0 (l * x) - gp κ k (l * x)) := by
  have h := ((gr_poly k l).smul (1 / 2)).add ((gr_poly k (-l)).smul ((-1) ^ κ / 2))
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun x => ?_⟩
  rw [← ha]; beta_reduce; unfold gp; rw [neg_mul]; ring

theorem conv_K (hev : ∀ y, φ (-y) = φ y) (κ : ℕ) (l : ℝ) :
    PolyLt ⌈s⌉₊ (fun x => (∫ y, φ y * (Kf s κ l (x - y) : ℂ)) -
      (∫ y, φ y * gr 0 (l * y)) * (Kf s κ l x : ℂ)) := by
  set ν := ⌈s⌉₊
  set c : ℂ := (it κ)⁻¹ * ((l ^ (-s) : ℝ) : ℂ)
  set Φ := ∫ y, φ y * gr 0 (l * y)
  have hK : ∀ x, (Kf s κ l x : ℂ) = c * gp κ ν (l * x) := fun x => by
    simp only [c]; rw [mul_assoc, ← it_Kf, inv_mul_cancel_left₀ (it_ne κ)]
  have h1 := conv_gp hφ hc hev κ (k := 0) (i := 0) le_rfl l
  simp only [iteratedDeriv_zero] at h1
  have hq := gp_poly κ ν l
  have h2 := ((hq.smul (Φ * c)).sub ((conv_poly hφ hc hq).smul c))
  obtain ⟨a, ha⟩ := h2
  refine ⟨a, fun x => ?_⟩
  rw [← ha]
  have hg : ∀ k, Integrable fun y => φ y * gp κ k (l * (x - y)) := fun k =>
    int_ok hφ hc (gp_smooth κ k l).continuous x
  have e1 : ∫ y, φ y * (gp κ 0 (l * (x - y)) - gp κ ν (l * (x - y))) =
      Φ * gp κ 0 (l * x) - ∫ y, φ y * gp κ ν (l * (x - y)) := by
    rw [← h1 x, ← integral_sub (hg 0) (hg ν)]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have e2 : ∫ y, φ y * (Kf s κ l (x - y) : ℂ) = c * ∫ y, φ y * gp κ ν (l * (x - y)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      show φ y * (Kf s κ l (x - y) : ℂ) = _; rw [hK]; ring)
  beta_reduce; rw [e1, e2, hK]; ring

omit hφ hc in
theorem pk_add (κ : ℕ) (x z : ℝ) : pk κ (x + z) = ∑ i ∈ Finset.range (κ + 1), pk i x * pk (κ - i) z := by
  unfold pk
  simp only [← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, add_pow, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have h' : (κ.choose i : ℝ) * i.factorial * (κ - i).factorial = κ.factorial := by exact_mod_cast h
  have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((κ - i).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (κ.factorial : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm, div_eq_div_iff h3 (mul_ne_zero h1 h2), ← h']; ring

/-- Mômen `∫ φ(y) (-y)^j/j! dy`. -/
theorem conv_pk (κ : ℕ) (x : ℝ) : ∫ y, φ y * pk κ (x - y) =
    ∑ i ∈ Finset.range (κ + 1), (∫ y, φ y * pk (κ - i) (-y)) * pk i x := by
  have hint : ∀ i, Integrable fun y => pk i x * (φ y * pk (κ - i) (-y)) := fun i =>
    (int_mul hφ hc (G := fun y => pk (κ - i) (-y))
      ((pk_smooth (κ - i)).continuous.comp continuous_neg)).const_mul _
  have e : (fun y => φ y * pk κ (x - y)) = fun y => ∑ i ∈ Finset.range (κ + 1),
      pk i x * (φ y * pk (κ - i) (-y)) := by
    funext y
    rw [sub_eq_add_neg, pk_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, integral_finset_sum _ fun i _ => hint i]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring

omit hc hφ in
theorem mom_odd (hev : ∀ y, φ (-y) = φ y) {j : ℕ} (hj : ¬ Even j) : ∫ y, φ y * pk j (-y) = 0 := by
  have h1 : ∫ y, φ y * pk j (-y) = ∫ y, φ y * pk j y := by
    rw [← integral_neg_eq_self]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      show φ (-y) * pk j (- -y) = _; rw [hev, neg_neg])
  have h2 : ∫ y, φ y * pk j (-y) = -∫ y, φ y * pk j y := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      show φ y * pk j (-y) = _
      rw [half_ev, (Nat.not_even_iff_odd.1 hj).neg_one_pow]; ring)
  have h3 : ∫ y, φ y * pk j y = 0 := by
    have h := h1.symm.trans h2
    have : (2:ℂ) * ∫ y, φ y * pk j y = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  rw [h1, h3]

theorem mom_le {t : ℝ} (ht1 : t ≤ 1) (hsup : ∀ y, t < |y| → φ y = 0)
    (hn : ∫ y, ‖φ y‖ = 1) {j : ℕ} (hj : 2 ≤ j) : ‖∫ y, φ y * pk j (-y)‖ ≤ t ^ 2 := by
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have : ∫ y, ‖φ y‖ * t ^ 2 = t ^ 2 := by rw [integral_mul_const, hn, one_mul]
  rw [← this]
  refine norm_integral_le_of_norm_le (hφi.norm.mul_const _) (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  by_cases hy : |y| ≤ t
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold pk
    have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j.factorial_ne_zero
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast]
    calc _ ≤ |y| ^ j := div_le_self (by positivity) hf
      _ ≤ |y| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) (hy.trans ht1) hj
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  · rw [hsup y (not_le.1 hy), norm_zero, zero_mul, zero_mul]

end conv

/-! ### Bessel -/

noncomputable def vh (R : ℝ) (V : ℝ → ℂ) (n : ℤ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y in Set.Icc (-R) R, ze y ^ (-n) * V y

theorem vh_bessel {R M : ℝ} (hR : R < Real.pi) {V : ℝ → ℂ} (hV : Continuous V)
    (hM : ∀ y, |y| ≤ R → ‖V y‖ ≤ M) (hM0 : 0 ≤ M) :
    Summable (fun n => ‖vh R V n‖ ^ 2) ∧ ∑' n, ‖vh R V n‖ ^ 2 ≤ M ^ 2 := by
  have hp := Real.pi_pos
  have hab : -Real.pi < Real.pi := by linarith
  set f : ℝ → ℂ := (Set.Icc (-R) R).indicator V with hf
  have hfb : ∀ y, ‖f y‖ ≤ M := fun y => by
    simp only [hf, Set.indicator]; split_ifs with h
    · exact hM y (abs_le.2 h)
    · rw [norm_zero]; exact hM0
  have hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (hV.stronglyMeasurable.indicator measurableSet_Icc).aestronglyMeasurable
  have hL2 : MemLp f 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    MemLp.of_bound hfm M (Eventually.of_forall hfb)
  have hsub : Set.Icc (-R) R ⊆ Set.Ioc (-Real.pi) Real.pi := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hco : ∀ n, fourierCoeffOn hab f n = vh R V n := fun n => by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hab.le, Complex.real_smul]
    unfold vh
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
    congr 1
    have e : ∀ x : ℝ, fourier (-n) (x : AddCircle (2 * Real.pi)) • f x =
        (Set.Icc (-R) R).indicator (fun y => ze y ^ (-n) * V y) x := fun x => by
      have hz : fourier (-n) (x : AddCircle (2 * Real.pi)) = ze x ^ (-n) := by
        rw [fourier_coe_apply, ze_zpow]; congr 1
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        push_cast; field_simp
      rw [hz, smul_eq_mul]
      simp only [hf, Set.indicator]; split_ifs <;> simp
    simp only [e]
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub]
  have h := hasSum_sq_fourierCoeffOn hab hL2
  simp only [hco] at h
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq, intervalIntegral.integral_of_le hab.le, smul_eq_mul, inv_mul_le_iff₀ (by linarith)]
  have h1 : ‖∫ x in Set.Ioc (-Real.pi) Real.pi, ‖f x‖ ^ 2‖ ≤
      M ^ 2 * (volume.real (Set.Ioc (-Real.pi) Real.pi)) := by
    refine norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) fun x _ => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hfb x) 2
  rw [Real.volume_real_Ioc_of_le hab.le] at h1
  rw [mul_comm]
  exact (le_abs_self _).trans h1

/-! ### Hàm trơn cố định `η` -/

theorem exists_eta (L : ℕ) : ∃ (η : ℝ → ℂ) (M : ℝ), 0 < M ∧ Cut L 1 M η ∧ (∀ y, η (-y) = η y) ∧
    HasCompactSupport η ∧ ∫ y, ‖η y‖ = 1 ∧ ∫ y, η y = 1 := by
  let ψ : ContDiffBump (0:ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set φ : ℝ → ℂ := fun y => ((ψ.normed volume y : ℝ) : ℂ) with hφd
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.ofRealCLM.contDiff.comp ψ.contDiff_normed
  have hφc : HasCompactSupport φ :=
    ψ.hasCompactSupport_normed.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have hφ0 : ∀ y, 1 < |y| → φ y = 0 := fun y hy => by
    have : ψ.normed volume y = 0 := by
      by_contra hne
      have h1 : y ∈ Function.support (ψ.normed volume) := hne
      rw [ψ.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h1
      exact absurd h1 (not_lt.2 hy.le)
    simp only [hφd, this, Complex.ofReal_zero]
  obtain ⟨M0, h0⟩ := hφc.exists_bound_of_continuous hφs.continuous
  obtain ⟨M1, h1⟩ := (cpt_iter hφc L).exists_bound_of_continuous (smi hφs L).continuous
  refine ⟨φ, max (max M0 M1) 1, by positivity, ⟨smn hφs L, hφ0,
    fun x => (h0 x).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun x => (h1 x).trans ((le_max_right _ _).trans (le_max_left _ _))⟩,
    fun y => by simp only [hφd]; rw [ψ.normed_neg], hφc, ?_, ?_⟩
  · rw [← ψ.integral_normed (μ := volume)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show ‖((ψ.normed volume y : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (ψ.nonneg_normed y)]
  · have := integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun y => ψ.normed volume y)
    rw [ψ.integral_normed] at this
    exact this.trans Complex.ofReal_one

/-! ### `η_t ⋆ V` là một phần tử của `A_s` với chuẩn nhỏ -/

theorem conv_elem {L : ℕ} (hL : ⌈s⌉₊ + 2 ≤ L) {η : ℝ → ℂ} {M : ℝ} (hM : 0 < M) (hη : Cut L 1 M η)
    (hηc : HasCompactSupport η) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 4) {V : ℝ → ℂ} (hV : Continuous V)
    {B : ℝ} (hB : 0 < B) (hVB : ∀ y, |y| ≤ 1 / 2 + t → ‖V y‖ ≤ B) :
    ∃ X : As s, ‖X‖ ≤ B * (2 * (2 ^ (L + 2) * 1 * M) * t ^ (-s - 1 / 2)) ∧
      Summable (fun n : ℤ => ‖X n‖ * |(n:ℝ)| ^ ⌈s⌉₊) ∧
      ∀ x, |x| ≤ 1 / 2 → fs x X = ∫ y, ((t⁻¹ : ℝ) : ℂ) * η (y / t) * V (x - y) := by
  have hs0 := hs.out
  have hp3 := Real.pi_gt_three
  set ν := ⌈s⌉₊
  have hsν : s ≤ ν := Nat.le_ceil s
  have hLr : (ν:ℝ) + 2 ≤ L := by exact_mod_cast hL
  set A : ℝ := 2 ^ (L + 2) * 1 * M with hA
  have hA0 : 0 < A := by positivity
  set R := 1 / 2 + t with hR
  set g : ℤ → ℂ := fun n => 𝓕 η (t * n / (2 * Real.pi))
  have hb1 : ∀ n : ℤ, 1 ≤ 1 + t * |(n:ℝ)| := fun n => by have := abs_nonneg (n:ℝ); nlinarith
  have hb0 : ∀ n : ℤ, 0 < 1 + t * |(n:ℝ)| := fun n => by linarith [hb1 n]
  have hg : ∀ n, ‖g n‖ ≤ A * (1 + t * |(n:ℝ)|) ^ (-(L:ℝ)) := fun n => by
    have h1 := four_decay zero_le_one hη (t * n / (2 * Real.pi))
    rw [show 2 * Real.pi * (t * n / (2 * Real.pi)) = t * n by field_simp, abs_mul, abs_of_pos ht] at h1
    rw [Real.rpow_neg (hb0 n).le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (hb0 n) _)]
    exact h1
  have hbn : ∀ n : ℤ, 1 + |(n:ℝ)| ≤ t⁻¹ * (1 + t * |(n:ℝ)|) := fun n => by
    rw [← div_eq_inv_mul, le_div_iff₀ ht]; nlinarith [abs_nonneg (n:ℝ)]
  set k : ℤ → ℝ := fun n => t * (1 + t * |(n:ℝ)|) ^ (-(2:ℝ))
  obtain ⟨hk1, hk2⟩ := ker_sum (p := 2) one_lt_two ht (by linarith)
  have hk3 : ∑' n, k n ≤ 3 := hk2.trans (by norm_num)
  have hk0 : ∀ n, 0 ≤ k n := fun n => mul_nonneg ht.le (Real.rpow_nonneg (hb0 n).le _)
  -- trọng số bất kỳ `0 ≤ q ≤ ν`
  have hgw : ∀ q : ℝ, 0 ≤ q → q ≤ ν → ∀ n : ℤ, ‖g n‖ * (1 + |(n:ℝ)|) ^ q ≤
      A * t ^ (-q) * (1 + t * |(n:ℝ)|) ^ (-(2:ℝ)) := fun q hq hqν n => by
    have h1 : (1 + |(n:ℝ)|) ^ q ≤ t ^ (-q) * (1 + t * |(n:ℝ)|) ^ q := by
      rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le, ← Real.mul_rpow (by positivity) (hb0 n).le]
      exact Real.rpow_le_rpow (by positivity) (hbn n) hq
    calc _ ≤ A * (1 + t * |(n:ℝ)|) ^ (-(L:ℝ)) * (t ^ (-q) * (1 + t * |(n:ℝ)|) ^ q) :=
          mul_le_mul (hg n) h1 (by positivity) (mul_nonneg hA0.le (Real.rpow_nonneg (hb0 n).le _))
      _ = A * t ^ (-q) * ((1 + t * |(n:ℝ)|) ^ (-(L:ℝ)) * (1 + t * |(n:ℝ)|) ^ q) := by ring
      _ ≤ _ := by
          rw [← Real.rpow_add (hb0 n)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hb1 n) (by linarith))
            (by positivity)
  obtain ⟨v1, v2⟩ := vh_bessel (R := R) (by linarith) hV hVB hB.le
  have hvB : ∀ n, ‖vh R V n‖ ≤ B := fun n => by
    have := (v1.le_tsum n fun _ _ => by positivity).trans v2
    exact (abs_le_of_sq_le_sq' this hB.le).2
  -- Cauchy–Schwarz
  set B0 := 2 * A * t ^ (-s - 1 / 2) with hB0d
  have htp : 0 < t ^ (-s - 1 / 2) := Real.rpow_pos_of_pos ht _
  have hB0 : 0 < B0 := by positivity
  have hsq : ∀ n : ℤ, (‖g n‖ * ws s n) ^ 2 ≤ A ^ 2 * (t ^ (-s - 1 / 2)) ^ 2 * k n := fun n => by
    have h1 := hgw s hs0 hsν n
    have h2 : (1 + t * |(n:ℝ)|) ^ (-(2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hb1 n) (by norm_num)
    have h3 : 0 ≤ (1 + t * |(n:ℝ)|) ^ (-(2:ℝ)) := Real.rpow_nonneg (hb0 n).le _
    have h4 : (t ^ (-s - 1 / 2)) ^ 2 * t = (t ^ (-s)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      conv_lhs => arg 2; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; congr 1; push_cast; ring
    calc _ ≤ (A * t ^ (-s) * (1 + t * |(n:ℝ)|) ^ (-(2:ℝ))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) ((ws_isW hs0).nn n)) h1 2
      _ = A ^ 2 * (t ^ (-s)) ^ 2 * ((1 + t * |(n:ℝ)|) ^ (-(2:ℝ)) * (1 + t * |(n:ℝ)|) ^ (-(2:ℝ))) := by ring
      _ ≤ A ^ 2 * (t ^ (-s)) ^ 2 * ((1 + t * |(n:ℝ)|) ^ (-(2:ℝ)) * 1) := by gcongr
      _ = _ := by rw [← h4]; simp only [k]; ring
  set θ := B0 / B
  have hθ : 0 < θ := by positivity
  have hterm : ∀ n : ℤ, ‖g n * vh R V n‖ * ws s n ≤
      θ / 2 * ‖vh R V n‖ ^ 2 + θ⁻¹ / 2 * (A ^ 2 * (t ^ (-s - 1 / 2)) ^ 2 * k n) := fun n => by
    have h1 : 0 ≤ θ⁻¹ / 2 * (θ * ‖vh R V n‖ - ‖g n‖ * ws s n) ^ 2 := by positivity
    have h2 : θ⁻¹ / 2 * (θ * ‖vh R V n‖ - ‖g n‖ * ws s n) ^ 2 =
        θ / 2 * ‖vh R V n‖ ^ 2 + θ⁻¹ / 2 * (‖g n‖ * ws s n) ^ 2 - ‖g n‖ * ‖vh R V n‖ * ws s n := by
      field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left (hsq n) (show 0 ≤ θ⁻¹ / 2 by positivity)
    rw [norm_mul]; linarith
  have hmaj := (v1.mul_left (θ / 2)).add ((hk1.mul_left (A ^ 2 * (t ^ (-s - 1 / 2)) ^ 2)).mul_left (θ⁻¹ / 2))
  have hXs : Summable fun n : ℤ => ‖g n * vh R V n‖ * ws s n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) ((ws_isW hs0).nn n)) hterm hmaj
  let X : As s := ⟨fun n => g n * vh R V n, hXs⟩
  have hX : ∀ n, X n = g n * vh R V n := fun _ => rfl
  refine ⟨X, ?_, ?_, fun x hx => ?_⟩
  · have e : ‖X‖ = ∑' n : ℤ, ‖g n * vh R V n‖ * ws s n := norm_def _
    rw [e]
    refine (hXs.tsum_le_tsum hterm hmaj).trans ?_
    rw [(v1.mul_left (θ / 2)).tsum_add ((hk1.mul_left _).mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_mul_left]
    have h1 : A ^ 2 * (t ^ (-s - 1 / 2)) ^ 2 * ∑' n, k n ≤ B0 ^ 2 := by
      calc _ ≤ A ^ 2 * (t ^ (-s - 1 / 2)) ^ 2 * 3 := mul_le_mul_of_nonneg_left hk3 (by positivity)
        _ ≤ B0 ^ 2 := by simp only [B0]; nlinarith [sq_nonneg (A * t ^ (-s - 1 / 2))]
    calc _ ≤ θ / 2 * B ^ 2 + θ⁻¹ / 2 * B0 ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left v2 (by positivity))
            (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = B * B0 := by simp only [θ]; field_simp; ring
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hk1.mul_left (A * t ^ (-(ν:ℝ)) * B * t⁻¹))
    have h1 := hgw ν (Nat.cast_nonneg _) le_rfl n
    have h2 : |(n:ℝ)| ^ ν ≤ (1 + |(n:ℝ)|) ^ (ν:ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
    have h3 : 0 ≤ (1 + t * |(n:ℝ)|) ^ (-(2:ℝ)) := Real.rpow_nonneg (hb0 n).le _
    rw [hX, norm_mul]
    calc _ ≤ ‖g n‖ * B * (1 + |(n:ℝ)|) ^ (ν:ℝ) := by gcongr; exact hvB n
      _ = (‖g n‖ * (1 + |(n:ℝ)|) ^ (ν:ℝ)) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hB.le
      _ = _ := by field_simp
  · -- khai triển
    set μ := volume.restrict (Set.Icc (-R) R)
    let F : ℤ → ℝ → ℂ := fun n y =>
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * g n * ze x ^ n * (ze y ^ (-n) * V y)
    have hzc : ∀ n : ℤ, Continuous fun y : ℝ => ze y ^ n := fun n => by simp only [ze_zpow]; fun_prop
    have hFc : ∀ n, Continuous (F n) := fun n => continuous_const.mul ((hzc _).mul hV)
    have hFi : ∀ n, Integrable (F n) μ := fun n => (hFc n).continuousOn.integrableOn_Icc
    have hgs : Summable fun n => ‖g n‖ := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hk1.mul_left (A * t⁻¹))
      have h1 := hgw 0 le_rfl (Nat.cast_nonneg _) n
      rw [Real.rpow_zero, mul_one, neg_zero, Real.rpow_zero, mul_one] at h1
      refine h1.trans (le_of_eq ?_); field_simp
    have hR0 : 0 ≤ R := by simp only [hR]; linarith
    have hFn : ∀ n, ∫ y, ‖F n y‖ ∂μ ≤ B * (2 * R) * ‖g n‖ := fun n => by
      have h1 : ‖∫ y in Set.Icc (-R) R, ‖F n y‖‖ ≤ B * ‖g n‖ * volume.real (Set.Icc (-R) R) := by
        refine norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
          fun y hy => ?_
        rw [norm_norm]
        simp only [F]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, ze_norm, ze_norm, one_mul, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have h2 : 1 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        calc _ ≤ 1 * ‖g n‖ * B := by gcongr; exact hVB y (abs_le.2 hy)
          _ = _ := by ring
      rw [Real.volume_real_Icc_of_le (by linarith)] at h1
      refine (le_abs_self _).trans (h1.trans (le_of_eq ?_)); ring
    have hFs : Summable fun n => ∫ y, ‖F n y‖ ∂μ :=
      Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) hFn (hgs.mul_left _)
    have hH := (hasSum_integral_of_summable_integral_norm hFi hFs).tsum_eq
    have hl : fs x X = ∑' n, ∫ y, F n y ∂μ := by
      rw [fs_apply]
      refine tsum_congr fun n => ?_
      simp only [F]
      rw [integral_const_mul, hX]; unfold vh; ring
    rw [hl, hH]
    have hr : ∀ y ∈ Set.Icc (-R) R, ∑' n, F n y = ((t⁻¹ : ℝ) : ℂ) * η ((x - y) / t) * V y := by
      intro y hy
      have hy' := abs_le.2 hy
      have hxy : |x - y| ≤ Real.pi := by have := abs_sub x y; simp only [hR] at hy'; linarith
      have h1 := cut_fs (s := s) (L := L) (by linarith) zero_le_one hM.le hη ht (by linarith)
        (by linarith : 1 * t < Real.pi) y hxy
      rw [add_sub_cancel, fs_apply] at h1
      rw [← h1, ← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun n => ?_
      rw [cut_apply (by linarith) zero_le_one hM.le hη ht (by linarith)]
      have h2 : ((t⁻¹ : ℝ) : ℂ) * ((t / (2 * Real.pi) : ℝ) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; field_simp
      simp only [F, cf]
      rw [← h2]; ring
    rw [setIntegral_congr_fun measurableSet_Icc hr,
      ← integral_sub_left_eq_self (fun y => ((t⁻¹ : ℝ) : ℂ) * η (y / t) * V (x - y)) volume x]
    simp only [sub_sub_cancel]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have h1 : R < |y| := by
      by_contra h; exact hy (abs_le.1 (not_lt.1 h))
    have h2 : 1 < |(x - y) / t| := by
      rw [abs_div, abs_of_pos ht, lt_div_iff₀ ht]
      have := abs_sub_abs_le_abs_sub y x
      rw [abs_sub_comm] at this; simp only [hR] at h1; linarith
    rw [hη.supp _ h2, mul_zero, zero_mul]

/-! ### Hiệu chỉnh -/

/-- Bước "Hiệu chỉnh phần dư" của Định lý 6.6. -/
theorem correct {κ : ℕ} (hsν : s < ⌈s⌉₊) (hsκ : s < κ) : ∃ C > 0, ∀ t : ℝ, 0 < t → t ≤ 1 / 4 → ∀ δ > 0,
    ∀ (N : ℕ) (c : Fin N → ℂ) (l : Fin N → ℝ), (∀ j, 0 < l j) →
    (∀ x : ℝ, |x| ≤ 1 / 2 → ‖∑ j, c j * (Kf s κ (l j) x : ℂ) - pk κ x‖ ≤ δ) →
    beta s κ ≤ (1 + 2 * t) ^ ((κ:ℝ) - s) * ∑ j, ‖c j‖ + C * (t ^ 2 + δ * t ^ (-s - 1 / 2)) := by
  have hs0 := hs.out
  set ν := ⌈s⌉₊ with hνd
  have hν : 0 < ν := by
    rcases Nat.eq_zero_or_pos ν with h | h
    · rw [h, Nat.cast_zero] at hsν; linarith
    · exact h
  have hνκ : ν ≤ κ := Nat.ceil_le.2 hsκ.le
  obtain ⟨η, M, hM, hη, hηev, hηc, hηn, hη1⟩ := exists_eta (ν + 2)
  have hr : ∀ i, ∃ r, 0 ≤ r ∧ (ν ≤ i → InB s i r (pk i)) := fun i => by
    by_cases h : ν ≤ i
    · obtain ⟨r, h1, h2⟩ := beta_ne (s := s) hν (hsν.trans_le (by exact_mod_cast h) : s < (i:ℝ))
      exact ⟨r, h1.le, fun _ => h2⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose r hr0 hr1 using hr
  set A : ℝ := 2 ^ (ν + 2 + 2) * 1 * M
  have hA0 : 0 < A := by positivity
  set C1 := ∑ i ∈ Finset.Ico ν κ, r i
  have hC1 : 0 ≤ C1 := Finset.sum_nonneg fun i _ => hr0 i
  set C2 : ℝ := (3 / 2) ^ κ * (2 * A)
  have hC2 : 0 < C2 := by positivity
  refine ⟨C1 + C2, by linarith, fun t ht ht1 δ hδ N c l hl hc => ?_⟩
  set ρ := 1 + 2 * t with hρ
  have hρ0 : 0 < ρ := by simp only [hρ]; linarith
  have hρ1 : ρ ≤ 3 / 2 := by simp only [hρ]; linarith
  set c' : Fin N → ℂ := fun j => ((ρ ^ ((κ:ℝ) - s) : ℝ) : ℂ) * c j
  set l' : Fin N → ℝ := fun j => l j / ρ
  have hl' : ∀ j, 0 < l' j := fun j => div_pos (hl j) hρ0
  have hKc : ∀ l, Continuous fun x : ℝ => (Kf s κ l x : ℂ) := fun l => by
    have : (fun x : ℝ => (Kf s κ l x : ℂ)) = fun x => (it κ)⁻¹ * (((l ^ (-s) : ℝ) : ℂ) * gp κ ν (l * x)) :=
      funext fun x => by rw [← it_Kf, inv_mul_cancel_left₀ (it_ne κ)]
    rw [this]
    exact continuous_const.mul (continuous_const.mul (gp_smooth κ ν l).continuous)
  set V : ℝ → ℂ := fun y => pk κ y - ∑ j, c' j * (Kf s κ (l' j) y : ℂ) with hVd
  have hVc : Continuous V := (pk_smooth κ).continuous.sub
    (continuous_finset_sum _ fun j _ => continuous_const.mul (hKc _))
  set B := (3 / 2 : ℝ) ^ κ * δ
  have hB : 0 < B := by positivity
  have hVB : ∀ y, |y| ≤ 1 / 2 + t → ‖V y‖ ≤ B := fun y hy => by
    have hy' : |y / ρ| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]; simp only [hρ]; linarith
    have e : V y = -(((ρ ^ κ : ℝ) : ℂ) * (∑ j, c j * (Kf s κ (l j) (y / ρ) : ℂ) - pk κ (y / ρ))) := by
      have e1 : pk κ y = ((ρ ^ κ : ℝ) : ℂ) * pk κ (y / ρ) := by
        unfold pk; rw [← Complex.ofReal_mul]; congr 1; rw [div_pow]; field_simp
      have e2 : ((ρ ^ ((κ:ℝ) - s) : ℝ) : ℂ) * ((ρ ^ s : ℝ) : ℂ) = ((ρ ^ κ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add hρ0, sub_add_cancel, Real.rpow_natCast]
      simp only [V]
      rw [e1, mul_sub, neg_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c', l']
      rw [Kf_scale κ hρ0 (hl j), Complex.ofReal_mul]
      linear_combination (c j * (Kf s κ (l j) (y / ρ) : ℂ)) * e2
    rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ hρ0.le hρ1 κ) (hc _ hy') (norm_nonneg _) (by positivity)
  obtain ⟨X, hXn, hXs, hXf⟩ := conv_elem (s := s) (L := ν + 2) le_rfl hM hη hηc ht ht1 hVc hB hVB
  -- hạt nhân làm trơn
  set φ : ℝ → ℂ := fun y => ((t⁻¹ : ℝ) : ℂ) * η (y / t) with hφd
  have hφ : Continuous φ := continuous_const.mul (hη.smooth.continuous.comp (by fun_prop))
  have hφ0 : ∀ y, t < |y| → φ y = 0 := fun y hy => by
    simp only [hφd]
    rw [hη.supp _ (by rwa [abs_div, abs_of_pos ht, lt_div_iff₀ ht, one_mul]), mul_zero]
  have hφc : HasCompactSupport φ := supp_cpt hφ0
  have hφev : ∀ y, φ (-y) = φ y := fun y => by simp only [hφd]; rw [neg_div, hηev]
  have hφn : ∫ y, ‖φ y‖ = 1 := by
    have h1 := Measure.integral_comp_div (fun y => ‖η y‖) t
    rw [hηn, abs_of_pos ht, smul_eq_mul, mul_one] at h1
    have : ∀ y, ‖φ y‖ = t⁻¹ * ‖η (y / t)‖ := fun y => by
      simp only [hφd]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 ht).le]
    simp only [this]; rw [integral_const_mul, h1, inv_mul_cancel₀ ht.ne']
  have hφ1 : ∫ y, φ y = 1 := by
    have h1 := Measure.integral_comp_div η t
    rw [hη1, abs_of_pos ht, Complex.real_smul, mul_one] at h1
    simp only [hφd]
    rw [integral_const_mul, h1, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one]
  set Φ : Fin N → ℂ := fun j => ∫ y, φ y * gr 0 (l' j * y)
  have hΦ : ∀ j, ‖Φ j‖ ≤ 1 := fun j => by
    rw [← hφn]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show ‖φ y * gr 0 (l' j * y)‖ = ‖φ y‖
    rw [norm_mul, gr_zero_eq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  set m : ℕ → ℂ := fun i => ∫ y, φ y * pk (κ - i) (-y)
  have hmκ : m κ = 1 := by
    simp only [m, Nat.sub_self]
    have : ∀ y, φ y * pk 0 (-y) = φ y := fun y => by unfold pk; simp
    simp only [this]; exact hφ1
  -- tổng cần chứng minh bằng `p`
  set P : ℝ → ℂ := fun x => pk κ x + ∑ i ∈ Finset.Ico ν κ, m i * pk i x -
    ∑ j, (c' j * Φ j) * (Kf s κ (l' j) x : ℂ) with hPd
  have hconv : PolyLt ν (fun x => (∫ y, φ y * V (x - y)) - P x) := by
    have q1 : PolyLt ν (fun x => ∑ i ∈ Finset.range ν, m i * pk i x) :=
      PolyLt.sum _ fun i hi => by
        have := (PolyLt.mon (Finset.mem_range.1 hi)).smul (m i * ((i.factorial : ℝ) : ℂ)⁻¹)
        obtain ⟨a, ha⟩ := this
        exact ⟨a, fun x => by rw [← ha]; unfold pk; push_cast; ring⟩
    have q2 : PolyLt ν (fun x => ∑ j, c' j * ((∫ y, φ y * (Kf s κ (l' j) (x - y) : ℂ)) -
        Φ j * (Kf s κ (l' j) x : ℂ))) :=
      PolyLt.sum _ fun j _ => (conv_K (s := s) hφ hφc hφev κ (l' j)).smul (c' j)
    obtain ⟨a, ha⟩ := q1.sub q2
    refine ⟨a, fun x => ?_⟩
    rw [← ha]
    have i1 : Integrable fun y => φ y * pk κ (x - y) := int_ok hφ hφc (pk_smooth κ).continuous x
    have i2 : ∀ j ∈ (Finset.univ : Finset (Fin N)), Integrable fun y =>
        c' j * (φ y * (Kf s κ (l' j) (x - y) : ℂ)) := fun j _ =>
      (int_ok hφ hφc (hKc (l' j)) x).const_mul _
    have e1 : ∫ y, φ y * V (x - y) = (∫ y, φ y * pk κ (x - y)) -
        ∑ j, c' j * ∫ y, φ y * (Kf s κ (l' j) (x - y) : ℂ) := by
      have : (fun y => φ y * V (x - y)) = fun y => φ y * pk κ (x - y) -
          ∑ j, c' j * (φ y * (Kf s κ (l' j) (x - y) : ℂ)) := by
        funext y; simp only [V]; rw [mul_sub, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, integral_sub i1 (integrable_finset_sum _ i2), integral_finset_sum _ i2]
      congr 1
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    have e2 : ∫ y, φ y * pk κ (x - y) = ∑ i ∈ Finset.range ν, m i * pk i x +
        ∑ i ∈ Finset.Ico ν κ, m i * pk i x + pk κ x := by
      rw [conv_pk hφ hφc, Finset.sum_range_succ, Finset.sum_range_add_sum_Ico _ hνκ]
      show _ + m κ * pk κ x = _
      rw [hmκ, one_mul]
    beta_reduce; rw [e1, e2]
    simp only [hPd, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
    ring
  set G : ℝ → ℂ := fun x => ∑' n : ℤ, X n * gr ν (n * x)
  have hGH : ∀ x, HasSum (fun n : ℤ => X n * gr ν (n * x))
      (fs x X - ∑ j ∈ Finset.range ν, Dj j X 0 * ((x:ℂ) ^ j / (j.factorial : ℂ))) := fun x => by
    have h := rem_series X (fun j hj => lt_nu hj) 0 x
    have h0 : ze 0 = 1 := by simp [ze]
    simpa [h0] using h
  have hGp : PolyLt ν (fun x => fs x X - G x) :=
    ⟨fun j => Dj j X 0 / (j.factorial : ℂ), fun x => by
      simp only [G]; rw [(hGH x).tsum_eq, sub_sub_cancel]
      exact Finset.sum_congr rfl fun j _ => by ring⟩
  -- cả hai đều `O(|x|^ν)`
  have hpk : ∀ i, ν ≤ i → ∀ x, |x| ≤ 1 / 2 → ‖pk i x‖ ≤ |x| ^ ν := fun i hi x hx => by
    unfold pk
    have hf : (1:ℝ) ≤ i.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 i.factorial_ne_zero
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    exact (div_le_self (by positivity) hf).trans (pow_le_pow_of_le_one (abs_nonneg _) (by linarith) hi)
  have hKx : ∀ (l x : ℝ), ‖(Kf s κ l x : ℂ)‖ ≤ (|l ^ (-s)| * ((3 + ν) * |l| ^ ν)) * |x| ^ ν := fun l x => by
    have h1 : ‖(Kf s κ l x : ℂ)‖ = ‖it κ * (Kf s κ l x : ℂ)‖ := by rw [norm_mul, it_norm, one_mul]
    have h2 : ‖gp κ ν (l * x)‖ ≤ (3 + ν) * |l * x| ^ ν := by
      have a1 := gr_pow ν (l * x)
      have a2 := gr_pow ν (-(l * x))
      rw [abs_neg] at a2
      unfold gp
      rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; linarith
    rw [h1, it_Kf, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans (le_of_eq ?_)) (abs_nonneg _)
    rw [abs_mul, mul_pow]; ring
  have hGx : ∀ x, ‖G x‖ ≤ ((3 + ν) * ∑' n : ℤ, ‖X n‖ * |(n:ℝ)| ^ ν) * |x| ^ ν := fun x => by
    have := tsum_of_norm_bounded ((hXs.hasSum.mul_left (3 + (ν:ℝ))).mul_right (|x| ^ ν))
      (f := fun n : ℤ => X n * gr ν (n * x)) fun n => by
        rw [norm_mul]
        calc _ ≤ ‖X n‖ * ((3 + ν) * |(n:ℝ) * x| ^ ν) :=
              mul_le_mul_of_nonneg_left (gr_pow ν _) (norm_nonneg _)
          _ = _ := by rw [abs_mul, mul_pow]; ring
    exact this
  have hkey : ∀ x, |x| ≤ 1 / 2 → P x - G x = 0 := by
    obtain ⟨a, ha⟩ := hGp.sub hconv
    refine PolyLt.eq_zero (f := fun x => (fs x X - G x) - ((∫ y, φ y * V (x - y)) - P x)) ⟨a, ha⟩
      (C := 1 + ∑ i ∈ Finset.Ico ν κ, ‖m i‖ + ∑ j, ‖c' j * Φ j‖ * (|l' j ^ (-s)| * ((3 + ν) * |l' j| ^ ν)) +
        (3 + ν) * ∑' n : ℤ, ‖X n‖ * |(n:ℝ)| ^ ν) (fun x hx => ?_) fun x hx => ?_
    · rw [hXf x hx]; ring
    · refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add ?_ (hGx x)
      simp only [hPd]
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add ((norm_add_le _ _).trans ?_) ?_
      · rw [add_mul, one_mul, Finset.sum_mul]
        refine add_le_add (hpk κ hνκ x hx) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpk i (Finset.mem_Ico.1 hi).1 x hx) (norm_nonneg _)
      · rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hKx _ _) (norm_nonneg _)).trans_eq (by ring)
  -- đối xứng hóa
  have hKev : ∀ l x : ℝ, (Kf s κ l (-x) : ℂ) = (-1) ^ κ * (Kf s κ l x : ℂ) := fun l x => by
    have h1 : it κ * (Kf s κ l (-x) : ℂ) = it κ * ((-1) ^ κ * (Kf s κ l x : ℂ)) := by
      rw [it_Kf, mul_neg, gp_neg]; linear_combination -((-1:ℂ) ^ κ) * it_Kf (s := s) κ l x
    exact mul_left_cancel₀ (it_ne κ) h1
  have hmev : ∀ i ∈ Finset.Ico ν κ, ¬(Even κ ↔ Even i) → m i = 0 := fun i hi h => by
    refine mom_odd hφev ?_
    rw [Nat.even_sub (Finset.mem_Ico.1 hi).2.le]; exact h
  have h1κ : ((-1:ℂ) ^ κ) * (-1) ^ κ = 1 := by rw [← mul_pow]; simp
  have hPev : ∀ x, P (-x) = (-1) ^ κ * P x := fun x => by
    simp only [hPd]
    rw [half_ev, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases h : (Even κ ↔ Even i)
      · have : ((-1:ℂ) ^ i) = (-1) ^ κ := by
          by_cases hk : Even κ
          · rw [hk.neg_one_pow, (h.1 hk).neg_one_pow]
          · rw [(Nat.not_even_iff_odd.1 hk).neg_one_pow,
              (Nat.not_even_iff_odd.1 fun hi => hk (h.2 hi)).neg_one_pow]
        rw [half_ev, this]; ring
      · rw [hmev i hi h]; ring
    · exact Finset.sum_congr rfl fun j _ => by rw [hKev]; ring
  have hsym : ∀ x, |x| ≤ 1 / 2 → P x = ∑' n : ℤ, X n * gp κ ν (n * x) := fun x hx => by
    have a1 := sub_eq_zero.1 (hkey x hx)
    have a2 := sub_eq_zero.1 (hkey (-x) (by rwa [abs_neg]))
    rw [hPev] at a2
    have a3 := (((hGH x).summable.hasSum).add (((hGH (-x)).summable.hasSum).mul_left ((-1) ^ κ))).div_const 2
    have a4 : HasSum (fun n : ℤ => X n * gp κ ν (n * x)) ((G x + (-1) ^ κ * G (-x)) / 2) := by
      refine (hs_congr fun n => ?_).1 a3
      unfold gp; rw [mul_neg]; ring
    rw [a4.tsum_eq, ← a1, ← a2]
    linear_combination -(P x / 2) * h1κ
  -- kết luận
  have b1 : InB s κ (∑ j, ‖c' j * Φ j‖) (fun x => ∑ j, (c' j * Φ j) * (Kf s κ (l' j) x : ℂ)) :=
    InB.fin _ _ hl'
  have b2 : InB s κ ‖X‖ (fun x => ∑' n : ℤ, X n * gp κ ν (n * x)) := by
    intro τ hτ
    obtain ⟨N', a', l1, h1, h2, h3⟩ := series_fin (κ := κ) hν X one_pos le_rfl (fun _ => it κ)
      (fun _ => (it_norm κ).le) 1 hτ
    refine ⟨N', a', l1, h1, by simpa using h2, fun x hx => ?_⟩
    have := h3 x hx
    simp only [one_mul] at this
    convert this using 5
    rw [mul_inv_cancel_right₀ (it_ne κ)]
  have b3 : InB s κ (∑ i ∈ Finset.Ico ν κ, t ^ 2 * r i) (fun x => ∑ i ∈ Finset.Ico ν κ, -m i * pk i x) := by
    refine InB.sum _ fun i hi => ?_
    have hi' := Finset.mem_Ico.1 hi
    by_cases h : (Even κ ↔ Even i)
    · refine (((hr1 i hi'.1).parity h).smul (-m i)).mono (mul_le_mul_of_nonneg_right ?_ (hr0 i))
      rw [norm_neg]
      refine mom_le hφ hφc (by linarith) hφ0 hφn ?_
      have h1 : Even (κ - i) := (Nat.even_sub hi'.2.le).2 h
      obtain ⟨q, hq⟩ := h1
      have := hi'.2
      omega
    · rw [hmev i hi h]
      refine ((InB.zero κ).mono (mul_nonneg (sq_nonneg t) (hr0 i))).congr fun x _ => by simp
  have b4 := ((b1.add b2).add b3).congr (W := pk κ) fun x hx => by
    rw [← hsym x hx]
    simp only [hPd, neg_mul, Finset.sum_neg_distrib]; ring
  have hc'n : ∑ j, ‖c' j * Φ j‖ ≤ ρ ^ ((κ:ℝ) - s) * ∑ j, ‖c j‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hΦ j)).trans (le_of_eq ?_)
    simp only [c']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ0.le _)]
  have htp : 0 < t ^ (-s - 1 / 2) := Real.rpow_pos_of_pos ht _
  have hfin : ∑ j, ‖c' j * Φ j‖ + ‖X‖ + ∑ i ∈ Finset.Ico ν κ, t ^ 2 * r i ≤
      ρ ^ ((κ:ℝ) - s) * ∑ j, ‖c j‖ + (C1 + C2) * (t ^ 2 + δ * t ^ (-s - 1 / 2)) := by
    rw [← Finset.mul_sum]
    have e : B * (2 * A * t ^ (-s - 1 / 2)) = C2 * (δ * t ^ (-s - 1 / 2)) := by
      simp only [B, C2]; ring
    rw [e] at hXn
    have h1 : 0 ≤ C1 * (δ * t ^ (-s - 1 / 2)) := by positivity
    have h2 : 0 ≤ C2 * t ^ 2 := by positivity
    show _ + _ + t ^ 2 * C1 ≤ _
    nlinarith
  refine beta_le ?_ (b4.mono hfin)
  have h1 : 0 ≤ ρ ^ ((κ:ℝ) - s) * ∑ j, ‖c j‖ :=
    mul_nonneg (Real.rpow_nonneg hρ0.le _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  positivity

end AS

#print axioms AS.correct
