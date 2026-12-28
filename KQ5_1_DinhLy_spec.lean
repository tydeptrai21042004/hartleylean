import KQ5_0_BoTro_l1w
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.LinearCombination

/-!
# S5 — Định lý `spec`: đồng cấu phức

Phần hình thức hóa:
* `aw w = inf_{n ≥ 1} n⁻¹ log w(n)` là giới hạn của `n⁻¹ log w(n)` (bổ đề Fekete);
* với `w` tựa đối xứng, cũng `n⁻¹ log w(-n) → a_w`, `a_w = inf_{n≥1} n⁻¹ log w(-n)`,
  và `w(±n) ≥ e^{a_w n}`;
* mọi phiếm hàm tuyến tính nhân tính khác không trên đại số chập nhóm các dãy giá hữu hạn
  `ℂ[ℤ]` thỏa `χ(e_0) = 1`, `χ(e_n) = z^n` với `z = χ(e_1) ≠ 0`;
* nếu `|χ(v)| ≤ ‖v‖_{1,w}` thì `e^{-a_w} ≤ |z| ≤ e^{a_w}`; ngược lại mỗi `z` trong vành khăn
  cho một đồng cấu `v ↦ Σ v(n) z^n` bị chặn bởi `‖·‖_{1,w}`;
* công thức `α e^{-ix} + β e^{ix} = cas x` với `x` phức, và `χ_{e^{-it}}(Ju) = Σ u(n) cas(nt)`.
-/

open Filter Topology Real

namespace DCP2.S5

/-- Trọng: `w ≥ 1`, `w(0) = 1`, dưới nhân. -/
structure IsWeight (w : ℤ → ℝ) : Prop where
  one_le : ∀ n, 1 ≤ w n
  zero : w 0 = 1
  submul : ∀ m n, w (m + n) ≤ w m * w n

/-- Tựa đối xứng với hằng số `ρ`: `w(-n) ≤ ρ w(n)` với mọi `n ∈ ℤ`. -/
def QuasiSym (w : ℤ → ℝ) (ρ : ℝ) : Prop := ∀ n, w (-n) ≤ ρ * w n

/-- `a_w = inf_{n ≥ 1} n⁻¹ log w(n)`. -/
noncomputable def aw (w : ℤ → ℝ) : ℝ :=
  sInf ((fun n : ℕ => Real.log (w n) / n) '' Set.Ici 1)

section Fekete
variable {w : ℤ → ℝ} (hw : IsWeight w)
include hw

lemma w_pos (n : ℤ) : 0 < w n := lt_of_lt_of_le one_pos (hw.one_le n)

lemma subadd_pos : Subadditive (fun n : ℕ => Real.log (w n)) := fun m n => by
  have := hw.submul m n
  push_cast
  rw [← Real.log_mul (w_pos hw _).ne' (w_pos hw _).ne']
  exact Real.log_le_log (w_pos hw _) this

lemma subadd_neg : Subadditive (fun n : ℕ => Real.log (w (-n))) := fun m n => by
  have := hw.submul (-m) (-n)
  push_cast
  rw [neg_add, ← Real.log_mul (w_pos hw _).ne' (w_pos hw _).ne']
  exact Real.log_le_log (w_pos hw _) this

lemma bdd_pos : BddBelow (Set.range fun n : ℕ => Real.log (w n) / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (Real.log_nonneg (hw.one_le _)) (Nat.cast_nonneg _)⟩

lemma bdd_neg : BddBelow (Set.range fun n : ℕ => Real.log (w (-n)) / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (Real.log_nonneg (hw.one_le _)) (Nat.cast_nonneg _)⟩

lemma aw_eq_lim : aw w = (subadd_pos hw).lim := by
  rw [Subadditive.lim]; rfl

/-- [Định lý spec, bước Fekete] `n⁻¹ log w(n) → a_w`. -/
theorem aw_tendsto : Tendsto (fun n : ℕ => Real.log (w n) / n) atTop (𝓝 (aw w)) := by
  rw [aw_eq_lim hw]; exact (subadd_pos hw).tendsto_lim (bdd_pos hw)

theorem aw_nonneg : 0 ≤ aw w := by
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.2 (le_refl 1), rfl⟩⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  exact div_nonneg (Real.log_nonneg (hw.one_le _)) (Nat.cast_nonneg _)

theorem aw_le {n : ℕ} (hn : 1 ≤ n) : aw w ≤ Real.log (w n) / n :=
  csInf_le ((bdd_pos hw).mono (Set.image_subset_range _ _)) ⟨n, hn, rfl⟩

/-- [Định lý spec] Với trọng tựa đối xứng, `n⁻¹ log w(-n) → a_w`. -/
theorem aw_tendsto_neg {ρ : ℝ} (hρ : QuasiSym w ρ) :
    Tendsto (fun n : ℕ => Real.log (w (-n)) / n) atTop (𝓝 (aw w)) := by
  have hρ1 : 1 ≤ ρ := by
    have := hρ 0; rw [neg_zero, hw.zero] at this; linarith
  have hρ0 : 0 < ρ := by linarith
  -- |log w(-n) - log w(n)| ≤ log ρ
  have key : ∀ n : ℤ, |Real.log (w (-n)) - Real.log (w n)| ≤ Real.log ρ := by
    intro n
    have a1 : Real.log (w (-n)) ≤ Real.log ρ + Real.log (w n) := by
      rw [← Real.log_mul hρ0.ne' (w_pos hw _).ne']
      exact Real.log_le_log (w_pos hw _) (hρ n)
    have a2 : Real.log (w n) ≤ Real.log ρ + Real.log (w (-n)) := by
      rw [← Real.log_mul hρ0.ne' (w_pos hw _).ne']
      have := hρ (-n); rw [neg_neg] at this
      exact Real.log_le_log (w_pos hw _) this
    rw [abs_le]; constructor <;> linarith
  have hdiff : Tendsto (fun n : ℕ => (Real.log (w (-n)) - Real.log (w n)) / n) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => Real.log ρ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (key n) (Nat.cast_nonneg _)
  have := (aw_tendsto hw).add hdiff
  rw [add_zero] at this
  refine this.congr fun n => ?_
  ring

/-- [Định lý spec] `a_w = inf_{n ≥ 1} n⁻¹ log w(-n)` khi `w` tựa đối xứng. -/
theorem aw_eq_inf_neg {ρ : ℝ} (hρ : QuasiSym w ρ) :
    aw w = sInf ((fun n : ℕ => Real.log (w (-n)) / n) '' Set.Ici 1) := by
  have h1 := (subadd_neg hw).tendsto_lim (bdd_neg hw)
  have h2 := aw_tendsto_neg hw hρ
  have := tendsto_nhds_unique h2 h1
  rw [this, Subadditive.lim]

theorem aw_le_neg {ρ : ℝ} (hρ : QuasiSym w ρ) {n : ℕ} (hn : 1 ≤ n) :
    aw w ≤ Real.log (w (-n)) / n := by
  rw [aw_eq_inf_neg hw hρ]
  exact csInf_le ((bdd_neg hw).mono (Set.image_subset_range _ _)) ⟨n, hn, rfl⟩

/-- [Định lý spec] `w(n) ≥ e^{a_w n}` và `w(-n) ≥ e^{a_w n}` với `n ≥ 1`. -/
theorem exp_aw_le {ρ : ℝ} (hρ : QuasiSym w ρ) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (aw w * n) ≤ w n ∧ Real.exp (aw w * n) ≤ w (-n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have := aw_le hw hn
    rw [le_div_iff₀ hn'] at this
    calc Real.exp (aw w * n) ≤ Real.exp (Real.log (w n)) := Real.exp_le_exp.2 this
      _ = w n := Real.exp_log (w_pos hw _)
  · have := aw_le_neg hw hρ hn
    rw [le_div_iff₀ hn'] at this
    calc Real.exp (aw w * n) ≤ Real.exp (Real.log (w (-n))) := Real.exp_le_exp.2 this
      _ = w (-n) := Real.exp_log (w_pos hw _)

end Fekete

/-- Khi `w = 1` thì `a_w = 0`. -/
theorem aw_one : aw (fun _ => 1) = 0 := by
  have : ((fun n : ℕ => Real.log ((fun _ : ℤ => (1 : ℝ)) n) / n) '' Set.Ici 1) = {0} := by
    ext x; simp only [Real.log_one, zero_div, Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨1, le_refl _, h.symm⟩⟩
  rw [aw, this, csInf_singleton]

/-! ### Đồng cấu trên đại số chập nhóm `ℂ[ℤ]` -/

open AddMonoidAlgebra

/-- Nguyên tử `e_n`. -/
noncomputable abbrev e (n : ℤ) : AddMonoidAlgebra ℂ ℤ := single n 1

/-- Chuẩn `‖v‖_{1,w} = Σ |v(n)| w(n)` trên dãy giá hữu hạn. -/
noncomputable def norm1w (w : ℤ → ℝ) (v : AddMonoidAlgebra ℂ ℤ) : ℝ :=
  v.coeff.sum fun n c => ‖c‖ * w n

/-- Đồng cấu phức: phiếm hàm tuyến tính khác không bảo toàn phép nhân. -/
structure IsChar (χ : AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] ℂ) : Prop where
  mul : ∀ x y, χ (x * y) = χ x * χ y
  ne : χ ≠ 0

theorem IsChar.map_one {χ : AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] ℂ} (h : IsChar χ) : χ 1 = 1 := by
  by_contra h1
  apply h.ne
  refine LinearMap.ext fun x => ?_
  have hx := h.mul x 1
  rw [mul_one] at hx
  have h2 := h.mul 1 1
  rw [mul_one] at h2
  -- χ 1 = χ 1 ^ 2 and χ 1 ≠ 1 ⇒ χ 1 = 0
  have h0 : χ 1 = 0 := by
    have : χ 1 * (χ 1 - 1) = 0 := by linear_combination -h2
    rcases mul_eq_zero.1 this with h3 | h3
    · exact h3
    · exact absurd (sub_eq_zero.1 h3) h1
  rw [hx, h0, mul_zero, LinearMap.zero_apply]

/-- [Định lý spec] `χ(e_n) = z^n` với `z = χ(e_1) ≠ 0`. -/
theorem IsChar.apply_e {χ : AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] ℂ} (h : IsChar χ) :
    χ (e 1) ≠ 0 ∧ ∀ n : ℤ, χ (e n) = χ (e 1) ^ n := by
  have hmul : ∀ m n : ℤ, e m * e n = e (m + n) := fun m n => by
    simp only [e, AddMonoidAlgebra.single_mul_single, mul_one]
  have h01 : χ (e 1) * χ (e (-1)) = 1 := by
    rw [← h.mul, hmul]; simp only [add_neg_cancel]
    rw [show e 0 = 1 from rfl]; exact h.map_one
  have hz : χ (e 1) ≠ 0 := left_ne_zero_of_mul_eq_one h01
  refine ⟨hz, fun n => ?_⟩
  induction n using Int.induction_on with
  | zero => simp only [zpow_zero]; exact h.map_one
  | succ k ih =>
    rw [← hmul, h.mul, ih, zpow_add_one₀ hz]
  | pred k ih =>
    have : e (-(k : ℤ) - 1) = e (-(k : ℤ)) * e (-1) := by rw [hmul]; ring_nf
    rw [this, h.mul, ih, zpow_sub_one₀ hz]
    congr 1
    exact eq_inv_of_mul_eq_one_right h01

/-- [Định lý spec] Nếu `|χ(v)| ≤ ‖v‖_{1,w}` thì `z = χ(e_1)` nằm trong vành khăn
`e^{-a_w} ≤ |z| ≤ e^{a_w}`. -/
theorem annulus_of_bounded {w : ℤ → ℝ} (hw : IsWeight w) {ρ : ℝ} (hρ : QuasiSym w ρ)
    {χ : AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] ℂ} (h : IsChar χ)
    (hb : ∀ v, ‖χ v‖ ≤ norm1w w v) :
    Real.exp (-aw w) ≤ ‖χ (e 1)‖ ∧ ‖χ (e 1)‖ ≤ Real.exp (aw w) := by
  obtain ⟨hz, hpow⟩ := h.apply_e
  set z := χ (e 1)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hnorm : ∀ n : ℤ, norm1w w (e n) = w n := fun n => by
    simp only [norm1w, e]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index] <;> simp
  have hle : ∀ n : ℤ, ‖z‖ ^ n ≤ w n := fun n => by
    have := hb (e n); rw [hpow, norm_zpow, hnorm] at this; exact this
  have hlog : ∀ n : ℤ, (n : ℝ) * Real.log ‖z‖ ≤ Real.log (w n) := fun n => by
    rw [← Real.log_zpow]; exact Real.log_le_log (zpow_pos hzpos _) (hle n)
  have up : Real.log ‖z‖ ≤ aw w := by
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.2 (le_refl 1), rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn', mul_comm]; exact_mod_cast hlog n
  have dn : -Real.log ‖z‖ ≤ aw w := by
    rw [aw_eq_inf_neg hw hρ]
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.2 (le_refl 1), rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have := hlog (-(n : ℤ)); push_cast at this ⊢; linarith
  constructor
  · calc Real.exp (-aw w) ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.2 (by linarith)
      _ = ‖z‖ := Real.exp_log hzpos
  · calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hzpos).symm
      _ ≤ Real.exp (aw w) := Real.exp_le_exp.2 up

/-- Đồng cấu đánh giá `v ↦ Σ v(n) z^n` với `z ≠ 0`. -/
noncomputable def evalChar (z : ℂ) (hz : z ≠ 0) : AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ
    { toFun := fun n => z ^ (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add₀ hz] }

theorem evalChar_apply (z : ℂ) (hz : z ≠ 0) (v : AddMonoidAlgebra ℂ ℤ) :
    evalChar z hz v = v.coeff.sum fun n c => c * z ^ n := by
  simp [evalChar, AddMonoidAlgebra.lift_apply, smul_eq_mul]

/-- [Định lý spec, chiều ngược] Mỗi `z` trong vành khăn `e^{-a_w} ≤ |z| ≤ e^{a_w}` cho một
đồng cấu phức `v ↦ Σ v(n) z^n` với `|χ_z(v)| ≤ ‖v‖_{1,w}`. -/
theorem bounded_of_annulus {w : ℤ → ℝ} (hw : IsWeight w) {ρ : ℝ} (hρ : QuasiSym w ρ)
    {z : ℂ} (hz : z ≠ 0) (h1 : Real.exp (-aw w) ≤ ‖z‖) (h2 : ‖z‖ ≤ Real.exp (aw w))
    (v : AddMonoidAlgebra ℂ ℤ) : ‖evalChar z hz v‖ ≤ norm1w w v := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hpt : ∀ n : ℤ, ‖z‖ ^ n ≤ w n := by
    intro n
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [hw.zero]
      · rw [zpow_natCast]
        calc ‖z‖ ^ k ≤ Real.exp (aw w) ^ k := pow_le_pow_left₀ hzpos.le h2 k
          _ = Real.exp (aw w * k) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ w k := (exp_aw_le hw hρ hk).1
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) ∧ 1 ≤ k :=
        ⟨n.natAbs, by omega, by omega⟩
      rw [hk.1, zpow_neg, zpow_natCast]
      have hinv : ‖z‖⁻¹ ≤ Real.exp (aw w) := by
        rw [inv_le_comm₀ hzpos (Real.exp_pos _), ← Real.exp_neg]; exact h1
      calc (‖z‖ ^ k)⁻¹ = (‖z‖⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ Real.exp (aw w) ^ k := pow_le_pow_left₀ (inv_nonneg.2 hzpos.le) hinv k
        _ = Real.exp (aw w * k) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ w (-(k : ℤ)) := (exp_aw_le hw hρ hk.2).2
  rw [evalChar_apply, norm1w]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_zpow]
  exact mul_le_mul_of_nonneg_left (hpt n) (norm_nonneg _)

/-! ### Công thức `ψ_t` qua `J` -/

/-- `α = (1+i)/2`. -/
noncomputable def α : ℂ := (1 + Complex.I) / 2
/-- `β = (1-i)/2`. -/
noncomputable def β : ℂ := (1 - Complex.I) / 2

/-- `cas x = cos x + sin x` trên `ℂ`. -/
noncomputable def ccas (x : ℂ) : ℂ := Complex.cos x + Complex.sin x

/-- [Định lý spec] `α e^{-ix} + β e^{ix} = cas x` với mọi `x ∈ ℂ`. -/
theorem alpha_beta_cas (x : ℂ) :
    α * Complex.exp (-(x * Complex.I)) + β * Complex.exp (x * Complex.I) = ccas x := by
  simp only [α, β, ccas, Complex.cos, Complex.sin]
  ring_nf

/-- `J u = α u + β R u` trên `ℂ[ℤ]`, với `R u (n) = u(-n)`. -/
noncomputable def Jop (u : AddMonoidAlgebra ℂ ℤ) : AddMonoidAlgebra ℂ ℤ :=
  .ofCoeff (α • u.coeff + β • Finsupp.mapDomain (fun n : ℤ => -n) u.coeff)

/-- [Định lý spec, công thức (char)] Với `z = e^{-it}`, `χ_z(J u) = Σ u(n) cas(nt)`,
với `t ∈ ℂ` bất kỳ. -/
theorem char_formula (t : ℂ) (u : AddMonoidAlgebra ℂ ℤ) :
    evalChar (Complex.exp (-(t * Complex.I))) (Complex.exp_ne_zero _) (Jop u) =
      u.coeff.sum fun n c => c * ccas (n * t) := by
  set z := Complex.exp (-(t * Complex.I))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hzn : ∀ n : ℤ, z ^ n = Complex.exp (-((n * t) * Complex.I)) := fun n => by
    rw [← Complex.exp_int_mul]; ring_nf
  have hzm : ∀ n : ℤ, z ^ (-n) = Complex.exp ((n * t) * Complex.I) := fun n => by
    rw [← Complex.exp_int_mul]; push_cast; ring_nf
  rw [evalChar_apply, Jop, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum_smul_index' (fun _ => by simp),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  simp only [Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hzn, hzm, ← alpha_beta_cas]
  ring

end DCP2.S5

#print axioms DCP2.S5.aw_tendsto
#print axioms DCP2.S5.aw_tendsto_neg
#print axioms DCP2.S5.aw_eq_inf_neg
#print axioms DCP2.S5.exp_aw_le
#print axioms DCP2.S5.aw_one
#print axioms DCP2.S5.IsChar.map_one
#print axioms DCP2.S5.IsChar.apply_e
#print axioms DCP2.S5.annulus_of_bounded
#print axioms DCP2.S5.bounded_of_annulus
#print axioms DCP2.S5.alpha_beta_cas
#print axioms DCP2.S5.char_formula

/-!
# Định lý 5.1 đầy đủ trên `ℓ¹_w(ℤ)`

`L1w.A w` là `ℓ¹_w(ℤ)` (mọi dãy khả tổng). `hs u v = u ⋆ v` theo (def). Kết quả:
`psi_isChar`, `char_is_psi`, `psi_inj`, `spec_homeo` (đồng phôi `Σ_w ≃ Δ_w`), `spec_spectrum`,
`spec_jacobson`.
-/

namespace S5Spec

open L1w DCP2.S5 Filter Topology

variable {w : ℤ → ℝ} [hw : Fact (IsW w)] [hq : Fact (∃ ρ, QuasiSym w ρ)]

theorem isWeight : IsWeight w := ⟨hw.out.one_le, hw.out.zero, hw.out.submul⟩

/-- `Ru(n) = u(-n)`. -/
noncomputable def R : A w →ₗ[ℂ] A w where
  toFun u := ⟨fun n => u (-n), by
    obtain ⟨ρ, hρ⟩ := hq.out
    have h : Summable fun n : ℤ => ‖u (-n)‖ * w (-n) := (Equiv.neg ℤ).summable_iff.2 u.summ
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (hw.out.nn n))
      (fun n => ?_) (h.mul_left ρ)
    have h2 := hρ (-n)
    rw [neg_neg] at h2
    calc _ ≤ ‖u (-n)‖ * (ρ * w (-n)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem R_apply (u : A w) (n : ℤ) : R u n = u (-n) := rfl
theorem R_R (u : A w) : R (R u) = u := A.ext fun n => by rw [R_apply, R_apply, neg_neg]

theorem chi_R (z : ℂ) (u : A w) : chi z (R u) = chi z⁻¹ u := by
  unfold chi
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  show u (- -n) * z ^ (-n) = _
  rw [neg_neg, inv_zpow']

theorem R_mul (u v : A w) : R (u * v) = R u * R v := ext_fourier fun t => by
  have h : (Complex.exp (t * Complex.I))⁻¹ = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [chi_R, mul_def, mul_def, chi_conv (adm_circle t), chi_R, chi_R, h, chi_conv (adm_circle _)]

theorem ab_add : α + β = 1 := by unfold α β; ring
theorem ab_mul : 2 * (α * β) = 1 := by unfold α β; ring_nf; simp [Complex.I_sq]; norm_num
theorem ab_sq : α ^ 2 + β ^ 2 = 0 := by unfold α β; ring_nf; simp [Complex.I_sq]

/-- `J = αI + βR`, song ánh với nghịch đảo `βI + αR`. -/
noncomputable def J : A w ≃ₗ[ℂ] A w :=
  LinearEquiv.ofLinear (α • LinearMap.id + β • R) (β • LinearMap.id + α • R)
    (by
      refine LinearMap.ext fun u => A.ext fun n => ?_
      show α * (β * u n + α * u (-n)) + β * (β * u (-n) + α * u (- -n)) = u n
      rw [neg_neg]; linear_combination u n * ab_mul + u (-n) * ab_sq)
    (by
      refine LinearMap.ext fun u => A.ext fun n => ?_
      show β * (α * u n + β * u (-n)) + α * (α * u (-n) + β * u (- -n)) = u n
      rw [neg_neg]; linear_combination u n * ab_mul + u (-n) * ab_sq)

theorem J_eq (u : A w) : J u = α • u + β • R u := rfl

/-- `u ⋆ v = ½(u*v + Ru*v + u*Rv - Ru*Rv)`. -/
noncomputable def hs (u v : A w) : A w := (1 / 2 : ℂ) • (u * v + R u * v + u * R v - R u * R v)

theorem J_hs (u v : A w) : J (hs u v) = J u * J v := by
  rw [J_eq, J_eq, J_eq, hs]
  simp only [map_smul, map_add, map_sub, R_mul, R_R]
  simp only [Algebra.smul_def]
  have k1 : algebraMap ℂ (A w) α * algebraMap ℂ (A w) (1 / 2) -
      algebraMap ℂ (A w) β * algebraMap ℂ (A w) (1 / 2) = algebraMap ℂ (A w) α ^ 2 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_pow]; congr 1
    unfold α β; ring_nf; simp [Complex.I_sq]
  have k2 : algebraMap ℂ (A w) α * algebraMap ℂ (A w) (1 / 2) +
      algebraMap ℂ (A w) β * algebraMap ℂ (A w) (1 / 2) =
      algebraMap ℂ (A w) α * algebraMap ℂ (A w) β := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add]; congr 1
    linear_combination (1 / 2 : ℂ) * ab_add - (1 / 2 : ℂ) * ab_mul
  have k3 : algebraMap ℂ (A w) β * algebraMap ℂ (A w) (1 / 2) -
      algebraMap ℂ (A w) α * algebraMap ℂ (A w) (1 / 2) = algebraMap ℂ (A w) β ^ 2 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_pow]; congr 1
    unfold α β; ring_nf; simp [Complex.I_sq]
  linear_combination (u * v) * k1 + (R u * v + u * R v) * k2 + (R u * R v) * k3

theorem J_one : J (E 0 : A w) = 1 := by
  apply A.ext; intro n
  show α * (E 0 : A w) n + β * (E 0 : A w) (-n) = (E 0 : A w) n
  rw [E_apply, E_apply]
  by_cases h : n = 0
  · subst h; simpa using ab_add
  · rw [if_neg h, if_neg (by omega)]; ring

/-! ### Vành khăn -/

/-- Vành khăn `e^{-a_w} ≤ |z| ≤ e^{a_w}`. -/
def Ann (w : ℤ → ℝ) : Set ℂ := {z | Real.exp (-aw w) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (aw w)}

theorem ann_ne {z : ℂ} (h : z ∈ Ann w) : z ≠ 0 := by
  rintro rfl
  have := h.1; rw [norm_zero] at this; exact absurd this (not_le.2 (Real.exp_pos _))

theorem adm_iff {z : ℂ} : Adm w z ↔ z ∈ Ann w := by
  obtain ⟨ρ, hρ⟩ := hq.out
  have hW : IsWeight w := isWeight
  constructor
  · rintro ⟨hz, h⟩
    have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : Real.log ‖z‖ ≤ aw w := by
      refine le_csInf ⟨_, ⟨1, Set.mem_Ici.2 le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      have hn' : (0:ℝ) < n := by exact_mod_cast (Set.mem_Ici.1 hn)
      rw [le_div_iff₀ hn', mul_comm, ← Real.log_pow]
      exact Real.log_le_log (pow_pos hp n) (by simpa using h n)
    have h2 : -Real.log ‖z‖ ≤ aw w := by
      rw [aw_eq_inf_neg hW hρ]
      refine le_csInf ⟨_, ⟨1, Set.mem_Ici.2 le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      have hn' : (0:ℝ) < n := by exact_mod_cast (Set.mem_Ici.1 hn)
      rw [le_div_iff₀ hn', ← Real.log_inv, mul_comm, ← Real.log_pow]
      refine Real.log_le_log (pow_pos (inv_pos.2 hp) n) ?_
      have := h (-(n:ℤ))
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at this
    constructor
    · rw [← Real.exp_log hp]; exact Real.exp_le_exp.2 (by linarith)
    · rw [← Real.exp_log hp]; exact Real.exp_le_exp.2 h1
  · intro h
    have hz := ann_ne h
    have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
    refine ⟨hz, fun n => ?_⟩
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hw.out.one_le 0
      · rw [zpow_natCast]
        calc ‖z‖ ^ k ≤ Real.exp (aw w) ^ k := pow_le_pow_left₀ hp.le h.2 k
          _ = Real.exp (aw w * k) := by rw [← Real.exp_nat_mul, mul_comm]
          _ ≤ _ := (exp_aw_le hW hρ hk).1
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hw.out.one_le 0
      · rw [zpow_neg, zpow_natCast, ← inv_pow]
        have h1 : ‖z‖⁻¹ ≤ Real.exp (aw w) := by
          rw [inv_le_comm₀ hp (Real.exp_pos _), ← Real.exp_neg]; exact h.1
        calc ‖z‖⁻¹ ^ k ≤ Real.exp (aw w) ^ k := pow_le_pow_left₀ (inv_pos.2 hp).le h1 k
          _ = Real.exp (aw w * k) := by rw [← Real.exp_nat_mul, mul_comm]
          _ ≤ _ := (exp_aw_le hW hρ hk).2

theorem ann_inv {z : ℂ} (h : z ∈ Ann w) : z⁻¹ ∈ Ann w := by
  have hp : 0 < ‖z‖ := norm_pos_iff.2 (ann_ne h)
  constructor
  · rw [norm_inv, Real.exp_neg]; exact inv_anti₀ hp h.2
  · rw [norm_inv, inv_le_comm₀ hp (Real.exp_pos _), ← Real.exp_neg]; exact h.1

/-- `z(t) = e^{-it}`. -/
noncomputable def zt (t : ℂ) : ℂ := Complex.exp (-(t * Complex.I))

theorem norm_zt (t : ℂ) : ‖zt t‖ = Real.exp t.im := by
  unfold zt; rw [Complex.norm_exp]; congr 1; simp

theorem zt_mem {t : ℂ} : zt t ∈ Ann w ↔ |t.im| ≤ aw w := by
  unfold Ann
  rw [Set.mem_setOf_eq, norm_zt, Real.exp_le_exp, Real.exp_le_exp, abs_le]

/-! ### Các đồng cấu `ψ_t` -/

/-- `ψ_t(u) = Σ u(n) cas(nt)`. -/
noncomputable def psi (t : ℂ) (u : A w) : ℂ := ∑' n : ℤ, u n * ccas (n * t)

/-- (char): `ψ_t(u) = Σ (Ju)(n) z^n`, `z = e^{-it}`. -/
theorem psi_eq {t : ℂ} (ht : |t.im| ≤ aw w) (u : A w) : psi t u = chi (zt t) (J u) := by
  have hz : zt t ∈ Ann w := zt_mem.2 ht
  have h1 : Adm w (zt t) := adm_iff.2 hz
  have h2 : Adm w (zt t)⁻¹ := adm_iff.2 (ann_inv hz)
  rw [J_eq, chi_add h1, chi_smul, chi_smul, chi_R]
  unfold chi
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((chi_summable h1 u).of_norm.mul_left α).tsum_add ((chi_summable h2 u).of_norm.mul_left β)]
  refine tsum_congr fun n => ?_
  have e1 : zt t ^ n = Complex.exp (-((n * t) * Complex.I)) := by
    unfold zt; rw [← Complex.exp_int_mul]; ring_nf
  have e2 : (zt t)⁻¹ ^ n = Complex.exp ((n * t) * Complex.I) := by
    rw [inv_zpow, e1, ← Complex.exp_neg, neg_neg]
  rw [e1, e2, ← alpha_beta_cas]; ring

/-- Đồng cấu phức của `(ℓ¹_w, ⋆)`: phiếm hàm tuyến tính khác không, bảo toàn `⋆`. -/
structure IsHChar (ψ : A w →ₗ[ℂ] ℂ) : Prop where
  mul : ∀ u v, ψ (hs u v) = ψ u * ψ v
  ne : ψ ≠ 0

/-- Đồng cấu ứng với `z` trong vành khăn. -/
noncomputable def psiZ (z : Ann w) : A w →ₗ[ℂ] ℂ :=
  (chiHom (adm_iff.2 z.2)).toLinearMap ∘ₗ J.toLinearMap

theorem psiZ_apply (z : Ann w) (u : A w) : psiZ z u = chi z (J u) := rfl

theorem psiZ_isChar (z : Ann w) : IsHChar (psiZ z) where
  mul u v := by
    rw [psiZ_apply, J_hs, mul_def, chi_conv (adm_iff.2 z.2)]; rfl
  ne h := by
    have h1 : psiZ z (E 0) = 1 := by rw [psiZ_apply, J_one, one_def, chi_E, zpow_zero]
    rw [h] at h1; simp at h1

/-- [Định lý 5.1] `ψ_t` là đồng cấu phức với mọi `|Im t| ≤ a_w`. -/
theorem psi_isChar {t : ℂ} (ht : |t.im| ≤ aw w) :
    ∃ ψ : A w →ₗ[ℂ] ℂ, IsHChar ψ ∧ ∀ u, ψ u = psi t u :=
  ⟨psiZ ⟨zt t, zt_mem.2 ht⟩, psiZ_isChar _, fun u => (psi_eq ht u).symm⟩

theorem char_is_psiZ {ψ : A w →ₗ[ℂ] ℂ} (h : IsHChar ψ) : ∃ z : Ann w, ψ = psiZ z := by
  set χ : A w →ₗ[ℂ] ℂ := ψ ∘ₗ J.symm.toLinearMap with hχ
  have hχJ : ∀ u, χ (J u) = ψ u := fun u => by simp [hχ]
  have hmul : ∀ u v, χ (u * v) = χ u * χ v := fun u v => by
    obtain ⟨u, rfl⟩ := J.surjective u; obtain ⟨v, rfl⟩ := J.surjective v
    rw [← J_hs, hχJ, hχJ, hχJ, h.mul]
  have h1 : χ 1 = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, χ u ≠ 0 := by
      by_contra hc; push Not at hc
      exact h.ne (LinearMap.ext fun u => by rw [← hχJ, hc]; rfl)
    have := hmul u 1
    rw [mul_one] at this
    exact mul_left_cancel₀ hu (by rw [← this, mul_one])
  obtain ⟨hz, he⟩ := char_eq (AlgHom.ofLinearMap χ h1 hmul)
  refine ⟨⟨_, adm_iff.1 hz⟩, LinearMap.ext fun u => ?_⟩
  rw [psiZ_apply, ← hχJ]; exact he (J u)

theorem zt_surj {z : ℂ} (hz : z ≠ 0) : zt (Complex.I * Complex.log z) = z := by
  unfold zt
  rw [show -(Complex.I * Complex.log z * Complex.I) = -(Complex.I * Complex.I) * Complex.log z by
    ring, Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log hz]

/-- [Định lý 5.1] Mọi đồng cấu phức là một `ψ_t`, `|Im t| ≤ a_w`. -/
theorem char_is_psi {ψ : A w →ₗ[ℂ] ℂ} (h : IsHChar ψ) :
    ∃ t : ℂ, |t.im| ≤ aw w ∧ ∀ u, ψ u = psi t u := by
  obtain ⟨z, rfl⟩ := char_is_psiZ h
  have e := zt_surj (ann_ne z.2)
  have ht : |(Complex.I * Complex.log z).im| ≤ aw w := zt_mem.1 (by rw [e]; exact z.2)
  exact ⟨_, ht, fun u => by rw [psi_eq ht, e]; rfl⟩

theorem psiZ_inj : Function.Injective (psiZ : Ann w → (A w →ₗ[ℂ] ℂ)) := fun z z' h => by
  have := congrArg (fun ψ => ψ (J.symm (E 1))) h
  simp only [psiZ_apply, LinearEquiv.apply_symm_apply, chi_E, zpow_one] at this
  exact Subtype.ext this

theorem zt_eq_iff {t t' : ℂ} : zt t = zt t' ↔ ∃ k : ℤ, t' = t + k * (2 * Real.pi) := by
  unfold zt
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have : (t' - t - k * (2 * Real.pi)) * Complex.I = 0 := by linear_combination h
    have := (mul_eq_zero.1 this).resolve_right Complex.I_ne_zero
    linear_combination this
  · rw [h]; ring

/-- [Định lý 5.1] `ψ_t = ψ_{t'}` khi và chỉ khi `t ≡ t' (mod 2π)`. -/
theorem psi_inj {t t' : ℂ} (ht : |t.im| ≤ aw w) (ht' : |t'.im| ≤ aw w) :
    (∀ u : A w, psi t u = psi t' u) ↔ ∃ k : ℤ, t' = t + k * (2 * Real.pi) := by
  rw [← zt_eq_iff]
  constructor
  · intro h
    have : psiZ (w := w) ⟨zt t, zt_mem.2 ht⟩ = psiZ ⟨zt t', zt_mem.2 ht'⟩ :=
      LinearMap.ext fun u => by rw [psiZ_apply, psiZ_apply, ← psi_eq ht, ← psi_eq ht', h]
    exact congrArg Subtype.val (psiZ_inj this)
  · intro h u; rw [psi_eq ht, psi_eq ht', h]

/-! ### Đồng phôi `Σ_w ≃ Δ_w` -/

variable (w) in
/-- `Δ_w` với tôpô hội tụ điểm. -/
def Del : Type := {ψ : A w →ₗ[ℂ] ℂ // IsHChar ψ}

noncomputable instance : TopologicalSpace (Del w) :=
  TopologicalSpace.induced (fun ψ : Del w => (fun u => ψ.1 u : A w → ℂ)) inferInstance

theorem coe_inj : Function.Injective (fun ψ : Del w => (fun u => ψ.1 u : A w → ℂ)) :=
  fun _ _ h => Subtype.ext (LinearMap.ext fun u => congrFun h u)

instance : T2Space (Del w) :=
  T2Space.of_injective_continuous coe_inj continuous_induced_dom

/-- `ℂ/(2πℤ)`. -/
noncomputable abbrev Cyl : Type := ℂ ⧸ AddSubgroup.zmultiples ((2 * Real.pi : ℝ) : ℂ)

variable (w) in
/-- `Σ_w = {t ∈ ℂ/(2πℤ) : |Im t| ≤ a_w}`. -/
def Sig : Set Cyl := {x | ∃ t : ℂ, (t : Cyl) = x ∧ |t.im| ≤ aw w}

theorem cyl_eq_iff {t t' : ℂ} : (t : Cyl) = t' ↔ zt t = zt t' := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, zt_eq_iff]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · rw [zsmul_eq_mul] at h; push_cast at h; linear_combination -h
  · rw [zsmul_eq_mul, h]; push_cast; ring

/-- `z` như hàm trên `ℂ/(2πℤ)`. -/
noncomputable def zq : Cyl → ℂ := Quotient.lift zt fun a b h =>
  cyl_eq_iff.1 (Quotient.sound h)

theorem zq_mk (t : ℂ) : zq (t : Cyl) = zt t := rfl

theorem zq_cont : Continuous zq :=
  Continuous.quotient_lift (by unfold zt; fun_prop) _

theorem zq_mem (x : Sig w) : zq x.1 ∈ Ann w := by
  obtain ⟨t, h1, h2⟩ := x.2; rw [← h1, zq_mk]; exact zt_mem.2 h2

theorem Sig_compact : IsCompact (Sig w) := by
  have hK : IsCompact ((Set.Icc 0 (2 * Real.pi)) ×ℂ (Set.Icc (-aw w) (aw w))) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have : Sig w = (fun t : ℂ => (t : Cyl)) '' ((Set.Icc 0 (2 * Real.pi)) ×ℂ (Set.Icc (-aw w) (aw w))) := by
    ext x; constructor
    · rintro ⟨t, rfl, ht⟩
      set k := ⌊t.re / (2 * Real.pi)⌋
      have hp := Real.two_pi_pos
      have h1 := Int.floor_le (t.re / (2 * Real.pi))
      have h2 := (Int.lt_floor_add_one (t.re / (2 * Real.pi))).le
      rw [le_div_iff₀ hp] at h1
      rw [div_le_iff₀ hp] at h2
      have hre : (t - k * (2 * Real.pi : ℝ)).re = t.re - k * (2 * Real.pi) := by
        rw [Complex.sub_re]; congr 1
        rw [show (k:ℂ) * ((2 * Real.pi : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      have him : (t - k * (2 * Real.pi : ℝ)).im = t.im := by
        rw [Complex.sub_im,
          show (k:ℂ) * ((2 * Real.pi : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_im, sub_zero]
      refine ⟨t - k * (2 * Real.pi : ℝ), ⟨?_, ?_⟩, ?_⟩
      · show (t - k * (2 * Real.pi : ℝ)).re ∈ Set.Icc 0 (2 * Real.pi)
        rw [hre]; constructor <;> linarith
      · show (t - k * (2 * Real.pi : ℝ)).im ∈ Set.Icc (-aw w) (aw w)
        rw [him]; exact abs_le.1 ht
      · refine cyl_eq_iff.2 (zt_eq_iff.2 ⟨k, ?_⟩); push_cast; ring
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, rfl, abs_le.2 ht.2⟩
  rw [this]; exact hK.image continuous_quotient_mk'

variable (w) in
/-- `t ↦ ψ_t`. -/
noncomputable def toDel (x : Sig w) : Del w := ⟨psiZ ⟨zq x.1, zq_mem x⟩, psiZ_isChar _⟩

theorem toDel_apply {t : ℂ} (ht : |t.im| ≤ aw w) (u : A w) :
    (toDel w ⟨(t : Cyl), t, rfl, ht⟩).1 u = psi t u := (psi_eq ht u).symm

theorem toDel_cont : Continuous (toDel w) := by
  refine continuous_induced_rng.2 (continuous_pi fun u => ?_)
  show Continuous fun x : Sig w => ∑' n : ℤ, (J u) n * zq x.1 ^ n
  refine continuous_tsum (fun n => ?_) (J u).summ fun n x => ?_
  · exact continuous_const.mul ((zq_cont.comp continuous_subtype_val).zpow₀ n
      fun x => Or.inl (ann_ne (zq_mem x)))
  · rw [norm_mul, norm_zpow]
    exact mul_le_mul_of_nonneg_left ((adm_iff.2 (zq_mem x)).2 n) (norm_nonneg _)

theorem toDel_bij : Function.Bijective (toDel w) := by
  constructor
  · rintro ⟨x, t, rfl, ht⟩ ⟨x', t', rfl, ht'⟩ h
    have h1 := congrArg Subtype.val (psiZ_inj (congrArg Subtype.val h))
    exact Subtype.ext (cyl_eq_iff.2 h1)
  · rintro ⟨ψ, hψ⟩
    obtain ⟨t, ht, h⟩ := char_is_psi hψ
    refine ⟨⟨(t : Cyl), t, rfl, ht⟩, Subtype.ext (LinearMap.ext fun u => ?_)⟩
    rw [toDel_apply ht, h]

/-- [Định lý 5.1] `t ↦ ψ_t` là đồng phôi `Σ_w ≃ Δ_w`. -/
theorem spec_homeo : ∃ Φ : Sig w ≃ₜ Del w, ∀ (t : ℂ) (ht : |t.im| ≤ aw w) (u : A w),
    (Φ ⟨(t : Cyl), t, rfl, ht⟩).1 u = psi t u := by
  haveI : CompactSpace (Sig w) := isCompact_iff_compactSpace.1 Sig_compact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ toDel_bij) toDel_cont,
    fun t ht u => toDel_apply ht u⟩

/-! ### Phổ và căn Jacobson -/

theorem unit_iff (v : A w) : IsUnit v ↔ ∀ z ∈ Ann w, chi z v ≠ 0 := by
  constructor
  · intro h z hz h0
    have := h.map (chiHom (adm_iff.2 hz))
    rw [chiHom_apply, h0] at this
    exact not_isUnit_zero this
  · intro h
    by_contra hv
    obtain ⟨f, hf⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hv
    set φ : A w →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.equivAlgHom f
    obtain ⟨h1, h2⟩ := char_eq φ
    refine h _ (adm_iff.1 h1) ?_
    rw [← h2]; exact hf

/-- `u` khả nghịch đối với `⋆` khi và chỉ khi `ψ_t(u) ≠ 0` với mọi `|Im t| ≤ a_w`. -/
theorem invertible_iff (u : A w) :
    (∃ v, hs u v = E 0) ↔ ∀ t : ℂ, |t.im| ≤ aw w → psi t u ≠ 0 := by
  have h1 : (∃ v, hs u v = E 0) ↔ IsUnit (J u) := by
    rw [isUnit_iff_exists_inv]
    constructor
    · rintro ⟨v, hv⟩; exact ⟨J v, by rw [← J_hs, hv, J_one]⟩
    · rintro ⟨b, hb⟩
      refine ⟨J.symm b, J.injective ?_⟩
      rw [J_hs, LinearEquiv.apply_symm_apply, hb, J_one]
  rw [h1, unit_iff]
  constructor
  · intro h t ht; rw [psi_eq ht]; exact h _ (zt_mem.2 ht)
  · intro h z hz
    have e := zt_surj (ann_ne hz)
    have ht : |(Complex.I * Complex.log z).im| ≤ aw w := zt_mem.1 (by rw [e]; exact hz)
    have := h _ ht
    rwa [psi_eq ht, e] at this

theorem psi_sub {t : ℂ} (ht : |t.im| ≤ aw w) (u : A w) (l : ℂ) :
    psi t (u - l • E 0) = psi t u - l := by
  have h := psiZ_apply (w := w) ⟨zt t, zt_mem.2 ht⟩
  have h0 : psiZ (w := w) ⟨zt t, zt_mem.2 ht⟩ (E 0) = 1 := by
    rw [psiZ_apply, J_one, one_def, chi_E, zpow_zero]
  rw [psi_eq ht, psi_eq ht, ← h, ← h, map_sub, map_smul, h0, smul_eq_mul, mul_one]

/-- [Định lý 5.1] Phổ của `u` là `{ψ_t(u) : t ∈ Σ_w}`. -/
theorem spec_spectrum (u : A w) :
    {l : ℂ | ¬ ∃ v, hs (u - l • E 0) v = E 0} = {l | ∃ t : ℂ, |t.im| ≤ aw w ∧ psi t u = l} := by
  ext l
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, invertible_iff]
  push Not
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [psi_sub ht, sub_eq_zero]

variable (w) in
/-- Vành `(ℓ¹_w, ⋆)`, chuyển cấu trúc qua `J`. -/
def H : Type := A w

/-- `J` như song ánh `H w ≃ A w`. -/
noncomputable def JH : H w ≃ A w := J.toEquiv

noncomputable instance : CommRing (H w) := JH.commRing

/-- Tích, tổng và đơn vị của `H w` đúng là `⋆`, `+` và `e_0`. -/
theorem H_ops (u v : H w) : u * v = hs (w := w) u v ∧
    u + v = @HAdd.hAdd (A w) (A w) (A w) _ u v ∧ (1 : H w) = (E 0 : A w) :=
  ⟨J.injective ((J.apply_symm_apply (J u * J v)).trans (J_hs u v).symm),
    J.injective ((J.apply_symm_apply (J u + J v)).trans (J.map_add u v).symm),
    J.injective ((J.apply_symm_apply 1).trans J_one.symm)⟩

/-- [Định lý 5.1] Giao của mọi iđêan cực đại của `(ℓ¹_w, ⋆)` bằng `0`. -/
theorem spec_jacobson : sInf {M : Ideal (H w) | M.IsMaximal} = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Ideal.mem_sInf] at hu
  have h0 : ∀ t : ℝ, chi (Complex.exp (t * Complex.I)) (JH u) = 0 := fun t => by
    set φ : H w →+* ℂ :=
      (chiHom (adm_circle (w := w) t)).toRingHom.comp (JH.ringEquiv : H w ≃+* A w).toRingHom
    have hsurj : Function.Surjective φ := fun c => by
      refine ⟨JH.symm (c • 1), ?_⟩
      show chi _ (JH (JH.symm (c • 1))) = c
      rw [Equiv.apply_symm_apply, chi_smul, one_def, chi_E, zpow_zero, mul_one]
    have := hu (I := RingHom.ker φ) (RingHom.ker_isMaximal_of_surjective φ hsurj)
    exact this
  have h1 : JH u = 0 := fourier_inj h0
  have h2 : JH u = JH (0 : H w) := by
    rw [h1]; exact (JH.apply_symm_apply (0 : A w)).symm
  rw [Ideal.mem_bot]; exact JH.injective h2

end S5Spec

#print axioms S5Spec.psi_isChar
#print axioms S5Spec.char_is_psi
#print axioms S5Spec.psi_inj
#print axioms S5Spec.spec_homeo
#print axioms S5Spec.invertible_iff
#print axioms S5Spec.spec_spectrum
#print axioms S5Spec.spec_jacobson
