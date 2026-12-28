import KQ6_1_BoDe_jet_cut
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# phần đại số của Định lý jet:ideals

Phần đầu tệp là các bước đại số hữu hạn chiều trong chứng minh; định lý đầy đủ trên `A_s` ở
cuối tệp (`AS.jet_ideals`):
1. iđêan của `k[X]/(X^{m+1})` (tương đương: iđêan của `k⟦X⟧` chứa `X^{m+1}`) là đúng
   các `(X^i)`, `0 ≤ i ≤ m+1`, với `i` duy nhất;
2. hạt nhân của ánh xạ jet trên đa thức bậc `< (m+1)|E|` là tầm thường
   (đa thức có mọi đạo hàm cấp `≤ m` triệt tiêu tại `|E|` điểm phân biệt);
3. số iđêan `(m+1)^{|E|}`;
4. tiêu chuẩn tổng hợp phổ: iđêan nhỏ nhất (`k_ξ = m+1`) trùng iđêan lớn nhất (`k_ξ = 1`)
   khi và chỉ khi `m = ⌊s⌋ = 0`, tức `s < 1`.
-/

open PowerSeries Polynomial

namespace S6Ideals

/-- [Định lý jet:ideals, bước đại số] Mọi iđêan `J` của `k⟦X⟧` chứa `X^{m+1}` có dạng
`(X^i)` với duy nhất một `i ≤ m+1`. (Tương ứng 1-1 với iđêan của `k⟦X⟧/(X^{m+1})
≅ k[X]/(X^{m+1})`.) -/
theorem ideal_trunc (k : Type*) [Field k] (m : ℕ) (J : Ideal k⟦X⟧)
    (hJ : (X : k⟦X⟧) ^ (m + 1) ∈ J) :
    ∃! i : ℕ, i ≤ m + 1 ∧ J = Ideal.span {(X : k⟦X⟧) ^ i} := by
  have hX0 : (X : k⟦X⟧) ≠ 0 := X_ne_zero
  have hXu : ¬ IsUnit (X : k⟦X⟧) := X_prime.not_isUnit
  have hJ0 : J ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hJ; exact pow_ne_zero _ hX0 hJ
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ0 X_irreducible
  refine ⟨n, ⟨?_, hn⟩, ?_⟩
  · rw [hn, Ideal.mem_span_singleton] at hJ
    exact (pow_dvd_pow_iff hX0 hXu).mp hJ
  · rintro i ⟨-, hi⟩
    rw [hn] at hi
    have h1 : (X : k⟦X⟧) ^ n ∈ Ideal.span {(X : k⟦X⟧) ^ i} := by
      rw [← hi]; exact Ideal.subset_span rfl
    have h2 : (X : k⟦X⟧) ^ i ∈ Ideal.span {(X : k⟦X⟧) ^ n} := by
      rw [hi]; exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at h1 h2
    exact le_antisymm ((pow_dvd_pow_iff hX0 hXu).mp h1) ((pow_dvd_pow_iff hX0 hXu).mp h2)

/-- [Định lý jet:ideals, tính đơn ánh của ánh xạ jet] Nếu `p ∈ ℂ[z]` có bậc `< (m+1)|E|`
và mọi đạo hàm cấp `≤ m` của `p` triệt tiêu tại mọi điểm của tập hữu hạn `E`, thì `p = 0`. -/
theorem jet_injective (E : Finset ℂ) (m : ℕ) (p : ℂ[X])
    (hdeg : p.natDegree < (m + 1) * E.card)
    (hroot : ∀ z ∈ E, ∀ j ≤ m, (Polynomial.derivative^[j] p).IsRoot z) : p = 0 := by
  classical
  by_contra hp
  have hmult : ∀ z ∈ E, m + 1 ≤ p.roots.count z := by
    intro z hz
    rw [count_roots]
    exact (lt_rootMultiplicity_iff_isRoot_iterate_derivative hp).mpr (hroot z hz)
  have hsum : (m + 1) * E.card ≤ Multiset.card p.roots := by
    calc (m + 1) * E.card = ∑ _z ∈ E, (m + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ E, p.roots.count z := Finset.sum_le_sum hmult
      _ ≤ ∑ z ∈ E ∪ p.roots.toFinset, p.roots.count z :=
          Finset.sum_le_sum_of_subset Finset.subset_union_left
      _ = Multiset.card p.roots :=
          Multiset.sum_count_eq_card (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
  have := card_roots' p
  omega

/-- [Định lý jet:ideals] Số bộ `(k_ξ)_{ξ∈E}` với `1 ≤ k_ξ ≤ m+1` là `(m+1)^{|E|}`. -/
theorem count_ideals (E : Type*) [Fintype E] [DecidableEq E] (m : ℕ) :
    Fintype.card (E → Fin (m + 1)) = (m + 1) ^ Fintype.card E := by
  simp

/-- [Định lý jet:ideals, tổng hợp phổ] Với `s ≥ 0`, `m = ⌊s⌋ = 0` khi và chỉ khi `s < 1`;
khi đó iđêan nhỏ nhất (`k_ξ = m+1`) trùng iđêan lớn nhất (`k_ξ = 1`). -/
theorem synthesis_iff {s : ℝ} (hs : 0 ≤ s) : (⌊s⌋₊ + 1 = 1) ↔ s < 1 := by
  rw [Nat.add_eq_right, Nat.floor_eq_zero]

end S6Ideals

#print axioms S6Ideals.ideal_trunc
#print axioms S6Ideals.jet_injective
#print axioms S6Ideals.count_ideals
#print axioms S6Ideals.synthesis_iff

/-!
# Định lý 6.2 đầy đủ

`E` là tập hữu hạn các đại diện thực, `e^{iξ}` đôi một khác nhau. `Ik E k` là iđêan (jet:class).
* `jet_ideals`: iđêan đóng `I` có tập không điểm `E` ⇔ `I = Ik E k`, `1 ≤ k_ξ ≤ m+1`;
* `Ik_inj`, `ideals_ncard`: có đúng `(m+1)^{|E|}` iđêan;
* `Ik_codim`: đối chiều `Σ k_ξ`;
* `smallest`: `Ik E (m+1)` là bao đóng của các hàm triệt tiêu trên một lân cận của `E`;
* `synthesis`: iđêan nhỏ nhất trùng iđêan các hàm triệt tiêu trên `E` ⇔ `s < 1`.
-/

namespace AS

open L1w S5Spec DCP2.S5 Filter Topology

variable {s : ℝ} [hs : Fact (0 ≤ s)]

/-! ### Hàm có giá nhỏ và jet cho trước -/

/-- Hàm trơn bằng `1` khi `|x| ≤ 1/2`, bằng `0` khi `|x| ≥ 1`. -/
theorem exists_bump : ∃ χ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
    (∀ x, |x| ≤ 1 / 2 → χ x = 1) ∧ ∀ x, 1 ≤ |x| → χ x = 0 := by
  let b : ContDiffBump (0:ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero, fun x hx => ?_, fun x hx => ?_⟩
  · have : b x = 1 := b.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])
    simp [this]
  · have : b x = 0 := b.zero_of_le_dist (by rwa [dist_zero_right, Real.norm_eq_abs])
    simp [this]

/-- Hàm trơn cố định. -/
noncomputable def bp : ℝ → ℂ := exists_bump.choose
theorem bp_smooth : ContDiff ℝ (⊤ : ℕ∞) bp := exists_bump.choose_spec.1
theorem bp_cpt : HasCompactSupport bp := exists_bump.choose_spec.2.1
theorem bp_one {x : ℝ} (h : |x| ≤ 1 / 2) : bp x = 1 := exists_bump.choose_spec.2.2.1 x h
theorem bp_zero {x : ℝ} (h : 1 ≤ |x|) : bp x = 0 := exists_bump.choose_spec.2.2.2 x h

/-- `t` ở cách `ξ` hơn `δ` trên đường tròn. -/
def Far (δ ξ t : ℝ) : Prop := ∀ k : ℤ, δ ≤ |t - ξ + 2 * Real.pi * k|

theorem far_of_ne {ξ t : ℝ} (h : ze t ≠ ze ξ) : ∃ δ > 0, Far δ ξ t := by
  obtain ⟨x, hx, k, rfl⟩ := exists_loc ξ t
  have hp := Real.pi_pos
  have hx0 : x ≠ 0 := by
    rintro rfl; apply h; rw [add_zero, ze_period]
  refine ⟨|x|, abs_pos.2 hx0, fun j => ?_⟩
  rw [show ξ + x + 2 * Real.pi * k - ξ + 2 * Real.pi * j = x + 2 * Real.pi * ((k + j : ℤ) : ℝ) by
    push_cast; ring]
  by_cases hkj : k + j = 0
  · rw [hkj]; simp
  · have h1 : (1:ℝ) ≤ |((k + j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hkj
    have h2 := abs_sub_abs_le_abs_sub (2 * Real.pi * ((k + j : ℤ) : ℝ)) (-x)
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi)] at h2
    rw [add_comm x]
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * Real.pi)
    linarith

theorem Far.mono {δ δ' ξ t : ℝ} (h : Far δ ξ t) (hd : δ' ≤ δ) : Far δ' ξ t := fun k => hd.trans (h k)

theorem Far.near {δ ξ t u : ℝ} (h : Far (2 * δ) ξ t) (hu : |u - t| ≤ δ) : Far δ ξ u := fun k => by
  have h1 := h k
  have h2 := abs_sub_abs_le_abs_sub (t - ξ + 2 * Real.pi * k) (u - ξ + 2 * Real.pi * k)
  rw [show t - ξ + 2 * Real.pi * k - (u - ξ + 2 * Real.pi * k) = -(u - t) by ring, abs_neg] at h2
  linarith

theorem uniform_far (E : Finset ℝ) (hE : Set.InjOn ze E) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ ξ ∈ E, ∀ η ∈ E, ξ ≠ η → Far (2 * δ) ξ η := by
  classical
  have h : ∀ p ∈ E ×ˢ E, ∃ δ > 0, p.1 ≠ p.2 → Far (2 * δ) p.1 p.2 := fun p hp => by
    by_cases hpp : p.1 = p.2
    · exact ⟨1, one_pos, fun h => absurd hpp h⟩
    · have hp' := Finset.mem_product.1 hp
      obtain ⟨δ, hδ, hf⟩ := far_of_ne (ξ := p.1) (t := p.2) fun h => hpp (hE hp'.1 hp'.2 h.symm)
      exact ⟨δ / 2, by positivity, fun _ => by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  choose! d hd hd' using h
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ p ∈ E ×ˢ E, δ ≤ d p := by
    rcases (E ×ˢ E).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by rw [h0]; simp⟩
    · obtain ⟨p, hp, hmin⟩ := (E ×ˢ E).exists_min_image d h0
      exact ⟨d p, hd p hp, hmin⟩
  refine ⟨min δ (1 / 2), by positivity, min_le_right _ _, fun ξ hξ η hη hne => ?_⟩
  have hp : (ξ, η) ∈ E ×ˢ E := Finset.mem_product.2 ⟨hξ, hη⟩
  exact (hd' _ hp hne).mono (by have := (min_le_left δ (1/2)).trans (hle _ hp); linarith)

theorem mon_cut (L j : ℕ) : ∃ M, 0 ≤ M ∧ Cut L 1 M fun x => bp x * (x:ℂ) ^ j := by
  have h1 : ContDiff ℝ L fun x : ℝ => bp x * (x:ℂ) ^ j :=
    (bp_smooth.of_le (by exact_mod_cast le_top)).mul (Complex.ofRealCLM.contDiff.pow j)
  have h2 : ∀ x : ℝ, 1 < |x| → bp x * (x:ℂ) ^ j = 0 := fun x hx => by rw [bp_zero hx.le, zero_mul]
  obtain ⟨M, hM, h⟩ := exists_bound h1 h2
  exact ⟨M, hM.le, cut_of_bound h1 h2 h⟩

variable (s) in
/-- `e_{ξ,j}`: bằng `x^j` gần `ξ` (`x = (t-ξ)/δ`), bằng `0` khi cách `ξ` hơn `δ`. -/
noncomputable def ej (δ ξ : ℝ) (j : ℕ) : As s := cut s (fun x => bp x * (x:ℂ) ^ j) δ ξ

theorem ej_fs {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : ℝ) (j : ℕ) {x : ℝ} (hx : |x| ≤ Real.pi) :
    fs (ξ + x) (ej s δ ξ j) = bp (x / δ) * ((x / δ : ℝ) : ℂ) ^ j := by
  obtain ⟨L, hL⟩ := exists_nat_gt (s + 1)
  obtain ⟨M, hM, h⟩ := mon_cut L j
  exact cut_fs hL zero_le_one hM h hδ hδ1 (by have := Real.pi_gt_three; linarith) ξ hx

theorem ej_near {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : ℝ) (j : ℕ) {t : ℝ} (ht : |t - ξ| ≤ δ / 2) :
    fs t (ej s δ ξ j) = (((t - ξ) / δ : ℝ) : ℂ) ^ j := by
  have := ej_fs (s := s) hδ hδ1 ξ j (x := t - ξ) (by have := Real.pi_gt_three; linarith)
  rw [add_sub_cancel] at this
  rw [this, bp_one, one_mul]
  rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; linarith

theorem ej_far {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : ℝ) (j : ℕ) {t : ℝ} (ht : Far δ ξ t) :
    fs t (ej s δ ξ j) = 0 := by
  obtain ⟨x, hx, k, rfl⟩ := exists_loc ξ t
  have h := ht (-k)
  rw [show ξ + x + 2 * Real.pi * k - ξ + 2 * Real.pi * ((-k : ℤ) : ℝ) = x by push_cast; ring] at h
  rw [fs_period, ej_fs hδ hδ1 ξ j hx, bp_zero, zero_mul]
  rwa [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul]

/-! ### Bậc triệt tiêu -/

/-- `F^{(j)}(ξ) = 0` với `j < k`. -/
def Van (k : ℕ) (ξ : ℝ) (F : As s) : Prop := ∀ j < k, iteratedDeriv j (fun t => fs t F) ξ = 0

/-- `F` triệt tiêu gần `ξ`. -/
def NearZ (ξ : ℝ) (F : As s) : Prop := (fun t => fs t F) =ᶠ[𝓝 ξ] fun _ => 0

theorem NearZ.van {ξ : ℝ} {F : As s} (h : NearZ ξ F) (k : ℕ) : Van k ξ F := fun j _ => by
  rw [h.iteratedDeriv_eq j, iteratedDeriv_const]; split_ifs <;> rfl

variable (s) in
/-- `m = ⌊s⌋`. -/
noncomputable def mm : ℕ := ⌊s⌋₊

theorem mm_le : ((mm s : ℕ) : ℝ) ≤ s := Nat.floor_le hs.out
theorem lt_mm : s < ((mm s + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one s
theorem le_s {j : ℕ} (h : j ≤ mm s) : (j:ℝ) ≤ s := le_trans (by exact_mod_cast h) (mm_le (s := s))

theorem cdiff {j : ℕ} (h : j ≤ mm s) (F : As s) (t : ℝ) : ContDiffAt ℝ j (fun t => fs t F) t :=
  (fs_contDiff (le_s h) F).contDiffAt

theorem iter_add {j : ℕ} (h : j ≤ mm s) (F G : As s) (t : ℝ) :
    iteratedDeriv j (fun t => fs t (F + G)) t =
      iteratedDeriv j (fun t => fs t F) t + iteratedDeriv j (fun t => fs t G) t := by
  rw [iter_fs (le_s h), iter_fs (le_s h), iter_fs (le_s h), Dj_add (le_s h)]

theorem iter_smul {j : ℕ} (h : j ≤ mm s) (c : ℂ) (F : As s) (t : ℝ) :
    iteratedDeriv j (fun t => fs t (c • F)) t = c * iteratedDeriv j (fun t => fs t F) t := by
  rw [iter_fs (le_s h), iter_fs (le_s h), Dj_smul]

theorem iter_sub {j : ℕ} (h : j ≤ mm s) (F G : As s) (t : ℝ) :
    iteratedDeriv j (fun t => fs t (F - G)) t =
      iteratedDeriv j (fun t => fs t F) t - iteratedDeriv j (fun t => fs t G) t := by
  rw [iter_fs (le_s h), iter_fs (le_s h), iter_fs (le_s h), Dj_sub (le_s h)]

theorem iter_mul {j : ℕ} (h : j ≤ mm s) (F G : As s) (t : ℝ) :
    iteratedDeriv j (fun t => fs t (F * G)) t = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
      iteratedDeriv i (fun t => fs t F) t * iteratedDeriv (j - i) (fun t => fs t G) t := by
  have e : (fun t => fs t (F * G)) = (fun t => fs t F) * fun t => fs t G := by
    funext t; exact map_mul (fs t) F G
  rw [e, iteratedDeriv_mul (cdiff h F t) (cdiff h G t)]

theorem Van.add {k : ℕ} (hk : k ≤ mm s + 1) {ξ : ℝ} {F G : As s} (hF : Van k ξ F) (hG : Van k ξ G) :
    Van k ξ (F + G) := fun j hj => by rw [iter_add (by omega), hF j hj, hG j hj, add_zero]
theorem Van.smul {k : ℕ} (hk : k ≤ mm s + 1) {ξ : ℝ} {F : As s} (c : ℂ) (hF : Van k ξ F) :
    Van k ξ (c • F) := fun j hj => by rw [iter_smul (by omega), hF j hj, mul_zero]
theorem Van.sub {k : ℕ} (hk : k ≤ mm s + 1) {ξ : ℝ} {F G : As s} (hF : Van k ξ F) (hG : Van k ξ G) :
    Van k ξ (F - G) := fun j hj => by rw [iter_sub (by omega), hF j hj, hG j hj, sub_zero]
theorem Van.mul {k : ℕ} (hk : k ≤ mm s + 1) {ξ : ℝ} (F : As s) {G : As s} (hG : Van k ξ G) :
    Van k ξ (F * G) := fun j hj => by
  rw [iter_mul (by omega)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hG (j - i) (by omega), mul_zero]

theorem NearZ.mul {ξ : ℝ} (F : As s) {G : As s} (h : NearZ ξ G) : NearZ ξ (F * G) := by
  filter_upwards [h] with t ht
  rw [map_mul, ht, mul_zero]

theorem ej_nearZ {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ξ η : ℝ} (j : ℕ) (h : Far (2 * δ) ξ η) :
    NearZ η (ej s δ ξ j) := by
  filter_upwards [Metric.ball_mem_nhds η hδ] with t ht
  exact ej_far hδ hδ1 ξ j (h.near (by rw [Metric.mem_ball, Real.dist_eq] at ht; exact ht.le))

theorem ej_iter {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : ℝ) (j i : ℕ) :
    iteratedDeriv i (fun t => fs t (ej s δ ξ j)) ξ =
      if i = j then (j.factorial : ℂ) * ((δ⁻¹ : ℝ) : ℂ) ^ j else 0 := by
  have h1 : (fun t => fs t (ej s δ ξ j)) =ᶠ[𝓝 ξ]
      fun t => ((δ⁻¹ : ℝ) : ℂ) ^ j * (((t - ξ) ^ j : ℝ) : ℂ) := by
    filter_upwards [Metric.closedBall_mem_nhds ξ (half_pos hδ)] with t ht
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    rw [ej_near hδ hδ1 ξ j ht, div_eq_inv_mul]; push_cast; rw [mul_pow]
  rw [h1.iteratedDeriv_eq i, iteratedDeriv_const_mul_field]
  have h2 : iteratedDeriv i (fun t : ℝ => (((t - ξ) ^ j : ℝ) : ℂ)) ξ =
      ((iteratedDeriv i (fun t : ℝ => (t - ξ) ^ j) ξ : ℝ) : ℂ) := by
    have key : ∀ (i : ℕ) (g : ℝ → ℝ), ContDiff ℝ i g → ∀ x,
        iteratedDeriv i (fun t => ((g t : ℝ) : ℂ)) x = ((iteratedDeriv i g x : ℝ) : ℂ) := by
      intro i
      induction i with
      | zero => intro g _ x; simp
      | succ i ih =>
        intro g hg x
        have hd : Differentiable ℝ g := hg.differentiable (by simp)
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have : deriv (fun t => ((g t : ℝ) : ℂ)) = fun t => ((deriv g t : ℝ) : ℂ) :=
          funext fun t => (hd t).hasDerivAt.ofReal_comp.deriv
        rw [this]
        exact ih _ (by
          have := (contDiff_succ_iff_deriv (n := (i : WithTop ℕ∞))).1
            (show ContDiff ℝ ((i : WithTop ℕ∞) + 1) g by exact_mod_cast hg)
          exact this.2.2) x
    exact key i _ (by fun_prop) ξ
  rw [h2, iteratedDeriv_comp_sub_const (f := fun t : ℝ => t ^ j)]
  show _ * ((iteratedDeriv i (fun t : ℝ => t ^ j) (ξ - ξ) : ℝ) : ℂ) = _
  rw [sub_self, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · push_cast; ring
  · simp

/-! ### Iđêan `I_k` -/

/-- (jet:class). -/
def Ik (E : Finset ℝ) (k : ℝ → ℕ) (hk : ∀ ξ ∈ E, k ξ ≤ mm s + 1) : Ideal (As s) where
  carrier := {F | ∀ ξ ∈ E, Van (k ξ) ξ F}
  zero_mem' := fun ξ hξ j hj => by
    have := iter_smul (s := s) (j := j) (by have := hk ξ hξ; omega) 0 0 ξ
    rw [zero_smul, zero_mul] at this; exact this
  add_mem' := fun hF hG ξ hξ => (hF ξ hξ).add (hk ξ hξ) (hG ξ hξ)
  smul_mem' := fun F _ hG ξ hξ => (hG ξ hξ).mul (hk ξ hξ) F

theorem mem_Ik {E : Finset ℝ} {k : ℝ → ℕ} {hk : ∀ ξ ∈ E, k ξ ≤ mm s + 1} {F : As s} :
    F ∈ Ik E k hk ↔ ∀ ξ ∈ E, Van (k ξ) ξ F := Iff.rfl

theorem Dj_contF {j : ℕ} (hj : (j:ℝ) ≤ s) (t : ℝ) : Continuous fun F : As s => Dj j F t := by
  have : (fun F : As s => Dj j F t) = LinearMap.mkContinuous
      ({ toFun := fun F : As s => Dj j F t
         map_add' := fun F G => Dj_add hj F G t
         map_smul' := fun c F => Dj_smul j c F t } : As s →ₗ[ℂ] ℂ) 1 (fun F => by rw [one_mul]; exact Dj_le hj F t) := rfl
  rw [this]; exact ContinuousLinearMap.continuous _

theorem Ik_closed (E : Finset ℝ) (k : ℝ → ℕ) (hk : ∀ ξ ∈ E, k ξ ≤ mm s + 1) :
    IsClosed (Ik (s := s) E k hk : Set (As s)) := by
  have : (Ik (s := s) E k hk : Set (As s)) = ⋂ ξ ∈ E, ⋂ j ∈ Set.Iio (k ξ),
      {F | Dj j F ξ = 0} := by
    ext F
    simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_setOf_eq, SetLike.mem_coe, mem_Ik]
    refine forall₂_congr fun ξ hξ => forall₂_congr fun j hj => ?_
    rw [iter_fs (le_s (s := s) (by have := hk ξ hξ; omega))]
  rw [this]
  exact isClosed_biInter fun ξ hξ => isClosed_biInter fun j hj =>
    isClosed_eq (Dj_contF (le_s (by have := hk ξ hξ; have := Set.mem_Iio.1 hj; omega)) ξ)
      continuous_const

/-- Tập không điểm chung của `I` trên đường tròn đúng bằng `E`. -/
def ZeroSet (I : Ideal (As s)) (E : Finset ℝ) : Prop :=
  ∀ t : ℝ, (∀ F ∈ I, fs t F = 0) ↔ ∃ ξ ∈ E, ze t = ze ξ

theorem fs_congr {t u : ℝ} (h : ze t = ze u) (F : As s) : fs t F = fs u F := by
  rw [fs_apply, fs_apply, h]

/-- Hàm `= 1` gần `t`, triệt tiêu gần mọi điểm của `E` khi `t ∉ E`. -/
theorem sep_bump (E : Finset ℝ) {t : ℝ} (ht : ∀ ξ ∈ E, ze t ≠ ze ξ) :
    ∃ H : As s, fs t H = 1 ∧ ∀ ξ ∈ E, NearZ ξ H := by
  classical
  have h : ∀ ξ ∈ E, ∃ δ > 0, Far (2 * δ) t ξ := fun ξ hξ => by
    obtain ⟨δ, hδ, hf⟩ := far_of_ne (ξ := t) (t := ξ) (ht ξ hξ).symm
    exact ⟨δ / 2, by positivity, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  choose! d hd hd' using h
  obtain ⟨δ, hδ, hδ1, hle⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ ξ ∈ E, δ ≤ d ξ := by
    rcases E.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, le_rfl, by rw [h0]; simp⟩
    · obtain ⟨p, hp, hmin⟩ := E.exists_min_image d h0
      exact ⟨min 1 (d p), lt_min one_pos (hd p hp), min_le_left _ _,
        fun ξ hξ => (min_le_right _ _).trans (hmin ξ hξ)⟩
  refine ⟨ej s δ t 0, ?_, fun ξ hξ => ej_nearZ hδ hδ1 0 ((hd' ξ hξ).mono (by linarith [hle ξ hξ]))⟩
  rw [ej_near hδ hδ1 t 0 (by rw [sub_self, abs_zero]; positivity), pow_zero]

theorem Ik_zeroSet (E : Finset ℝ) (k : ℝ → ℕ) (hk : ∀ ξ ∈ E, k ξ ≤ mm s + 1)
    (hk1 : ∀ ξ ∈ E, 1 ≤ k ξ) : ZeroSet (Ik (s := s) E k hk) E := by
  intro t
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨H, h1, h2⟩ := sep_bump (s := s) E hc
    rw [h H fun ξ hξ => (h2 ξ hξ).van _] at h1
    exact zero_ne_one h1
  · rintro ⟨ξ, hξ, e⟩ F hF
    have := hF ξ hξ 0 (hk1 ξ hξ)
    rw [iteratedDeriv_zero] at this
    rw [fs_congr e]; exact this

/-! ### Hàm triệt tiêu gần `E` thuộc mọi iđêan có tập không điểm `E` -/

theorem mem_of_nearZ {I : Ideal (As s)} {E : Finset ℝ} (hI : ZeroSet I E) {F : As s}
    (hF : ∀ ξ ∈ E, NearZ ξ F) : F ∈ I := by
  set N : Ideal (As s) :=
    { carrier := {H | H * F = 0}
      zero_mem' := zero_mul F
      add_mem' := fun {a b} ha hb => by
        show (a + b) * F = 0
        rw [add_mul, show a * F = 0 from ha, show b * F = 0 from hb, add_zero]
      smul_mem' := fun c x hx => by
        show c * x * F = 0
        rw [mul_assoc, show x * F = 0 from hx, mul_zero] }
  have htop : I ⊔ N = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    haveI := hM
    set φ : As s →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.equivAlgHom M.toCharacterSpace
    have hφ : ∀ x ∈ M, φ x = 0 := fun x hx => M.toCharacterSpace_apply_eq_zero_of_mem hx
    obtain ⟨h1, h2⟩ := char_eq φ
    set z := φ (L1w.E 1)
    have hz : ‖z‖ = 1 := by
      have := adm_iff.1 h1
      have ha : aw (ws s) = 0 := by
        refine le_antisymm ?_ (aw_nonneg isWeight)
        refine ge_of_tendsto (x := atTop) (f := fun n : ℕ => s * (Real.log (1 + n) / n)) ?_ ?_
        · have hlog : Tendsto (fun n : ℕ => Real.log (1 + n) / n) atTop (𝓝 0) := by
            have h3 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
              (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_add_atTop_nat 1))
            have h4 : Tendsto (fun n : ℕ => ((n:ℝ) + 1) / n) atTop (𝓝 1) := by
              have := (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
              rw [add_zero] at this
              refine this.congr' ?_
              filter_upwards [eventually_gt_atTop 0] with n hn
              have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
              field_simp
            have h5 := h3.mul h4
            rw [zero_mul] at h5
            refine h5.congr' ?_
            filter_upwards [eventually_gt_atTop 0] with n hn
            have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
            have h6 : (n:ℝ) + 1 ≠ 0 := by positivity
            simp only [Function.comp_apply, id]
            push_cast; rw [add_comm (1:ℝ)]; field_simp
          simpa using hlog.const_mul s
        · filter_upwards [eventually_ge_atTop 1] with n hn
          refine (aw_le isWeight hn).trans (le_of_eq ?_)
          unfold ws
          rw [Real.log_rpow (base_pos _), Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
            mul_div_assoc]
      have h3 := this.1; have h4 := this.2
      rw [ha] at h3 h4; rw [neg_zero] at h3; rw [Real.exp_zero] at h3 h4
      exact le_antisymm h4 h3
    have hzt : z = ze z.arg := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have hφt : ∀ x, φ x = fs z.arg x := fun x => by
      rw [h2 x]; show chi z x = chi (ze z.arg) x; rw [← hzt]
    obtain ⟨ξ, hξ, e⟩ := (hI z.arg).1 fun G hG => by
      rw [← hφt]; exact hφ G (hle (Ideal.mem_sup_left hG))
    -- hàm `= 1` tại `ξ` triệt tiêu ngoài lân cận nơi `F = 0`
    obtain ⟨r, hr, hrF⟩ := Metric.eventually_nhds_iff.1 (hF ξ hξ)
    set δ := min (r / 2) 1
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hH : ej s δ ξ 0 ∈ N := by
      show ej s δ ξ 0 * F = 0
      refine ext_loc ξ fun x hx => ?_
      rw [map_mul, map_zero]
      by_cases hxδ : |x| < r
      · rw [show fs (ξ + x) F = 0 from hrF (by rw [Real.dist_eq, add_sub_cancel_left]; exact hxδ),
          mul_zero]
      · rw [ej_fs hδ hδ1 ξ 0 hx, bp_zero, zero_mul, zero_mul]
        rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul]
        have := min_le_left (r / 2) 1
        push Not at hxδ; linarith
    have h5 := hφ _ (hle (Ideal.mem_sup_right hH))
    rw [hφt, fs_congr e, ej_near hδ hδ1 ξ 0 (by rw [sub_self, abs_zero]; positivity), pow_zero] at h5
    exact one_ne_zero h5
  obtain ⟨G, hG, H, hH, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
  have : F = G * F := by
    have h1 : H * F = 0 := hH
    calc F = (G + H) * F := by rw [e, one_mul]
      _ = _ := by rw [add_mul, h1, add_zero]
  rw [this]; exact I.mul_mem_right F hG

/-! ### `ker 𝒥_m` là bao đóng của các hàm triệt tiêu gần `E` -/

/-- Phép nhúng `A_κ → A_s`, `s ≤ κ`. -/
def incl {κ : ℝ} [Fact (0 ≤ κ)] (h : s ≤ κ) (F : As κ) : As s :=
  ⟨F.1, Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) ((ws_isW hs.out).nn n))
    (fun n => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (base_ge _) h) (norm_nonneg _)) F.summ⟩

theorem incl_fs {κ : ℝ} [Fact (0 ≤ κ)] (h : s ≤ κ) (F : As κ) (t : ℝ) :
    fs t (incl h F) = fs t F := rfl

instance (n : ℕ) : Fact (0 ≤ (n:ℝ)) := ⟨Nat.cast_nonneg n⟩

theorem ej_incl {κ : ℝ} [Fact (0 ≤ κ)] (h : s ≤ κ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : ℝ) (j : ℕ) :
    incl h (ej κ δ ξ j) = ej s δ ξ j := ext_loc ξ fun x hx => by
  rw [incl_fs, ej_fs hδ hδ1 ξ j hx, ej_fs hδ hδ1 ξ j hx]

theorem approx_nearZ (E : Finset ℝ) (hE : Set.InjOn ze E) {F : As s}
    (hF : ∀ ξ ∈ E, Van (mm s + 1) ξ F) {η : ℝ} (hη : 0 < η) :
    ∃ G : As s, ‖F - G‖ < η ∧ ∀ ξ ∈ E, NearZ ξ G := by
  classical
  obtain ⟨δ, hδ, hδ2, hfar⟩ := uniform_far E hE
  have hδ1 : δ ≤ 1 := by linarith
  have hsκ : s < ((mm s + 1 : ℕ) : ℝ) := lt_mm
  set κ := mm s + 1
  -- đa thức lượng giác
  let P : Finset ℤ → As (κ:ℝ) := fun T => ∑ n ∈ T, F n • (L1w.E n : As (κ:ℝ))
  let P' : Finset ℤ → As s := fun T => ∑ n ∈ T, F n • (L1w.E n : As s)
  have hPP : ∀ T t, fs t (P T) = fs t (P' T) := fun T t => by
    simp only [P, P', map_sum, map_smul, fs_E]
  have hP' : Tendsto P' atTop (𝓝 F) := hasSum_E F
  let q : Finset ℤ → ℝ → ℕ → ℂ := fun T ξ j => Dj j (P' T) ξ / ((j.factorial : ℂ) * ((δ⁻¹ : ℝ) : ℂ) ^ j)
  let Q : Finset ℤ → As s := fun T => P' T - ∑ ξ ∈ E, ∑ j ∈ Finset.range κ, q T ξ j • ej s δ ξ j
  have hQ : Tendsto Q atTop (𝓝 F) := by
    have : Tendsto Q atTop (𝓝 (F - ∑ ξ ∈ E, ∑ j ∈ Finset.range κ, (0:ℂ) • ej s δ ξ j)) := by
      refine hP'.sub (tendsto_finset_sum _ fun ξ hξ => tendsto_finset_sum _ fun j hj => ?_)
      refine Tendsto.smul_const ?_ _
      have hj' : j ≤ mm s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h1 := ((Dj_contF (le_s hj') ξ).tendsto F).comp hP'
      have h2 : Dj j F ξ = 0 := by
        rw [← iter_fs (le_s hj')]; exact hF ξ hξ j (Finset.mem_range.1 hj)
      rw [h2] at h1
      have h3 := h1.div_const ((j.factorial : ℂ) * ((δ⁻¹ : ℝ) : ℂ) ^ j)
      rw [zero_div] at h3; exact h3
    simpa using this
  obtain ⟨T, hT⟩ := (hQ.eventually (Metric.ball_mem_nhds F (half_pos hη))).exists
  rw [dist_comm, dist_eq_norm] at hT
  set Qκ : As (κ:ℝ) := P T - ∑ ξ ∈ E, ∑ j ∈ Finset.range κ, q T ξ j • ej (κ:ℝ) δ ξ j
  have hQκ : ∀ t, fs t Qκ = fs t (Q T) := fun t => by
    simp only [Qκ, Q, map_sub, map_sum, map_smul, hPP]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← ej_incl hsκ.le hδ hδ1, incl_fs]
  have hjet : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t Qκ) ξ = 0 := by
    intro ξ hξ j hj
    have hj' : j ≤ mm s := Nat.lt_succ_iff.1 hj
    rw [show (fun t => fs t Qκ) = fun t => fs t (Q T) from funext hQκ, iter_sub hj']
    have hsum : iteratedDeriv j (fun t => fs t (∑ ξ ∈ E, ∑ j ∈ Finset.range κ,
        q T ξ j • ej s δ ξ j)) ξ = Dj j (P' T) ξ := by
      have hlin : ∀ (X : As s), iteratedDeriv j (fun t => fs t X) ξ =
          ({ toFun := fun F : As s => Dj j F ξ
             map_add' := fun F G => Dj_add (le_s hj') F G ξ
             map_smul' := fun c F => Dj_smul j c F ξ } : As s →ₗ[ℂ] ℂ) X := fun X => by
        rw [iter_fs (le_s hj')]; rfl
      rw [hlin, map_sum, Finset.sum_eq_single ξ]
      · rw [map_sum, Finset.sum_eq_single j]
        · rw [map_smul, ← hlin, ej_iter hδ hδ1, if_pos rfl, smul_eq_mul]
          have h1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
          have h2 : ((δ⁻¹ : ℝ) : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (inv_pos.2 hδ).ne')
          exact div_mul_cancel₀ _ (mul_ne_zero h1 h2)
        · intro i _ hij
          rw [map_smul, ← hlin, ej_iter hδ hδ1, if_neg (Ne.symm hij), smul_zero]
        · exact fun h => absurd (Finset.mem_range.2 hj) h
      · intro ζ hζ hne
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, ← hlin, (ej_nearZ hδ hδ1 i (hfar ζ hζ ξ hξ hne)).van (j + 1) j (Nat.lt_succ_self _),
          smul_zero]
      · exact fun h => absurd hξ h
    rw [hsum, iter_fs (le_s hj'), sub_self]
  -- cắt ở tỉ lệ ε
  obtain ⟨C, hC, ε₀, hε₀, hcut⟩ := jet_tail (s := s) (κ := κ) hsκ bp_smooth bp_cpt
  have hlim : Tendsto (fun ε : ℝ => E.card * (C * ε ^ ((κ:ℝ) - s) * ‖Qκ‖)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ε ^ ((κ:ℝ) - s)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 ((κ:ℝ) - s) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using ((h1.const_mul C).mul_const ‖Qκ‖).const_mul (E.card : ℝ)
  obtain ⟨ε, hε1, hε2, hε3⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hη))).and
    (Ioc_mem_nhdsGT (show (0:ℝ) < min ε₀ δ by positivity))).exists
  have hεε : ε ≤ ε₀ := hε3.trans (min_le_left _ _)
  have hεδ : ε ≤ δ := hε3.trans (min_le_right _ _)
  choose! G hG1 hG2 using fun ξ (hξ : ξ ∈ E) => hcut ξ ε hε2 hεε Qκ (hjet ξ hξ)
  refine ⟨Q T - ∑ ξ ∈ E, G ξ, ?_, fun ξ hξ => ?_⟩
  · have h1 : ‖∑ ξ ∈ E, G ξ‖ < η / 2 := by
      refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hG2)) ?_
      rwa [nsmul_eq_mul]
    calc ‖F - (Q T - ∑ ξ ∈ E, G ξ)‖ = ‖(F - Q T) + ∑ ξ ∈ E, G ξ‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add hT h1
      _ = η := add_halves η
  · filter_upwards [Metric.ball_mem_nhds ξ (half_pos hε2)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hpi := Real.pi_gt_three
    rw [map_sub, map_sum, Finset.sum_eq_single ξ]
    · have := hG1 ξ hξ (t - ξ) (by linarith)
      rw [add_sub_cancel] at this
      rw [this, bp_one (by rw [abs_div, abs_of_pos hε2, div_le_iff₀ hε2]; linarith), one_mul, hQκ,
        sub_self]
    · intro ζ hζ hne
      have hf : Far δ ζ t := (hfar ζ hζ ξ hξ hne).near (by linarith)
      obtain ⟨x, hx, k, rfl⟩ := exists_loc ζ t
      have h := hf (-k)
      rw [show ζ + x + 2 * Real.pi * k - ζ + 2 * Real.pi * ((-k : ℤ) : ℝ) = x by push_cast; ring] at h
      rw [fs_period, hG1 ζ hζ x hx, bp_zero, zero_mul]
      rw [abs_div, abs_of_pos hε2, le_div_iff₀ hε2, one_mul]; linarith
    · exact fun h => absurd hξ h

variable (s) in
/-- `ker 𝒥_m`. -/
noncomputable def Kmin (E : Finset ℝ) : Ideal (As s) := Ik E (fun _ => mm s + 1) fun _ _ => le_rfl

/-- [Định lý 6.2] Iđêan nhỏ nhất là bao đóng của tập các hàm triệt tiêu trên một lân cận của `E`. -/
theorem smallest (E : Finset ℝ) (hE : Set.InjOn ze E) :
    (Kmin s E : Set (As s)) = closure {F : As s | ∀ ξ ∈ E, NearZ ξ F} := by
  refine Set.Subset.antisymm (fun F hF => ?_) (closure_minimal (fun F hF ξ hξ => (hF ξ hξ).van _)
    (Ik_closed _ _ _))
  rw [Metric.mem_closure_iff]
  intro η hη
  obtain ⟨G, h1, h2⟩ := approx_nearZ E hE hF hη
  exact ⟨G, h2, by rwa [dist_eq_norm]⟩

theorem Kmin_le {I : Ideal (As s)} (hcl : IsClosed (I : Set (As s))) {E : Finset ℝ}
    (hE : Set.InjOn ze E) (hI : ZeroSet I E) : Kmin s E ≤ I := by
  intro F hF
  have h1 : F ∈ closure {F : As s | ∀ ξ ∈ E, NearZ ξ F} := by
    rw [← smallest E hE]; exact hF
  exact closure_minimal (fun G hG => mem_of_nearZ hI hG) hcl h1

/-! ### Phân loại -/

/-- [Định lý 6.2] Mọi iđêan đóng có tập không điểm `E` là một `I_k`. -/
theorem jet_ideals_aux {I : Ideal (As s)} (hcl : IsClosed (I : Set (As s))) {E : Finset ℝ}
    (hE : Set.InjOn ze E) (hI : ZeroSet I E) :
    ∃ (k : ℝ → ℕ) (hk : ∀ ξ ∈ E, k ξ ≤ mm s + 1), (∀ ξ ∈ E, 1 ≤ k ξ) ∧ I = Ik E k hk := by
  classical
  obtain ⟨δ, hδ, hδ2, hfar⟩ := uniform_far E hE
  have hδ1 : δ ≤ 1 := by linarith
  -- bậc nhỏ nhất
  have hex : ∀ ξ, ∃ k, k = mm s + 1 ∨ (k ≤ mm s ∧ ∃ G ∈ I, iteratedDeriv k (fun t => fs t G) ξ ≠ 0) :=
    fun ξ => ⟨_, Or.inl rfl⟩
  set k : ℝ → ℕ := fun ξ => Nat.find (hex ξ)
  have hkle : ∀ ξ, k ξ ≤ mm s + 1 := fun ξ => Nat.find_min' (hex ξ) (Or.inl rfl)
  have hvan : ∀ ξ, ∀ G ∈ I, Van (k ξ) ξ G := fun ξ G hG j hj => by
    by_contra hne
    exact Nat.find_min (hex ξ) hj (Or.inr ⟨by have := hkle ξ; omega, G, hG, hne⟩)
  have hk1 : ∀ ξ ∈ E, 1 ≤ k ξ := fun ξ hξ => by
    by_contra hc
    have h0 : k ξ = 0 := by omega
    rcases Nat.find_spec (hex ξ) with h | ⟨-, G, hG, hne⟩
    · change k ξ = _ at h; omega
    · change iteratedDeriv (k ξ) _ ξ ≠ 0 at hne
      rw [h0, iteratedDeriv_zero] at hne
      exact hne ((hI ξ).2 ⟨ξ, hξ, rfl⟩ G hG)
  refine ⟨k, fun ξ _ => hkle ξ, hk1, le_antisymm (fun G hG ξ _ => hvan ξ G hG) ?_⟩
  -- quy nạp lùi
  have hstep : ∀ ξ ∈ E, ∀ d j, j + d = mm s + 1 → k ξ ≤ j → ∀ F : As s, Van j ξ F →
      (∀ η ∈ E, η ≠ ξ → Van (mm s + 1) η F) → F ∈ I := by
    intro ξ hξ d
    induction d with
    | zero =>
      intro j hj _ F hF hF'
      refine Kmin_le hcl hE hI fun η hη => ?_
      by_cases h : η = ξ
      · subst h; rw [show mm s + 1 = j by omega]; exact hF
      · exact hF' η hη h
    | succ d ih =>
      intro j hj hkj F hF hF'
      have hjm : j ≤ mm s := by omega
      obtain ⟨-, G, hG, hne⟩ := (Nat.find_spec (hex ξ)).resolve_left (by
        change ¬ k ξ = _; omega)
      change iteratedDeriv (k ξ) _ ξ ≠ 0 at hne
      set b := ej s δ ξ (j - k ξ) * G
      have hbI : b ∈ I := I.mul_mem_left _ hG
      have hbj : ∀ i ≤ j, iteratedDeriv i (fun t => fs t b) ξ = if i = j then
          (j.choose (j - k ξ) : ℂ) * (((j - k ξ).factorial : ℂ) * ((δ⁻¹ : ℝ) : ℂ) ^ (j - k ξ)) *
            iteratedDeriv (k ξ) (fun t => fs t G) ξ else 0 := by
        intro i hi
        rw [iter_mul (by omega)]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, Finset.sum_eq_single (i - k ξ)]
          · rw [ej_iter hδ hδ1, if_pos rfl, Nat.sub_sub_self hkj]
          · intro l _ hl; rw [ej_iter hδ hδ1, if_neg hl]; ring
          · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
        · rw [if_neg hij]
          refine Finset.sum_eq_zero fun l hl => ?_
          rw [ej_iter hδ hδ1]
          by_cases hl' : l = j - k ξ
          · rw [hvan ξ G hG (i - l) (by have := Finset.mem_range.1 hl; omega), mul_zero]
          · rw [if_neg hl']; ring
      have hbn : iteratedDeriv j (fun t => fs t b) ξ ≠ 0 := by
        rw [hbj j le_rfl, if_pos rfl]
        refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)) hne
        · exact_mod_cast (Nat.choose_pos (Nat.sub_le _ _)).ne'
        · exact_mod_cast (Nat.factorial_ne_zero _)
        · exact pow_ne_zero _ (by exact_mod_cast (inv_pos.2 hδ).ne')
      set c := iteratedDeriv j (fun t => fs t F) ξ / iteratedDeriv j (fun t => fs t b) ξ
      have h1 : F - c • b ∈ I := by
        refine ih (j + 1) (by omega) (by omega) _ (fun i hi => ?_) fun η hη hne' => ?_
        · rw [iter_sub (by omega), iter_smul (by omega)]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
          · rw [hF i h, hbj i h.le, if_neg h.ne]; ring
          · subst h; simp only [c]; rw [div_mul_cancel₀ _ hbn, sub_self]
        · refine (hF' η hη hne').sub le_rfl (Van.smul le_rfl c ?_)
          have h2 : NearZ η b := by
            have := (ej_nearZ (s := s) hδ hδ1 (j - k ξ) (hfar ξ hξ η hη hne'.symm)).mul G
            rwa [mul_comm] at this
          exact h2.van _
      have h2 : F = (F - c • b) + c • b := by abel
      rw [h2]
      refine I.add_mem h1 ?_
      rw [Algebra.smul_def]; exact I.mul_mem_left _ hbI
  -- ghép
  intro F hF
  have e : F = (F - ∑ ξ ∈ E, ej s δ ξ 0 * F) + ∑ ξ ∈ E, ej s δ ξ 0 * F := by abel
  rw [e]
  refine I.add_mem (mem_of_nearZ hI fun ξ hξ => ?_) (I.sum_mem fun ξ hξ => ?_)
  · filter_upwards [Metric.ball_mem_nhds ξ (half_pos hδ)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    rw [map_sub, map_sum, Finset.sum_eq_single ξ]
    · rw [map_mul, ej_near hδ hδ1 ξ 0 ht.le, pow_zero, one_mul, sub_self]
    · intro ζ hζ hne
      rw [map_mul, ej_far hδ hδ1 ζ 0 ((hfar ζ hζ ξ hξ hne).near (by linarith)), zero_mul]
    · exact fun h => absurd hξ h
  · refine hstep ξ hξ (mm s + 1 - k ξ) (k ξ) (by have := hkle ξ; omega) le_rfl _
      ((hF ξ hξ).mul (hkle ξ) _) fun η hη hne => ?_
    have := (ej_nearZ (s := s) hδ hδ1 0 (hfar ξ hξ η hη hne.symm)).mul F
    rw [mul_comm] at this
    exact this.van _

/-- [Định lý 6.2] Phân loại. -/
theorem jet_ideals {E : Finset ℝ} (hE : Set.InjOn ze E) (I : Ideal (As s)) :
    (IsClosed (I : Set (As s)) ∧ ZeroSet I E) ↔
      ∃ (k : ℝ → ℕ) (hk : ∀ ξ ∈ E, k ξ ≤ mm s + 1), (∀ ξ ∈ E, 1 ≤ k ξ) ∧ I = Ik E k hk := by
  constructor
  · rintro ⟨h1, h2⟩; exact jet_ideals_aux h1 hE h2
  · rintro ⟨k, hk, hk1, rfl⟩; exact ⟨Ik_closed E k hk, Ik_zeroSet E k hk hk1⟩

theorem Ik_le {E : Finset ℝ} (hE : Set.InjOn ze E) {k k' : ℝ → ℕ} {hk : ∀ ξ ∈ E, k ξ ≤ mm s + 1}
    {hk' : ∀ ξ ∈ E, k' ξ ≤ mm s + 1} (h : Ik (s := s) E k hk ≤ Ik E k' hk') : ∀ ξ ∈ E, k' ξ ≤ k ξ := by
  obtain ⟨δ, hδ, hδ2, hfar⟩ := uniform_far E hE
  have hδ1 : δ ≤ 1 := by linarith
  intro ξ hξ
  by_contra hc
  push Not at hc
  have h1 : ej s δ ξ (k ξ) ∈ Ik (s := s) E k hk := fun η hη => by
    by_cases hne : ξ = η
    · subst hne; intro j hj; rw [ej_iter hδ hδ1, if_neg hj.ne]
    · exact (ej_nearZ hδ hδ1 _ (hfar ξ hξ η hη hne)).van _
  have h2 := h h1 ξ hξ (k ξ) hc
  rw [ej_iter hδ hδ1, if_pos rfl] at h2
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
    (pow_ne_zero _ (by exact_mod_cast (inv_pos.2 hδ).ne')) h2

/-- [Định lý 6.2] Các `I_k` khác nhau khi `k` khác nhau trên `E`. -/
theorem Ik_inj {E : Finset ℝ} (hE : Set.InjOn ze E) {k k' : ℝ → ℕ} {hk : ∀ ξ ∈ E, k ξ ≤ mm s + 1}
    {hk' : ∀ ξ ∈ E, k' ξ ≤ mm s + 1} : Ik (s := s) E k hk = Ik E k' hk' ↔ ∀ ξ ∈ E, k ξ = k' ξ := by
  constructor
  · intro h ξ hξ
    exact le_antisymm (Ik_le hE h.ge ξ hξ) (Ik_le hE h.le ξ hξ)
  · intro h
    ext F
    exact forall₂_congr fun ξ hξ => by rw [h ξ hξ]

/-- [Định lý 6.2] Có đúng `(m+1)^{|E|}` iđêan đóng có tập không điểm `E`. -/
theorem ideals_ncard {E : Finset ℝ} (hE : Set.InjOn ze E) :
    {I : Ideal (As s) | IsClosed (I : Set (As s)) ∧ ZeroSet I E}.ncard = (mm s + 1) ^ E.card := by
  classical
  let κ : (E → Fin (mm s + 1)) → ℝ → ℕ := fun a ξ => if h : ξ ∈ E then (a ⟨ξ, h⟩ : ℕ) + 1 else 0
  have hκ : ∀ a, ∀ ξ ∈ E, κ a ξ ≤ mm s + 1 := fun a ξ hξ => by
    simp only [κ, dif_pos hξ]; have := (a ⟨ξ, hξ⟩).2; omega
  let f : (E → Fin (mm s + 1)) → Ideal (As s) := fun a => Ik E (κ a) (hκ a)
  have hf : Function.Injective f := fun a b h => by
    funext ⟨ξ, hξ⟩
    have := (Ik_inj hE).1 h ξ hξ
    simp only [κ, dif_pos hξ] at this
    exact Fin.ext (by omega)
  have e : {I : Ideal (As s) | IsClosed (I : Set (As s)) ∧ ZeroSet I E} = Set.range f := by
    ext I
    rw [Set.mem_setOf_eq, jet_ideals hE]
    constructor
    · rintro ⟨k, hk, hk1, rfl⟩
      refine ⟨fun ξ => ⟨k ξ - 1, by have := hk ξ ξ.2; have := hk1 ξ ξ.2; omega⟩, ?_⟩
      refine (Ik_inj hE).2 fun ξ hξ => ?_
      simp only [κ, dif_pos hξ]; have := hk1 ξ hξ; omega
    · rintro ⟨a, rfl⟩
      exact ⟨κ a, hκ a, fun ξ hξ => by simp only [κ, dif_pos hξ]; omega, rfl⟩
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]
  simp

/-- [Định lý 6.2] Đối chiều của `I_k` bằng `Σ_{ξ∈E} k_ξ`. -/
theorem Ik_codim {E : Finset ℝ} (hE : Set.InjOn ze E) (k : ℝ → ℕ) (hk : ∀ ξ ∈ E, k ξ ≤ mm s + 1) :
    Module.finrank ℂ (As s ⧸ (Ik (s := s) E k hk).restrictScalars ℂ) = ∑ ξ ∈ E, k ξ := by
  classical
  obtain ⟨δ, hδ, hδ2, hfar⟩ := uniform_far E hE
  have hδ1 : δ ≤ 1 := by linarith
  have hle : ∀ p : (ξ : E) × Fin (k ξ), (p.2 : ℕ) ≤ mm s := fun p => by
    have := hk p.1 p.1.2; have := p.2.2; omega
  let Φ : As s →ₗ[ℂ] ((ξ : E) × Fin (k ξ)) → ℂ := LinearMap.pi fun p =>
    { toFun := fun F => Dj p.2 F p.1
      map_add' := fun F G => Dj_add (le_s (hle p)) F G p.1
      map_smul' := fun c F => Dj_smul p.2 c F p.1 }
  have hΦ : ∀ F p, Φ F p = iteratedDeriv p.2 (fun t => fs t F) p.1 := fun F p => by
    rw [iter_fs (le_s (hle p))]; rfl
  have hker : LinearMap.ker Φ = (Ik (s := s) E k hk).restrictScalars ℂ := by
    ext F
    rw [LinearMap.mem_ker]
    constructor
    · intro h ξ hξ j hj
      rw [← hΦ F ⟨⟨ξ, hξ⟩, ⟨j, hj⟩⟩, h]; rfl
    · intro h; funext p
      rw [hΦ]; exact h p.1 p.1.2 p.2 p.2.2
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨∑ p, (y p / (((p.2 : ℕ).factorial : ℂ) * ((δ⁻¹ : ℝ) : ℂ) ^ (p.2 : ℕ))) • ej s δ p.1 p.2, ?_⟩
    funext q
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q]
    · rw [map_smul, Pi.smul_apply, hΦ, ej_iter hδ hδ1, if_pos rfl, smul_eq_mul]
      exact div_mul_cancel₀ _ (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
        (pow_ne_zero _ (by exact_mod_cast (inv_pos.2 hδ).ne')))
    · intro p _ hp
      rw [map_smul, Pi.smul_apply, hΦ]
      by_cases h : (p.1 : ℝ) = q.1
      · have h1 : p.1 = q.1 := Subtype.ext h
        have h4 : ∀ (a b : ℕ) (x y : ℝ), x = y → a ≠ b →
            iteratedDeriv a (fun t => fs t (ej s δ x b)) y = 0 := by
          rintro a b x _ rfl hab; rw [ej_iter hδ hδ1, if_neg hab]
        rw [h4 _ _ _ _ h, smul_zero]
        intro h2; apply hp
        obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
        simp only at h1 h2; subst h1; congr 1; exact Fin.ext h2.symm
      · rw [(ej_nearZ hδ hδ1 _ (hfar p.1 p.1.2 q.1 q.1.2 h)).van _ _ (Nat.lt_succ_self _), smul_zero]
    · exact fun h => absurd (Finset.mem_univ q) h
  rw [← hker, (Φ.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_pi]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort E k

/-- [Định lý 6.2] `E` là tập tổng hợp phổ khi và chỉ khi `s < 1`. -/
theorem synthesis {E : Finset ℝ} (hE : Set.InjOn ze E) (hne : E.Nonempty) :
    (closure {F : As s | ∀ ξ ∈ E, NearZ ξ F} = {F : As s | ∀ ξ ∈ E, fs ξ F = 0}) ↔ s < 1 := by
  have h1 : {F : As s | ∀ ξ ∈ E, fs ξ F = 0} =
      (Ik (s := s) E (fun _ => 1) (fun _ _ => by omega) : Set (As s)) := by
    ext F
    refine forall₂_congr fun ξ _ => ⟨fun h j hj => ?_, fun h => ?_⟩
    · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      rw [iteratedDeriv_zero]; exact h
    · have := h 0 Nat.one_pos; rw [iteratedDeriv_zero] at this; exact this
  rw [h1, ← smallest E hE, SetLike.coe_set_eq]
  show Ik E _ _ = Ik E _ _ ↔ _
  rw [Ik_inj hE]
  obtain ⟨ξ, hξ⟩ := hne
  have h2 : (∀ ζ ∈ E, mm s + 1 = 1) ↔ mm s = 0 := ⟨fun h => by have := h ξ hξ; omega,
    fun h _ _ => by omega⟩
  rw [h2, mm, Nat.floor_eq_zero]

theorem Jsymm_eq (u : As s) : J.symm u = R (J u) := by
  rw [J_eq, map_add, map_smul, map_smul, R_R]
  show β • u + α • R u = _
  abel

theorem Jsymm_add (u v : As s) : J.symm (u + v) = J.symm u + J.symm v := map_add _ _ _

theorem Jsymm_hs (u v : As s) : J.symm (S5Spec.hs u v) = J.symm u * J.symm v := by
  rw [Jsymm_eq, Jsymm_eq, Jsymm_eq, J_hs, S5Spec.R_mul]

/-- [Định lý 6.2] `H` là đẳng cấu vành từ đại số Hartley `(ℓ¹_{w_s}, ⋆)` lên `A_s`: các iđêan của
đại số Hartley là các nghịch ảnh `H⁻¹I` của các iđêan `I` của `A_s`. -/
theorem hartley_ideals : ∃ e : H (ws s) ≃+* As s,
    (∀ (u : H (ws s)) (t : ℝ), fs t (e u) = ∑' n : ℤ, (show As s from u) n * ccas (n * t)) ∧
    ∀ I' : Ideal (H (ws s)), ∃ I : Ideal (As s), I' = I.comap (e : H (ws s) →+* As s) := by
  let e : H (ws s) ≃+* As s :=
    { toEquiv := (J (w := ws s)).symm.toEquiv
      map_mul' := fun u v =>
        (congrArg (fun x : As s => J.symm x) (H_ops u v).1).trans (Jsymm_hs (s := s) u v)
      map_add' := fun u v =>
        (congrArg (fun x : As s => J.symm x) (H_ops u v).2.1).trans
          (Jsymm_add (s := s) u v) }
  refine ⟨e, fun u t => cas_fs u t, fun I' => ⟨I'.comap (e.symm : As s →+* H (ws s)), ?_⟩⟩
  ext u
  rw [Ideal.mem_comap, Ideal.mem_comap]
  simp

end AS

#print axioms AS.jet_ideals
#print axioms AS.ideals_ncard
#print axioms AS.Ik_codim
#print axioms AS.smallest
#print axioms AS.synthesis
#print axioms AS.hartley_ideals
