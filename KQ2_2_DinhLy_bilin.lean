import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Module

/-!
# Định lý bilin (Mục 2): chuẩn song tuyến tính `C_w`, `‖R‖`, `‖J^{±1}‖`

Trên các dãy có giá hữu hạn `ℤ →₀ ℂ` với chuẩn `‖u‖_{1,w} = Σ |u(n)| w(n)`:
* (bil) `C_w = max{1, sup_{x,y≠0} D(x,y)/(2d(x)d(y))}` (và `C_w = +∞` khi sup vô hạn),
  `‖R‖ = ρ_w`, `‖J^{±1}‖ = (1+ρ_w)/√2`;
* (bounds) cận dưới và cận trên `C_w ≤ (1+3ρ_w)/2`;
* `⋆` bị chặn khi và chỉ khi `ρ_w < ∞`;
* các trọng đạt `C_w = (1+3ρ)/2` và `C_w = 1` với `ρ_w = ρ` cho trước; `C_1 = 2`.
Ở đây "chuẩn" = hằng số nhỏ nhất (`IsLeast`) của bất đẳng thức tương ứng.
-/

open Complex

namespace S2S3a.Bilin

noncomputable abbrev α : ℂ := (1 + I) / 2
noncomputable abbrev β : ℂ := (1 - I) / 2

abbrev L := AddMonoidAlgebra ℂ ℤ

/-- `e_n`. -/
noncomputable def e (n : ℤ) : L := AddMonoidAlgebra.single n 1

/-- Phản xạ `Ru(n) = u(-n)`. -/
noncomputable def refl : L →ₐ[ℂ] L :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (negAddMonoidHom : ℤ →+ ℤ)

theorem refl_single (n : ℤ) (c : ℂ) :
    refl (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single (-n) c := by
  rw [refl, AddMonoidAlgebra.mapDomainAlgHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

theorem refl_refl (x : L) : refl (refl x) = x := by
  induction x using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add a b f _ _ ih => rw [map_add, map_add, refl_single, refl_single, neg_neg, ih]

/-- Chuẩn có trọng `‖u‖_{1,w} = Σ |u(n)| w(n)`. -/
noncomputable def wn (w : ℤ → ℝ) (u : L) : ℝ := ∑ n ∈ u.coeff.support, ‖u.coeff n‖ * w n

theorem wn_eq_of_subset (w : ℤ → ℝ) (u : L) {s : Finset ℤ} (hs : u.coeff.support ⊆ s) :
    wn w u = ∑ n ∈ s, ‖u.coeff n‖ * w n := by
  unfold wn
  apply Finset.sum_subset hs
  intro n _ hn
  rw [Finsupp.notMem_support_iff.1 hn]; simp

theorem wn_nonneg {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (u : L) : 0 ≤ wn w u :=
  Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (hw n)

theorem wn_zero (w : ℤ → ℝ) : wn w 0 = 0 := by simp [wn]

theorem wn_add_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (u v : L) :
    wn w (u + v) ≤ wn w u + wn w v := by
  classical
  have h1 : u.coeff.support ⊆ u.coeff.support ∪ v.coeff.support := Finset.subset_union_left
  have h2 : v.coeff.support ⊆ u.coeff.support ∪ v.coeff.support := Finset.subset_union_right
  have h3 : (u + v).coeff.support ⊆ u.coeff.support ∪ v.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [wn_eq_of_subset w _ h1, wn_eq_of_subset w _ h2, wn_eq_of_subset w _ h3,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw n)

theorem wn_smul (w : ℤ → ℝ) (c : ℂ) (u : L) : wn w (c • u) = ‖c‖ * wn w u := by
  have h : (c • u).coeff.support ⊆ u.coeff.support := by
    rw [AddMonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
  rw [wn_eq_of_subset w _ h, wn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]; ring

theorem wn_single (w : ℤ → ℝ) (n : ℤ) (c : ℂ) :
    wn w (AddMonoidAlgebra.single n c) = ‖c‖ * w n := by
  have h : (AddMonoidAlgebra.single n c).coeff.support ⊆ {n} := by
    rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.support_single_subset
  rw [wn_eq_of_subset w _ h, Finset.sum_singleton, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]

theorem wn_e (w : ℤ → ℝ) (n : ℤ) : wn w (e n) = w n := by
  rw [e, wn_single]; simp

theorem wn_single_add (w : ℤ → ℝ) (m : ℤ) (r : ℂ) (x : L) (hm : m ∉ x.coeff.support) :
    wn w (AddMonoidAlgebra.single m r + x) = ‖r‖ * w m + wn w x := by
  classical
  have h : (AddMonoidAlgebra.single m r + x).coeff.support ⊆ insert m x.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single]
    refine Finsupp.support_add.trans ?_
    exact Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
      (Finset.subset_insert _ _)
  rw [wn_eq_of_subset w _ h, Finset.sum_insert hm]
  have hx : x.coeff m = 0 := Finsupp.notMem_support_iff.1 hm
  congr 1
  · rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_eq_same, hx, add_zero]
  · unfold wn
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnm : m ≠ n := fun h => hm (h ▸ hn)
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply, if_neg hnm, zero_add]

theorem single_eq_smul_e (m : ℤ) (r : ℂ) : AddMonoidAlgebra.single m r = r • e m := by
  rw [e, AddMonoidAlgebra.smul_single', mul_one]

/-- Toán tử tuyến tính bị chặn khi và chỉ khi bị chặn trên các nguyên tử:
`‖T e_n‖ ≤ M w(n)` với mọi `n` kéo theo `‖Tu‖ ≤ M ‖u‖`. -/
theorem lin_bound {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (T : L → L)
    (hadd : ∀ u v, T (u + v) = T u + T v) (hsmul : ∀ (c : ℂ) u, T (c • u) = c • T u)
    (M : ℝ) (hT : ∀ n, wn w (T (e n)) ≤ M * w n) (u : L) : wn w (T u) ≤ M * wn w u := by
  induction u using AddMonoidAlgebra.induction with
  | zero =>
    have : T 0 = 0 := by simpa using hsmul 0 0
    rw [this, wn_zero]; simp
  | single_add m r x hm _ ih =>
    rw [hadd, wn_single_add w m r x hm, single_eq_smul_e, hsmul]
    calc wn w (r • T (e m) + T x) ≤ wn w (r • T (e m)) + wn w (T x) := wn_add_le hw _ _
      _ = ‖r‖ * wn w (T (e m)) + wn w (T x) := by rw [wn_smul]
      _ ≤ ‖r‖ * (M * w m) + M * wn w x := by gcongr; exact hT m
      _ = M * (‖r‖ * w m + wn w x) := by ring

/-! ### Tích `⋆` trên `ℤ →₀ ℂ` -/

/-- `u ⋆ v = ½(u*v + Ru*v + u*Rv − Ru*Rv)`. -/
noncomputable def hp (u v : L) : L :=
  (1 / 2 : ℂ) • (u * v + refl u * v + u * refl v - refl u * refl v)

theorem hp_add_left (u u' v : L) : hp (u + u') v = hp u v + hp u' v := by
  simp only [hp, map_add, add_mul, mul_add]; rw [← smul_add]; congr 1; ring

theorem hp_add_right (u v v' : L) : hp u (v + v') = hp u v + hp u v' := by
  simp only [hp, map_add, add_mul, mul_add]; rw [← smul_add]; congr 1; ring

theorem hp_smul_left (c : ℂ) (u v : L) : hp (c • u) v = c • hp u v := by
  simp only [hp, map_smul, smul_mul_assoc]; module

theorem hp_smul_right (c : ℂ) (u v : L) : hp u (c • v) = c • hp u v := by
  simp only [hp, map_smul, mul_smul_comm, smul_mul_assoc]; module

theorem e_zero : e 0 = 1 := rfl

theorem hp_one_left (v : L) : hp 1 v = v := by
  simp only [hp, map_one, one_mul]; module

theorem hp_one_right (v : L) : hp v 1 = v := by
  simp only [hp, map_one, mul_one]; module

/-- (two): `2 e_x ⋆ e_y = e_{x+y} + e_{x−y} + e_{y−x} − e_{−x−y}`. -/
theorem hp_e_e (x y : ℤ) :
    hp (e x) (e y) = (1 / 2 : ℂ) • (e (x + y) + e (x - y) + e (y - x) - e (-x - y)) := by
  simp only [hp, e, refl_single, AddMonoidAlgebra.single_mul_single, mul_one]
  rw [show -x + y = y - x by ring, show x + -y = x - y by ring, show -x + -y = -x - y by ring]
  congr 1; abel

/-- `‖u ⋆ v‖ ≤ M ‖u‖‖v‖` với mọi `u, v` khi và chỉ khi đúng trên các nguyên tử. -/
theorem bilin_of_atoms {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (M : ℝ)
    (h : ∀ x y, wn w (hp (e x) (e y)) ≤ M * w x * w y) (u v : L) :
    wn w (hp u v) ≤ M * wn w u * wn w v := by
  have h1 : ∀ x, wn w (hp (e x) v) ≤ M * w x * wn w v := by
    intro x
    exact lin_bound hw (fun v => hp (e x) v) (hp_add_right _) (fun c v => hp_smul_right c _ v)
      (M * w x) (h x) v
  have := lin_bound hw (fun u => hp u v) (fun a b => hp_add_left a b v)
    (fun c u => hp_smul_left c u v) (M * wn w v)
    (fun x => by have := h1 x; linarith [show M * w x * wn w v = M * wn w v * w x by ring]) u
  linarith [show M * wn w v * wn w u = M * wn w u * wn w v by ring]

/-! ### Các đại lượng `d`, `D` -/

/-- `d(n) = min(w(n), w(-n))`. -/
noncomputable def d (w : ℤ → ℝ) (n : ℤ) : ℝ := min (w n) (w (-n))

/-- `D(x,y) = Σ_{σ,τ=±1} w(σx+τy)`. -/
def D (w : ℤ → ℝ) (x y : ℤ) : ℝ := w (x + y) + w (x - y) + w (y - x) + w (-x - y)

theorem D_neg_left (w : ℤ → ℝ) (x y : ℤ) : D w (-x) y = D w x y := by
  unfold D
  rw [show -x + y = y - x by ring, show -x - y = -x - y by ring, show y - -x = x + y by ring,
    show - -x - y = x - y by ring]; ring

theorem D_neg_right (w : ℤ → ℝ) (x y : ℤ) : D w x (-y) = D w x y := by
  unfold D
  rw [show x + -y = x - y by ring, show x - -y = x + y by ring, show -y - x = -x - y by ring,
    show -x - -y = y - x by ring]; ring

theorem D_comm (w : ℤ → ℝ) (x y : ℤ) : D w x y = D w y x := by
  unfold D; rw [add_comm x y, show -x - y = -y - x by ring]; ring

theorem d_neg (w : ℤ → ℝ) (n : ℤ) : d w (-n) = d w n := by
  unfold d; rw [neg_neg, min_comm]

theorem d_le (w : ℤ → ℝ) (n : ℤ) : d w n ≤ w n := min_le_left _ _

theorem d_le' (w : ℤ → ℝ) (n : ℤ) : d w n ≤ w (-n) := min_le_right _ _

theorem exists_sign (w : ℤ → ℝ) (n : ℤ) : ∃ n', (n' = n ∨ n' = -n) ∧ w n' = d w n := by
  by_cases h : w n ≤ w (-n)
  · exact ⟨n, Or.inl rfl, (min_eq_left h).symm⟩
  · exact ⟨-n, Or.inr rfl, (min_eq_right (le_of_lt (not_le.1 h))).symm⟩

theorem D_sign (w : ℤ → ℝ) (x y x' y' : ℤ) (hx : x' = x ∨ x' = -x) (hy : y' = y ∨ y' = -y) :
    D w x' y' = D w x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp only [D_neg_left, D_neg_right]

/-! ### Chuẩn chính xác của tích hai nguyên tử -/

theorem notMem_supp_single {a m : ℤ} {r : ℂ} (h : a ≠ m) :
    a ∉ (AddMonoidAlgebra.single m r).coeff.support := by
  rw [AddMonoidAlgebra.coeff_single]
  intro ha
  exact h (Finset.mem_singleton.1 (Finsupp.support_single_subset ha))

theorem notMem_supp_single_add {a m : ℤ} {r : ℂ} {x : L} (h1 : a ≠ m)
    (h2 : a ∉ x.coeff.support) : a ∉ (AddMonoidAlgebra.single m r + x).coeff.support := by
  intro ha
  rw [AddMonoidAlgebra.coeff_add] at ha
  rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
  · exact notMem_supp_single h1 h
  · exact h2 h

theorem wn_neg (w : ℤ → ℝ) (u : L) : wn w (-u) = wn w u := by
  rw [show -u = (-1 : ℂ) • u by simp, wn_smul]; simp

theorem wn_sub_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (u v : L) :
    wn w (u - v) ≤ wn w u + wn w v := by
  rw [sub_eq_add_neg]; exact (wn_add_le hw _ _).trans (by rw [wn_neg])

/-- Cận trên `‖e_x ⋆ e_y‖ ≤ D(x,y)/2`. -/
theorem wn_hp_e_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (x y : ℤ) :
    wn w (hp (e x) (e y)) ≤ D w x y / 2 := by
  rw [hp_e_e, wn_smul]
  have h1 := wn_sub_le hw (e (x + y) + e (x - y) + e (y - x)) (e (-x - y))
  have h2 := wn_add_le hw (e (x + y) + e (x - y)) (e (y - x))
  have h3 := wn_add_le hw (e (x + y)) (e (x - y))
  simp only [wn_e] at h1 h2 h3
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hn]; unfold D; linarith

/-- Đẳng thức `‖e_x ⋆ e_y‖ = D(x,y)/2` khi `x, y, x + y ≠ 0`. -/
theorem wn_hp_e_eq (w : ℤ → ℝ) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    wn w (hp (e x) (e y)) = D w x y / 2 := by
  by_cases hxy' : x = y
  · subst hxy'
    have e1 : hp (e x) (e x) = AddMonoidAlgebra.single (x + x) (1 / 2 : ℂ) +
        (AddMonoidAlgebra.single 0 (1 : ℂ) + AddMonoidAlgebra.single (-x - x) (-1 / 2 : ℂ)) := by
      rw [hp_e_e, sub_self]
      simp only [e, smul_sub, smul_add, AddMonoidAlgebra.smul_single', mul_one]
      rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, AddMonoidAlgebra.single_neg,
        show (1 : ℂ) = 1 / 2 + 1 / 2 by norm_num, AddMonoidAlgebra.single_add]
      norm_num; abel
    rw [e1, wn_single_add, wn_single_add, wn_single]
    · unfold D; rw [sub_self]; simp; ring
    · exact notMem_supp_single (by omega)
    · exact notMem_supp_single_add (by omega) (notMem_supp_single (by omega))
  · have e1 : hp (e x) (e y) = AddMonoidAlgebra.single (x + y) (1 / 2 : ℂ) +
        (AddMonoidAlgebra.single (x - y) (1 / 2 : ℂ) + (AddMonoidAlgebra.single (y - x) (1 / 2 : ℂ)
          + AddMonoidAlgebra.single (-x - y) (-1 / 2 : ℂ))) := by
      rw [hp_e_e]
      simp only [e, smul_sub, smul_add, AddMonoidAlgebra.smul_single', mul_one]
      rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, AddMonoidAlgebra.single_neg]
      abel
    rw [e1, wn_single_add, wn_single_add, wn_single_add, wn_single]
    · unfold D; simp; ring
    · exact notMem_supp_single (by omega)
    · exact notMem_supp_single_add (by omega) (notMem_supp_single (by omega))
    · exact notMem_supp_single_add (by omega)
        (notMem_supp_single_add (by omega) (notMem_supp_single (by omega)))

/-! ### Định lý bilin -/

/-- Tập các tỉ số `D(x,y)/(2d(x)d(y))`, `x,y ≠ 0`. -/
def ratioSet (w : ℤ → ℝ) : Set ℝ :=
  {r | ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ r = D w x y / (2 * d w x * d w y)}

/-- Tập các hằng số `M` với `‖u ⋆ v‖_{1,w} ≤ M ‖u‖_{1,w} ‖v‖_{1,w}` trên dãy có giá hữu hạn;
`C_w` là phần tử nhỏ nhất (bằng `+∞` khi tập rỗng). -/
def bilinBounds (w : ℤ → ℝ) : Set ℝ :=
  {M | ∀ u v : L, wn w (hp u v) ≤ M * wn w u * wn w v}

/-- Tập các hằng số của toán tử tuyến tính `T`. -/
def opBounds (w : ℤ → ℝ) (T : L → L) : Set ℝ := {M | ∀ u, wn w (T u) ≤ M * wn w u}

theorem d_pos {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (n : ℤ) : 0 < d w n :=
  lt_of_lt_of_le one_pos (le_min (hw n) (hw (-n)))

/-- Với mọi `M ∈ bilinBounds`, mọi tỉ số `D/(2dd)` không vượt quá `M`, và `1 ≤ M`. -/
theorem ratio_le_of_mem {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) {M : ℝ}
    (hM : M ∈ bilinBounds w) : 1 ≤ M ∧ ∀ r ∈ ratioSet w, r ≤ M := by
  refine ⟨?_, ?_⟩
  · have := hM (e 0) (e 0)
    rw [e_zero, hp_one_left, ← e_zero, wn_e, hw0] at this; linarith
  · rintro r ⟨x, y, hx, hy, rfl⟩
    obtain ⟨x', hx', wx⟩ := exists_sign w x
    obtain ⟨y', hy', wy⟩ := exists_sign w y
    have hx0 : x' ≠ 0 := by rcases hx' with rfl | rfl <;> omega
    have hy0 : y' ≠ 0 := by rcases hy' with rfl | rfl <;> omega
    have hdx := d_pos hw x
    have hdy := d_pos hw y
    rw [div_le_iff₀ (by positivity)]
    by_cases hs : x' + y' = 0
    · -- `|x| = |y|`: lấy `y'' = x'`
      have hyx : y' = -x' := by omega
      have hy'' : x' = y ∨ x' = -y := by
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> omega
      have hdxy : d w y = d w x := by
        rcases hy'' with h | h
        · rw [← h]; rcases hx' with rfl | rfl
          · rfl
          · rw [d_neg]
        · rw [show y = -x' by omega]; rcases hx' with rfl | rfl
          · rw [d_neg]
          · rw [neg_neg]
      have h1 := wn_hp_e_eq w x' x' hx0 hx0 (by omega)
      have h2 := hM (e x') (e x')
      rw [h1, wn_e, D_sign w x y x' x' hx' hy''] at h2
      rw [wx] at h2
      rw [hdxy]
      nlinarith
    · have h1 := wn_hp_e_eq w x' y' hx0 hy0 hs
      have h2 := hM (e x') (e y')
      rw [h1, wn_e, wn_e, D_sign w x y x' y' hx' hy', wx, wy] at h2
      nlinarith

/-- Nếu `1 ≤ M` và mọi tỉ số `D/(2dd) ≤ M` thì `M` là một hằng số song tuyến tính. -/
theorem mem_bilinBounds_of {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) {M : ℝ}
    (hM1 : 1 ≤ M) (hr : ∀ r ∈ ratioSet w, r ≤ M) : M ∈ bilinBounds w := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  intro u v
  apply bilin_of_atoms hw' _ _ u v
  intro x y
  by_cases hx : x = 0
  · subst hx; rw [e_zero, hp_one_left, wn_e, hw0]
    nlinarith [hw' y]
  by_cases hy : y = 0
  · subst hy; rw [e_zero, hp_one_right, wn_e, hw0]
    nlinarith [hw' x]
  have h0 : D w x y / (2 * d w x * d w y) ≤ M := hr _ ⟨x, y, hx, hy, rfl⟩
  have hdx := d_pos hw x
  have hdy := d_pos hw y
  have h1 := wn_hp_e_le hw' x y
  rw [div_le_iff₀ (by positivity)] at h0
  have hdd : d w x * d w y ≤ w x * w y :=
    mul_le_mul (d_le w x) (d_le w y) hdy.le (hw' x)
  have : M * (d w x * d w y) ≤ M * (w x * w y) := mul_le_mul_of_nonneg_left hdd (by linarith)
  nlinarith

/-- [Định lý bilin] Công thức (bil): nếu `S = sup_{x,y≠0} D(x,y)/(2d(x)d(y))` hữu hạn thì
`C_w = max(1, S)`, tức là `max(1,S)` là hằng số nhỏ nhất của bất đẳng thức song tuyến tính
`‖u ⋆ v‖_{1,w} ≤ C ‖u‖_{1,w}‖v‖_{1,w}` trên các dãy có giá hữu hạn. -/
theorem bilin_formula {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) {S : ℝ}
    (hS : IsLUB (ratioSet w) S) : IsLeast (bilinBounds w) (max 1 S) := by
  refine ⟨mem_bilinBounds_of hw hw0 (le_max_left 1 S)
    (fun r hr => (hS.1 hr).trans (le_max_right 1 S)), ?_⟩
  intro M hM
  obtain ⟨h1, h2⟩ := ratio_le_of_mem hw hw0 hM
  exact max_le h1 (hS.2 h2)

/-- [Định lý bilin] Khi tập tỉ số không bị chặn trên, `C_w = +∞`: không có hằng số nào. -/
theorem bilin_unbounded {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (h : ¬ BddAbove (ratioSet w)) : bilinBounds w = ∅ := by
  ext M; simp only [Set.mem_empty_iff_false, iff_false]
  intro hM
  exact h ⟨M, (ratio_le_of_mem hw hw0 hM).2⟩

/-! ### `‖R‖ = ρ_w`, `‖J^{±1}‖ = (1+ρ_w)/√2` -/

/-- Tập các tỉ số `w(-n)/w(n)`; `ρ_w` là cận trên đúng. -/
def rhoSet (w : ℤ → ℝ) : Set ℝ := Set.range fun n : ℤ => w (-n) / w n

theorem le_rho_mul {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) {ρ : ℝ} (hρ : IsLUB (rhoSet w) ρ) (n : ℤ) :
    w (-n) ≤ ρ * w n := by
  have h := hρ.1 ⟨n, rfl⟩
  have hp : 0 < w n := lt_of_lt_of_le one_pos (hw n)
  rw [div_le_iff₀ hp] at h; exact h

theorem one_le_rho {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) {ρ : ℝ} (hρ : IsLUB (rhoSet w) ρ) :
    1 ≤ ρ := by
  have h := hρ.1 ⟨0, rfl⟩
  have hp : 0 < w 0 := lt_of_lt_of_le one_pos (hw 0)
  simp only [neg_zero, div_self hp.ne'] at h; exact h

/-- [Định lý bilin] `‖R‖ = ρ_w`. -/
theorem norm_refl {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) {ρ : ℝ} (hρ : IsLUB (rhoSet w) ρ) :
    IsLeast (opBounds w refl) ρ := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  refine ⟨fun u => lin_bound hw' refl (map_add refl) (fun c u => map_smul refl c u) ρ
    (fun n => by rw [e, refl_single, wn_single]; simpa using le_rho_mul hw hρ n) u, ?_⟩
  intro M hM
  apply hρ.2
  rintro _ ⟨n, rfl⟩
  have h := hM (e n)
  rw [e, refl_single, wn_single, wn_single] at h
  have hp : 0 < w n := lt_of_lt_of_le one_pos (hw n)
  simp only [norm_one, one_mul] at h
  rw [div_le_iff₀ hp]; exact h

theorem norm_alpha : ‖α‖ = 1 / Real.sqrt 2 := by
  have h : ‖α‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm]; simp [normSq_apply]; norm_num
  have h0 : 0 ≤ ‖α‖ := norm_nonneg _
  rw [show (1:ℝ) / Real.sqrt 2 = Real.sqrt (1/2) by
    rw [Real.sqrt_div' 1 (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_one]]
  rw [← h, Real.sqrt_sq h0]

theorem norm_beta : ‖β‖ = 1 / Real.sqrt 2 := by
  have h : ‖β‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm]; simp [normSq_apply]; norm_num
  have h0 : 0 ≤ ‖β‖ := norm_nonneg _
  rw [show (1:ℝ) / Real.sqrt 2 = Real.sqrt (1/2) by
    rw [Real.sqrt_div' 1 (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_one]]
  rw [← h, Real.sqrt_sq h0]

/-- Chuẩn của `aI + bR` với `‖a‖ = ‖b‖ = 1/√2` bằng `(1+ρ_w)/√2`. -/
theorem norm_comb {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) {ρ : ℝ} (hρ : IsLUB (rhoSet w) ρ)
    (a b : ℂ) (ha : ‖a‖ = 1 / Real.sqrt 2) (hb : ‖b‖ = 1 / Real.sqrt 2) :
    IsLeast (opBounds w (fun u => a • u + b • refl u)) ((1 + ρ) / Real.sqrt 2) := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  have hs : 0 < Real.sqrt 2 := by positivity
  refine ⟨fun u => ?_, ?_⟩
  · refine lin_bound hw' (fun u => a • u + b • refl u) (fun x y => by
      simp only [map_add, smul_add]; abel)
      (fun c x => by simp only [map_smul, smul_add, smul_comm a c, smul_comm b c]) _
      (fun n => ?_) u
    calc wn w (a • e n + b • refl (e n)) ≤ wn w (a • e n) + wn w (b • refl (e n)) :=
          wn_add_le hw' _ _
      _ = (1 / Real.sqrt 2) * w n + (1 / Real.sqrt 2) * w (-n) := by
          rw [wn_smul, wn_smul, ha, hb, wn_e, e, refl_single, wn_single, norm_one, one_mul]
      _ ≤ (1 / Real.sqrt 2) * w n + (1 / Real.sqrt 2) * (ρ * w n) := by
          gcongr; exact le_rho_mul hw hρ n
      _ = (1 + ρ) / Real.sqrt 2 * w n := by ring
  · intro M hM
    -- với `n ≠ 0`: `(w n + w(-n))/√2 ≤ M w n`
    have key : ∀ n : ℤ, n ≠ 0 → w (-n) / w n ≤ Real.sqrt 2 * M - 1 := by
      intro n hn
      have h := hM (e n)
      have hJ : a • e n + b • refl (e n) =
          AddMonoidAlgebra.single n a + AddMonoidAlgebra.single (-n) b := by
        simp only [e, refl_single, AddMonoidAlgebra.smul_single', mul_one]
      simp only at h
      rw [hJ, wn_single_add _ _ _ _ (notMem_supp_single (by omega)), wn_single, wn_e, ha, hb] at h
      have hp : 0 < w n := lt_of_lt_of_le one_pos (hw n)
      rw [div_le_iff₀ hp]
      have h2 : w n + w (-n) ≤ Real.sqrt 2 * M * w n := by
        have := mul_le_mul_of_nonneg_left h hs.le
        have e2 : Real.sqrt 2 * (1 / Real.sqrt 2 * w n + 1 / Real.sqrt 2 * w (-n)) =
            w n + w (-n) := by field_simp
        nlinarith
      nlinarith
    apply (show ρ ≤ Real.sqrt 2 * M - 1 → (1 + ρ) / Real.sqrt 2 ≤ M by
      intro h; rw [div_le_iff₀ hs]; nlinarith)
    apply hρ.2
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst hn
      have hp1 : 0 < w 1 := lt_of_lt_of_le one_pos (hw 1)
      have hm1 : 0 < w (-1) := lt_of_lt_of_le one_pos (hw (-1))
      have k1 := key 1 (by norm_num)
      have k2 := key (-1) (by norm_num)
      rw [neg_neg] at k2
      simp only [neg_zero]
      rw [div_self (lt_of_lt_of_le one_pos (hw 0)).ne']
      by_contra hc
      push Not at hc
      have a1 : w (-1) < w 1 := by
        rw [div_le_iff₀ hp1] at k1; nlinarith
      have a2 : w 1 < w (-1) := by
        rw [div_le_iff₀ hm1] at k2; nlinarith
      linarith
    · exact key n hn

/-- [Định lý bilin] `‖J‖ = (1+ρ_w)/√2`. -/
theorem norm_J {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) {ρ : ℝ} (hρ : IsLUB (rhoSet w) ρ) :
    IsLeast (opBounds w (fun u => α • u + β • refl u)) ((1 + ρ) / Real.sqrt 2) :=
  norm_comb hw hρ α β norm_alpha norm_beta

/-- [Định lý bilin] `‖J⁻¹‖ = (1+ρ_w)/√2`. -/
theorem norm_Jinv {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) {ρ : ℝ} (hρ : IsLUB (rhoSet w) ρ) :
    IsLeast (opBounds w (fun u => β • u + α • refl u)) ((1 + ρ) / Real.sqrt 2) :=
  norm_comb hw hρ β α norm_beta norm_alpha

/-! ### Các cận (bounds) -/

/-- Cận trên trong (bounds): `D(x,y)/(2d(x)d(y)) ≤ (1+3ρ)/2`. -/
theorem ratio_le_upper {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    {ρ : ℝ} (hρ : ∀ n, w (-n) ≤ ρ * w n) (x y : ℤ) :
    D w x y / (2 * d w x * d w y) ≤ (1 + 3 * ρ) / 2 := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  obtain ⟨x', hx', wx⟩ := exists_sign w x
  obtain ⟨y', hy', wy⟩ := exists_sign w y
  have hdx := d_pos hw x
  have hdy := d_pos hw y
  rw [div_le_iff₀ (by positivity), ← D_sign w x y x' y' hx' hy', ← wx, ← wy]
  have hρ0 : 0 ≤ ρ := by
    have := hρ 0; simp only [neg_zero] at this; nlinarith [hw 0]
  have h1 := hsub x' y'
  have h2 : w (x' - y') ≤ ρ * (w x' * w y') := by
    have := hsub x' (-y'); rw [← sub_eq_add_neg] at this
    have := hρ y'; nlinarith [hw' x']
  have h3 : w (y' - x') ≤ ρ * (w x' * w y') := by
    have := hsub y' (-x'); rw [← sub_eq_add_neg] at this
    have := hρ x'; nlinarith [hw' y']
  have h4 : w (-x' - y') ≤ ρ * (w x' * w y') := by
    have := hρ (x' + y'); rw [show -(x' + y') = -x' - y' by ring] at this
    nlinarith
  unfold D; nlinarith

/-- [Định lý bilin] Cận trên `C_w ≤ (1+3ρ_w)/2`. -/
theorem bilin_upper {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) {ρ : ℝ} (hρ : ∀ n, w (-n) ≤ ρ * w n) :
    (1 + 3 * ρ) / 2 ∈ bilinBounds w := by
  have hρ1 : 1 ≤ ρ := by
    have := hρ 0; simp only [neg_zero, hw0] at this; linarith
  exact mem_bilinBounds_of hw hw0 (by linarith) (by
    rintro r ⟨x, y, _, _, rfl⟩; exact ratio_le_upper hw hsub hρ x y)

/-- Bước chính của cận dưới: `(1 + w(-n)/w(n)) X_k ≤ M` với `n ≠ 0`,
`X_k = (w(k)+w(-k))/(2w(k)w(-k)d(k))`. -/
theorem lower_key {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) {M : ℝ} (hM : M ∈ bilinBounds w)
    (k : ℤ) (hk : k ≠ 0) (n : ℤ) (hn : n ≠ 0) :
    (1 + w (-n) / w n) * ((w k + w (-k)) / (2 * w k * w (-k) * d w k)) ≤ M := by
  have hr := (ratio_le_of_mem hw hw0 hM).2 _ ⟨n, k, hn, hk, rfl⟩
  have hdn := d_pos hw n
  have hdk := d_pos hw k
  set a := w n; set b := w (-n); set p := w k; set q := w (-k)
  have ha : 1 ≤ a := hw n
  have hb : 1 ≤ b := hw (-n)
  have hp : 1 ≤ p := hw k
  have hq : 1 ≤ q := hw (-k)
  rw [div_le_iff₀ (by positivity)] at hr
  have s1 : a ≤ w (n + k) * q := by
    have := hsub (n + k) (-k); rwa [show n + k + -k = n by ring] at this
  have s2 : a ≤ w (n - k) * p := by
    have := hsub (n - k) k; rwa [show n - k + k = n by ring] at this
  have s3 : b ≤ w (k - n) * q := by
    have := hsub (k - n) (-k); rwa [show k - n + -k = -n by ring] at this
  have s4 : b ≤ w (-n - k) * p := by
    have := hsub (-n - k) k; rwa [show -n - k + k = -n by ring] at this
  have hD : (a + b) * (p + q) ≤ D w n k * (p * q) := by
    unfold D; nlinarith
  have hdna : d w n ≤ a := d_le w n
  -- `(1 + b/a) d(n) ≤ a + b`
  have h1 : (1 + b / a) * d w n ≤ a + b := by
    rw [show (1 + b / a) * d w n = (a + b) * (d w n / a) by field_simp]
    have : d w n / a ≤ 1 := by rw [div_le_one (by linarith)]; exact hdna
    nlinarith
  have h2 : (1 + b / a) * d w n * (p + q) ≤ M * (2 * d w n * d w k) * (p * q) := by
    calc (1 + b / a) * d w n * (p + q) ≤ (a + b) * (p + q) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ D w n k * (p * q) := hD
      _ ≤ M * (2 * d w n * d w k) * (p * q) := mul_le_mul_of_nonneg_right hr (by positivity)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have h3 : d w n * ((1 + b / a) * (p + q)) ≤ d w n * (M * (2 * p * q * d w k)) := by
    nlinarith
  exact le_of_mul_le_mul_left h3 hdn

/-- [Định lý bilin] Cận dưới trong (bounds):
`(1+ρ_w) (w(k)+w(-k))/(2w(k)w(-k)d(k)) ≤ C_w` với mọi `k ≥ 1`, và `1 ≤ C_w`. -/
theorem bilin_lower {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) {ρ : ℝ} (hρ : IsLUB (rhoSet w) ρ)
    {M : ℝ} (hM : M ∈ bilinBounds w) (k : ℤ) (hk : 1 ≤ k) :
    1 ≤ M ∧ (1 + ρ) * ((w k + w (-k)) / (2 * w k * w (-k) * d w k)) ≤ M := by
  refine ⟨(ratio_le_of_mem hw hw0 hM).1, ?_⟩
  have hk0 : k ≠ 0 := by omega
  set X := (w k + w (-k)) / (2 * w k * w (-k) * d w k)
  have hX : 0 < X := by
    have := d_pos hw k; have := hw k; have := hw (-k)
    apply div_pos <;> positivity
  have key := lower_key hw hw0 hsub hM k hk0
  have bound : ∀ r ∈ rhoSet w, r ≤ M / X - 1 := by
    rintro _ ⟨n, rfl⟩
    have g : ∀ m : ℤ, m ≠ 0 → w (-m) / w m ≤ M / X - 1 := by
      intro m hm
      have := key m hm
      rw [le_sub_iff_add_le, le_div_iff₀ hX]; linarith
    by_cases hn : n = 0
    · subst hn
      have hp1 : 0 < w 1 := lt_of_lt_of_le one_pos (hw 1)
      have hm1 : 0 < w (-1) := lt_of_lt_of_le one_pos (hw (-1))
      have k1 := g 1 (by norm_num)
      have k2 := g (-1) (by norm_num)
      rw [neg_neg] at k2
      simp only [neg_zero]
      rw [div_self (lt_of_lt_of_le one_pos (hw 0)).ne']
      by_contra hc
      push Not at hc
      have a1 : w (-1) < w 1 := by rw [div_le_iff₀ hp1] at k1; nlinarith
      have a2 : w 1 < w (-1) := by rw [div_le_iff₀ hm1] at k2; nlinarith
      linarith
    · exact g n hn
  have := hρ.2 bound
  rw [le_sub_iff_add_le, le_div_iff₀ hX] at this
  linarith

/-- [Định lý bilin] `⋆` bị chặn khi và chỉ khi `w` tựa đối xứng (`ρ_w < ∞`). -/
theorem bounded_iff {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) :
    (bilinBounds w).Nonempty ↔ BddAbove (rhoSet w) := by
  constructor
  · rintro ⟨M, hM⟩
    set X := (w 1 + w (-1)) / (2 * w 1 * w (-1) * d w 1)
    have hX : 0 < X := by
      have := d_pos hw 1; have := hw 1; have := hw (-1)
      apply div_pos <;> positivity
    refine ⟨max 1 (M / X - 1), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst hn; simp only [neg_zero]
      rw [div_self (lt_of_lt_of_le one_pos (hw 0)).ne']; exact le_max_left _ _
    · have := lower_key hw hw0 hsub hM 1 (by norm_num) n hn
      refine le_trans ?_ (le_max_right _ _)
      rw [le_sub_iff_add_le, le_div_iff₀ hX]; linarith
  · intro h
    have hne : (rhoSet w).Nonempty := ⟨_, ⟨0, rfl⟩⟩
    have hL := isLUB_csSup hne h
    exact ⟨_, bilin_upper hw hw0 hsub (le_rho_mul hw hL)⟩

/-! ### Các ví dụ: đạt `(1+3ρ)/2` và đạt `1` -/

/-- `w = 1` trên `{0,2,3,…}`, `w = ρ` ở ngoài. -/
noncomputable def wS (ρ : ℝ) (n : ℤ) : ℝ := if n = 0 ∨ 2 ≤ n then 1 else ρ

theorem wS_ge_one {ρ : ℝ} (hρ : 1 ≤ ρ) (n : ℤ) : 1 ≤ wS ρ n := by
  unfold wS; split_ifs <;> linarith

theorem wS_zero (ρ : ℝ) : wS ρ 0 = 1 := by simp [wS]

theorem wS_submul {ρ : ℝ} (hρ : 1 ≤ ρ) (a b : ℤ) : wS ρ (a + b) ≤ wS ρ a * wS ρ b := by
  unfold wS
  split_ifs <;> first | nlinarith | (exfalso; omega)

theorem wS_rho {ρ : ℝ} (hρ : 1 ≤ ρ) : IsLUB (rhoSet (wS ρ)) ρ := by
  refine IsGreatest.isLUB ⟨⟨2, by simp [wS]⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hpos : 0 < wS ρ n := lt_of_lt_of_le one_pos (wS_ge_one hρ n)
  show wS ρ (-n) / wS ρ n ≤ ρ
  rw [div_le_iff₀ hpos]; unfold wS; split_ifs <;> nlinarith

/-- [Định lý bilin] Với mọi `ρ ≥ 1` có trọng `ρ_w = ρ` và `C_w = (1+3ρ)/2`. -/
theorem wS_Cw {ρ : ℝ} (hρ : 1 ≤ ρ) :
    IsLUB (rhoSet (wS ρ)) ρ ∧ IsLeast (bilinBounds (wS ρ)) ((1 + 3 * ρ) / 2) := by
  refine ⟨wS_rho hρ, ?_⟩
  have hL : IsLUB (ratioSet (wS ρ)) ((1 + 3 * ρ) / 2) := by
    refine IsGreatest.isLUB ⟨⟨3, 2, by norm_num, by norm_num, ?_⟩, ?_⟩
    · simp [D, d, wS, min_eq_left hρ]
      ring
    · rintro r ⟨x, y, _, _, rfl⟩
      exact ratio_le_upper (wS_ge_one hρ) (wS_submul hρ)
        (fun n => by unfold wS; split_ifs <;> nlinarith) x y
  have := bilin_formula (wS_ge_one hρ) (wS_zero ρ) hL
  rwa [max_eq_right (by linarith)] at this

/-- `w(0)=1`, `w(n)=1+ρ` khi `n>0`, `w(n)=ρ(1+ρ)` khi `n<0`. -/
noncomputable def wA (ρ : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 1 else if 0 < n then 1 + ρ else ρ * (1 + ρ)

theorem wA_ge_one {ρ : ℝ} (hρ : 1 ≤ ρ) (n : ℤ) : 1 ≤ wA ρ n := by
  unfold wA; split_ifs <;> nlinarith

theorem wA_submul {ρ : ℝ} (hρ : 1 ≤ ρ) (a b : ℤ) : wA ρ (a + b) ≤ wA ρ a * wA ρ b := by
  have q0 : 1 + ρ ≤ ρ * (1 + ρ) := by nlinarith
  have q1 : ρ * (1 + ρ) ≤ (1 + ρ) * (1 + ρ) := by nlinarith
  have q2 : ρ * (1 + ρ) ≤ (1 + ρ) * (ρ * (1 + ρ)) := by nlinarith
  have q3 : ρ * (1 + ρ) ≤ ρ * (1 + ρ) * (1 + ρ) := by nlinarith
  have q4 : ρ * (1 + ρ) ≤ ρ * (1 + ρ) * (ρ * (1 + ρ)) := by nlinarith
  unfold wA
  split_ifs <;> first | (exfalso; omega) | linarith

theorem wA_rho {ρ : ℝ} (hρ : 1 ≤ ρ) : IsLUB (rhoSet (wA ρ)) ρ := by
  have h1 : (1:ℝ) + ρ ≠ 0 := by linarith
  refine IsGreatest.isLUB ⟨⟨1, ?_⟩, ?_⟩
  · show wA ρ (-1) / wA ρ 1 = ρ
    simp only [wA]; norm_num; field_simp
  · rintro _ ⟨n, rfl⟩
    have hpos : 0 < wA ρ n := lt_of_lt_of_le one_pos (wA_ge_one hρ n)
    show wA ρ (-n) / wA ρ n ≤ ρ
    rw [div_le_iff₀ hpos]
    have r0 : 1 ≤ ρ * ρ := by nlinarith
    have r1 : 1 + ρ ≤ ρ * (ρ * (1 + ρ)) := by
      have := mul_le_mul_of_nonneg_right r0 (by linarith : (0:ℝ) ≤ 1 + ρ)
      linarith [show ρ * (ρ * (1 + ρ)) = ρ * ρ * (1 + ρ) by ring]
    have r2 : ρ * (1 + ρ) ≤ ρ * (1 + ρ) := le_rfl
    unfold wA
    split_ifs <;> first | (exfalso; omega) | linarith

theorem wA_d {ρ : ℝ} (hρ : 1 ≤ ρ) (x : ℤ) (hx : x ≠ 0) : d (wA ρ) x = 1 + ρ := by
  have q0 : 1 + ρ ≤ ρ * (1 + ρ) := by nlinarith
  have h1 : ¬ (-x = 0) := by omega
  unfold d wA
  rcases lt_or_gt_of_ne hx with h | h
  · have h2 : 0 < -x := by omega
    rw [if_neg hx, if_neg (not_lt.2 h.le), if_neg h1, if_pos h2]
    exact min_eq_right q0
  · have h2 : ¬ (0 < -x) := by omega
    rw [if_neg hx, if_pos h, if_neg h1, if_neg h2]
    exact min_eq_left q0

/-- [Định lý bilin] Với mọi `ρ ≥ 1` có trọng `ρ_w = ρ` và `C_w = 1`. -/
theorem wA_Cw {ρ : ℝ} (hρ : 1 ≤ ρ) :
    IsLUB (rhoSet (wA ρ)) ρ ∧ IsLeast (bilinBounds (wA ρ)) 1 := by
  refine ⟨wA_rho hρ, ?_, fun M hM => (ratio_le_of_mem (wA_ge_one hρ) (by simp [wA]) hM).1⟩
  refine mem_bilinBounds_of (wA_ge_one hρ) (by simp [wA]) le_rfl ?_
  rintro r ⟨x, y, hx, hy, rfl⟩
  have hdx : d (wA ρ) x = 1 + ρ := wA_d hρ x hx
  have hdy : d (wA ρ) y = 1 + ρ := wA_d hρ y hy
  have hsum : ∀ m : ℤ, wA ρ m + wA ρ (-m) ≤ (1 + ρ) ^ 2 := by
    intro m; unfold wA; split_ifs <;> first | (exfalso; omega) | nlinarith
  rw [hdx, hdy, div_le_one (by positivity)]
  have a1 := hsum (x + y)
  have a2 := hsum (x - y)
  rw [show -(x + y) = -x - y by ring] at a1
  rw [show -(x - y) = y - x by ring] at a2
  unfold D; nlinarith

/-- [Định lý bilin] Trường hợp `w = 1`: `C_1 = 2` (cận trên và tính sắc). -/
theorem C_one : IsLeast (bilinBounds (fun _ => (1 : ℝ))) 2 := by
  have hL : IsLUB (ratioSet (fun _ => (1 : ℝ))) 2 := by
    refine IsGreatest.isLUB ⟨⟨1, 1, by norm_num, by norm_num, by simp [D, d]; norm_num⟩, ?_⟩
    rintro r ⟨x, y, _, _, rfl⟩
    simp [D, d]; norm_num
  have := bilin_formula (fun _ => le_rfl) rfl hL
  rwa [max_eq_right (by norm_num)] at this

end S2S3a.Bilin

#print axioms S2S3a.Bilin.hp_e_e
#print axioms S2S3a.Bilin.bilin_of_atoms
#print axioms S2S3a.Bilin.wn_hp_e_eq
#print axioms S2S3a.Bilin.bilin_formula
#print axioms S2S3a.Bilin.bilin_unbounded
#print axioms S2S3a.Bilin.norm_refl
#print axioms S2S3a.Bilin.norm_J
#print axioms S2S3a.Bilin.norm_Jinv
#print axioms S2S3a.Bilin.bilin_upper
#print axioms S2S3a.Bilin.bilin_lower
#print axioms S2S3a.Bilin.bounded_iff
#print axioms S2S3a.Bilin.wS_Cw
#print axioms S2S3a.Bilin.wA_Cw
#print axioms S2S3a.Bilin.C_one
