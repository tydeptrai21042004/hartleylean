import KQ3_7_HeQua_Ceta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Nhóm S3b: Định lý `threshold` và Ví dụ `explicit` (nửa sau Mục 3) — tệp tổng hợp

Tệp này gồm trọng `w_θ`, hệ số `K`, cách chọn tham số và các kết luận cuối.

## Phần 1: trọng `w_θ`

Ta dựng trọng `w_θ` của chứng minh Định lý `threshold` (biến thể của
\eqref{odd:weight} với giá trị tại `-G` là `θ A^3`) với các tham số thực tổng quát
`c > 1`, `0 < ε < min(1, t, t^2)`, `ε^2 A ≥ 2b`, `ε ≤ θ ≤ b - 2ε`
(`t = c-1`, `b = c+1`), `(g₁,g₂,g₃) = (1,10,100)`, và chứng minh **trên toàn bộ `ℤ`**:

* `w_θ` là trọng dưới nhân, `w(0)=1`, `1 ≤ w ≤ bA^3`, hằng `εA^3` ngoài một tập hữu hạn;
* `sup_{x,y≠0} D(x,y)/(2d(x)d(y)) = c` (đạt tại `(g₁,g₂)`), tức bước (i);
* với tích hai nguyên tử `e_x ⋆ e_y` cho bởi \eqref{two}: `sup ‖e_x⋆e_y‖/(w(x)w(y)) = c`;
* với tích ba nguyên tử cho bởi \eqref{odd:triple}:
  `sup ‖e_x⋆e_y⋆e_z‖/(w(x)w(y)w(z)) = max{c,(θ+3t)/2}`, tức bước (ii).

Chuẩn `‖·‖_{1,w}` được định nghĩa thật sự trên `ℤ →₀ ℝ` (có tính đến việc gộp chỉ số).
Các công thức \eqref{two} và \eqref{odd:triple} của tích `⋆` (Mục 2–3) được lấy làm định nghĩa
của tích các nguyên tử trong phần này.

## Phần cuối (`S3bRange`): định lý đầy đủ

Nối với tích `⋆` thật của Mục 2–3: `Cw_eq`, `K_eq` tính `C_w`, `K_w` cho `w_θ`;
`range_K_mid`, `range_K_end` cho tập (range:K); `range_K_nice` cho câu cuối về trọng bị chặn,
hằng ngoài một tập hữu hạn.
-/

namespace S3b

open Finsupp

/-! ## Chuẩn `ℓ¹` có trọng trên dãy có giá hữu hạn -/

/-- `‖f‖_{1,W} = ∑ |f(n)| W(n)`. -/
noncomputable def nrm (W : ℤ → ℝ) (f : ℤ →₀ ℝ) : ℝ := ∑ n ∈ f.support, |f n| * W n

section Norm
variable {W : ℤ → ℝ} (hW : ∀ n, 0 ≤ W n)
include hW

lemma nrm_eq_of_subset {f : ℤ →₀ ℝ} {S : Finset ℤ} (h : f.support ⊆ S) :
    nrm W f = ∑ n ∈ S, |f n| * W n := by
  unfold nrm
  refine Finset.sum_subset h (fun n _ hn => ?_)
  rw [Finsupp.mem_support_iff, not_not] at hn
  simp [hn]

lemma nrm_ge (f : ℤ →₀ ℝ) (S : Finset ℤ) : ∑ n ∈ S, |f n| * W n ≤ nrm W f := by
  classical
  rw [nrm_eq_of_subset hW (Finset.subset_union_right : f.support ⊆ S ∪ f.support)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun n _ _ => mul_nonneg (abs_nonneg _) (hW n))

lemma nrm_add_le (f g : ℤ →₀ ℝ) : nrm W (f + g) ≤ nrm W f + nrm W g := by
  classical
  have h1 : (f + g).support ⊆ f.support ∪ g.support := Finsupp.support_add
  rw [nrm_eq_of_subset hW h1, nrm_eq_of_subset hW (Finset.subset_union_left : f.support ⊆ _),
    nrm_eq_of_subset hW (Finset.subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun n _ => ?_)
  rw [Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hW n)

lemma nrm_smul (a : ℝ) (f : ℤ →₀ ℝ) : nrm W (a • f) = |a| * nrm W f := by
  classical
  rw [nrm_eq_of_subset hW (Finsupp.support_smul : (a • f).support ⊆ f.support), nrm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]; ring

lemma nrm_neg (f : ℤ →₀ ℝ) : nrm W (-f) = nrm W f := by
  unfold nrm; rw [Finsupp.support_neg]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Finsupp.neg_apply, abs_neg]

lemma nrm_sub_le (f g : ℤ →₀ ℝ) : nrm W (f - g) ≤ nrm W f + nrm W g := by
  rw [sub_eq_add_neg]
  have := nrm_add_le hW f (-g)
  rwa [nrm_neg hW] at this

lemma nrm_single (n : ℤ) (a : ℝ) : nrm W (Finsupp.single n a) = |a| * W n := by
  classical
  rw [nrm_eq_of_subset hW (Finsupp.support_single_subset : (Finsupp.single n a).support ⊆ {n})]
  simp

end Norm

/-- Tích hai nguyên tử theo \eqref{two}: `2 e_x⋆e_y = e_{x+y}+e_{x-y}+e_{y-x}-e_{-x-y}`. -/
noncomputable def pair (x y : ℤ) : ℤ →₀ ℝ :=
  (1/2 : ℝ) • (single (x+y) 1 + single (x-y) 1 + single (y-x) 1 - single (-x-y) 1)

/-- Tích ba nguyên tử theo \eqref{odd:triple}:
`2 e_x⋆e_y⋆e_z = e_{x+y-z} - e_{-x-y-z} + e_{x-y+z} + e_{-x+y+z}`. -/
noncomputable def trip (x y z : ℤ) : ℤ →₀ ℝ :=
  (1/2 : ℝ) • (single (x+y-z) 1 - single (-x-y-z) 1 + single (x-y+z) 1 + single (-x+y+z) 1)

lemma pair_zero_left (y : ℤ) : pair 0 y = single y 1 := by
  unfold pair
  simp only [zero_add, zero_sub, sub_zero, neg_zero, neg_neg]
  have : single y (1:ℝ) + single (-y) 1 + single y 1 - single (-y) 1 = (2:ℝ) • single y 1 := by
    rw [two_smul]; abel
  rw [this, smul_smul]; norm_num

lemma pair_zero_right (x : ℤ) : pair x 0 = single x 1 := by
  unfold pair
  simp only [add_zero, zero_sub, sub_zero]
  have : single x (1:ℝ) + single x 1 + single (-x) 1 - single (-x) 1 = (2:ℝ) • single x 1 := by
    rw [two_smul]; abel
  rw [this, smul_smul]; norm_num

lemma trip_x00 (x : ℤ) : trip x 0 0 = single x 1 := by
  unfold trip
  simp only [add_zero, sub_zero]
  have : single x (1:ℝ) - single (-x) 1 + single x 1 + single (-x) 1 = (2:ℝ) • single x 1 := by
    rw [two_smul]; abel
  rw [this, smul_smul]; norm_num

lemma trip_0y0 (y : ℤ) : trip 0 y 0 = single y 1 := by
  unfold trip
  simp only [zero_add, sub_zero, neg_zero, zero_sub, add_zero]
  have : single y (1:ℝ) - single (-y) 1 + single (-y) 1 + single y 1 = (2:ℝ) • single y 1 := by
    rw [two_smul]; abel
  rw [this, smul_smul]; norm_num

lemma trip_00z (z : ℤ) : trip 0 0 z = single z 1 := by
  unfold trip
  simp only [add_zero, zero_sub, neg_zero, sub_zero, zero_add]
  have : single (-z) (1:ℝ) - single (-z) 1 + single z 1 + single z 1 = (2:ℝ) • single z 1 := by
    rw [two_smul]; abel
  rw [this, smul_smul]; norm_num

section Tri
variable {W : ℤ → ℝ} (hW : ∀ n, 0 ≤ W n)
include hW

lemma nrm_pair_le (x y : ℤ) :
    nrm W (pair x y) ≤ (W (x+y) + W (x-y) + W (-x+y) + W (-x-y)) / 2 := by
  have e : y - x = -x + y := by ring
  unfold pair
  rw [e, nrm_smul hW]
  have h := nrm_sub_le hW (single (x+y) (1:ℝ) + single (x-y) 1 + single (-x+y) 1) (single (-x-y) 1)
  have h2 := nrm_add_le hW (single (x+y) (1:ℝ) + single (x-y) 1) (single (-x+y) 1)
  have h3 := nrm_add_le hW (single (x+y) (1:ℝ)) (single (x-y) 1)
  simp only [nrm_single hW, abs_one, one_mul] at h h2 h3
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

lemma nrm_trip_le (x y z : ℤ) :
    nrm W (trip x y z) ≤ (W (x+y-z) + W (-x-y-z) + W (x-y+z) + W (-x+y+z)) / 2 := by
  unfold trip
  rw [nrm_smul hW]
  have h := nrm_add_le hW (single (x+y-z) (1:ℝ) - single (-x-y-z) 1 + single (x-y+z) 1)
    (single (-x+y+z) 1)
  have h2 := nrm_add_le hW (single (x+y-z) (1:ℝ) - single (-x-y-z) 1) (single (x-y+z) 1)
  have h3 := nrm_sub_le hW (single (x+y-z) (1:ℝ)) (single (-x-y-z) 1)
  simp only [nrm_single hW, abs_one, one_mul] at h h2 h3
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

end Tri

/-! ## Các loại chỉ số với `(g₁,g₂,g₃) = (1,10,100)` -/

def g1 : ℤ := 1
def g2 : ℤ := 10
def g3 : ℤ := 100
def GG : ℤ := g1 + g2 + g3

/-- chỉ số bậc một dương `g_i` -/
def LP1 : List ℤ := [g1, g2, g3]
/-- chỉ số bậc một âm `-g_i` -/
def LN1 : List ℤ := [-g1, -g2, -g3]
/-- `±(g_i+g_j)`, `i ≤ j` -/
def LS2 : List ℤ := [g1+g1, g1+g2, g1+g3, g2+g2, g2+g3, g3+g3,
  -(g1+g1), -(g1+g2), -(g1+g3), -(g2+g2), -(g2+g3), -(g3+g3)]
/-- `g_i - g_j`, `i ≠ j` -/
def LD2 : List ℤ := [g1-g2, g1-g3, g2-g1, g2-g3, g3-g1, g3-g2]
/-- `-G` -/
def LNG : List ℤ := [-GG]
/-- `G - 2 g_i` -/
def LPG : List ℤ := [GG - 2*g1, GG - 2*g2, GG - 2*g3]
/-- chỉ số bậc một và bậc hai -/
def LT : List ℤ := LP1 ++ LN1 ++ LS2 ++ LD2
def LT1 : List ℤ := LP1 ++ LN1
/-- tập hữu hạn ngoài đó trọng là hằng -/
def LAll : List ℤ := 0 :: (LT ++ LNG ++ LPG)

/-- Các dòng của \eqref{odd:weight} rời nhau, nên định nghĩa theo từng trường hợp là đúng đắn. -/
theorem cases_disjoint : LAll.Nodup := by decide +kernel

inductive Ty | Z | P1 | N1 | S2 | D2 | NG | PG | O
  deriving DecidableEq, Repr

def ty (n : ℤ) : Ty :=
  if n = 0 then .Z else if n ∈ LP1 then .P1 else if n ∈ LN1 then .N1
  else if n ∈ LS2 then .S2 else if n ∈ LD2 then .D2 else if n ∈ LNG then .NG
  else if n ∈ LPG then .PG else .O

def deg : Ty → ℕ
  | .Z => 0 | .P1 => 1 | .N1 => 1 | .S2 => 2 | .D2 => 2 | .NG => 3 | .PG => 3 | .O => 3

/-- hệ số của trọng: `w = kap · A^deg` -/
def kap (c ε θ : ℝ) : Ty → ℝ
  | .Z => 1 | .P1 => 1 | .N1 => c + 1 | .S2 => 1 | .D2 => c - 1 | .NG => θ | .PG => c - 1
  | .O => ε

def val (c ε A θ : ℝ) (τ : Ty) : ℝ := kap c ε θ τ * A ^ deg τ

/-- Trọng `w_θ`: `1` tại `0`, `A` tại `g_i`, `bA` tại `-g_i`, `A²` tại `±(g_i+g_j)`,
`tA²` tại `g_i-g_j`, `θA³` tại `-G`, `tA³` tại `G-2g_i`, `εA³` ở các chỉ số còn lại. -/
noncomputable def w (c ε A θ : ℝ) (n : ℤ) : ℝ := val c ε A θ (ty n)

noncomputable def dd (c ε A θ : ℝ) (n : ℤ) : ℝ := min (w c ε A θ n) (w c ε A θ (-n))

noncomputable def DD (c ε A θ : ℝ) (x y : ℤ) : ℝ :=
  w c ε A θ (x+y) + w c ε A θ (x-y) + w c ε A θ (-x+y) + w c ε A θ (-x-y)

/-- Giả thiết của chứng minh Định lý `threshold` (`t=c-1`, `b=c+1`). -/
structure Hyp (c ε A θ : ℝ) : Prop where
  hc : 1 < c
  hε0 : 0 < ε
  hε1 : ε < 1
  hεt : ε < c - 1
  hεt2 : ε < (c - 1) ^ 2
  hA : 2 * (c + 1) ≤ ε ^ 2 * A
  hθ1 : ε ≤ θ
  hθ2 : θ ≤ c + 1 - 2 * ε

variable {c ε A θ : ℝ}

namespace Hyp
variable (H : Hyp c ε A θ)
include H

lemma A_pos : 0 < A := by
  have h1 := H.hA; have h2 := H.hc; have h3 := H.hε0
  by_contra h; push Not at h
  have : ε ^ 2 * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  linarith

lemma eA : 2 * (c + 1) ≤ ε * A := by
  have := H.A_pos; have := H.hA
  nlinarith [mul_pos (mul_pos H.hε0 H.A_pos) (sub_pos.2 H.hε1)]

lemma tA : 2 * (c + 1) ≤ (c - 1) * A := by
  nlinarith [H.eA, mul_le_mul_of_nonneg_right H.hεt.le H.A_pos.le]

lemma t2A : 2 * (c + 1) ≤ (c - 1) ^ 2 * A := by
  nlinarith [H.eA, mul_le_mul_of_nonneg_right H.hεt2.le H.A_pos.le]

lemma oneA : 2 * (c + 1) ≤ A := by
  nlinarith [H.eA, mul_le_mul_of_nonneg_right H.hε1.le H.A_pos.le]

lemma A1 : 1 ≤ A := by linarith [H.oneA, H.hc]

lemma kap_pos (τ : Ty) : 0 < kap c ε θ τ := by
  have := H.hc; have := H.hε0; have := H.hθ1
  cases τ <;> simp only [kap] <;> linarith

lemma kap_le (τ : Ty) : kap c ε θ τ ≤ c + 1 := by
  have := H.hc; have := H.hε0; have := H.hε1; have := H.hθ2
  cases τ <;> simp only [kap] <;> linarith

lemma val_pos (τ : Ty) : 0 < val c ε A θ τ :=
  mul_pos (H.kap_pos τ) (pow_pos H.A_pos _)

lemma deg_le (τ : Ty) : deg τ ≤ 3 := by cases τ <;> decide

lemma val_le (τ : Ty) : val c ε A θ τ ≤ (c + 1) * A ^ 3 :=
  mul_le_mul (H.kap_le τ) (pow_le_pow_right₀ H.A1 (H.deg_le τ)) (pow_nonneg H.A_pos.le _)
    (by linarith [H.hc])

lemma w_pos (n : ℤ) : 0 < w c ε A θ n := H.val_pos _
lemma w_le (n : ℤ) : w c ε A θ n ≤ (c + 1) * A ^ 3 := H.val_le _

end Hyp

/-! ## Các sự kiện hữu hạn về loại chỉ số (kiểm bằng `decide`) -/

lemma ty_zero : ty 0 = .Z := by decide

lemma ty_out {n : ℤ} (h0 : n ≠ 0) (h : n ∉ LT) :
    ty n = .NG ∨ ty n = .PG ∨ ty n = .O := by
  simp only [LT, List.mem_append, not_or] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  unfold ty
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  split_ifs <;> simp

lemma ty_out1 {n : ℤ} (h0 : n ≠ 0) (h : n ∉ LT1) :
    ty n = .S2 ∨ ty n = .D2 ∨ ty n = .NG ∨ ty n = .PG ∨ ty n = .O := by
  simp only [LT1, List.mem_append, not_or] at h
  obtain ⟨h1, h2⟩ := h
  unfold ty
  rw [if_neg h0, if_neg h1, if_neg h2]
  split_ifs <;> simp

lemma ty_out_const {n : ℤ} (h : n ∉ LAll) : ty n = .O := by
  simp only [LAll, LT, List.mem_cons, List.mem_append, not_or] at h
  obtain ⟨h0, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩ := h
  unfold ty
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]

lemma LT_neg : ∀ n ∈ LT, -n ∈ LT := by decide +kernel

lemma LT_neg' {n : ℤ} (h : n ∉ LT) : -n ∉ LT := fun h' => h (by simpa using LT_neg _ h')

lemma LT_ne_zero : ∀ n ∈ LT, n ≠ 0 := by decide +kernel

lemma LT1_sub : ∀ n ∈ LT1, n ∈ LT := by decide +kernel

lemma ty_LT1 : ∀ n ∈ LT1, ty n = .P1 ∨ ty n = .N1 := by decide +kernel

/-- loại của `d(n) = min(w(n), w(-n))` khi `n` có bậc một hoặc hai -/
def dty : Ty → Ty
  | .N1 => .P1 | τ => τ

lemma ty_pairs : ∀ n ∈ LT, (ty n, ty (-n)) ∈
    [(Ty.P1, Ty.N1), (Ty.N1, Ty.P1), (Ty.S2, Ty.S2), (Ty.D2, Ty.D2)] := by decide +kernel

lemma dd_LT (H : Hyp c ε A θ) {n : ℤ} (hn : n ∈ LT) :
    dd c ε A θ n = val c ε A θ (dty (ty n)) := by
  have h := ty_pairs n hn
  have hc := H.hc; have hA := H.A_pos
  have hb : A ≤ (c + 1) * A := by nlinarith
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  unfold dd w
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [h1, h2, dty, val, kap, deg, pow_one, one_mul, min_self]
  · exact min_eq_left hb
  · exact min_eq_right hb

/-! ## Tính dưới nhân trên toàn `ℤ` -/

def mm (c : ℝ) : ℝ := min 1 (c - 1)

def inT : List Ty := [.P1, .N1, .S2, .D2]

lemma kap_inT (H : Hyp c ε A θ) {τ : Ty} (h : τ ∈ inT) : mm c ≤ kap c ε θ τ := by
  have := H.hc
  simp only [inT, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp only [kap, mm]
  · exact min_le_left _ _
  · exact (min_le_left _ _).trans (by linarith)
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma mm_pos (H : Hyp c ε A θ) : 0 < mm c := lt_min one_pos (by linarith [H.hc])

lemma mm_sq (H : Hyp c ε A θ) : 2 * (c + 1) ≤ mm c * mm c * A := by
  unfold mm
  rcases le_total 1 (c - 1) with h | h
  · rw [min_eq_left h]; linarith [H.oneA]
  · rw [min_eq_right h]; nlinarith [H.t2A]

lemma lowpair (H : Hyp c ε A θ) {a b : Ty} (ha : a ∈ inT) (hb : b ∈ inT) :
    2 * (c + 1) ≤ kap c ε θ a * kap c ε θ b * A := by
  have h1 := kap_inT H ha; have h2 := kap_inT H hb; have hm := mm_pos H
  have : mm c * mm c ≤ kap c ε θ a * kap c ε θ b := mul_le_mul h1 h2 hm.le (by linarith)
  nlinarith [mm_sq H, H.A_pos]

lemma stepUp (H : Hyp c ε A θ) {a b e : Ty} (ha : a ∈ inT) (hb : b ∈ inT)
    (hd : deg e + 1 ≤ deg a + deg b) : val c ε A θ e ≤ val c ε A θ a * val c ε A θ b := by
  have k1 := H.kap_le e
  have k2 := lowpair H ha hb
  have hA := H.A_pos
  have hc := H.hc
  have hab : 0 < kap c ε θ a * kap c ε θ b := mul_pos (H.kap_pos a) (H.kap_pos b)
  calc val c ε A θ e = kap c ε θ e * A ^ deg e := rfl
    _ ≤ (kap c ε θ a * kap c ε θ b * A) * A ^ deg e :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hA.le _)
    _ = kap c ε θ a * kap c ε θ b * A ^ (deg e + 1) := by ring
    _ ≤ kap c ε θ a * kap c ε θ b * A ^ (deg a + deg b) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.A1 hd) hab.le
    _ = val c ε A θ a * val c ε A θ b := by simp only [val]; ring

lemma stepEq {a b e : Ty} (hd : deg e = deg a + deg b)
    (hk : kap c ε θ e ≤ kap c ε θ a * kap c ε θ b) (hA : 0 ≤ A) :
    val c ε A θ e ≤ val c ε A θ a * val c ε A θ b := by
  calc val c ε A θ e = kap c ε θ e * A ^ deg e := rfl
    _ ≤ (kap c ε θ a * kap c ε θ b) * A ^ deg e :=
        mul_le_mul_of_nonneg_right hk (pow_nonneg hA _)
    _ = val c ε A θ a * val c ε A θ b := by simp only [val, hd]; ring

def LSubUp : List (Ty × Ty × Ty) :=
  [(.P1, .N1, .Z), (.P1, .S2, .N1), (.P1, .D2, .P1), (.N1, .P1, .Z), (.N1, .S2, .P1),
   (.N1, .D2, .N1), (.S2, .N1, .P1), (.S2, .S2, .O), (.S2, .S2, .Z), (.S2, .S2, .D2),
   (.S2, .D2, .O), (.S2, .D2, .S2), (.S2, .P1, .N1), (.D2, .P1, .P1), (.D2, .N1, .N1),
   (.D2, .S2, .O), (.D2, .S2, .S2), (.D2, .D2, .O), (.D2, .D2, .Z), (.D2, .D2, .D2)]

def LSubEq : List (Ty × Ty × Ty) :=
  [(.P1, .P1, .S2), (.P1, .N1, .D2), (.P1, .S2, .O), (.P1, .D2, .O), (.P1, .D2, .PG),
   (.N1, .P1, .D2), (.N1, .N1, .S2), (.N1, .S2, .O), (.N1, .S2, .PG), (.N1, .S2, .NG),
   (.N1, .D2, .O), (.S2, .P1, .O), (.S2, .N1, .O), (.S2, .N1, .PG), (.S2, .N1, .NG),
   (.D2, .P1, .O), (.D2, .P1, .PG), (.D2, .N1, .O)]

lemma sub_types : ∀ m ∈ LT, ∀ n ∈ LT, (ty m, ty n, ty (m + n)) ∈ LSubUp ++ LSubEq := by
  decide +kernel

lemma subUp_cond : ∀ p ∈ LSubUp, p.1 ∈ inT ∧ p.2.1 ∈ inT ∧ deg p.2.2 + 1 ≤ deg p.1 + deg p.2.1 := by
  decide

lemma subEq_deg : ∀ p ∈ LSubEq, deg p.2.2 = deg p.1 + deg p.2.1 := by decide

lemma subEq_kap (H : Hyp c ε A θ) :
    ∀ p ∈ LSubEq, kap c ε θ p.2.2 ≤ kap c ε θ p.1 * kap c ε θ p.2.1 := by
  have := H.hc; have := H.hε0; have := H.hε1; have := H.hεt; have := H.hθ2; have := H.hθ1
  simp only [LSubEq, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    kap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith

lemma val_sub_T (H : Hyp c ε A θ) {m n : ℤ} (hm : m ∈ LT) (hn : n ∈ LT) :
    w c ε A θ (m + n) ≤ w c ε A θ m * w c ε A θ n := by
  have h := sub_types m hm n hn
  rcases List.mem_append.1 h with h | h
  · obtain ⟨h1, h2, h3⟩ := subUp_cond _ h
    exact stepUp H h1 h2 h3
  · exact stepEq (subEq_deg _ h) (subEq_kap H _ h) H.A_pos.le

lemma w_ge_A (H : Hyp c ε A θ) {n : ℤ} (hn : n ≠ 0) : A ≤ w c ε A θ n := by
  have hA := H.A_pos; have hA1 := H.A1; have hc := H.hc
  have e := H.eA; have t := H.tA; have hθ := H.hθ1; have hε := H.hε0
  unfold w val
  have hz : ty n ≠ .Z := by
    unfold ty; rw [if_neg hn]; split_ifs <;> simp
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have hA3 : A ^ 2 ≤ A ^ 3 := by nlinarith
  cases h : ty n <;> simp only [kap, deg, pow_one, one_mul]
  · exact absurd h hz
  · exact le_rfl
  · nlinarith
  · exact hA2
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right hθ (pow_nonneg hA.le 3)]
  · nlinarith
  · nlinarith

lemma w_ge_out (H : Hyp c ε A θ) {n : ℤ} (h0 : n ≠ 0) (hn : n ∉ LT) :
    ε * A ^ 3 ≤ w c ε A θ n := by
  have hA := H.A_pos
  have hθ := H.hθ1; have ht := H.hεt
  unfold w val
  rcases ty_out h0 hn with h | h | h <;> rw [h] <;> simp only [kap, deg]
  · exact mul_le_mul_of_nonneg_right hθ (by positivity)
  · exact mul_le_mul_of_nonneg_right ht.le (by positivity)
  · exact le_rfl

/-- [Định lý threshold, bước (i)] `w_θ` là trọng dưới nhân trên `ℤ`. -/
theorem w_submul (H : Hyp c ε A θ) (m n : ℤ) :
    w c ε A θ (m + n) ≤ w c ε A θ m * w c ε A θ n := by
  have hA := H.A_pos
  by_cases hm0 : m = 0
  · subst hm0
    simp only [zero_add, w, ty_zero, val, kap, deg, pow_zero, one_mul, mul_one, le_refl]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [add_zero, w, ty_zero, val, kap, deg, pow_zero, one_mul, mul_one, le_refl]
  have big : ∀ x y : ℤ, x ≠ 0 → x ∉ LT → y ≠ 0 → ∀ z : ℤ,
      w c ε A θ z ≤ w c ε A θ x * w c ε A θ y := by
    intro x y hx hxT hy z
    have h1 := w_ge_out H hx hxT
    have h2 := w_ge_A H hy
    have h3 := H.w_le z
    have e := H.eA
    have : ε * A ^ 3 * A ≤ w c ε A θ x * w c ε A θ y :=
      mul_le_mul h1 h2 hA.le (H.w_pos x).le
    have h4 := mul_le_mul_of_nonneg_right e (pow_pos hA 3).le
    have h5 : 0 ≤ (c + 1) * A ^ 3 := mul_nonneg (by linarith [H.hc]) (pow_pos hA 3).le
    nlinarith
  by_cases hmT : m ∈ LT
  · by_cases hnT : n ∈ LT
    · exact val_sub_T H hmT hnT
    · rw [mul_comm]; exact big n m hn0 hnT hm0 _
  · exact big m n hm0 hmT hn0 _

/-- [Định lý threshold] `w_θ` là một trọng tựa đối xứng: `w(0)=1`, `1 ≤ w ≤ bA³`,
và `w = εA³` ngoài tập hữu hạn `LAll` (trọng bị chặn, hằng ngoài một tập hữu hạn). -/
theorem w_is_weight (H : Hyp c ε A θ) :
    w c ε A θ 0 = 1 ∧ (∀ n, 1 ≤ w c ε A θ n) ∧ (∀ n, w c ε A θ n ≤ (c + 1) * A ^ 3) ∧
    (∀ m n, w c ε A θ (m + n) ≤ w c ε A θ m * w c ε A θ n) ∧
    (∀ n, n ∉ LAll → w c ε A θ n = ε * A ^ 3) := by
  refine ⟨?_, ?_, H.w_le, w_submul H, ?_⟩
  · simp [w, ty_zero, val, kap, deg]
  · intro n
    by_cases hn : n = 0
    · subst hn; simp [w, ty_zero, val, kap, deg]
    · exact H.A1.trans (w_ge_A H hn)
  · intro n hn; simp [w, ty_out_const hn, val, kap, deg]

end S3b

namespace S3b

variable {c ε A θ : ℝ}

/-! ## Chuẩn song tuyến tính: `sup D/(2dd) = c` -/

/-- gói các bất đẳng thức một biến dùng cho `linarith` -/
lemma hint_pack (H : Hyp c ε A θ) (j : ℕ) :
    2 * (c + 1) * A ^ j ≤ A ^ j * A ∧ 2 * (c + 1) * A ^ j ≤ (c - 1) * (A ^ j * A) ∧
    A ^ j ≤ A ^ j * A ∧ (c - 1) * A ^ j ≤ (c - 1) * (A ^ j * A) ∧
    ε * A ^ j ≤ A ^ j ∧ ε * A ^ j ≤ (c - 1) * A ^ j ∧ ε * A ^ j ≤ (c - 1) ^ 2 * A ^ j ∧
    θ * A ^ j ≤ (c + 1 - 2 * ε) * A ^ j ∧ 0 ≤ A ^ j ∧ 0 ≤ (c - 1) * A ^ j ∧
    0 ≤ ε * A ^ j := by
  have hP : 0 ≤ A ^ j := pow_nonneg H.A_pos.le j
  have ht : 0 ≤ c - 1 := by linarith [H.hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, mul_nonneg ht hP, mul_nonneg H.hε0.le hP⟩
  · nlinarith [mul_le_mul_of_nonneg_left H.oneA hP]
  · nlinarith [mul_le_mul_of_nonneg_left H.tA hP]
  · nlinarith [mul_le_mul_of_nonneg_left H.A1 hP]
  · nlinarith [mul_le_mul_of_nonneg_left H.A1 (mul_nonneg ht hP)]
  · nlinarith [mul_le_mul_of_nonneg_right H.hε1.le hP]
  · nlinarith [mul_le_mul_of_nonneg_right H.hεt.le hP]
  · nlinarith [mul_le_mul_of_nonneg_right H.hεt2.le hP]
  · nlinarith [mul_le_mul_of_nonneg_right H.hθ2 hP]

def LDUp : List (Ty × Ty × Ty × Ty × Ty × Ty) :=
  [(.S2, .S2, .O, .Z, .Z, .O), (.S2, .S2, .O, .D2, .D2, .O), (.S2, .S2, .O, .O, .O, .O),
   (.S2, .S2, .Z, .O, .O, .Z), (.S2, .S2, .D2, .O, .O, .D2), (.S2, .D2, .O, .S2, .S2, .O),
   (.S2, .D2, .S2, .O, .O, .S2), (.S2, .D2, .O, .O, .O, .O), (.S2, .D2, .S2, .S2, .S2, .S2),
   (.D2, .S2, .O, .S2, .S2, .O), (.D2, .S2, .S2, .S2, .S2, .S2), (.D2, .S2, .S2, .O, .O, .S2),
   (.D2, .S2, .O, .O, .O, .O), (.D2, .D2, .O, .Z, .Z, .O), (.D2, .D2, .O, .D2, .D2, .O),
   (.D2, .D2, .Z, .O, .O, .Z), (.D2, .D2, .D2, .O, .O, .D2)]

def LDTop : List (Ty × Ty × Ty × Ty × Ty × Ty) :=
  [(.P1, .P1, .S2, .Z, .Z, .S2), (.P1, .P1, .S2, .D2, .D2, .S2), (.P1, .P1, .Z, .S2, .S2, .Z),
   (.P1, .P1, .D2, .S2, .S2, .D2), (.P1, .S2, .O, .N1, .P1, .O), (.P1, .S2, .O, .O, .O, .O),
   (.P1, .S2, .O, .O, .PG, .NG), (.P1, .S2, .N1, .O, .O, .P1), (.P1, .S2, .O, .O, .NG, .PG),
   (.P1, .D2, .O, .P1, .N1, .O), (.P1, .D2, .P1, .O, .O, .N1), (.P1, .D2, .PG, .PG, .O, .O),
   (.P1, .S2, .P1, .O, .O, .N1), (.P1, .S2, .PG, .NG, .O, .O), (.P1, .S2, .O, .P1, .N1, .O),
   (.P1, .S2, .NG, .PG, .O, .O), (.P1, .D2, .N1, .O, .O, .P1), (.P1, .D2, .O, .N1, .P1, .O),
   (.P1, .D2, .O, .O, .PG, .PG), (.S2, .P1, .O, .P1, .N1, .O), (.S2, .P1, .O, .O, .O, .O),
   (.S2, .P1, .P1, .O, .O, .N1), (.S2, .P1, .O, .PG, .O, .NG), (.S2, .P1, .PG, .O, .NG, .O),
   (.S2, .P1, .N1, .O, .O, .P1), (.S2, .P1, .O, .N1, .P1, .O), (.S2, .P1, .O, .NG, .O, .PG),
   (.S2, .P1, .NG, .O, .PG, .O), (.D2, .P1, .O, .N1, .P1, .O), (.D2, .P1, .P1, .O, .O, .N1),
   (.D2, .P1, .PG, .O, .PG, .O), (.D2, .P1, .N1, .O, .O, .P1), (.D2, .P1, .O, .P1, .N1, .O),
   (.D2, .P1, .O, .PG, .O, .PG)]

lemma D_types : ∀ x ∈ LT, ∀ y ∈ LT,
    (dty (ty x), dty (ty y), ty (x + y), ty (x - y), ty (-x + y), ty (-x - y)) ∈ LDUp ++ LDTop := by
  decide +kernel

lemma DUp_cond : ∀ p ∈ LDUp, p.1 ∈ inT ∧ p.2.1 ∈ inT ∧
    deg p.2.2.1 + 1 ≤ deg p.1 + deg p.2.1 ∧ deg p.2.2.2.1 + 1 ≤ deg p.1 + deg p.2.1 ∧
    deg p.2.2.2.2.1 + 1 ≤ deg p.1 + deg p.2.1 ∧ deg p.2.2.2.2.2 + 1 ≤ deg p.1 + deg p.2.1 := by
  decide

lemma Dup (H : Hyp c ε A θ) {a b o1 o2 o3 o4 : Ty} (ha : a ∈ inT) (hb : b ∈ inT)
    (h1 : deg o1 + 1 ≤ deg a + deg b) (h2 : deg o2 + 1 ≤ deg a + deg b)
    (h3 : deg o3 + 1 ≤ deg a + deg b) (h4 : deg o4 + 1 ≤ deg a + deg b) :
    val c ε A θ o1 + val c ε A θ o2 + val c ε A θ o3 + val c ε A θ o4 ≤
      2 * c * (val c ε A θ a * val c ε A θ b) := by
  have hA := H.A_pos
  have key : ∀ o, deg o + 1 ≤ deg a + deg b →
      val c ε A θ o * A ≤ (c + 1) * A ^ (deg a + deg b) := fun o ho => by
    calc val c ε A θ o * A = kap c ε θ o * A ^ (deg o + 1) := by simp only [val]; ring
      _ ≤ (c + 1) * A ^ (deg a + deg b) :=
        mul_le_mul (H.kap_le o) (pow_le_pow_right₀ H.A1 ho) (pow_nonneg hA.le _) (by linarith [H.hc])
  have hv : val c ε A θ a * val c ε A θ b = kap c ε θ a * kap c ε θ b * A ^ (deg a + deg b) := by
    simp only [val]; ring
  have k2 := lowpair H ha hb
  have hP : 0 < A ^ (deg a + deg b) := pow_pos hA _
  have hkk : 0 < kap c ε θ a * kap c ε θ b := mul_pos (H.kap_pos a) (H.kap_pos b)
  have e1 := key o1 h1; have e2 := key o2 h2; have e3 := key o3 h3; have e4 := key o4 h4
  have e5 := mul_le_mul_of_nonneg_right k2 hP.le
  have e6 : 0 ≤ (c - 1) * (kap c ε θ a * kap c ε θ b * A * A ^ (deg a + deg b)) :=
    mul_nonneg (by linarith [H.hc]) (mul_nonneg (mul_nonneg hkk.le hA.le) hP.le)
  have : (val c ε A θ o1 + val c ε A θ o2 + val c ε A θ o3 + val c ε A θ o4) * A ≤
      2 * c * (val c ε A θ a * val c ε A θ b) * A := by
    rw [hv]; nlinarith
  exact le_of_mul_le_mul_right this hA

lemma DTop_all (H : Hyp c ε A θ) : ∀ p ∈ LDTop,
    val c ε A θ p.2.2.1 + val c ε A θ p.2.2.2.1 + val c ε A θ p.2.2.2.2.1 +
      val c ε A θ p.2.2.2.2.2 ≤ 2 * c * (val c ε A θ p.1 * val c ε A θ p.2.1) := by
  have hc := H.hc; have hε0 := H.hε0; have hε1 := H.hε1; have hεt := H.hεt
  have hθ2 := H.hθ2
  obtain ⟨a0, b0, c0, d0, e0, f0, g0, h0, i0, j0, k0⟩ := hint_pack H 0
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, h1, i1, j1, k1⟩ := hint_pack H 1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, h2, i2, j2, k2⟩ := hint_pack H 2
  obtain ⟨a3, b3, c3, d3, e3, f3, g3, h3, i3, j3, k3⟩ := hint_pack H 3
  simp only [pow_zero, pow_one, one_mul, mul_one] at *
  simp only [LDTop, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    val, kap, deg, pow_zero, pow_one, one_mul, mul_one]
  repeat' apply And.intro
  all_goals first | linarith | nlinarith

lemma val_LT_dty (H : Hyp c ε A θ) {x y : ℤ} (hx : x ∈ LT) (hy : y ∈ LT) :
    DD c ε A θ x y ≤ 2 * c * (dd c ε A θ x * dd c ε A θ y) := by
  rw [dd_LT H hx, dd_LT H hy]
  have h := D_types x hx y hy
  unfold DD w
  rcases List.mem_append.1 h with h | h
  · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := DUp_cond _ h
    exact Dup H c1 c2 c3 c4 c5 c6
  · exact DTop_all H _ h

lemma dd_ge_A (H : Hyp c ε A θ) {n : ℤ} (hn : n ≠ 0) : A ≤ dd c ε A θ n :=
  le_min (w_ge_A H hn) (w_ge_A H (neg_ne_zero.2 hn))

lemma dd_pos (H : Hyp c ε A θ) (n : ℤ) : 0 < dd c ε A θ n := lt_min (H.w_pos n) (H.w_pos _)

lemma DD_le (H : Hyp c ε A θ) (x y : ℤ) : DD c ε A θ x y ≤ 4 * ((c + 1) * A ^ 3) := by
  unfold DD
  linarith [H.w_le (x + y), H.w_le (x - y), H.w_le (-x + y), H.w_le (-x - y)]

/-- [Định lý threshold, bước (i)] Với `x,y ≠ 0`: `D(x,y) ≤ 2c d(x) d(y)` trên toàn `ℤ`. -/
theorem D_bound (H : Hyp c ε A θ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    DD c ε A θ x y ≤ 2 * c * (dd c ε A θ x * dd c ε A θ y) := by
  have hA := H.A_pos; have e := H.eA; have hc := H.hc
  have big : ∀ u v : ℤ, u ≠ 0 → u ∉ LT → v ≠ 0 →
      4 * ((c + 1) * A ^ 3) ≤ 2 * c * (dd c ε A θ u * dd c ε A θ v) := by
    intro u v hu huT hv
    have h1 : ε * A ^ 3 ≤ dd c ε A θ u :=
      le_min (w_ge_out H hu huT) (w_ge_out H (neg_ne_zero.2 hu) (LT_neg' huT))
    have h2 := dd_ge_A H hv
    have h3 : ε * A ^ 3 * A ≤ dd c ε A θ u * dd c ε A θ v :=
      mul_le_mul h1 h2 hA.le (dd_pos H u).le
    have h4 : 0 ≤ (c - 1) * (dd c ε A θ u * dd c ε A θ v) :=
      mul_nonneg (by linarith) (mul_pos (dd_pos H u) (dd_pos H v)).le
    nlinarith [pow_pos hA 3, mul_le_mul_of_nonneg_right e (pow_pos hA 3).le]
  by_cases hxT : x ∈ LT
  · by_cases hyT : y ∈ LT
    · exact val_LT_dty H hxT hyT
    · refine (DD_le H x y).trans ?_
      rw [mul_comm (dd c ε A θ x)]; exact big y x hy hyT hx
  · exact (DD_le H x y).trans (big x y hx hxT hy)

lemma ty_1 : ty 1 = .P1 := by decide
lemma ty_10 : ty 10 = .P1 := by decide
lemma ty_100 : ty 100 = .P1 := by decide
lemma ty_m1 : ty (-1) = .N1 := by decide
lemma ty_m10 : ty (-10) = .N1 := by decide
lemma ty_11 : ty 11 = .S2 := by decide
lemma ty_m11 : ty (-11) = .S2 := by decide
lemma ty_9 : ty 9 = .D2 := by decide
lemma ty_m9 : ty (-9) = .D2 := by decide
lemma ty_m89 : ty (-89) = .PG := by decide
lemma ty_91 : ty 91 = .PG := by decide
lemma ty_109 : ty 109 = .PG := by decide
lemma ty_m111 : ty (-111) = .NG := by decide

/-- [Định lý threshold, bước (i)]
`sup_{x,y ≠ 0} D(x,y)/(2 d(x) d(y)) = c`, đạt tại `(g₁,g₂) = (1,10)`; theo \eqref{bil} suy ra
`C_{w_θ} = max{1, c} = c`. -/
theorem bil_sup (H : Hyp c ε A θ) :
    IsGreatest {r | ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧
      r = DD c ε A θ x y / (2 * (dd c ε A θ x * dd c ε A θ y))} c := by
  have hA := H.A_pos
  constructor
  · refine ⟨1, 10, by decide, by decide, ?_⟩
    have h1 : dd c ε A θ 1 = A := by
      rw [dd_LT H (by decide)]; simp [ty_1, dty, val, kap, deg]
    have h2 : dd c ε A θ 10 = A := by
      rw [dd_LT H (by decide)]; simp [ty_10, dty, val, kap, deg]
    have hD : DD c ε A θ 1 10 = 2 * c * (A * A) := by
      unfold DD w
      norm_num [ty_11, ty_m9, ty_9, ty_m11, val, kap, deg]
      ring
    rw [h1, h2, hD]
    have : (0:ℝ) < 2 * (A * A) := by positivity
    rw [eq_div_iff this.ne']; ring
  · rintro r ⟨x, y, hx, hy, rfl⟩
    have hp : 0 < 2 * (dd c ε A θ x * dd c ε A θ y) :=
      mul_pos two_pos (mul_pos (dd_pos H x) (dd_pos H y))
    rw [div_le_iff₀ hp]
    linarith [D_bound H hx hy]

/-! ## Tích hai nguyên tử: `C_{w_θ} = c` -/

lemma wnn (H : Hyp c ε A θ) : ∀ n, 0 ≤ w c ε A θ n := fun n => (H.w_pos n).le

lemma w0 : w c ε A θ 0 = 1 := by simp [w, ty_zero, val, kap, deg]

theorem pair_bound (H : Hyp c ε A θ) (x y : ℤ) :
    nrm (w c ε A θ) (pair x y) ≤ c * (w c ε A θ x * w c ε A θ y) := by
  have hc := H.hc
  by_cases hx : x = 0
  · subst hx
    rw [pair_zero_left, nrm_single (wnn H), w0]
    have := H.w_pos y; simp only [abs_one, one_mul]; nlinarith
  by_cases hy : y = 0
  · subst hy
    rw [pair_zero_right, nrm_single (wnn H), w0]
    have := H.w_pos x; simp only [abs_one, one_mul, mul_one]; nlinarith
  have h1 := nrm_pair_le (wnn H) x y
  have h2 := D_bound H hx hy
  have h3 : dd c ε A θ x * dd c ε A θ y ≤ w c ε A θ x * w c ε A θ y :=
    mul_le_mul (min_le_left _ _) (min_le_left _ _) (dd_pos H y).le (H.w_pos x).le
  unfold DD at h2
  nlinarith

lemma nrm_pair_1_10 (H : Hyp c ε A θ) :
    nrm (w c ε A θ) (pair 1 10) = c * (w c ε A θ 1 * w c ε A θ 10) := by
  refine le_antisymm (pair_bound H 1 10) ?_
  refine le_trans ?_ (nrm_ge (wnn H) _ ({11, -9, 9, -11} : Finset ℤ))
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pair, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply,
    Finsupp.single_apply, smul_eq_mul]
  norm_num [w, ty_1, ty_10, ty_11, ty_m9, ty_9, ty_m11, val, kap, deg]
  have := H.A_pos
  nlinarith [sq_nonneg A]

/-- [Định lý threshold, bước (i)] Với tích hai nguyên tử \eqref{two} và \eqref{atoms}:
`C_{w_θ} = sup_{x,y} ‖e_x⋆e_y‖_{1,w}/(w(x)w(y)) = c`, đạt tại `(1,10)`. -/
theorem C_eq (H : Hyp c ε A θ) :
    IsGreatest {r | ∃ x y : ℤ, r = nrm (w c ε A θ) (pair x y) / (w c ε A θ x * w c ε A θ y)} c := by
  constructor
  · refine ⟨1, 10, ?_⟩
    rw [nrm_pair_1_10 H]
    exact (mul_div_cancel_right₀ c (mul_pos (H.w_pos 1) (H.w_pos 10)).ne').symm
  · rintro r ⟨x, y, rfl⟩
    have hp : 0 < w c ε A θ x * w c ε A θ y := mul_pos (H.w_pos x) (H.w_pos y)
    rw [div_le_iff₀ hp]
    exact pair_bound H x y

/-! ## Tích ba nguyên tử: `ν₃ = max{c, (θ+3t)/2}` -/

def LTr : List (Ty × Ty × Ty × Ty) :=
  [(.P1, .O, .P1, .P1), (.O, .O, .P1, .P1), (.O, .N1, .N1, .N1), (.O, .O, .N1, .N1),
   (.P1, .O, .O, .P1), (.P1, .O, .P1, .O), (.PG, .NG, .PG, .PG), (.O, .N1, .N1, .O),
   (.O, .N1, .O, .N1), (.O, .O, .O, .O), (.N1, .N1, .O, .N1), (.N1, .N1, .O, .O),
   (.P1, .P1, .P1, .O), (.P1, .P1, .O, .O), (.N1, .O, .O, .N1), (.O, .P1, .P1, .O),
   (.PG, .PG, .PG, .NG), (.N1, .N1, .N1, .O), (.P1, .P1, .O, .P1), (.N1, .O, .N1, .O),
   (.O, .P1, .O, .P1), (.PG, .PG, .NG, .PG), (.O, .P1, .P1, .P1), (.N1, .O, .N1, .N1),
   (.NG, .PG, .PG, .PG)]

lemma Tr_types : ∀ x ∈ LT1, ∀ y ∈ LT1, ∀ z ∈ LT1,
    (ty (x + y - z), ty (-x - y - z), ty (x - y + z), ty (-x + y + z)) ∈ LTr := by
  decide +kernel

/-- `ν₃` của `w_θ` theo \eqref{range:construction} -/
noncomputable def nu3 (c θ : ℝ) : ℝ := max c ((θ + 3 * (c - 1)) / 2)

lemma Tr_all (H : Hyp c ε A θ) : ∀ p ∈ LTr,
    (val c ε A θ p.1 + val c ε A θ p.2.1 + val c ε A θ p.2.2.1 + val c ε A θ p.2.2.2) / 2 ≤
      nu3 c θ * A ^ 3 := by
  have hc := H.hc; have hε0 := H.hε0; have hε1 := H.hε1; have hεt := H.hεt
  have hθ2 := H.hθ2
  have n1 : c * A ^ 3 ≤ nu3 c θ * A ^ 3 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos H.A_pos 3).le
  have n2 : (θ + 3 * (c - 1)) / 2 * A ^ 3 ≤ nu3 c θ * A ^ 3 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos H.A_pos 3).le
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, h1, i1, j1, k1⟩ := hint_pack H 1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, h2, i2, j2, k2⟩ := hint_pack H 2
  obtain ⟨a3, b3, c3, d3, e3, f3, g3, h3, i3, j3, k3⟩ := hint_pack H 3
  simp only [pow_one] at *
  simp only [LTr, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    val, kap, deg, pow_one, one_mul]
  repeat' apply And.intro
  all_goals first | linarith | nlinarith

lemma T3_zero_z (W : ℤ → ℝ) (x y : ℤ) :
    (W (x+y-0) + W (-x-y-0) + W (x-y+0) + W (-x+y+0)) / 2 =
      (W (x+y) + W (x-y) + W (-x+y) + W (-x-y)) / 2 := by
  simp only [sub_zero, add_zero]; ring

lemma T3_zero_y (W : ℤ → ℝ) (x z : ℤ) :
    (W (x+0-z) + W (-x-0-z) + W (x-0+z) + W (-x+0+z)) / 2 =
      (W (x+z) + W (x-z) + W (-x+z) + W (-x-z)) / 2 := by
  simp only [sub_zero, add_zero]; ring

lemma T3_zero_x (W : ℤ → ℝ) (y z : ℤ) :
    (W (0+y-z) + W (-0-y-z) + W (0-y+z) + W (-0+y+z)) / 2 =
      (W (y+z) + W (y-z) + W (-y+z) + W (-y-z)) / 2 := by
  simp only [zero_add, neg_zero, zero_sub]; ring

/-- Cận trên cho nửa tổng bốn trọng của ba chỉ số khác không. -/
theorem T3_bound (H : Hyp c ε A θ) {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (w c ε A θ (x+y-z) + w c ε A θ (-x-y-z) + w c ε A θ (x-y+z) + w c ε A θ (-x+y+z)) / 2 ≤
      nu3 c θ * (w c ε A θ x * w c ε A θ y * w c ε A θ z) := by
  have hc := H.hc; have hA := H.A_pos
  have hν : c ≤ nu3 c θ := le_max_left _ _
  have hwx := H.w_pos x; have hwy := H.w_pos y; have hwz := H.w_pos z
  -- ba chỉ số khác không
  have hν0 : 0 ≤ nu3 c θ := by linarith
  by_cases hall : x ∈ LT1 ∧ y ∈ LT1 ∧ z ∈ LT1
  · obtain ⟨h1, h2, h3⟩ := hall
    have hcase := Tr_all H _ (Tr_types x h1 y h2 z h3)
    have hprod : A ^ 3 ≤ w c ε A θ x * w c ε A θ y * w c ε A θ z := by
      have a := w_ge_A H hx; have b := w_ge_A H hy; have d := w_ge_A H hz
      have : A * A ≤ w c ε A θ x * w c ε A θ y := mul_le_mul a b hA.le hwx.le
      calc A ^ 3 = (A * A) * A := by ring
        _ ≤ _ := mul_le_mul this d hA.le (mul_pos hwx hwy).le
    have := mul_le_mul_of_nonneg_left hprod hν0
    dsimp only at hcase
    unfold w at this ⊢
    linarith
  · -- một chỉ số có bậc ít nhất hai: `w ≥ 2bA`
    have hbig : ∀ u : ℤ, u ≠ 0 → u ∉ LT1 → 2 * (c + 1) * A ≤ w c ε A θ u := by
      intro u hu huT
      have e := H.eA; have t := H.tA; have o := H.oneA; have hθ := H.hθ1
      have hA2 : A ≤ A ^ 2 := by nlinarith [H.A1]
      unfold w val
      rcases ty_out1 hu huT with h | h | h | h | h <;> rw [h] <;> simp only [kap, deg, one_mul]
      · nlinarith [mul_le_mul_of_nonneg_right o hA.le]
      · nlinarith [mul_le_mul_of_nonneg_right t hA.le]
      · nlinarith [mul_le_mul_of_nonneg_right hθ (pow_pos hA 3).le,
          mul_le_mul_of_nonneg_right e (pow_pos hA 2).le,
          mul_le_mul_of_nonneg_left hA2 (by linarith : (0:ℝ) ≤ 2 * (c + 1))]
      · nlinarith [mul_le_mul_of_nonneg_right t (pow_pos hA 2).le,
          mul_le_mul_of_nonneg_left hA2 (by linarith : (0:ℝ) ≤ 2 * (c + 1))]
      · nlinarith [mul_le_mul_of_nonneg_right e (pow_pos hA 2).le,
          mul_le_mul_of_nonneg_left hA2 (by linarith : (0:ℝ) ≤ 2 * (c + 1))]
    have hsum : (w c ε A θ (x+y-z) + w c ε A θ (-x-y-z) + w c ε A θ (x-y+z) +
        w c ε A θ (-x+y+z)) / 2 ≤ 2 * (c + 1) * A ^ 3 := by
      linarith [H.w_le (x+y-z), H.w_le (-x-y-z), H.w_le (x-y+z), H.w_le (-x+y+z)]
    have hprod : 2 * (c + 1) * A ^ 3 ≤ w c ε A θ x * w c ε A θ y * w c ε A θ z := by
      have a := w_ge_A H hx; have b := w_ge_A H hy; have d := w_ge_A H hz
      have hb : 0 < 2 * (c + 1) * A := mul_pos (by linarith) hA
      rcases not_and_or.1 hall with h | h
      · have e := hbig x hx h
        have : 2 * (c + 1) * A * A ≤ w c ε A θ x * w c ε A θ y := mul_le_mul e b hA.le hwx.le
        calc 2 * (c + 1) * A ^ 3 = (2 * (c + 1) * A * A) * A := by ring
          _ ≤ _ := mul_le_mul this d hA.le (mul_pos hwx hwy).le
      rcases not_and_or.1 h with h | h
      · have e := hbig y hy h
        have : A * (2 * (c + 1) * A) ≤ w c ε A θ x * w c ε A θ y := mul_le_mul a e hb.le hwx.le
        calc 2 * (c + 1) * A ^ 3 = (A * (2 * (c + 1) * A)) * A := by ring
          _ ≤ _ := mul_le_mul this d hA.le (mul_pos hwx hwy).le
      · have e := hbig z hz h
        have : A * A ≤ w c ε A θ x * w c ε A θ y := mul_le_mul a b hA.le hwx.le
        calc 2 * (c + 1) * A ^ 3 = (A * A) * (2 * (c + 1) * A) := by ring
          _ ≤ _ := mul_le_mul this e hb.le (mul_pos hwx hwy).le
    have h1 : 0 ≤ (nu3 c θ - 1) * (w c ε A θ x * w c ε A θ y * w c ε A θ z) :=
      mul_nonneg (by linarith) (mul_pos (mul_pos hwx hwy) hwz).le
    nlinarith

theorem trip_bound (H : Hyp c ε A θ) (x y z : ℤ) :
    nrm (w c ε A θ) (trip x y z) ≤ nu3 c θ * (w c ε A θ x * w c ε A θ y * w c ε A θ z) := by
  have hc := H.hc; have hA := H.A_pos
  have hν : c ≤ nu3 c θ := le_max_left _ _
  have hwx := H.w_pos x; have hwy := H.w_pos y; have hwz := H.w_pos z
  have hW := wnn H
  -- two dữ kiện cho trường hợp có đúng một chỉ số bằng không
  have one0 : ∀ u v : ℤ, u ≠ 0 → v ≠ 0 →
      DD c ε A θ u v / 2 ≤ nu3 c θ * (w c ε A θ u * w c ε A θ v) := by
    intro u v hu hv
    have h2 := D_bound H hu hv
    have h3 : dd c ε A θ u * dd c ε A θ v ≤ w c ε A θ u * w c ε A θ v :=
      mul_le_mul (min_le_left _ _) (min_le_left _ _) (dd_pos H v).le (H.w_pos u).le
    have h4 := mul_le_mul_of_nonneg_right hν (mul_pos (H.w_pos u) (H.w_pos v)).le
    nlinarith
  by_cases hz : z = 0
  · subst hz
    by_cases hy : y = 0
    · subst hy; rw [trip_x00, nrm_single hW, w0]; simp only [abs_one, one_mul, mul_one]; nlinarith
    by_cases hx : x = 0
    · subst hx; rw [trip_0y0, nrm_single hW, w0]; simp only [abs_one, one_mul, mul_one]; nlinarith
    have := nrm_trip_le hW x y 0
    rw [T3_zero_z (w c ε A θ) x y] at this
    have h := one0 x y hx hy
    unfold DD at h
    rw [w0, mul_one]; linarith
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · subst hx; rw [trip_00z, nrm_single hW, w0]; simp only [abs_one, one_mul]; nlinarith
    have := nrm_trip_le hW x 0 z
    rw [T3_zero_y (w c ε A θ) x z] at this
    have h := one0 x z hx hz
    unfold DD at h
    rw [w0, mul_one]; nlinarith
  by_cases hx : x = 0
  · subst hx
    have := nrm_trip_le hW 0 y z
    rw [T3_zero_x (w c ε A θ) y z] at this
    have h := one0 y z hy hz
    unfold DD at h
    rw [w0, one_mul]; linarith
  exact (nrm_trip_le hW x y z).trans (T3_bound H hx hy hz)

lemma nrm_trip_1_10_100 (H : Hyp c ε A θ) :
    nrm (w c ε A θ) (trip 1 10 100) =
      (θ + 3 * (c - 1)) / 2 * (w c ε A θ 1 * w c ε A θ 10 * w c ε A θ 100) := by
  have hle : (θ + 3 * (c - 1)) / 2 * (w c ε A θ 1 * w c ε A θ 10 * w c ε A θ 100) ≤
      nrm (w c ε A θ) (trip 1 10 100) := by
    refine le_trans ?_ (nrm_ge (wnn H) _ ({-89, -111, 91, 109} : Finset ℤ))
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [trip, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.single_apply, smul_eq_mul]
    norm_num [w, ty_1, ty_10, ty_100, ty_m89, ty_m111, ty_91, ty_109, val, kap, deg]
    have := H.hθ1; have := H.hε0
    linarith
  refine le_antisymm ?_ hle
  have h := nrm_trip_le (wnn H) 1 10 100
  norm_num [w, ty_1, ty_10, ty_100, ty_m89, ty_m111, ty_91, ty_109, val, kap, deg] at h ⊢
  linarith

lemma nrm_trip_0_1_10 (H : Hyp c ε A θ) :
    nrm (w c ε A θ) (trip 0 1 10) = c * (w c ε A θ 0 * w c ε A θ 1 * w c ε A θ 10) := by
  have hle : c * (w c ε A θ 0 * w c ε A θ 1 * w c ε A θ 10) ≤ nrm (w c ε A θ) (trip 0 1 10) := by
    refine le_trans ?_ (nrm_ge (wnn H) _ ({-9, -11, 9, 11} : Finset ℤ))
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [trip, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.single_apply, smul_eq_mul]
    norm_num [w, ty_zero, ty_1, ty_10, ty_m9, ty_m11, ty_9, ty_11, val, kap, deg]
    have := H.hc
    linarith
  refine le_antisymm ?_ hle
  have h := nrm_trip_le (wnn H) 0 1 10
  norm_num [w, ty_zero, ty_1, ty_10, ty_m9, ty_m11, ty_9, ty_11, val, kap, deg] at h ⊢
  have := H.hc
  linarith

/-- [Định lý threshold, bước (ii)] Với tích ba nguyên tử \eqref{odd:triple} và \eqref{atoms}:
`ν₃(w_θ) = sup ‖e_x⋆e_y⋆e_z‖/(w(x)w(y)w(z)) = max{c, (θ+3t)/2}`
(đạt tại `(g₁,g₂,g₃)` hoặc tại `(0,g₁,g₂)`). -/
theorem nu3_eq (H : Hyp c ε A θ) :
    IsGreatest {r | ∃ x y z : ℤ, r = nrm (w c ε A θ) (trip x y z) /
      (w c ε A θ x * w c ε A θ y * w c ε A θ z)} (nu3 c θ) := by
  constructor
  · rcases le_total c ((θ + 3 * (c - 1)) / 2) with h | h
    · refine ⟨1, 10, 100, ?_⟩
      rw [nrm_trip_1_10_100 H, nu3, max_eq_right h]
      exact (mul_div_cancel_right₀ _
        (mul_pos (mul_pos (H.w_pos 1) (H.w_pos 10)) (H.w_pos 100)).ne').symm
    · refine ⟨0, 1, 10, ?_⟩
      rw [nrm_trip_0_1_10 H, nu3, max_eq_left h]
      exact (mul_div_cancel_right₀ _
        (mul_pos (mul_pos (H.w_pos 0) (H.w_pos 1)) (H.w_pos 10)).ne').symm
  · rintro r ⟨x, y, z, rfl⟩
    have hp : 0 < w c ε A θ x * w c ε A θ y * w c ε A θ z :=
      mul_pos (mul_pos (H.w_pos x) (H.w_pos y)) (H.w_pos z)
    rw [div_le_iff₀ hp]
    exact trip_bound H x y z

end S3b


/-!
# Nhóm S3b, phần 2: hệ số đổi chuẩn `K_w`, chọn tham số và Ví dụ `explicit`

Các bổ đề thực thuần túy dùng trong bước (iii) và đoạn cuối của chứng minh Định lý `threshold`,
và các phép so sánh số của Ví dụ `explicit`.
-/

namespace S3b

/-- [Định lý threshold, bước (iii)] Từ \eqref{lambda}: nếu `ν₁ = 1`, `ν₂ = c`, `ν₃ = n₃ ≥ c`
và `ν_k ≤ n₃` với mọi `k ≥ 4`, thì `K = sup_k ν_k^{1/k} = max{√c, n₃^{1/3}}`. -/
theorem K_formula (ν : ℕ → ℝ) (c n3 : ℝ) (hc : 1 ≤ c) (hn3 : c ≤ n3)
    (h1 : ν 1 = 1) (h2 : ν 2 = c) (h3 : ν 3 = n3)
    (h4 : ∀ k, 4 ≤ k → 0 ≤ ν k ∧ ν k ≤ n3) :
    (⨆ k : ℕ, ν (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) = max (Real.sqrt c) (n3 ^ ((3 : ℝ)⁻¹)) := by
  set M := max (Real.sqrt c) (n3 ^ ((3 : ℝ)⁻¹)) with hMdef
  have hn0 : 0 ≤ n3 := by linarith
  have hs1 : 1 ≤ Real.sqrt c := by
    have := Real.sqrt_le_sqrt hc; rwa [Real.sqrt_one] at this
  have hM1 : 1 ≤ M := le_max_of_le_left hs1
  have hM0 : 0 ≤ M := by linarith
  have e3 : (n3 ^ ((3 : ℝ)⁻¹)) ^ 3 = n3 := by
    have := Real.rpow_inv_natCast_pow (x := n3) (n := 3) hn0 (by norm_num)
    simpa using this
  have key : ∀ k : ℕ, 0 ≤ ν (k + 1) ∧ ν (k + 1) ≤ M ^ (k + 1) := by
    intro k
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k
      · simp only [zero_add, h1, pow_one]; exact ⟨zero_le_one, hM1⟩
      · simp only [Nat.reduceAdd, h2]
        refine ⟨by linarith, ?_⟩
        calc c = Real.sqrt c ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) (le_max_left _ _) 2
      · simp only [Nat.reduceAdd, h3]
        refine ⟨hn0, ?_⟩
        calc n3 = (n3 ^ ((3 : ℝ)⁻¹)) ^ 3 := e3.symm
          _ ≤ M ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg hn0 _) (le_max_right _ _) 3
    · obtain ⟨a, b⟩ := h4 (k + 1) (by omega)
      refine ⟨a, b.trans ?_⟩
      calc n3 = (n3 ^ ((3 : ℝ)⁻¹)) ^ 3 := e3.symm
        _ ≤ M ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg hn0 _) (le_max_right _ _) 3
        _ ≤ M ^ (k + 1) := pow_le_pow_right₀ hM1 (by omega)
  have upper : ∀ k : ℕ, ν (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹) ≤ M := by
    intro k
    obtain ⟨a, b⟩ := key k
    calc ν (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹) ≤ (M ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow a b (by positivity)
      _ = M := Real.pow_rpow_inv_natCast hM0 (by omega)
  have hb : BddAbove (Set.range fun k : ℕ => ν (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) :=
    ⟨M, by rintro _ ⟨k, rfl⟩; exact upper k⟩
  refine le_antisymm (ciSup_le upper) (max_le ?_ ?_)
  · have e : ν (1 + 1) ^ (((1 + 1 : ℕ) : ℝ)⁻¹) = Real.sqrt c := by
      rw [Real.sqrt_eq_rpow]; norm_num [h2]
    calc Real.sqrt c = ν (1 + 1) ^ (((1 + 1 : ℕ) : ℝ)⁻¹) := e.symm
      _ ≤ _ := le_ciSup hb 1
  · have e : ν (2 + 1) ^ (((2 + 1 : ℕ) : ℝ)⁻¹) = n3 ^ ((3 : ℝ)⁻¹) := by norm_num [h3]
    calc n3 ^ ((3 : ℝ)⁻¹) = ν (2 + 1) ^ (((2 + 1 : ℕ) : ℝ)⁻¹) := e.symm
      _ ≤ _ := le_ciSup hb 2

/-- `max{√c, (max{c,X})^{1/3}} = max{√c, X^{1/3}}` khi `c ≥ 1`, `X ≥ 0`
(nên hai cách viết của `K_{w_θ}` trong \eqref{range:construction} trùng nhau). -/
theorem max_root (c X : ℝ) (hc : 1 ≤ c) (hX : 0 ≤ X) :
    max (Real.sqrt c) ((max c X) ^ ((3 : ℝ)⁻¹)) = max (Real.sqrt c) (X ^ ((3 : ℝ)⁻¹)) := by
  rcases le_total c X with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h]
    have hs : c ^ ((3 : ℝ)⁻¹) ≤ Real.sqrt c := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
    have hx : X ^ ((3 : ℝ)⁻¹) ≤ c ^ ((3 : ℝ)⁻¹) := Real.rpow_le_rpow hX h (by norm_num)
    rw [max_eq_left hs, max_eq_left (hx.trans hs)]

/-- `q < (2c-1)^{1/3}` với `q ≥ 0` kéo theo `q³ < 2c-1`. -/
lemma cube_lt_of_lt_root {c q : ℝ} (hc : 1 < c) (hq0 : 0 ≤ q)
    (hq : q < (2 * c - 1) ^ ((3 : ℝ)⁻¹)) : q ^ 3 < 2 * c - 1 := by
  have h0 : (0 : ℝ) ≤ 2 * c - 1 := by linarith
  have := pow_lt_pow_left₀ hq hq0 (by norm_num : (3 : ℕ) ≠ 0)
  have e := Real.rpow_inv_natCast_pow (x := 2 * c - 1) (n := 3) h0 (by norm_num)
  simp only [Nat.cast_ofNat] at e
  rwa [e] at this

/-- [Định lý threshold, đoạn cuối] Chọn tham số: với `1 < c`, `√c ≤ q`, `q³ < 2c-1`,
lấy `0 < ε < min(r, t², 2c-1-q³)`, `A = 2b/ε²`, `θ = 2q³ - 3t`. Khi đó các giả thiết
`0<ε<min(1,t,t²)`, `ε²A ≥ 2b`, `ε ≤ θ ≤ b-2ε` đều đúng, `(θ+3t)/2 = q³` và `c ≤ q³`. -/
theorem choose_params (c q : ℝ) (hc : 1 < c) (hq : Real.sqrt c ≤ q) (hq3 : q ^ 3 < 2 * c - 1) :
    ∃ ε A θ : ℝ, (0 < ε ∧ ε < 1 ∧ ε < c - 1 ∧ ε < (c - 1) ^ 2 ∧ 2 * (c + 1) ≤ ε ^ 2 * A ∧
      ε ≤ θ ∧ θ ≤ c + 1 - 2 * ε) ∧ (θ + 3 * (c - 1)) / 2 = q ^ 3 ∧ c ≤ q ^ 3 := by
  set s := Real.sqrt c with hs
  have hs2 : s ^ 2 = c := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    have := Real.sqrt_le_sqrt hc.le; rwa [Real.sqrt_one] at this
  have hq3s : s ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by linarith) hq 3
  have hcq : c ≤ q ^ 3 := by nlinarith
  have hθ2 : 2 ≤ 2 * q ^ 3 - 3 * (c - 1) := by
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (by linarith : (0:ℝ) ≤ 2 * s + 1)]
  set ε := min (min (1/2) ((c - 1) / 2)) (min ((c - 1) ^ 2 / 2) ((2 * c - 1 - q ^ 3) / 2))
    with hε
  have ht : 0 < c - 1 := by linarith
  have hε0 : 0 < ε := lt_min (lt_min (by norm_num) (by linarith))
    (lt_min (by positivity) (by linarith))
  have a1 : ε ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : ε ≤ (c - 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : ε ≤ (c - 1) ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have a4 : ε ≤ (2 * c - 1 - q ^ 3) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, 2 * (c + 1) / ε ^ 2, 2 * q ^ 3 - 3 * (c - 1), ⟨hε0, by linarith, by linarith,
    by nlinarith [sq_nonneg (c - 1)], ?_, by linarith, by linarith⟩, by ring, hcq⟩
  rw [mul_div_cancel₀ _ (by positivity)]

/-- [Định lý threshold] Với mọi `c > 1`, chọn `θ = ε` cho `(θ+3t)/2 ≤ c^{3/2}`, tức giá trị
`√c` cũng thực hiện được. -/
theorem choose_params_sqrt (c : ℝ) (hc : 1 < c) :
    ∃ ε A θ : ℝ, (0 < ε ∧ ε < 1 ∧ ε < c - 1 ∧ ε < (c - 1) ^ 2 ∧ 2 * (c + 1) ≤ ε ^ 2 * A ∧
      ε ≤ θ ∧ θ ≤ c + 1 - 2 * ε) ∧ (θ + 3 * (c - 1)) / 2 ≤ Real.sqrt c ^ 3 := by
  set s := Real.sqrt c with hs
  have hs2 : s ^ 2 = c := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    have := Real.sqrt_le_sqrt hc.le; rwa [Real.sqrt_one] at this
  set ε := min (1/2) (min ((c - 1) / 2) ((c - 1) ^ 2 / 2)) with hε
  have ht : 0 < c - 1 := by linarith
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have a1 : ε ≤ 1/2 := min_le_left _ _
  have a2 : ε ≤ (c - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : ε ≤ (c - 1) ^ 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, 2 * (c + 1) / ε ^ 2, ε, ⟨hε0, by linarith, by linarith,
    by nlinarith [sq_nonneg (c - 1)], ?_, le_rfl, by linarith⟩, ?_⟩
  · rw [mul_div_cancel₀ _ (by positivity)]
  · nlinarith [mul_nonneg (sq_nonneg (s - 1)) (by linarith : (0:ℝ) ≤ 2 * s + 1)]

/-- `(q³)^{1/3} = q` và `max{√c, q} = q` khi `√c ≤ q`. -/
lemma max_sqrt_cuberoot (c q : ℝ) (hq : Real.sqrt c ≤ q) :
    max (Real.sqrt c) ((q ^ 3) ^ ((3 : ℝ)⁻¹)) = q := by
  have hq0 : 0 ≤ q := (Real.sqrt_nonneg c).trans hq
  have e := Real.pow_rpow_inv_natCast (x := q) (n := 3) hq0 (by norm_num)
  simp only [Nat.cast_ofNat] at e
  rw [e, max_eq_right hq]

lemma max_sqrt_cuberoot' (c X : ℝ) (hc : 0 ≤ c) (hX : 0 ≤ X) (h : X ≤ Real.sqrt c ^ 3) :
    max (Real.sqrt c) (X ^ ((3 : ℝ)⁻¹)) = Real.sqrt c := by
  have e := Real.pow_rpow_inv_natCast (x := Real.sqrt c) (n := 3) (Real.sqrt_nonneg c) (by norm_num)
  simp only [Nat.cast_ofNat] at e
  have : X ^ ((3 : ℝ)⁻¹) ≤ Real.sqrt c := by
    calc X ^ ((3 : ℝ)⁻¹) ≤ (Real.sqrt c ^ 3) ^ ((3 : ℝ)⁻¹) := Real.rpow_le_rpow hX h (by norm_num)
      _ = Real.sqrt c := e
  exact max_eq_left this

/-- [Định lý threshold, bước (iii)] Với `k = m+4 ≥ 4` chỉ số khác không (mỗi trọng `≥ A`,
mỗi trọng đầu ra `≤ bA³`, tổng môđun hệ số `2^{⌊k/2⌋}` theo \eqref{signs}):
`2^{⌊k/2⌋} b A^{3-k} ≤ 4b/A ≤ 2ε² < c`.
(Bài báo viết `2ε² < 1`; điều này chỉ đúng khi `ε < 1/√2`, nhưng `2ε² < c` là đủ.) -/
theorem high_order (c ε A : ℝ) (hc : 1 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hεt : ε < c - 1)
    (hA : 2 * (c + 1) ≤ ε ^ 2 * A) (m : ℕ) :
    (2 : ℝ) ^ ((m + 4) / 2) * ((c + 1) * A ^ 3) / A ^ (m + 4) ≤ 4 * (c + 1) / A ∧
    4 * (c + 1) / A ≤ 2 * ε ^ 2 ∧ 2 * ε ^ 2 < c := by
  have hA0 : 0 < A := by
    by_contra h; push Not at h
    have : ε ^ 2 * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hA2 : 2 ≤ A := by nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hε0.le hε1.le) hA0.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (pow_pos hA0 _) hA0]
    have h1 : (2 : ℝ) ^ ((m + 4) / 2) ≤ 2 ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ m ≤ A ^ m := pow_le_pow_left₀ (by norm_num) hA2 m
    have h3 : (2 : ℝ) ^ ((m + 4) / 2) ≤ 4 * A ^ m := by
      calc (2 : ℝ) ^ ((m + 4) / 2) ≤ 2 ^ (m + 2) := h1
        _ = 4 * 2 ^ m := by ring
        _ ≤ 4 * A ^ m := by linarith
    have hb : 0 ≤ (c + 1) * A ^ 3 * A := by have := pow_pos hA0 3; positivity
    calc (2 : ℝ) ^ ((m + 4) / 2) * ((c + 1) * A ^ 3) * A
        ≤ (4 * A ^ m) * ((c + 1) * A ^ 3) * A := by
          have := mul_le_mul_of_nonneg_right h3 hb; linarith
      _ = 4 * (c + 1) * A ^ (m + 4) := by ring
  · rw [div_le_iff₀ hA0]; nlinarith
  · nlinarith

/-! ## Ví dụ `explicit`: các phép so sánh số -/

/-- [Ví dụ explicit] `ν₃ = max{2, (27/10+3)/2} = 57/20`. -/
theorem explicit_nu3_value : max (2 : ℝ) ((27/10 + 3 * (2 - 1)) / 2) = 57/20 := by
  rw [max_eq_right (by norm_num)]; norm_num

/-- [Ví dụ explicit] `θ = 1/20`: `ν₃ = max{2, 61/40} = 2`. -/
theorem explicit_nu3_value' : max (2 : ℝ) ((1/20 + 3 * (2 - 1)) / 2) = 2 := by
  rw [max_eq_left (by norm_num)]

/-- [Ví dụ explicit] `K = max{√2, (57/20)^{1/3}} = (57/20)^{1/3} > √2`. -/
theorem explicit_K_value :
    max (Real.sqrt 2) ((57/20 : ℝ) ^ ((3 : ℝ)⁻¹)) = (57/20 : ℝ) ^ ((3 : ℝ)⁻¹) ∧
    Real.sqrt 2 < (57/20 : ℝ) ^ ((3 : ℝ)⁻¹) := by
  have hx0 : 0 ≤ (57/20 : ℝ) ^ ((3 : ℝ)⁻¹) := Real.rpow_nonneg (by norm_num) _
  have e3 : ((57/20 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 3 = 57/20 := by
    have := Real.rpow_inv_natCast_pow (x := (57/20 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    simpa using this
  have hlt : Real.sqrt 2 < (57/20 : ℝ) ^ ((3 : ℝ)⁻¹) := by
    by_contra h; push Not at h
    have h6 := pow_le_pow_left₀ hx0 h 6
    have l : ((57/20 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 6 = (57/20) ^ 2 := by
      rw [show ((57/20 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 6 = (((57/20 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 3) ^ 2 by ring, e3]
    have r : Real.sqrt 2 ^ 6 = 8 := by
      rw [show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]; norm_num
    rw [l, r] at h6; norm_num at h6
  exact ⟨max_eq_right hlt.le, hlt⟩

/-- [Ví dụ explicit] `θ = 1/20`: `K = max{√2, 2^{1/3}} = √2`. -/
theorem explicit_K_value' : max (Real.sqrt 2) ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) = Real.sqrt 2 := by
  have hx0 : 0 ≤ (2 : ℝ) ^ ((3 : ℝ)⁻¹) := Real.rpow_nonneg (by norm_num) _
  have e3 : ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 3 = 2 := by
    have := Real.rpow_inv_natCast_pow (x := (2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    simpa using this
  refine max_eq_left ?_
  by_contra h; push Not at h
  have h6 := pow_lt_pow_left₀ h (Real.sqrt_nonneg 2) (by norm_num : (6 : ℕ) ≠ 0)
  have l : ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 6 = 2 ^ 2 := by
    rw [show ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 6 = (((2 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 3) ^ 2 by ring, e3]
  have r : Real.sqrt 2 ^ 6 = 8 := by
    rw [show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rw [l, r] at h6; norm_num at h6

/-- Bất đẳng thức `2c-1 > c^{3/2} ⇔ 1 < c < (3+√5)/2` (cuối chứng minh Định lý `odd:sharp`,
dùng để tách hai trường hợp của \eqref{range:K}); dạng `s = √c`:
`2s²-1 > s³ ⇔ (s-1)(s²-s-1) < 0`. -/
theorem split_identity (s : ℝ) : (2 * s ^ 2 - 1) - s ^ 3 = -((s - 1) * (s ^ 2 - s - 1)) := by ring

end S3b



/-! ## Phần 3: các kết luận của Định lý `threshold` và Ví dụ `explicit` -/

namespace S3b

variable {c ε A θ : ℝ}

/-- Trọng dựng được không bao giờ đạt `2c-1`: `ν₃(w_θ) < 2c-1` (phù hợp Mệnh đề `strict`). -/
theorem nu3_lt (H : Hyp c ε A θ) : nu3 c θ < 2 * c - 1 :=
  max_lt (by linarith [H.hc]) (by linarith [H.hθ2, H.hε0])

/-- [Định lý threshold, \eqref{range:construction}, công thức cuối] Nếu dãy chuẩn đa tuyến tính
`ν_k` của `w_θ` thỏa `ν₁ = 1`, `ν₂ = C_{w_θ} = c`, `ν₃ = max{c,(θ+3t)/2}` (đã chứng minh ở
`C_eq`, `nu3_eq`) và `ν_k ≤ ν₃` với `k ≥ 4` (bước (iii): bỏ đơn vị và `high_order`), thì
theo \eqref{lambda}: `K_{w_θ} = max{√c, ((θ+3t)/2)^{1/3}}`. -/
theorem K_wθ (H : Hyp c ε A θ) (ν : ℕ → ℝ) (h1 : ν 1 = 1) (h2 : ν 2 = c)
    (h3 : ν 3 = nu3 c θ) (h4 : ∀ k, 4 ≤ k → 0 ≤ ν k ∧ ν k ≤ nu3 c θ) :
    (⨆ k : ℕ, ν (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) =
      max (Real.sqrt c) (((θ + 3 * (c - 1)) / 2) ^ ((3 : ℝ)⁻¹)) := by
  rw [K_formula ν c (nu3 c θ) H.hc.le (le_max_left _ _) h1 h2 h3 h4, nu3,
    max_root c _ H.hc.le (by linarith [H.hθ1, H.hε0, H.hc])]

lemma Hyp.of_params {c ε A θ : ℝ} (hc : 1 < c)
    (h : 0 < ε ∧ ε < 1 ∧ ε < c - 1 ∧ ε < (c - 1) ^ 2 ∧ 2 * (c + 1) ≤ ε ^ 2 * A ∧
      ε ≤ θ ∧ θ ≤ c + 1 - 2 * ε) : Hyp c ε A θ :=
  ⟨hc, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- [Định lý threshold] Mỗi `q ∈ [√c, (2c-1)^{1/3})` (với `c > 1`) được thực hiện:
có trọng `w_θ` (bị chặn, hằng ngoài tập hữu hạn) với `C_{w_θ} = c`, `ν₃ = q³` và
`max{√c, ν₃^{1/3}} = q`; cùng với \eqref{lambda} và bước (iii) ta được `K_{w_θ} = q`. -/
theorem threshold_realize (c q : ℝ) (hc : 1 < c) (hq : Real.sqrt c ≤ q)
    (hq3 : q < (2 * c - 1) ^ ((3 : ℝ)⁻¹)) :
    ∃ ε A θ : ℝ, Hyp c ε A θ ∧
      IsGreatest {r | ∃ x y : ℤ, r = nrm (w c ε A θ) (pair x y) /
        (w c ε A θ x * w c ε A θ y)} c ∧
      IsGreatest {r | ∃ x y z : ℤ, r = nrm (w c ε A θ) (trip x y z) /
        (w c ε A θ x * w c ε A θ y * w c ε A θ z)} (q ^ 3) ∧
      max (Real.sqrt c) ((nu3 c θ) ^ ((3 : ℝ)⁻¹)) = q ∧
      (∀ ν : ℕ → ℝ, ν 1 = 1 → ν 2 = c → ν 3 = nu3 c θ → (∀ k, 4 ≤ k → 0 ≤ ν k ∧ ν k ≤ nu3 c θ) →
        (⨆ k : ℕ, ν (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) = q) := by
  have hq0 : 0 ≤ q := (Real.sqrt_nonneg c).trans hq
  obtain ⟨ε, A, θ, hp, hθq, hcq⟩ := choose_params c q hc hq (cube_lt_of_lt_root hc hq0 hq3)
  have H := Hyp.of_params hc hp
  have hn : nu3 c θ = q ^ 3 := by unfold nu3; rw [hθq, max_eq_right hcq]
  refine ⟨ε, A, θ, H, C_eq H, hn ▸ nu3_eq H, by rw [hn]; exact max_sqrt_cuberoot c q hq, ?_⟩
  intro ν h1 h2 h3 h4
  rw [K_wθ H ν h1 h2 h3 h4, hθq]
  exact max_sqrt_cuberoot c q hq

/-- [Định lý threshold] Giá trị `√c` cũng được thực hiện với mọi `c > 1` (lấy `θ = ε`). -/
theorem threshold_realize_sqrt (c : ℝ) (hc : 1 < c) :
    ∃ ε A θ : ℝ, Hyp c ε A θ ∧
      IsGreatest {r | ∃ x y : ℤ, r = nrm (w c ε A θ) (pair x y) /
        (w c ε A θ x * w c ε A θ y)} c ∧
      max (Real.sqrt c) ((nu3 c θ) ^ ((3 : ℝ)⁻¹)) = Real.sqrt c ∧
      (∀ ν : ℕ → ℝ, ν 1 = 1 → ν 2 = c → ν 3 = nu3 c θ → (∀ k, 4 ≤ k → 0 ≤ ν k ∧ ν k ≤ nu3 c θ) →
        (⨆ k : ℕ, ν (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) = Real.sqrt c) := by
  obtain ⟨ε, A, θ, hp, hX⟩ := choose_params_sqrt c hc
  have H := Hyp.of_params hc hp
  have hX0 : 0 ≤ (θ + 3 * (c - 1)) / 2 := by linarith [H.hθ1, H.hε0, H.hc]
  have key : max (Real.sqrt c) (((θ + 3 * (c - 1)) / 2) ^ ((3 : ℝ)⁻¹)) = Real.sqrt c :=
    max_sqrt_cuberoot' c _ (by linarith) hX0 hX
  refine ⟨ε, A, θ, H, C_eq H, ?_, ?_⟩
  · rw [nu3, max_root c _ H.hc.le hX0]; exact key
  · intro ν h1 h2 h3 h4
    rw [K_wθ H ν h1 h2 h3 h4]; exact key

/-! ### Trường hợp `c = 1`: trọng bằng `2` ngoài gốc -/

noncomputable def w1 (n : ℤ) : ℝ := if n = 0 then 1 else 2

lemma w1_nn (n : ℤ) : 0 ≤ w1 n := by unfold w1; split_ifs <;> norm_num
lemma w1_pos (n : ℤ) : 0 < w1 n := by unfold w1; split_ifs <;> norm_num
lemma w1_le (n : ℤ) : w1 n ≤ 2 := by unfold w1; split_ifs <;> norm_num
lemma w1_ne {n : ℤ} (h : n ≠ 0) : w1 n = 2 := by simp [w1, h]
lemma w1_zero : w1 0 = 1 := by simp [w1]

/-- [Định lý threshold, `c = 1`] `w(0)=1`, `w = 2` ngoài gốc là trọng dưới nhân. -/
theorem c1_weight : w1 0 = 1 ∧ (∀ n, 1 ≤ w1 n) ∧ ∀ m n, w1 (m + n) ≤ w1 m * w1 n := by
  refine ⟨w1_zero, fun n => by unfold w1; split_ifs <;> norm_num, fun m n => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [w1_zero]
  by_cases hn : n = 0
  · subst hn; simp [w1_zero]
  rw [w1_ne hm, w1_ne hn]; linarith [w1_le (m + n)]

/-- [Định lý threshold, `c = 1`] `C_w = 1`. -/
theorem c1_C : IsGreatest {r | ∃ x y : ℤ, r = nrm w1 (pair x y) / (w1 x * w1 y)} 1 := by
  constructor
  · refine ⟨0, 0, ?_⟩
    rw [pair_zero_left, nrm_single w1_nn, w1_zero]; norm_num
  · rintro r ⟨x, y, rfl⟩
    rw [div_le_iff₀ (mul_pos (w1_pos x) (w1_pos y)), one_mul]
    by_cases hx : x = 0
    · subst hx; rw [pair_zero_left, nrm_single w1_nn, w1_zero]; simp
    by_cases hy : y = 0
    · subst hy; rw [pair_zero_right, nrm_single w1_nn, w1_zero]; simp
    have := nrm_pair_le w1_nn x y
    rw [w1_ne hx, w1_ne hy]
    linarith [w1_le (x + y), w1_le (x - y), w1_le (-x + y), w1_le (-x - y)]

/-- [Định lý threshold, `c = 1`] `ν₃ = 1`. -/
theorem c1_nu3 :
    IsGreatest {r | ∃ x y z : ℤ, r = nrm w1 (trip x y z) / (w1 x * w1 y * w1 z)} 1 := by
  constructor
  · refine ⟨0, 0, 0, ?_⟩
    rw [trip_x00, nrm_single w1_nn, w1_zero]; norm_num
  · rintro r ⟨x, y, z, rfl⟩
    rw [div_le_iff₀ (mul_pos (mul_pos (w1_pos x) (w1_pos y)) (w1_pos z)), one_mul]
    have hT := nrm_trip_le w1_nn x y z
    have b := fun n => w1_le n
    by_cases hz : z = 0
    · subst hz
      by_cases hy : y = 0
      · subst hy; rw [trip_x00, nrm_single w1_nn, w1_zero]; simp
      by_cases hx : x = 0
      · subst hx; rw [trip_0y0, nrm_single w1_nn, w1_zero]; simp
      rw [w1_ne hx, w1_ne hy, w1_zero]
      linarith [b (x + y - 0), b (-x - y - 0), b (x - y + 0), b (-x + y + 0)]
    by_cases hy : y = 0
    · subst hy
      by_cases hx : x = 0
      · subst hx; rw [trip_00z, nrm_single w1_nn, w1_zero]; simp
      rw [w1_ne hx, w1_ne hz, w1_zero]
      linarith [b (x + 0 - z), b (-x - 0 - z), b (x - 0 + z), b (-x + 0 + z)]
    by_cases hx : x = 0
    · subst hx
      simp only [zero_add, neg_zero, zero_sub] at hT
      rw [w1_ne hy, w1_ne hz, w1_zero]
      linarith [b (y - z), b (-y - z), b (-y + z), b (y + z)]
    rw [w1_ne hx, w1_ne hy, w1_ne hz]
    linarith [b (x + y - z), b (-x - y - z), b (x - y + z), b (-x + y + z)]

/-- [Định lý threshold, `c = 1`] `K_w = 1 = √1` (qua \eqref{lambda} với `ν_k ≤ 1`, `k ≥ 4`). -/
theorem c1_K (ν : ℕ → ℝ) (h1 : ν 1 = 1) (h2 : ν 2 = 1) (h3 : ν 3 = 1)
    (h4 : ∀ k, 4 ≤ k → 0 ≤ ν k ∧ ν k ≤ 1) :
    (⨆ k : ℕ, ν (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) = 1 := by
  rw [K_formula ν 1 1 le_rfl le_rfl h1 h2 h3 h4]; simp

/-! ### Ví dụ `explicit` -/

/-- tham số của Ví dụ `explicit`: `c=2`, `ε=1/20`, `A=2400`, `θ=27/10` -/
theorem hyp_explicit : Hyp 2 (1/20) 2400 (27/10) := by
  constructor <;> norm_num

theorem hyp_explicit' : Hyp 2 (1/20) 2400 (1/20) := by
  constructor <;> norm_num

/-- [Ví dụ explicit] `c=2`, `ε=1/20`, `A = 2400 = 2b/ε²`, `θ = 27/10 < b-2ε`:
`C_{w_θ} = 2`, `ν₃ = 57/20`, `max{√2, ν₃^{1/3}} = (57/20)^{1/3} > √2`; và với dãy `ν_k`
thỏa bước (iii), `K_{w_θ} = (57/20)^{1/3}`. -/
theorem explicit :
    (2400 : ℝ) = 2 * (2 + 1) / (1/20) ^ 2 ∧ (27/10 : ℝ) < (2 + 1) - 2 * (1/20) ∧
    IsGreatest {r | ∃ x y : ℤ, r = nrm (w 2 (1/20) 2400 (27/10)) (pair x y) /
      (w 2 (1/20) 2400 (27/10) x * w 2 (1/20) 2400 (27/10) y)} 2 ∧
    IsGreatest {r | ∃ x y z : ℤ, r = nrm (w 2 (1/20) 2400 (27/10)) (trip x y z) /
      (w 2 (1/20) 2400 (27/10) x * w 2 (1/20) 2400 (27/10) y * w 2 (1/20) 2400 (27/10) z)}
      (57/20) ∧
    max (Real.sqrt 2) ((nu3 2 (27/10)) ^ ((3 : ℝ)⁻¹)) = (57/20 : ℝ) ^ ((3 : ℝ)⁻¹) ∧
    Real.sqrt 2 < (57/20 : ℝ) ^ ((3 : ℝ)⁻¹) ∧
    (∀ ν : ℕ → ℝ, ν 1 = 1 → ν 2 = 2 → ν 3 = 57/20 → (∀ k, 4 ≤ k → 0 ≤ ν k ∧ ν k ≤ 57/20) →
      (⨆ k : ℕ, ν (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) = (57/20 : ℝ) ^ ((3 : ℝ)⁻¹)) := by
  have hn : nu3 2 (27/10) = 57/20 := explicit_nu3_value
  refine ⟨by norm_num, by norm_num, C_eq hyp_explicit, hn ▸ nu3_eq hyp_explicit, ?_,
    explicit_K_value.2, ?_⟩
  · rw [hn]; exact explicit_K_value.1
  · intro ν h1 h2 h3 h4
    rw [K_formula ν 2 (57/20) (by norm_num) (by norm_num) h1 h2 h3 h4]
    exact explicit_K_value.1

/-- [Ví dụ explicit] với `θ = 1/20`: `C = 2`, `ν₃ = 2` và `K_{w_θ} = √2`. -/
theorem explicit' :
    IsGreatest {r | ∃ x y : ℤ, r = nrm (w 2 (1/20) 2400 (1/20)) (pair x y) /
      (w 2 (1/20) 2400 (1/20) x * w 2 (1/20) 2400 (1/20) y)} 2 ∧
    IsGreatest {r | ∃ x y z : ℤ, r = nrm (w 2 (1/20) 2400 (1/20)) (trip x y z) /
      (w 2 (1/20) 2400 (1/20) x * w 2 (1/20) 2400 (1/20) y * w 2 (1/20) 2400 (1/20) z)} 2 ∧
    max (Real.sqrt 2) ((nu3 2 (1/20)) ^ ((3 : ℝ)⁻¹)) = Real.sqrt 2 ∧
    (∀ ν : ℕ → ℝ, ν 1 = 1 → ν 2 = 2 → ν 3 = 2 → (∀ k, 4 ≤ k → 0 ≤ ν k ∧ ν k ≤ 2) →
      (⨆ k : ℕ, ν (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) = Real.sqrt 2) := by
  have hn : nu3 2 (1/20) = 2 := explicit_nu3_value'
  refine ⟨C_eq hyp_explicit', by have h := nu3_eq hyp_explicit'; rw [hn] at h; exact h, ?_, ?_⟩
  · rw [hn]; exact explicit_K_value'
  · intro ν h1 h2 h3 h4
    rw [K_formula ν 2 2 (by norm_num) le_rfl h1 h2 h3 h4]
    exact explicit_K_value'

end S3b

/-!
# Định lý 3.8 (threshold): dạng đầy đủ cho `K_w`

Nối phần trên với `bilinBounds`, `KBounds` (định nghĩa trong 2.2, 3.2) và dùng 3.4, 3.6.
-/

namespace S3bRange

open S2S3a.Bilin S2S3a.Sign S2S3a.OddSharp

/-! ### Tổng môđun các hệ số trong (signs) là không quá `2^{⌊k/2⌋}` -/

theorem sum_abs_Er (k : ℕ) : ∑ σ : Fin k → Bool, |Er (lc σ) k| ≤ 2 ^ (k / 2) := by
  have h1 : ∑ σ : Fin k → Bool, |Er (k - lc σ) k| = ∑ σ : Fin k → Bool, |Er (lc σ) k| := by
    rw [← flip.sum_comp (fun σ : Fin k → Bool => |Er (lc σ) k|)]
    simp only [lc_flip]
  have h2 : ∑ σ : Fin k → Bool, (|Er (lc σ) k| + |Er (k - lc σ) k|) ≤
      ∑ _σ : Fin k → Bool, (2 * 2 ^ (k / 2) / 2 ^ k : ℝ) :=
    Finset.sum_le_sum fun σ _ => pair_coef _ _ (lc_le σ)
  rw [Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : ((2 ^ k : ℕ) : ℝ) * (2 * 2 ^ (k / 2) / 2 ^ k) = 2 * 2 ^ (k / 2) := by
    push_cast; field_simp
  rw [h3] at h2; linarith

theorem atoms_le_bdd {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) {B : ℝ} (hB : ∀ n, w n ≤ B) (ms : List ℤ) :
    wn w (hpL (ms.map e)) ≤ 2 ^ (ms.length / 2) * B := by
  have hB0 : 0 ≤ B := (hw 0).trans (hB 0)
  rw [signs]
  refine (wn_sum_le hw _ _).trans ?_
  calc _ ≤ ∑ σ : Fin ms.length → Bool, |Er (lc σ) ms.length| * B := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [wn_smul, wn_e, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
    _ = (∑ σ : Fin ms.length → Bool, |Er (lc σ) ms.length|) * B := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_abs_Er _) hB0

/-- Chuẩn của `e_1 ⋆ e_10 ⋆ e_100`: bốn chỉ số đầu ra đôi một khác nhau. -/
theorem wn_111 (w : ℤ → ℝ) : wn w (hp (hp (e 1) (e 10)) (e 100)) =
    (w (-89) + w (-111) + w 91 + w 109) / 2 := by
  have E : hp (hp (e 1) (e 10)) (e 100) = AddMonoidAlgebra.single (-89) (1 / 2 : ℂ) +
      (AddMonoidAlgebra.single (-111) (-1 / 2 : ℂ) + (AddMonoidAlgebra.single 91 (1 / 2 : ℂ) +
        AddMonoidAlgebra.single 109 (1 / 2 : ℂ))) := by
    rw [hp3_e, show (1:ℤ) + 10 - 100 = -89 by norm_num, show (-1:ℤ) - 10 - 100 = -111 by norm_num,
      show (1:ℤ) - 10 + 100 = 91 by norm_num, show (-1:ℤ) + 10 + 100 = 109 by norm_num]
    simp only [e, smul_sub, smul_add, AddMonoidAlgebra.smul_single', mul_one]
    rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, AddMonoidAlgebra.single_neg]
    abel
  have n1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have n2 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, norm_neg, n1]
  rw [E, wn_single_add, wn_single_add, wn_single_add, wn_single, n1, n2]
  · ring
  · exact notMem_supp_single (by norm_num)
  · exact notMem_supp_single_add (by norm_num) (notMem_supp_single (by norm_num))
  · exact notMem_supp_single_add (by norm_num)
      (notMem_supp_single_add (by norm_num) (notMem_supp_single (by norm_num)))

variable {c ε A θ : ℝ}

theorem one_le (H : S3b.Hyp c ε A θ) : ∀ n, 1 ≤ S3b.w c ε A θ n := (S3b.w_is_weight H).2.1

theorem D_eq (x y : ℤ) : D (S3b.w c ε A θ) x y = S3b.DD c ε A θ x y := by
  unfold D S3b.DD; rw [show -x + y = y - x by ring]

/-- (range:construction) `C_{w_θ} = c`. -/
theorem Cw_eq (H : S3b.Hyp c ε A θ) : IsLeast (bilinBounds (S3b.w c ε A θ)) c := by
  have hL : IsLUB (ratioSet (S3b.w c ε A θ)) c := by
    obtain ⟨⟨x, y, hx, hy, h⟩, hub⟩ := S3b.bil_sup H
    have key : ∀ x y : ℤ, D (S3b.w c ε A θ) x y /
        (2 * d (S3b.w c ε A θ) x * d (S3b.w c ε A θ) y) =
        S3b.DD c ε A θ x y / (2 * (S3b.dd c ε A θ x * S3b.dd c ε A θ y)) := fun x y => by
      rw [D_eq, mul_assoc]; rfl
    refine IsGreatest.isLUB ⟨⟨x, y, hx, hy, h.trans (key x y).symm⟩, ?_⟩
    rintro r ⟨x, y, hx, hy, rfl⟩
    exact hub ⟨x, y, hx, hy, key x y⟩
  have := bilin_formula (one_le H) S3b.w0 hL
  rwa [max_eq_right H.hc.le] at this

/-- (range:construction) `K_{w_θ} = max{√c, ((θ+3t)/2)^{1/3}}`, `t = c − 1`. -/
theorem K_eq (H : S3b.Hyp c ε A θ) : IsLeast (KBounds (S3b.w c ε A θ))
    (max (Real.sqrt c) (((θ + 3 * (c - 1)) / 2) ^ ((1 : ℝ) / 3))) := by
  obtain ⟨hw0, hw, hwB, hsub, -⟩ := S3b.w_is_weight H
  have hc := H.hc
  have hC := Cw_eq H
  have HH := S2S3a.OddUniv.Hyp.of_least hw hw0 hsub hC
  have hX0 : 0 ≤ (θ + 3 * (c - 1)) / 2 := by linarith [H.hε0, H.hθ1]
  have hs : 1 ≤ Real.sqrt c := Real.one_le_sqrt.2 hc.le
  constructor
  · set M := max (Real.sqrt c) (((θ + 3 * (c - 1)) / 2) ^ ((1 : ℝ) / 3))
    have hM1 : 1 ≤ M := hs.trans (le_max_left _ _)
    have hM0 : 0 ≤ M := by linarith
    have hM2 : c ≤ M ^ 2 := by
      rw [← Real.sq_sqrt (by linarith : 0 ≤ c)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
    have hMk : ∀ k, 2 ≤ k → c ≤ M ^ k := fun k hk => hM2.trans (pow_le_pow_right₀ hM1 hk)
    have hM3 : S3b.nu3 c θ ≤ M ^ 3 := max_le (hMk 3 (by norm_num))
      ((S2S3a.OddUniv.root_le_iff (k := 3) hX0 hM0 (by norm_num)).1
        (by exact_mod_cast le_max_right (Real.sqrt c) _))
    refine S2S3a.OddUniv.mem_KBounds_of_nz HH.nn hw0 hM1 fun ms hnz => ?_
    have hP0 := S2S3a.OddUniv.prodw_nonneg HH.nn ms
    match ms, hnz, hP0 with
    | [], _, _ =>
      simp only [List.map_nil, hpL, List.length_nil, pow_zero, List.prod_nil, mul_one]
      rw [← e_zero, wn_e, hw0]
    | [x], _, _ =>
      simp only [List.map_cons, List.map_nil, hpL, hp_one_right, wn_e, List.prod_cons,
        List.prod_nil, mul_one, List.length_cons, List.length_nil, Nat.zero_add, pow_one]
      exact le_mul_of_one_le_left (HH.nn x) hM1
    | [x, y], hnz, hP0 =>
      refine ((HH.inv_even 1 [x, y] rfl hnz).norm_le HH.nn).trans
        (mul_le_mul_of_nonneg_right ?_ hP0)
      rw [pow_one]; exact hM2
    | [x, y, z], hnz, hP0 =>
      have h1 := wn_hp3_le HH.nn x y z
      have h2 := S3b.T3_bound H (hnz x (by simp)) (hnz y (by simp)) (hnz z (by simp))
      have h3 := mul_le_mul_of_nonneg_right hM3 hP0
      simp only [List.map_cons, List.map_nil, hpL, hp_one_right, List.prod_cons, List.prod_nil,
        mul_one, List.length_cons, List.length_nil] at h3 ⊢
      rw [← S2S3a.OddUniv.hp_assoc]
      calc _ ≤ _ := h1.trans h2
        _ = S3b.nu3 c θ * (S3b.w c ε A θ x * (S3b.w c ε A θ y * S3b.w c ε A θ z)) := by ring
        _ ≤ _ := h3
    | x :: y :: z :: u :: l, hnz, hP0 =>
      set ms := x :: y :: z :: u :: l
      have hl : ms.length = l.length + 4 := by simp [ms]
      have hA := H.A_pos
      have h1 := atoms_le_bdd HH.nn hwB ms
      obtain ⟨g1, g2, g3⟩ := S3b.high_order c ε A hc H.hε0 H.hε1 H.hεt H.hA l.length
      have h2 := (div_le_iff₀ (pow_pos hA _)).1 (g1.trans (g2.trans g3.le))
      have h3 : A ^ ms.length ≤ (ms.map (S3b.w c ε A θ)).prod := by
        have key : ∀ l : List ℤ, (∀ m ∈ l, m ≠ 0) →
            A ^ l.length ≤ (l.map (S3b.w c ε A θ)).prod := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a l ih =>
            intro h
            simp only [List.length_cons, List.map_cons, List.prod_cons]
            rw [pow_succ, mul_comm]
            exact mul_le_mul (S3b.w_ge_A H (h a (by simp))) (ih fun m hm => h m (by simp [hm]))
              (pow_nonneg hA.le _) (HH.nn a)
        exact key ms hnz
      rw [hl] at h1 h3 ⊢
      calc _ ≤ _ := h1
        _ ≤ c * A ^ (l.length + 4) := h2
        _ ≤ M ^ (l.length + 4) * (ms.map (S3b.w c ε A θ)).prod :=
          mul_le_mul (hMk _ (by omega)) h3 (pow_nonneg hA.le _) (pow_nonneg hM0 _)
  · intro K hK
    refine max_le (Real.sqrt_le_iff.2 ⟨hK.1, S2S3a.OddUniv.le_sq_of_mem hC hK⟩) ?_
    have h := hK.2 [e 1, e 10, e 100]
    simp only [hpL, hp_one_right, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, wn_e] at h
    rw [← S2S3a.OddUniv.hp_assoc, wn_111] at h
    have v1 : S3b.w c ε A θ 1 = A := by simp [S3b.w, S3b.ty_1, S3b.val, S3b.kap, S3b.deg]
    have v2 : S3b.w c ε A θ 10 = A := by simp [S3b.w, S3b.ty_10, S3b.val, S3b.kap, S3b.deg]
    have v3 : S3b.w c ε A θ 100 = A := by simp [S3b.w, S3b.ty_100, S3b.val, S3b.kap, S3b.deg]
    have v4 : S3b.w c ε A θ (-89) = (c - 1) * A ^ 3 := by
      simp [S3b.w, S3b.ty_m89, S3b.val, S3b.kap, S3b.deg]
    have v5 : S3b.w c ε A θ 91 = (c - 1) * A ^ 3 := by
      simp [S3b.w, S3b.ty_91, S3b.val, S3b.kap, S3b.deg]
    have v6 : S3b.w c ε A θ 109 = (c - 1) * A ^ 3 := by
      simp [S3b.w, S3b.ty_109, S3b.val, S3b.kap, S3b.deg]
    have v7 : S3b.w c ε A θ (-111) = θ * A ^ 3 := by
      simp [S3b.w, S3b.ty_m111, S3b.val, S3b.kap, S3b.deg]
    rw [v1, v2, v3, v4, v5, v6, v7] at h
    have hA3 : 0 < A ^ 3 := pow_pos H.A_pos 3
    have h' : (θ + 3 * (c - 1)) / 2 ≤ K ^ 3 := by
      refine le_of_mul_le_mul_right ?_ hA3
      norm_num at h
      linarith
    exact_mod_cast (S2S3a.OddUniv.root_le_iff (k := 3) hX0 hK.1 (by norm_num)).2 h'

/-! ### Tập giá trị `𝒦(c)` -/

/-- Trọng dưới nhân tựa đối xứng. -/
def IsWeight (w : ℤ → ℝ) : Prop :=
  (∀ n, 1 ≤ w n) ∧ w 0 = 1 ∧ (∀ m n, w (m + n) ≤ w m * w n) ∧ BddAbove (rhoSet w)

/-- `𝒦(c) = {K_w : C_w = c}`. -/
def KK (c : ℝ) : Set ℝ :=
  {K | ∃ w, IsWeight w ∧ IsLeast (bilinBounds w) c ∧ IsLeast (KBounds w) K}

/-- Trọng bị chặn, hằng ngoài một tập hữu hạn. -/
def Nice (w : ℤ → ℝ) : Prop :=
  (∃ B, ∀ n, w n ≤ B) ∧ ∃ (S : Finset ℤ) (a : ℝ), ∀ n, n ∉ S → w n = a

theorem isWeight_of_bdd {w : ℤ → ℝ} (h1 : ∀ n, 1 ≤ w n) (h0 : w 0 = 1)
    (hs : ∀ m n, w (m + n) ≤ w m * w n) {B : ℝ} (hB : ∀ n, w n ≤ B) : IsWeight w := by
  refine ⟨h1, h0, hs, B, ?_⟩
  rintro _ ⟨n, rfl⟩
  have := h1 n
  exact (div_le_self (by linarith [h1 (-n)]) this).trans (hB _)

theorem wθ_weight (H : S3b.Hyp c ε A θ) : IsWeight (S3b.w c ε A θ) ∧ Nice (S3b.w c ε A θ) := by
  obtain ⟨hw0, hw, hwB, hsub, hout⟩ := S3b.w_is_weight H
  refine ⟨isWeight_of_bdd hw hw0 hsub hwB, ⟨_, hwB⟩, S3b.LAll.toFinset, _, fun n hn => hout n ?_⟩
  simpa using hn

/-- Trọng bằng `2` ngoài gốc cho `c = 1`. -/
theorem w2_nice : IsWeight w2 ∧ Nice w2 := by
  have hB : ∀ n, w2 n ≤ 2 := fun n => by unfold w2; split_ifs <;> norm_num
  refine ⟨isWeight_of_bdd w2_ge_one (by simp [w2]) w2_submul hB, ⟨2, hB⟩, {0}, 2, fun n hn => ?_⟩
  simp only [Finset.mem_singleton] at hn; simp [w2, hn]

/-- Mọi `q` với `√c ≤ q < (2c−1)^{1/3}`, `c > 1`, là `K_w` của một trọng bị chặn, hằng ngoài một
tập hữu hạn, với `C_w = c`. -/
theorem realize {q : ℝ} (hc : 1 < c) (hq : Real.sqrt c ≤ q)
    (hq3 : q < (2 * c - 1) ^ ((1 : ℝ) / 3)) :
    ∃ w, IsWeight w ∧ Nice w ∧ IsLeast (bilinBounds w) c ∧ IsLeast (KBounds w) q := by
  have hq0 : 0 ≤ q := (Real.sqrt_nonneg _).trans hq
  have h3 : q ^ 3 < 2 * c - 1 := S3b.cube_lt_of_lt_root hc hq0 (by rwa [← one_div])
  obtain ⟨ε, A, θ, hP, hX, -⟩ := S3b.choose_params c q hc hq h3
  have H := S3b.Hyp.of_params hc hP
  refine ⟨_, (wθ_weight H).1, (wθ_weight H).2, Cw_eq H, ?_⟩
  have := K_eq H
  rwa [hX, one_div, S3b.max_sqrt_cuberoot c q hq] at this

/-- Với mọi `c > 1`, giá trị `√c` thực hiện được. -/
theorem realize_sqrt (hc : 1 < c) :
    ∃ w, IsWeight w ∧ Nice w ∧ IsLeast (bilinBounds w) c ∧ IsLeast (KBounds w) (Real.sqrt c) := by
  obtain ⟨ε, A, θ, hP, hX⟩ := S3b.choose_params_sqrt c hc
  have H := S3b.Hyp.of_params hc hP
  refine ⟨_, (wθ_weight H).1, (wθ_weight H).2, Cw_eq H, ?_⟩
  have := K_eq H
  rwa [one_div, S3b.max_sqrt_cuberoot' c _ (by linarith)
    (by linarith [H.hε0, H.hθ1]) hX] at this

theorem realize_one : ∃ w, IsWeight w ∧ Nice w ∧ IsLeast (bilinBounds w) 1 ∧
    IsLeast (KBounds w) (Real.sqrt 1) :=
  ⟨w2, w2_nice.1, w2_nice.2, w2_Cw, sign_K w2_ge_one (by simp [w2]) w2_submul
    (fun n => by simp [w2]) w2_Cw⟩

/-- [Định lý 3.8, (range:K), trường hợp giữa] `𝒦(c) = [√c, (2c−1)^{1/3})` khi `1 < c < (3+√5)/2`. -/
theorem range_K_mid (hc : 1 < c) (hc' : c < (3 + Real.sqrt 5) / 2) :
    KK c = Set.Ico (Real.sqrt c) ((2 * c - 1) ^ ((1 : ℝ) / 3)) := by
  ext K; constructor
  · rintro ⟨w, ⟨h1, h0, hs, hb⟩, hC, hK⟩
    have hρ : IsLUB (rhoSet w) (sSup (rhoSet w)) := isLUB_csSup (Set.range_nonempty _) hb
    exact ⟨(S2S3a.OddUniv.odd_univ h1 h0 hs hC hK).1,
      S2S3a.OddUniv.strict_K h1 h0 hs hC hρ hc hc' hK⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hw, -, hC, hK⟩ := realize hc h1 h2
    exact ⟨w, hw, hC, hK⟩

/-- [Định lý 3.8, (range:K), hai đầu] `𝒦(c) = {√c}` khi `c = 1` hoặc `c ≥ (3+√5)/2`. -/
theorem range_K_end (hc : c = 1 ∨ (3 + Real.sqrt 5) / 2 ≤ c) : KK c = {Real.sqrt c} := by
  have h5 := Real.sqrt_nonneg 5
  have hc1 : 1 ≤ c := by rcases hc with rfl | h <;> linarith
  ext K; constructor
  · rintro ⟨w, ⟨h1, h0, hs, hb⟩, hC, hK⟩
    obtain ⟨l, u, -⟩ := S2S3a.OddUniv.odd_univ h1 h0 hs hC hK
    refine le_antisymm (u.trans (max_le le_rfl ?_)) l
    have hle : 2 * c - 1 ≤ c ^ ((3 : ℝ) / 2) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨a1, a2⟩ := (S2S3a.Univ.odd_equiv c hc1).1 hlt
      rcases hc with rfl | h <;> linarith
    rw [← S2S3a.OddUniv.sqrt_pow_three (by linarith)] at hle
    exact_mod_cast (S2S3a.OddUniv.root_le_iff (k := 3) (by linarith) (Real.sqrt_nonneg c)
      (by norm_num)).2 hle
  · rintro rfl
    rcases hc1.eq_or_lt with rfl | h
    · obtain ⟨w, hw, -, hC, hK⟩ := realize_one; exact ⟨w, hw, hC, hK⟩
    · obtain ⟨w, hw, -, hC, hK⟩ := realize_sqrt h; exact ⟨w, hw, hC, hK⟩

/-- [Định lý 3.8, câu cuối] Mọi giá trị của `𝒦(c)`, `c ≥ 1`, đều thực hiện được bởi trọng bị chặn,
hằng ngoài một tập hữu hạn. -/
theorem range_K_nice (hc : 1 ≤ c) {K : ℝ} (hK : K ∈ KK c) :
    ∃ w, IsWeight w ∧ Nice w ∧ IsLeast (bilinBounds w) c ∧ IsLeast (KBounds w) K := by
  have aux : K = Real.sqrt c → ∃ w, IsWeight w ∧ Nice w ∧ IsLeast (bilinBounds w) c ∧
      IsLeast (KBounds w) K := by
    rintro rfl
    rcases hc.eq_or_lt with rfl | h
    exacts [realize_one, realize_sqrt h]
  by_cases h1 : c = 1
  · rw [range_K_end (Or.inl h1)] at hK; exact aux hK
  by_cases h2 : (3 + Real.sqrt 5) / 2 ≤ c
  · rw [range_K_end (Or.inr h2)] at hK; exact aux hK
  · have h3 : 1 < c := lt_of_le_of_ne hc (Ne.symm h1)
    rw [range_K_mid h3 (not_le.1 h2)] at hK
    exact realize h3 hK.1 hK.2

end S3bRange

#print axioms S3bRange.Cw_eq
#print axioms S3bRange.K_eq
#print axioms S3bRange.range_K_mid
#print axioms S3bRange.range_K_end
#print axioms S3bRange.range_K_nice
#print axioms S3b.cases_disjoint
#print axioms S3b.w_is_weight
#print axioms S3b.bil_sup
#print axioms S3b.D_bound
#print axioms S3b.C_eq
#print axioms S3b.nu3_eq
#print axioms S3b.nu3_lt
#print axioms S3b.K_formula
#print axioms S3b.K_wθ
#print axioms S3b.high_order
#print axioms S3b.choose_params
#print axioms S3b.threshold_realize
#print axioms S3b.threshold_realize_sqrt
#print axioms S3b.c1_weight
#print axioms S3b.c1_C
#print axioms S3b.c1_nu3
#print axioms S3b.c1_K
#print axioms S3b.explicit
#print axioms S3b.explicit'
