import KQ6_8a_BoTro_so_goi
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Bộ kiểm chứng chỉ bằng số nguyên gói (tính đúng)

Kết quả chính `run_sound`: nếu `run` trả về `true` thì `|Σ_j y_j sin(k a_j Δ) - (m₀ + m₁ k)|` không vượt
ngưỡng (cộng sai số làm tròn `2^{-36} Σ|y_j|`) tại mọi `k` của mọi khối.
-/

open Finset

namespace Goi

/-! ### Số học làm tròn -/

theorem fl_eq (d : ℕ) (hd : 0 < d) (x : ℤ) : fl d x = x / (d : ℤ) := by
  cases x with
  | ofNat a => rfl
  | negSucc a =>
    rw [Int.negSucc_ediv _ (by exact_mod_cast hd)]; rfl

noncomputable def toC (z : Z2) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

theorem toC_mul (x y : Z2) : toC (re x y, im x y) = toC x * toC y := by
  have h1 : re x y = x.1 * y.1 - x.2 * y.2 := rfl
  have h2 : im x y = x.1 * y.2 + x.2 * y.1 := rfl
  simp only [toC, h1, h2]; push_cast
  linear_combination (-(x.2 : ℂ) * y.2) * Complex.I_sq

theorem fl_err (d : ℕ) (hd : 0 < d) (a b : ℤ) : ‖toC (fl d a, fl d b) - toC (a, b) / d‖ ≤ 2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have key : ∀ x : ℤ, |((fl d x : ℤ) : ℝ) - x / d| ≤ 1 := fun x => by
    rw [fl_eq d hd]
    have h1 : ((x / (d:ℤ) : ℤ) : ℝ) * d ≤ x := by exact_mod_cast Int.ediv_mul_le x (by exact_mod_cast hd.ne')
    have h2 : (x : ℝ) < (((x / (d:ℤ) : ℤ) : ℝ) + 1) * d := by
      exact_mod_cast Int.lt_ediv_add_one_mul_self x (by exact_mod_cast hd)
    rw [abs_le]
    have h3 : (x:ℝ) / d * d = x := div_mul_cancel₀ _ hd'.ne'
    constructor <;> nlinarith
  have e : toC (fl d a, fl d b) - toC (a, b) / d =
      (((fl d a : ℤ) : ℝ) - a / d : ℝ) + (((fl d b : ℤ) : ℝ) - b / d : ℝ) * Complex.I := by
    simp only [toC]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [key a, key b]

/-- `e^{i x Δ}`, `Δ = 2^{-24}`. -/
noncomputable def ang (x : ℝ) : ℂ := Complex.exp ((x / 2 ^ 24 : ℝ) * Complex.I)

theorem ang_norm (x : ℝ) : ‖ang x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem ang_add (x y : ℝ) : ang (x + y) = ang x * ang y := by
  unfold ang; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem ang_zero : ang 0 = 1 := by simp [ang]
theorem ang_re (x : ℝ) : (ang x).re = Real.cos (x / 2 ^ 24) := Complex.exp_ofReal_mul_I_re _
theorem ang_im (x : ℝ) : (ang x).im = Real.sin (x / 2 ^ 24) := Complex.exp_ofReal_mul_I_im _

theorem prod_err {X Y A C : ℂ} {p q : ℝ} (hA : ‖A‖ = 1) (hC : ‖C‖ = 1) (h1 : ‖X - A‖ ≤ p) (h2 : ‖Y - C‖ ≤ q) :
    ‖X * Y - A * C‖ ≤ p + q + p * q := by
  have e : X * Y - A * C = (X - A) * C + A * (Y - C) + (X - A) * (Y - C) := by ring
  have hp := (norm_nonneg _).trans h1
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, hC, mul_one]; exact h1
  · rw [norm_mul, hA, one_mul]; exact h2
  · rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) hp

theorem n2 (k : ℕ) : ‖(2:ℂ) ^ k‖ = 2 ^ k := by simp

/-- `z/2^96 ≈ e^{inΔ}`. -/
def Ap (n : ℕ) (z : Z2) : Prop := ‖toC z / (2:ℂ) ^ 96 - ang n‖ ≤ (2 * n - 1) / 2 ^ 94

theorem P96_eq : P96 = 2 ^ 96 := by norm_num [P96]
theorem P56_eq : P56 = 2 ^ 56 := by norm_num [P56]

theorem Ap.mulr {n m : ℕ} {x y : Z2} (hn : 1 ≤ n) (hm : 1 ≤ m) (hn' : n ≤ 2 ^ 40) (hm' : m ≤ 2 ^ 40)
    (hx : Ap n x) (hy : Ap m y) : Ap (n + m) (mulr x y) := by
  unfold Ap at *
  have h1 := prod_err (ang_norm n) (ang_norm m) hx hy
  have h2 := fl_err P96 (by norm_num [P96]) (re x y) (im x y)
  rw [toC_mul] at h2
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hnr' : (n:ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn'
  have hmr' : (m:ℝ) ≤ 2 ^ 40 := by exact_mod_cast hm'
  have e : toC (Goi.mulr x y) / (2:ℂ) ^ 96 - ang ((n + m : ℕ) : ℝ) =
      (toC (fl P96 (re x y), fl P96 (im x y)) - toC x * toC y / (P96 : ℕ)) / (2:ℂ) ^ 96 +
      (toC x / (2:ℂ) ^ 96 * (toC y / (2:ℂ) ^ 96) - ang n * ang m) := by
    rw [Nat.cast_add, ang_add, P96_eq]; unfold Goi.mulr; rw [P96_eq]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (b := 2 / 2 ^ 96) ?_ h1).trans ?_)
  · rw [norm_div, n2]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  · have h3 : (2 * (n:ℝ) - 1) * (2 * m - 1) ≤ 2 ^ 41 * 2 ^ 41 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have h4 : (2 * (n:ℝ) - 1) / 2 ^ 94 * ((2 * m - 1) / 2 ^ 94) ≤ 1 / 2 / 2 ^ 94 := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    have e2 : (2:ℝ) / 2 ^ 96 = 1 / 2 / 2 ^ 94 := by norm_num
    have e3 : (2 * ((n:ℝ) + m) - 1) / 2 ^ 94 = (2 * n - 1) / 2 ^ 94 + (2 * m - 1) / 2 ^ 94 + 1 / 2 ^ 94 := by ring
    rw [e2, e3]
    have e4 : (1:ℝ) / 2 / 2 ^ 94 + 1 / 2 / 2 ^ 94 = 1 / 2 ^ 94 := by ring
    linarith

theorem Ap_u : Ap 1 u := by
  unfold Ap
  set D : ℝ := 1 / 2 ^ 24 with hD
  have hD1 : |D| ≤ 1 := by rw [abs_of_pos (by positivity)]; norm_num [hD]
  have hc := Real.cos_bound hD1
  have hs := Real.sin_bound hD1
  have e : toC u / (2:ℂ) ^ 96 - ang ((1:ℕ):ℝ) =
      (((u.1 : ℝ) / 2 ^ 96 - Real.cos D : ℝ) : ℂ) + (((u.2 : ℝ) / 2 ^ 96 - Real.sin D : ℝ) : ℂ) * Complex.I := by
    have : ang ((1:ℕ):ℝ) = (Real.cos D : ℂ) + (Real.sin D : ℂ) * Complex.I := by
      unfold ang; rw [Complex.exp_mul_I]; simp [hD]
    rw [this]; simp only [toC]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [abs_of_pos (by positivity : 0 < D)] at hc hs
  have hc' := abs_le.1 hc
  have hs' := abs_le.1 hs
  have b1 : |(u.1 : ℝ) / 2 ^ 96 - Real.cos D| ≤ 1 / 2 ^ 96 := by
    rw [abs_le]; norm_num [u, hD] at *; constructor <;> linarith
  have b2 : |(u.2 : ℝ) / 2 ^ 96 - Real.sin D| ≤ 2 / 2 ^ 96 := by
    rw [abs_le]; norm_num [u, hD] at *; constructor <;> linarith
  refine (add_le_add b1 b2).trans ?_
  norm_num

theorem cpow_zero (e : ℕ) : cpow 0 e = u := rfl
theorem cpow_succ (f e : ℕ) : cpow (f + 1) e = cond (Nat.ble e 1) u
      (cond (Nat.beq (e % 2) 1) (mulr (mulr (cpow f (e / 2)) (cpow f (e / 2))) u)
        (mulr (cpow f (e / 2)) (cpow f (e / 2)))) := rfl

theorem cpow_ap (f : ℕ) : ∀ e : ℕ, 1 ≤ e → e < 2 ^ (f + 1) → e ≤ 2 ^ 40 → Ap e (cpow f e) := by
  induction f with
  | zero => intro e h1 h2 _; rw [show e = 1 by omega]; exact Ap_u
  | succ f ih =>
    intro e h1 h2 h3
    rw [cpow_succ]
    by_cases he : e ≤ 1
    · rw [Nat.ble_eq_true_of_le he, show e = 1 by omega]; exact Ap_u
    · rw [show Nat.ble e 1 = false from Bool.eq_false_iff.2 fun h => he (Nat.le_of_ble_eq_true h), Bool.cond_false]
      have hh := ih (e / 2) (by omega) (by rw [pow_succ] at h2; omega) (by omega)
      have h4 := Ap.mulr (n := e / 2) (m := e / 2) (by omega) (by omega) (by omega) (by omega) hh hh
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · rw [h]; show Ap e (mulr _ _)
        rwa [show e / 2 + e / 2 = e by omega] at h4
      · rw [h]; show Ap e (mulr (mulr _ _) u)
        have h5 := Ap.mulr (by omega) le_rfl (by omega) (by norm_num) h4 Ap_u
        rwa [show e / 2 + e / 2 + 1 = e by omega] at h5

theorem it_succ (w : Z2) (n : ℕ) (cur : Z2) : it w (n + 1) cur = it w n (mulr cur w) := rfl
theorem it_ap {m : ℕ} {w : Z2} (hm : 1 ≤ m) (hw : Ap m w) (r : ℕ) : ∀ (n : ℕ) (cur : Z2), 1 ≤ n →
    n + r * m ≤ 2 ^ 40 → Ap n cur → Ap (n + r * m) (it w r cur) := by
  induction r with
  | zero => intro n cur _ _ h; rw [Nat.zero_mul, Nat.add_zero]; exact h
  | succ r ih =>
    intro n cur hn hb h
    rw [it_succ]
    have hb' : n + m + r * m ≤ 2 ^ 40 := by rw [Nat.succ_mul] at hb; omega
    have := ih (n + m) (mulr cur w) (by omega) hb' (Ap.mulr hn hm (by omega) (by nlinarith) h hw)
    rwa [show n + m + r * m = n + (r + 1) * m by ring] at this

/-- `z/2^40 ≈ e^{inΔ}` với sai số `2^{-38}`. -/
def Lw (n : ℕ) (z : Z2) : Prop := ‖toC z / (2:ℂ) ^ 40 - ang n‖ ≤ 1 / 2 ^ 38

theorem Ap.low {n : ℕ} {z : Z2} (hn : n ≤ 2 ^ 40) (h : Ap n z) : Lw n (low z) := by
  unfold Lw; unfold Ap at h
  have h2 := fl_err P56 (by norm_num [P56]) z.1 z.2
  have hn' : (n:ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn
  have e : toC (Goi.low z) / (2:ℂ) ^ 40 - ang (n:ℝ) =
      (toC (fl P56 z.1, fl P56 z.2) - toC (z.1, z.2) / (P56 : ℕ)) / (2:ℂ) ^ 40 +
        (toC z / (2:ℂ) ^ 96 - ang n) := by
    unfold Goi.low; rw [P56_eq]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (b := 2 / 2 ^ 40) ?_ h).trans ?_)
  · rw [norm_div, n2]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  · have : (2 * (n:ℝ) - 1) / 2 ^ 94 ≤ 2 ^ 41 / 2 ^ 94 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine (add_le_add le_rfl this).trans ?_
    norm_num

/-! ### Véc-tơ gói -/

/-- Gói `K` làn. -/
def pk (b : ℤ) (K : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ range K, f i * b ^ i

theorem pk_add (b : ℤ) (K : ℕ) (f g : ℕ → ℤ) : pk b K f + pk b K g = pk b K fun i => f i + g i := by
  simp only [pk, ← sum_add_distrib, add_mul]
theorem pk_sub (b : ℤ) (K : ℕ) (f g : ℕ → ℤ) : pk b K f - pk b K g = pk b K fun i => f i - g i := by
  simp only [pk, ← sum_sub_distrib, sub_mul]
theorem pk_mul (b : ℤ) (K : ℕ) (c : ℤ) (f : ℕ → ℤ) : c * pk b K f = pk b K fun i => c * f i := by
  simp only [pk, mul_sum, mul_assoc]
theorem pk_append (b : ℤ) (K L : ℕ) (f : ℕ → ℤ) :
    pk b (K + L) f = pk b K f + b ^ K * pk b L fun i => f (K + i) := by
  simp only [pk, sum_range_add, mul_sum]
  congr 1; refine sum_congr rfl fun i _ => ?_
  rw [pow_add]; ring

theorem vec_succ (b : ℤ) (w : Z2) (n : ℕ) (cur : Z2) : vec b w (n + 1) cur =
    ((low cur).1 + b * (vec b w n (mulr cur w)).1, (low cur).2 + b * (vec b w n (mulr cur w)).2) := rfl

theorem vec_eq (b : ℤ) (w : Z2) (n : ℕ) : ∀ cur, vec b w n cur =
    (pk b n fun r => (low (it w r cur)).1, pk b n fun r => (low (it w r cur)).2) := by
  induction n with
  | zero => intro cur; simp only [pk, range_zero, sum_empty]; rfl
  | succ n ih =>
    intro cur
    rw [vec_succ, ih]
    simp only [pk, sum_range_succ', mul_sum, it_succ, pow_zero, mul_one, pow_succ]
    refine Prod.ext ?_ ?_
    · simp only; rw [add_comm]; congr 1; exact sum_congr rfl fun i _ => by ring
    · simp only; rw [add_comm]; congr 1; exact sum_congr rfl fun i _ => by ring

noncomputable def ent (w : Z2) : ℕ → Z2
  | 0 => (2 ^ 40, 0)
  | r + 1 => low (it w r w)

theorem vec0_eq (b : ℤ) (w : Z2) (n : ℕ) :
    vec0 b w n = (pk b (n + 1) fun r => (ent w r).1, pk b (n + 1) fun r => (ent w r).2) := by
  have h : vec0 b w n = (2 ^ 40 + b * (vec b w n w).1, b * (vec b w n w).2) := rfl
  rw [h, vec_eq]
  simp only [pk, sum_range_succ', mul_sum, ent, pow_zero, mul_one, pow_succ, add_zero]
  refine Prod.ext ?_ ?_
  · simp only; rw [add_comm]; congr 1; exact sum_congr rfl fun i _ => by ring
  · simp only; exact sum_congr rfl fun i _ => by ring

theorem ent_lw {m : ℕ} {w : Z2} (hm : 1 ≤ m) (hw : Ap m w) (r : ℕ) (hr : r * m ≤ 2 ^ 40) : Lw (r * m) (ent w r) := by
  cases r with
  | zero => unfold Lw; simp [ent, toC, ang_zero]; norm_num
  | succ r =>
    have h1 : m + r * m = (r + 1) * m := by ring
    have := it_ap hm hw r m w hm (by rw [h1]; exact hr) hw
    rw [h1] at this
    exact this.low hr

theorem pk_prod (b : ℤ) (n m : ℕ) (f g : ℕ → ℤ) (hn : 0 < n) :
    pk b n f * pk (b ^ n) m g = pk b (n * m) fun k => f (k % n) * g (k / n) := by
  induction m with
  | zero => simp [pk]
  | succ m ih =>
    have : pk (b ^ n) (m + 1) g = pk (b ^ n) m g + g m * (b ^ n) ^ m := by simp only [pk, sum_range_succ]
    rw [this, mul_add, Nat.mul_succ, pk_append, ← ih]; congr 1
    simp only [pk, sum_mul, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi', Nat.mul_add_div hn, Nat.div_eq_of_lt hi', add_zero, pow_mul]
    ring

/-! ### Trạng thái của một nút -/

/-- `s` mô tả đúng nút `(y,a)` khi pha ở chỉ số `k`, khối dài `K`. -/
structure Ok (K k : ℕ) (p : ℤ × ℕ) (s : St) : Prop where
  y : s.y = p.1
  ph : Ap (k * p.2) s.ph
  step : Ap (K * p.2) s.step
  V : ∃ v : ℕ → Z2, s.V = (pk B K fun i => (v i).1, pk B K fun i => (v i).2) ∧
    ∀ i < K, ‖toC (v i) / (2:ℂ) ^ 80 - ang (i * p.2 : ℕ)‖ ≤ 1 / 2 ^ 38 + 1 / 2 ^ 38 + 1 / 2 ^ 38 * (1 / 2 ^ 38)

theorem init_ok {K2 k0 : ℕ} {p : ℤ × ℕ} (hK : 1 ≤ K2) (hk : 1 ≤ k0) (ha : 1 ≤ p.2)
    (h1 : 32 * K2 * p.2 ≤ 2 ^ 40) (h2 : k0 * p.2 ≤ 2 ^ 40) : Ok (32 * K2) k0 p (init K2 k0 p) := by
  have hp : p.2 ≤ 2 ^ 40 := by nlinarith
  have hw : Ap p.2 (cpow 40 p.2) := cpow_ap 40 _ ha (by omega) hp
  have hw' : Ap (32 * p.2) (it (cpow 40 p.2) 31 (cpow 40 p.2)) := by
    have := it_ap ha hw 31 p.2 _ ha (by nlinarith) hw
    rwa [show p.2 + 31 * p.2 = 32 * p.2 by ring] at this
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show Ap _ (cond (Nat.beq k0 1) (cpow 40 p.2) (cpow 40 (k0 * p.2)))
    by_cases h : k0 = 1
    · subst h; simpa using hw
    · rw [show Nat.beq k0 1 = false from Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')]
      exact cpow_ap 40 _ (Nat.mul_pos hk ha) (by omega) h2
  · show Ap _ (it _ (K2 - 1) _)
    have := it_ap (by omega) hw' (K2 - 1) (32 * p.2) _ (by omega) ?_ hw'
    · obtain ⟨q, rfl⟩ : ∃ q, K2 = q + 1 := ⟨K2 - 1, by omega⟩
      rwa [show 32 * p.2 + (q + 1 - 1) * (32 * p.2) = 32 * (q + 1) * p.2 by
        rw [Nat.add_sub_cancel]; ring] at this
    · obtain ⟨q, rfl⟩ : ∃ q, K2 = q + 1 := ⟨K2 - 1, by omega⟩
      rw [Nat.add_sub_cancel]; nlinarith
  · set w := cpow 40 p.2
    set w' := it w 31 w
    obtain ⟨q, rfl⟩ : ∃ q, K2 = q + 1 := ⟨K2 - 1, by omega⟩
    refine ⟨fun k => (re (ent w (k % 32)) (ent w' (k / 32)), im (ent w (k % 32)) (ent w' (k / 32))), ?_, ?_⟩
    · have e : (init (q + 1) k0 p).V = (re (vec0 B w 31) (vec0 (B ^ 32) w' q), im (vec0 B w 31) (vec0 (B ^ 32) w' q)) := rfl
      rw [e, vec0_eq, vec0_eq]
      have r1 : ∀ x y : Z2, re x y = x.1 * y.1 - x.2 * y.2 := fun _ _ => rfl
      have r2 : ∀ x y : Z2, im x y = x.1 * y.2 + x.2 * y.1 := fun _ _ => rfl
      simp only [r1, r2, show 31 + 1 = 32 from rfl, pk_prod B 32 _ _ _ (by norm_num), pk_sub, pk_add]
    · intro i hi
      rw [toC_mul]
      have a1 := ent_lw ha hw (i % 32) (by have := Nat.mod_lt i (by norm_num : 0 < 32); nlinarith)
      have hq : i / 32 < q + 1 := Nat.div_lt_of_lt_mul hi
      have a2 := ent_lw (by omega) hw' (i / 32) (by nlinarith)
      have a3 := prod_err (ang_norm _) (ang_norm _) a1 a2
      have e : ang ((i % 32 * p.2 : ℕ) : ℝ) * ang ((i / 32 * (32 * p.2) : ℕ) : ℝ) = ang ((i * p.2 : ℕ) : ℝ) := by
        rw [← ang_add]; congr 1; norm_cast
        conv_rhs => rw [← Nat.mod_add_div i 32]
        ring
      rw [e] at a3
      convert a3 using 2
      push_cast; ring

theorem Ok.next {K k : ℕ} {p : ℤ × ℕ} {s : St} (hK : 1 ≤ K) (hk : 1 ≤ k) (ha : 1 ≤ p.2) (hb : K * p.2 ≤ 2 ^ 40)
    (hb' : k * p.2 ≤ 2 ^ 40) (h : Ok K k p s) : Ok K (k + K) p s.next :=
  ⟨h.y, by
    have := Ap.mulr (Nat.mul_pos hk ha) (Nat.mul_pos hK ha) hb' hb h.ph h.step
    rwa [← Nat.add_mul] at this, h.step, h.V⟩

/-! ### Tổng trên cây -/

def Tr.sum {α : Type} (f : α → ℝ) : Tr α → ℝ
  | .lf a => f a
  | .nd l r => l.sum f + r.sum f

def Tr.All {α : Type} (P : α → Prop) : Tr α → Prop
  | .lf a => P a
  | .nd l r => l.All P ∧ r.All P

/-- Phần cần dùng: cos hoặc sin. -/
noncomputable def cis (cs : Bool) (x : ℝ) : ℝ := cond cs (Real.cos x) (Real.sin x)

/-- `Σ_j y_j sin(x a_j Δ)` (hoặc cos). -/
noncomputable def Gf (cs : Bool) (t : Tr (ℤ × ℕ)) (x : ℝ) : ℝ := t.sum fun p => p.1 * cis cs (x * p.2 / 2 ^ 24)

noncomputable def ab (t : Tr (ℤ × ℕ)) : ℝ := t.sum fun p => |(p.1 : ℝ)|

theorem Tr.sum_nonneg {α : Type} {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : ∀ t : Tr α, 0 ≤ t.sum f
  | .lf a => h a
  | .nd l r => add_nonneg (sum_nonneg h l) (sum_nonneg h r)

theorem ab_nonneg (t : Tr (ℤ × ℕ)) : 0 ≤ ab t := t.sum_nonneg fun _ => abs_nonneg _

theorem cis_le (cs : Bool) (x : ℝ) : |cis cs x| ≤ 1 := by
  cases cs; exacts [Real.abs_sin_le_one x, Real.abs_cos_le_one x]

theorem Gf_le (cs : Bool) (x : ℝ) : ∀ t : Tr (ℤ × ℕ), |Gf cs t x| ≤ ab t
  | .lf p => by
    show |(p.1:ℝ) * _| ≤ |(p.1:ℝ)|
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (cis_le _ _)
  | .nd l r => (abs_add_le _ _).trans (add_le_add (Gf_le cs x l) (Gf_le cs x r))

theorem cis_err (cs : Bool) {z : Z2} {x : ℝ} {ε : ℝ} (h : ‖toC z / (2:ℂ) ^ 120 - ang x‖ ≤ ε) :
    |((cond cs z.1 z.2 : ℤ) : ℝ) / 2 ^ 120 - cis cs (x / 2 ^ 24)| ≤ ε := by
  have e : toC z / (2:ℂ) ^ 120 = (((z.1:ℝ) / 2 ^ 120 : ℝ) : ℂ) + (((z.2:ℝ) / 2 ^ 120 : ℝ) : ℂ) * Complex.I := by
    simp only [toC]; push_cast; ring
  have e1 : (toC z / (2:ℂ) ^ 120).re = (z.1:ℝ) / 2 ^ 120 := by
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
  have e2 : (toC z / (2:ℂ) ^ 120).im = (z.2:ℝ) / 2 ^ 120 := by
    rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
  cases cs
  · refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans h)
    rw [Complex.sub_im, ang_im, e2]; rfl
  · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
    rw [Complex.sub_re, ang_re, e1]; rfl

theorem tot_nd (cs : Bool) (l r : Tr St) : tot cs (.nd l r) = tot cs l + tot cs r := rfl

theorem tot_lanes (cs : Bool) {K k : ℕ} (F : ℤ × ℕ → St) : ∀ t : Tr (ℤ × ℕ),
    t.All (fun p => Ok K k p (F p) ∧ k * p.2 ≤ 2 ^ 40) →
    ∃ X : ℕ → ℤ, tot cs (t.map F) = pk B K X ∧
      ∀ i < K, |(X i : ℝ) / 2 ^ 120 - Gf cs t (k + i : ℕ)| ≤ ab t * (1 / 2 ^ 36)
  | .lf p, h => by
    obtain ⟨⟨hy, hph, -, v, hV, hv⟩, hb⟩ := h
    set s := F p
    refine ⟨fun i => p.1 * cond cs (re (low s.ph) (v i)) (im (low s.ph) (v i)), ?_, fun i hi => ?_⟩
    · have e : tot cs ((Tr.lf p).map F) = cond cs (re s.q s.V) (im s.q s.V) := rfl
      have r1 : re s.q s.V = p.1 * (low s.ph).1 * s.V.1 - p.1 * (low s.ph).2 * s.V.2 := by rw [← hy]; rfl
      have r2 : im s.q s.V = p.1 * (low s.ph).1 * s.V.2 + p.1 * (low s.ph).2 * s.V.1 := by rw [← hy]; rfl
      have r3 : ∀ x y : Z2, re x y = x.1 * y.1 - x.2 * y.2 := fun _ _ => rfl
      have r4 : ∀ x y : Z2, im x y = x.1 * y.2 + x.2 * y.1 := fun _ _ => rfl
      rw [e, r1, r2, hV]
      cases cs
      · simp only [Bool.cond_false, r4, pk_mul, pk_add]; congr 1; funext i; ring
      · simp only [Bool.cond_true, r3, pk_mul, pk_sub]; congr 1; funext i; ring
    · have a1 := prod_err (ang_norm _) (ang_norm _) (hph.low hb) (hv i hi)
      rw [← ang_add] at a1
      have e1 : ((k * p.2 : ℕ) : ℝ) + ((i * p.2 : ℕ) : ℝ) = ((k + i : ℕ) : ℝ) * p.2 := by push_cast; ring
      rw [e1] at a1
      have a2 : ‖toC (re (low s.ph) (v i), im (low s.ph) (v i)) / (2:ℂ) ^ 120 - ang (((k + i : ℕ) : ℝ) * p.2)‖
          ≤ 1 / 2 ^ 36 := by
        rw [toC_mul]
        refine le_trans (le_of_eq ?_) (a1.trans (by norm_num))
        congr 2; push_cast; ring
      have a3 := cis_err cs a2
      show |((p.1 * _ : ℤ) : ℝ) / 2 ^ 120 - (p.1:ℝ) * _| ≤ |(p.1:ℝ)| * _
      have e2 : ((p.1 * cond cs (re (low s.ph) (v i)) (im (low s.ph) (v i)) : ℤ) : ℝ) / 2 ^ 120 -
          (p.1:ℝ) * cis cs (((k + i : ℕ) : ℝ) * p.2 / 2 ^ 24) = p.1 *
          (((cond cs (re (low s.ph) (v i)) (im (low s.ph) (v i)) : ℤ) : ℝ) / 2 ^ 120 -
            cis cs (((k + i : ℕ) : ℝ) * p.2 / 2 ^ 24)) := by push_cast; ring
      rw [e2, abs_mul]
      exact mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
  | .nd l r, h => by
    obtain ⟨X, h1, h2⟩ := tot_lanes cs F l h.1
    obtain ⟨Y, h3, h4⟩ := tot_lanes cs F r h.2
    refine ⟨fun i => X i + Y i, ?_, fun i hi => ?_⟩
    · have : tot cs ((Tr.nd l r).map F) = tot cs (l.map F) + tot cs (r.map F) := rfl
      rw [this, h1, h3, pk_add]
    · have e : ((X i + Y i : ℤ) : ℝ) / 2 ^ 120 - Gf cs (.nd l r) (k + i : ℕ) =
          ((X i : ℝ) / 2 ^ 120 - Gf cs l (k + i : ℕ)) + ((Y i : ℝ) / 2 ^ 120 - Gf cs r (k + i : ℕ)) := by
        have : Gf cs (.nd l r) (k + i : ℕ) = Gf cs l (k + i : ℕ) + Gf cs r (k + i : ℕ) := rfl
        rw [this]; push_cast; ring
      have e2 : ab (.nd l r) = ab l + ab r := rfl
      rw [e, e2, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (h2 i hi) (h4 i hi))

/-! ### So sánh từng làn -/

theorem lane_div (C : ℕ) (hC : 0 < C) (i : ℕ) : ∀ (K : ℕ) (n : ℕ → ℕ), (∀ j < K, n j < C) → i < K →
    (∑ j ∈ range K, n j * C ^ j) / C ^ i % C = n i := by
  induction i with
  | zero =>
    intro K n hn hi
    obtain ⟨q, rfl⟩ : ∃ q, K = q + 1 := ⟨K - 1, by omega⟩
    rw [pow_zero, Nat.div_one, sum_range_succ', pow_zero, mul_one]
    have : ∑ j ∈ range q, n (j + 1) * C ^ (j + 1) = C * ∑ j ∈ range q, n (j + 1) * C ^ j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (hn 0 (by omega))]
  | succ i ih =>
    intro K n hn hi
    obtain ⟨q, rfl⟩ : ∃ q, K = q + 1 := ⟨K - 1, by omega⟩
    rw [sum_range_succ', pow_zero, mul_one]
    have : ∑ j ∈ range q, n (j + 1) * C ^ (j + 1) = C * ∑ j ∈ range q, n (j + 1) * C ^ j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hC, Nat.div_eq_of_lt (hn 0 (by omega)), add_zero]
    exact ih q (fun j => n (j + 1)) (fun j hj => hn _ (by omega)) (by omega)

theorem lane_bit (i K : ℕ) (n : ℕ → ℕ) (hn : ∀ j < K, n j < 2 ^ 176) (hi : i < K) :
    Nat.testBit (∑ j ∈ range K, n j * (2 ^ 176) ^ j) (175 + 176 * i) = Nat.testBit (n i) 175 := by
  have h := lane_div (2 ^ 176) (by positivity) i K n hn hi
  rw [← Nat.testBit_div_two_pow, pow_mul, ← h, Nat.testBit_mod_two_pow]
  simp

theorem B_eq : B = 2 ^ 176 := by norm_num [B]

theorem ones_eq (L : ℕ) : ones L = pk B L fun _ => 1 := by
  have h : (pk B L fun _ => 1) * (B - 1) = B ^ L - 1 := by
    simp only [pk, one_mul]; exact geom_sum_mul B L
  unfold ones; rw [← h]; exact Int.mul_ediv_cancel _ (by norm_num [B])

theorem iota_eq (L : ℕ) : iota L = pk B L fun i => (i : ℤ) := by
  have h : (pk B L fun i => (i : ℤ)) * (B - 1) = L * B ^ L - B * ones L := by
    rw [ones_eq]
    induction L with
    | zero => simp [pk]
    | succ L ih =>
      simp only [pk, sum_range_succ, one_mul] at ih ⊢
      rw [add_mul, ih]; push_cast; ring
  unfold iota; rw [← h]; exact Int.mul_ediv_cancel _ (by norm_num [B])

theorem nn_sound {K : ℕ} {U : ℕ → ℤ} (hU : ∀ i < K, |U i| < 2 ^ 175) (h : nn K (pk B K U) = true) :
    ∀ i < K, 0 ≤ U i := by
  intro i hi
  have ho : off K = pk B K fun _ => 2 ^ 175 := by
    have : off K = 2 ^ 175 * ones K := by unfold off; norm_num
    rw [this, ones_eq, pk_mul]; simp only [mul_one]
  have h1 : Nat.land (pk B K U + off K).toNat (off K).toNat = (off K).toNat := Nat.eq_of_beq_eq_true h
  have cast : ∀ f : ℕ → ℤ, (∀ j < K, 0 ≤ f j) →
      (pk B K f).toNat = ∑ j ∈ range K, (f j).toNat * (2 ^ 176) ^ j := fun f hf => by
    have : pk B K f = ((∑ j ∈ range K, (f j).toNat * (2 ^ 176) ^ j : ℕ) : ℤ) := by
      unfold pk; rw [Nat.cast_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [B_eq, Nat.cast_mul, Int.toNat_of_nonneg (hf j (mem_range.1 hj)), Nat.cast_pow, Nat.cast_pow]; rfl
    rw [this, Int.toNat_natCast]
  have hp : ∀ j < K, 0 ≤ U j + 2 ^ 175 ∧ U j + 2 ^ 175 < 2 ^ 176 := fun j hj => by
    have := abs_lt.1 (hU j hj); constructor <;> [linarith [this.1]; linarith [this.2]]
  rw [ho, pk_add, cast _ fun j hj => (hp j hj).1, cast _ fun _ _ => by positivity] at h1
  have h2 := congrArg (fun m => Nat.testBit m (175 + 176 * i)) h1
  have h2' : (Nat.testBit (∑ j ∈ range K, (U j + 2 ^ 175).toNat * (2 ^ 176) ^ j) (175 + 176 * i) &&
      Nat.testBit (∑ j ∈ range K, ((2:ℤ) ^ 175).toNat * (2 ^ 176) ^ j) (175 + 176 * i)) =
      Nat.testBit (∑ j ∈ range K, ((2:ℤ) ^ 175).toNat * (2 ^ 176) ^ j) (175 + 176 * i) := by
    rw [← Nat.testBit_and]; exact h2
  have hlt : ∀ j < K, (U j + 2 ^ 175).toNat < 2 ^ 176 := fun j hj => by
    have := hp j hj
    zify; rw [Int.toNat_of_nonneg this.1]; exact this.2
  rw [lane_bit i K _ hlt hi, lane_bit i K (fun _ => ((2:ℤ) ^ 175).toNat) (fun _ _ => by norm_num) hi] at h2'
  have h3 : Nat.testBit ((2:ℤ) ^ 175).toNat 175 = true := by
    rw [show ((2:ℤ) ^ 175).toNat = 2 ^ 175 by norm_num]; exact Nat.testBit_two_pow_self
  rw [h3, Bool.and_true] at h2'
  have h4 := Nat.ge_two_pow_of_testBit h2'
  have h5 := (hp i hi).1
  zify at h4; rw [Int.toNat_of_nonneg h5] at h4
  linarith

/-! ### Ngưỡng -/

def plen : List Pc → ℕ
  | [] => 0
  | p :: r => p.L + plen r

def line : List Pc → ℕ → ℤ
  | [], _ => 0
  | p :: r, i => if i < p.L then p.A + p.S * i else line r (i - p.L)

theorem tp_eq : ∀ ps : List Pc, tp ps = pk B (plen ps) (line ps)
  | [] => by simp [tp, plen, pk]
  | p :: r => by
    have e : tp (p :: r) = p.A * ones p.L + p.S * iota p.L + B ^ p.L * tp r := rfl
    rw [e, tp_eq r, ones_eq, iota_eq, pk_mul, pk_mul, pk_add]
    show _ = pk B (p.L + plen r) _
    rw [pk_append]
    congr 1
    · unfold pk; refine sum_congr rfl fun i hi => ?_
      simp only [line, ite_eq_left (mem_range.1 hi)]; ring
    · congr 1; unfold pk; refine sum_congr rfl fun i _ => ?_
      simp only [line]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Kích thước ngưỡng vừa làn. -/
def small : List Pc → Bool
  | [] => true
  | p :: r => decide (|p.A| ≤ 2 ^ 51) && decide (|p.S| * p.L ≤ 2 ^ 51) && small r

theorem line_le : ∀ (ps : List Pc) (i : ℕ), small ps = true → |line ps i| ≤ 2 ^ 52
  | [], _, _ => by simp [line]
  | p :: r, i, h => by
    simp only [small, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [line]
    split_ifs with hi
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have : |p.S| * |(i:ℤ)| ≤ |p.S| * p.L := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hi.le
      linarith [h.1.1, h.1.2]
    · exact line_le r _ h.2

theorem run_cons (cs : Bool) (K : ℕ) (m1 m0 : ℤ) (t : List Pc) (ts : List (List Pc)) (st : Tr St) :
    run cs K m1 m0 (t :: ts) st = and (and (nn K (2 ^ 120 * (tp t + (m0 * ones K + m1 * iota K)) - tot cs st))
      (nn K (2 ^ 120 * (tp t - (m0 * ones K + m1 * iota K)) + tot cs st)))
      (run cs K m1 (m0 + m1 * K) ts (st.map St.next)) := rfl

theorem map_map {α β γ : Type} (f : α → β) (g : β → γ) : ∀ t : Tr α, (t.map f).map g = t.map (g ∘ f)
  | .lf _ => rfl
  | .nd l r => by
    have e1 : ((Tr.nd l r).map f).map g = .nd ((l.map f).map g) ((r.map f).map g) := rfl
    have e2 : (Tr.nd l r).map (g ∘ f) = .nd (l.map (g ∘ f)) (r.map (g ∘ f)) := rfl
    rw [e1, e2, map_map f g l, map_map f g r]

theorem All.imp {α : Type} {P Q : α → Prop} (h : ∀ a, P a → Q a) : ∀ t : Tr α, t.All P → t.All Q
  | .lf a, ha => h a ha
  | .nd l r, ha => ⟨All.imp h l ha.1, All.imp h r ha.2⟩

/-- Tính đúng của `run`. -/
theorem run_sound (cs : Bool) {K : ℕ} (hK : 1 ≤ K) (m1 : ℤ) (t : Tr (ℤ × ℕ)) (hab : ab t ≤ 2 ^ 52) :
    ∀ (ts : List (List Pc)) (m0 : ℤ) (k : ℕ) (F : ℤ × ℕ → St), 1 ≤ k →
    (∀ ps ∈ ts, plen ps = K ∧ small ps = true) →
    (∀ i : ℕ, i < K * ts.length → |m0 + m1 * i| ≤ 2 ^ 52) →
    t.All (fun p => Ok K k p (F p) ∧ 1 ≤ p.2 ∧ K * p.2 ≤ 2 ^ 40 ∧ (k + K * ts.length) * p.2 ≤ 2 ^ 40) →
    run cs K m1 m0 ts (t.map F) = true →
    ∀ (b : ℕ) (ps : List Pc), ts[b]? = some ps → ∀ i < K,
      |Gf cs t (k + K * b + i : ℕ) - (m0 + m1 * (K * b + i))| ≤ line ps i + ab t * (1 / 2 ^ 36) := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ _ _ _ _ b ps hb; simp at hb
  | cons p0 ts ih =>
    intro m0 k F hk hts hm hF hrun b ps hb i hi
    rw [run_cons, Bool.and_eq_true, Bool.and_eq_true] at hrun
    obtain ⟨⟨r1, r2⟩, r3⟩ := hrun
    have hlen : (p0 :: ts).length = ts.length + 1 := rfl
    cases b with
    | zero =>
      have hp : p0 = ps := by simpa using hb
      subst hp
      obtain ⟨hl, hsm⟩ := hts p0 (by simp)
      obtain ⟨X, hX, hX2⟩ := tot_lanes cs F t (All.imp (fun p h => ⟨h.1, by
        have := h.2.2.2; nlinarith [Nat.zero_le (K * (p0 :: ts).length * p.2)]⟩) t hF)
      rw [tp_eq, hl, ones_eq, iota_eq, hX] at r1 r2
      simp only [pk_mul, pk_add, pk_sub] at r1 r2
      have bX : ∀ j < K, |(X j : ℝ)| ≤ 2 ^ 173 := fun j hj => by
        have h1 := hX2 j hj
        have h2 := Gf_le cs (k + j : ℕ) t
        have h3 : |(X j : ℝ) / 2 ^ 120| ≤ 2 ^ 53 := by
          have := abs_add_le ((X j : ℝ) / 2 ^ 120 - Gf cs t (k + j : ℕ)) (Gf cs t (k + j : ℕ))
          rw [sub_add_cancel] at this
          have h4 : ab t * (1 / 2 ^ 36) ≤ 2 ^ 52 * (1 / 2 ^ 36) := mul_le_mul_of_nonneg_right hab (by positivity)
          refine this.trans ((add_le_add h1 h2).trans ((add_le_add h4 hab).trans ?_)); norm_num
        rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 120), div_le_iff₀ (by positivity)] at h3
        refine h3.trans (by norm_num)
      have bX' : ∀ j < K, |X j| ≤ 2 ^ 173 := fun j hj => by exact_mod_cast bX j hj
      have bm : ∀ j < K, |m0 + m1 * j| ≤ 2 ^ 52 := fun j hj => hm j (by rw [hlen]; nlinarith)
      have bl := fun j => line_le p0 j hsm
      have s1 := nn_sound (fun j hj => ?_) r1 i hi
      have s2 := nn_sound (fun j hj => ?_) r2 i hi
      · have h1 := abs_le.1 (hX2 i hi)
        have t1 : (X i : ℝ) ≤ 2 ^ 120 * (line p0 i + (m0 + m1 * i)) := by
          have : X i ≤ 2 ^ 120 * (line p0 i + (m0 + m1 * i)) := by linarith
          exact_mod_cast this
        have t2 : -(2 ^ 120 * (line p0 i - (m0 + m1 * i))) ≤ (X i : ℝ) := by
          have : -(2 ^ 120 * (line p0 i - (m0 + m1 * i))) ≤ X i := by linarith
          exact_mod_cast this
        have t3 : (X i : ℝ) / 2 ^ 120 ≤ line p0 i + (m0 + m1 * i) := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have t4 : -(line p0 i - (m0 + m1 * i)) ≤ (X i : ℝ) / 2 ^ 120 := by
          rw [le_div_iff₀ (by positivity)]; linarith
        rw [Nat.mul_zero, Nat.add_zero, Nat.cast_zero, mul_zero, zero_add, abs_le]
        constructor <;> linarith [h1.1, h1.2]
      · have := abs_le.1 (bX' j hj); have := abs_le.1 (bm j hj); have := abs_le.1 (bl j)
        rw [abs_lt]; constructor <;> norm_num at * <;> linarith
      · have := abs_le.1 (bX' j hj); have := abs_le.1 (bm j hj); have := abs_le.1 (bl j)
        rw [abs_lt]; constructor <;> norm_num at * <;> linarith
    | succ b =>
      have hb' : ts[b]? = some ps := by simpa using hb
      rw [map_map] at r3
      have := ih (m0 + m1 * K) (k + K) (St.next ∘ F) (by omega) (fun q hq => hts q (by simp [hq])) (fun j hj => by
          have := hm (K + j) (by rw [hlen]; nlinarith)
          rw [show m0 + m1 * K + m1 * j = m0 + m1 * ((K + j : ℕ) : ℤ) by push_cast; ring]; exact this)
        (All.imp (fun p h => ⟨h.1.next hK hk h.2.1 h.2.2.1 (by
          have := h.2.2.2; nlinarith [Nat.zero_le (K * (p0 :: ts).length * p.2)]), h.2.1, h.2.2.1, by
          have := h.2.2.2; rw [hlen] at this; rw [show k + K + K * ts.length = k + K * (ts.length + 1) by ring]
          exact this⟩) t hF) r3 b ps hb' i hi
      convert this using 2
      · rw [show k + K * (b + 1) + i = k + K + K * b + i by ring]; push_cast; ring

end Goi

#print axioms Goi.run_sound
