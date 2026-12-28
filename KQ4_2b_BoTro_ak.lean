import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bổ trợ cho 4.3 và 4.4: trung bình dấu và các đại lượng `a_k`

`avg k f c = 𝔼 f(c + S_k)`, `S_k = ε_1 + ⋯ + ε_k`, `ε_i = ±1` độc lập, đều.
`a s k = 2^{⌊k/2⌋ - ks} 𝔼 w_s(S_k)` đúng như (poly:M) (`a_eq_rpow`); `a_odd_lt`: `a_{2j+1} < a_{2j}`;
`a2_le`: `a_2 ≤ 2^{1-s}`.
-/

open Finset Real

namespace S4.Walk

/-- `avg k f c = 𝔼 f(c + S_k)`. -/
noncomputable def avg : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f, c => f c
  | k + 1, f, c => (avg k f (c + 1) + avg k f (c - 1)) / 2

lemma avg_zero (f : ℤ → ℝ) (c : ℤ) : avg 0 f c = f c := rfl
lemma avg_succ (k : ℕ) (f : ℤ → ℝ) (c : ℤ) :
    avg (k + 1) f c = (avg k f (c + 1) + avg k f (c - 1)) / 2 := rfl

/-- Tính trung thực của định nghĩa: `2^k avg k f c = Σ_{ε ∈ {±1}^k} f(c + Σ ε_i)`. -/
theorem avg_eq_sum (f : ℤ → ℝ) (k : ℕ) : ∀ c : ℤ, avg k f c * 2 ^ k =
    ∑ ε : Fin k → Bool, f (c + ∑ i, (if ε i then (1:ℤ) else -1)) := by
  induction k with
  | zero => intro c; simp [avg]
  | succ k ih =>
    intro c
    rw [avg_succ, ← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ite_true, Bool.false_eq_true, ite_false]
    have e1 : ∀ x : ℤ, c + (1 + x) = (c + 1) + x := fun x => by ring
    have e2 : ∀ x : ℤ, c + (-1 + x) = (c - 1) + x := fun x => by ring
    simp only [e1, e2]
    rw [← ih (c + 1), ← ih (c - 1), pow_succ]
    ring

/-- `𝔼 f(c + S_{k+1}) = 𝔼 g(c + S_k)` với `g(n) = (f(n+1)+f(n-1))/2` (lấy trung bình theo
dấu cuối). -/
theorem avg_last (f : ℤ → ℝ) (k : ℕ) :
    ∀ c, avg (k + 1) f c = avg k (fun n => (f (n + 1) + f (n - 1)) / 2) c := by
  induction k with
  | zero => intro c; rfl
  | succ k ih => intro c; rw [avg_succ, ih, ih, avg_succ]

theorem avg_mono {f g : ℤ → ℝ} (k : ℕ) : ∀ c : ℤ,
    (∀ n : ℤ, c - k ≤ n → n ≤ c + k → f n ≤ g n) → avg k f c ≤ avg k g c := by
  induction k with
  | zero => intro c h; exact h c (by simp) (by simp)
  | succ k ih =>
    intro c h
    rw [avg_succ, avg_succ]
    have h1 := ih (c + 1) (fun n h1 h2 => h n (by omega) (by omega))
    have h2 := ih (c - 1) (fun n h1 h2 => h n (by omega) (by omega))
    linarith

theorem avg_strict {f g : ℤ → ℝ} (k : ℕ) : ∀ c : ℤ,
    (∀ n : ℤ, c - k ≤ n → n ≤ c + k → f n ≤ g n) → f (c + k) < g (c + k) →
      avg k f c < avg k g c := by
  induction k with
  | zero => intro c _ h; show f c < g c; simpa using h
  | succ k ih =>
    intro c h hs
    rw [avg_succ, avg_succ]
    have h1 := ih (c + 1) (fun n h1 h2 => h n (by omega) (by omega)) (by
      have : c + 1 + (k:ℤ) = c + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact hs)
    have h2 := avg_mono k (c - 1) (fun n h1 h2 => h n (by omega) (by omega))
    linarith

theorem avg_const (r : ℝ) (k : ℕ) : ∀ c, avg k (fun _ => r) c = r := by
  induction k with
  | zero => intro c; rfl
  | succ k ih => intro c; rw [avg_succ, ih, ih]; ring

theorem avg_smul (r : ℝ) (f : ℤ → ℝ) (k : ℕ) : ∀ c, avg k (fun n => r * f n) c = r * avg k f c := by
  induction k with
  | zero => intro c; rfl
  | succ k ih => intro c; rw [avg_succ, avg_succ, ih, ih]; ring

theorem avg_add (f g : ℤ → ℝ) (k : ℕ) :
    ∀ c, avg k (fun n => f n + g n) c = avg k f c + avg k g c := by
  induction k with
  | zero => intro c; rfl
  | succ k ih => intro c; rw [avg_succ, avg_succ, avg_succ, ih, ih]; ring

theorem avg_nonneg {f : ℤ → ℝ} (hf : ∀ n, 0 ≤ f n) (k : ℕ) (c : ℤ) : 0 ≤ avg k f c := by
  have := avg_mono (f := fun _ => (0:ℝ)) (g := f) k c (fun n _ _ => hf n)
  rwa [avg_const] at this

/-- `𝔼 (c + S_k)^2 = c^2 + k`. -/
theorem avg_sq (k : ℕ) : ∀ c : ℤ, avg k (fun n => ((n:ℝ)) ^ 2) c = (c:ℝ) ^ 2 + k := by
  induction k with
  | zero => intro c; simp [avg]
  | succ k ih => intro c; rw [avg_succ, ih, ih]; push_cast; ring

/-- Bất đẳng thức Jensen cho hàm lõm trên `[0,∞)`. -/
theorem avg_jensen {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Ici 0) φ) {f : ℤ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (k : ℕ) : ∀ c, avg k (fun n => φ (f n)) c ≤ φ (avg k f c) := by
  induction k with
  | zero => intro c; exact le_rfl
  | succ k ih =>
    intro c
    rw [avg_succ, avg_succ]
    have hA := avg_nonneg hf k (c + 1)
    have hB := avg_nonneg hf k (c - 1)
    have hc := hφ.2 (Set.mem_Ici.2 hA) (Set.mem_Ici.2 hB) (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have e : 1 / 2 * avg k f (c + 1) + 1 / 2 * avg k f (c - 1) =
        (avg k f (c + 1) + avg k f (c - 1)) / 2 := by ring
    rw [e] at hc
    linarith [ih (c + 1), ih (c - 1)]

/-- `(𝔼 f)^2 ≤ 𝔼 f^2`. -/
theorem avg_sq_jensen (f : ℤ → ℝ) (k : ℕ) : ∀ c, (avg k f c) ^ 2 ≤ avg k (fun n => (f n) ^ 2) c := by
  induction k with
  | zero => intro c; exact le_rfl
  | succ k ih =>
    intro c
    rw [avg_succ, avg_succ]
    nlinarith [sq_nonneg (avg k f (c + 1) - avg k f (c - 1)), ih (c + 1), ih (c - 1)]

lemma pascal_sum (k : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ range (k + 1 + 1), ((k + 1).choose i : ℝ) * F i =
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * F (i + 1) +
        ∑ i ∈ range (k + 1), (k.choose i : ℝ) * F i := by
  rw [Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one]
  have h2 : ∑ i ∈ range (k + 1), (k.choose (i + 1) : ℝ) * F (i + 1) + 1 * F 0 =
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * F i := by
    have := Finset.sum_range_succ' (fun i => (k.choose i : ℝ) * F i) (k + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero] at this
    simp only [Nat.choose_zero_right, Nat.cast_one] at this
    linarith
  linarith

/-- Dạng đóng nhị thức: `𝔼 f(c+S_k) = 2^{-k} Σ_i C(k,i) f(c + 2i - k)`. -/
theorem avg_binom (f : ℤ → ℝ) (k : ℕ) : ∀ c : ℤ,
    avg k f c = (1 / 2 ^ k) * ∑ i ∈ range (k + 1), (k.choose i : ℝ) * f (c + 2 * i - k) := by
  induction k with
  | zero => intro c; simp [avg]
  | succ k ih =>
    intro c
    rw [avg_succ, ih, ih]
    have := pascal_sum k (fun i => f (c + 2 * (i:ℤ) - ((k + 1 : ℕ) : ℤ)))
    rw [this]
    have e1 : ∀ i : ℕ, f (c + 1 + 2 * (i:ℤ) - k) =
        f (c + 2 * ((i + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
      intro i; congr 1; push_cast; ring
    have e2 : ∀ i : ℕ, f (c - 1 + 2 * (i:ℤ) - k) = f (c + 2 * (i : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
      intro i; congr 1; push_cast; ring
    simp only [e1, e2]
    rw [pow_succ]; ring

/-! ## Trọng đa thức và các đại lượng `a_k` -/

/-- `w_s(n) = (1+|n|)^s`. -/
noncomputable def ws (s : ℝ) (n : ℤ) : ℝ := (1 + |(n:ℝ)|) ^ s

/-- `a_k = 2^{⌊k/2⌋} (2^s)^{-k} 𝔼 w_s(S_k)` (xem `a_eq_rpow`). -/
noncomputable def a (s : ℝ) (k : ℕ) : ℝ := (2:ℝ) ^ (k / 2) / ((2:ℝ) ^ s) ^ k * avg k (ws s) 0

/-- `a_k = 2^{⌊k/2⌋ - ks} 𝔼 w_s(S_k)`, đúng như (poly:M). -/
theorem a_eq_rpow (s : ℝ) (k : ℕ) :
    a s k = (2:ℝ) ^ (((k / 2 : ℕ) : ℝ) - k * s) * avg k (ws s) 0 := by
  unfold a
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast, mul_comm (k:ℝ) s,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]

lemma two_rpow_one_sub (s : ℝ) : (2:ℝ) ^ (1 - s) = 2 / 2 ^ s := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]

lemma ws_ge_one {s : ℝ} (hs : 0 ≤ s) (n : ℤ) : 1 ≤ ws s n :=
  Real.one_le_rpow (by linarith [abs_nonneg (n:ℝ)]) hs

lemma ws_shift {s : ℝ} (hs : 0 < s) (n : ℤ) :
    (ws s (n + 1) + ws s (n - 1)) / 2 ≤ 2 ^ s * ws s n ∧
    (n ≠ 0 → (ws s (n + 1) + ws s (n - 1)) / 2 < 2 ^ s * ws s n) := by
  have hn0 := abs_nonneg (n:ℝ)
  have k1 : 1 + |((n + 1 : ℤ) : ℝ)| ≤ 2 * (1 + |(n:ℝ)|) := by
    push_cast; linarith [abs_add_le (n:ℝ) 1, abs_one (α := ℝ)]
  have k2 : 1 + |((n - 1 : ℤ) : ℝ)| ≤ 2 * (1 + |(n:ℝ)|) := by
    push_cast; linarith [abs_sub (n:ℝ) 1, abs_one (α := ℝ)]
  have e : (2:ℝ) ^ s * ws s n = (2 * (1 + |(n:ℝ)|)) ^ s := by
    unfold ws; rw [Real.mul_rpow (by norm_num) (by positivity)]
  rw [e]
  have p1 : ws s (n + 1) ≤ (2 * (1 + |(n:ℝ)|)) ^ s :=
    Real.rpow_le_rpow (by positivity) k1 hs.le
  have p2 : ws s (n - 1) ≤ (2 * (1 + |(n:ℝ)|)) ^ s :=
    Real.rpow_le_rpow (by positivity) k2 hs.le
  refine ⟨by linarith, fun hn => ?_⟩
  have h1 : (1:ℝ) ≤ |(n:ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have k1' : 1 + |((n + 1 : ℤ) : ℝ)| < 2 * (1 + |(n:ℝ)|) := by
    push_cast; linarith [abs_add_le (n:ℝ) 1, abs_one (α := ℝ)]
  have p1' : ws s (n + 1) < (2 * (1 + |(n:ℝ)|)) ^ s :=
    Real.rpow_lt_rpow (by positivity) k1' hs
  linarith

/-- [Định lý poly:thm, Bước 3]  `a_{2j+1} < a_{2j}` với `j ≥ 1`, `s > 0`. -/
theorem a_odd_lt {s : ℝ} (hs : 0 < s) (j : ℕ) (hj : 1 ≤ j) : a s (2 * j + 1) < a s (2 * j) := by
  have hT : 0 < (2:ℝ) ^ s := by positivity
  have hlt : avg (2 * j + 1) (ws s) 0 < avg (2 * j) (fun n => 2 ^ s * ws s n) 0 := by
    rw [avg_last]
    apply avg_strict
    · intro n _ _; exact (ws_shift hs n).1
    · exact (ws_shift hs _).2 (by omega)
  rw [avg_smul] at hlt
  unfold a
  rw [show (2 * j + 1) / 2 = j by omega, show (2 * j) / 2 = j by omega, pow_succ]
  have hP : 0 < (2:ℝ) ^ j / (((2:ℝ) ^ s) ^ (2 * j) * 2 ^ s) := by positivity
  calc (2:ℝ) ^ j / (((2:ℝ) ^ s) ^ (2 * j) * 2 ^ s) * avg (2 * j + 1) (ws s) 0
      < (2:ℝ) ^ j / (((2:ℝ) ^ s) ^ (2 * j) * 2 ^ s) * (2 ^ s * avg (2 * j) (ws s) 0) :=
        mul_lt_mul_of_pos_left hlt hP
    _ = (2:ℝ) ^ j / ((2:ℝ) ^ s) ^ (2 * j) * avg (2 * j) (ws s) 0 := by
        field_simp

lemma ws_val (s : ℝ) : ws s 0 = 1 ∧ ws s 2 = 3 ^ s ∧ ws s (-2) = 3 ^ s ∧ ws s 4 = 5 ^ s ∧
    ws s (-4) = 5 ^ s := by
  unfold ws; norm_num

/-- `𝔼 w_s(S_2) = (3^s+1)/2`. -/
lemma avg2 (s : ℝ) : avg 2 (ws s) 0 = (3 ^ s + 1) / 2 := by
  obtain ⟨h0, h2, h2', _, _⟩ := ws_val s
  simp only [avg_succ, avg_zero]
  norm_num [h0, h2, h2']
  ring

/-- `𝔼 w_s(S_4) = (6 + 8·3^s + 2·5^s)/16`. -/
lemma avg4 (s : ℝ) : avg 4 (ws s) 0 = (6 + 8 * 3 ^ s + 2 * 5 ^ s) / 16 := by
  obtain ⟨h0, h2, h2', h4, h4'⟩ := ws_val s
  simp only [avg_succ, avg_zero]
  norm_num [h0, h2, h2', h4, h4']
  ring

/-- [Định lý poly:thm, Bước 3]  `a_2 ≤ 2^{1-s} = C_{w_s}` với `0 ≤ s ≤ 1`. -/
theorem a2_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : a s 2 ≤ (2:ℝ) ^ (1 - s) := by
  have hc := (Real.concaveOn_rpow hs0 hs1).2 (Set.mem_Ici.2 (by norm_num : (0:ℝ) ≤ 3))
    (Set.mem_Ici.2 (by norm_num : (0:ℝ) ≤ 1)) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  norm_num at hc
  have hT : 0 < (2:ℝ) ^ s := by positivity
  rw [two_rpow_one_sub]
  unfold a
  rw [avg2]
  norm_num
  rw [div_le_div_iff₀ (by positivity) hT]
  nlinarith [mul_le_mul_of_nonneg_left hc hT.le]

end S4.Walk

#print axioms S4.Walk.avg_eq_sum
#print axioms S4.Walk.avg_binom
#print axioms S4.Walk.a_eq_rpow
#print axioms S4.Walk.a_odd_lt
#print axioms S4.Walk.a2_le
