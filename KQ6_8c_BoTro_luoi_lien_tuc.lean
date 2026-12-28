import KQ6_8b_BoTro_dung_dan
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Từ lưới tần số sang mọi tần số

`Lvl.sound`: nếu các phép kiểm trên số nguyên của một mức lưới đều đúng thì
`|Σ_j y_j sin(z a_j Δ) - m₀| ≤ √(C z)` với mọi `z` thực trong khoảng của mức đó.
-/

open Finset

namespace Goi

/-! ### Nội suy -/

theorem interp_le {f f1 f2 : ℝ → ℝ} {M a : ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x) (h2 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hM : ∀ x, |f2 x| ≤ M) (ha : f a ≤ 0) (hb : f (a + 1) ≤ 0) {x : ℝ} (hx : a ≤ x) (hx' : x ≤ a + 1) :
    f x ≤ M / 8 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a)
  let g : ℝ → ℝ := fun x => f x - M / 2 * ((x - a) * (a + 1 - x))
  have g1 : ∀ x, HasDerivAt g (f1 x - M / 2 * (1 * (a + 1 - x) + (x - a) * (-1))) x := fun x =>
    (h1 x).sub ((((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).const_sub (a + 1))).const_mul (M / 2))
  have g2 : ∀ x, HasDerivAt (fun x => f1 x - M / 2 * (1 * (a + 1 - x) + (x - a) * (-1))) (f2 x + M) x := fun x => by
    have := (h2 x).sub ((((((hasDerivAt_id x).const_sub (a + 1)).const_mul 1).add
      (((hasDerivAt_id x).sub_const a).mul_const (-1)))).const_mul (M / 2))
    exact this.congr_deriv (by ring)
  have hmono : Monotone fun x => f1 x - M / 2 * (1 * (a + 1 - x) + (x - a) * (-1)) :=
    monotone_of_hasDerivAt_nonneg g2 fun x => by
      show 0 ≤ f2 x + M
      have := (abs_le.1 (hM x)).1; linarith
  have hd : deriv g = fun x => f1 x - M / 2 * (1 * (a + 1 - x) + (x - a) * (-1)) := funext fun x => (g1 x).deriv
  have hc : ConvexOn ℝ Set.univ g := MonotoneOn.convexOn_of_deriv convex_univ
    (fun x _ => (g1 x).continuousAt.continuousWithinAt) (fun x _ => (g1 x).differentiableAt.differentiableWithinAt)
    (by rw [hd]; exact hmono.monotoneOn _)
  have h3 := hc.2 (Set.mem_univ a) (Set.mem_univ (a + 1)) (by linarith : 0 ≤ a + 1 - x) (by linarith : 0 ≤ x - a) (by ring)
  have e : (a + 1 - x) • a + (x - a) • (a + 1) = x := by simp only [smul_eq_mul]; ring
  rw [e] at h3
  simp only [g, smul_eq_mul, sub_self, zero_mul, mul_zero, sub_zero] at h3
  have t1 : (a + 1 - x) * f a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) ha
  have t2 : (x - a) * f (a + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hb
  have t3 : (x - a) * (a + 1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - a - 1 / 2)]
  have t4 := mul_le_mul_of_nonneg_left t3 (by linarith : 0 ≤ M / 2)
  linarith

/-- `Σ_j |y_j| a_j²`. -/
noncomputable def m2 (t : Tr (ℤ × ℕ)) : ℝ := t.sum fun p => |(p.1 : ℝ)| * (p.2 / 2 ^ 24) ^ 2

theorem Gf_deriv (cs : Bool) : ∀ t : Tr (ℤ × ℕ), ∃ f1 f2 : ℝ → ℝ,
    (∀ x, HasDerivAt (Gf cs t) (f1 x) x) ∧ (∀ x, HasDerivAt f1 (f2 x) x) ∧ ∀ x, |f2 x| ≤ m2 t
  | .lf p => by
    set c : ℝ := p.2 / 2 ^ 24 with hc
    have e : Gf cs (.lf p) = fun x => (p.1:ℝ) * cis cs (x * c) := by
      funext x; show (p.1:ℝ) * _ = _; rw [hc, mul_div_assoc]
    have hl : ∀ x : ℝ, HasDerivAt (fun x => x * c) c x := fun x => by simpa using (hasDerivAt_id x).mul_const c
    rw [e]
    have hb : ∀ v : ℝ, |v| ≤ 1 → |(p.1:ℝ) * (-(v * c) * c)| ≤ m2 (.lf p) := fun v hv => by
      show _ ≤ |(p.1:ℝ)| * c ^ 2
      rw [show (p.1:ℝ) * (-(v * c) * c) = -((p.1:ℝ) * v * c ^ 2) by ring, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg c)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hv) (sq_nonneg c)
    cases cs
    · refine ⟨fun x => p.1 * (Real.cos (x * c) * c), fun x => p.1 * (-(Real.sin (x * c) * c) * c),
        fun x => (Real.hasDerivAt_sin (x * c) |>.comp x (hl x)).const_mul _, fun x => ?_, fun x => hb _ (Real.abs_sin_le_one _)⟩
      have := ((Real.hasDerivAt_cos (x * c) |>.comp x (hl x)).mul_const c).const_mul (p.1:ℝ)
      exact this.congr_deriv (by ring)
    · refine ⟨fun x => p.1 * (-Real.sin (x * c) * c), fun x => p.1 * (-(Real.cos (x * c) * c) * c),
        fun x => (Real.hasDerivAt_cos (x * c) |>.comp x (hl x)).const_mul _, fun x => ?_, fun x => hb _ (Real.abs_cos_le_one _)⟩
      have := ((Real.hasDerivAt_sin (x * c) |>.comp x (hl x)).neg.mul_const c).const_mul (p.1:ℝ)
      exact this
  | .nd l r => by
    obtain ⟨f1, f2, a1, a2, a3⟩ := Gf_deriv cs l
    obtain ⟨g1, g2, b1, b2, b3⟩ := Gf_deriv cs r
    exact ⟨fun x => f1 x + g1 x, fun x => f2 x + g2 x, fun x => (a1 x).add (b1 x), fun x => (a2 x).add (b2 x),
      fun x => (abs_add_le _ _).trans (add_le_add (a3 x) (b3 x))⟩

theorem Gf_interp (cs : Bool) (t : Tr (ℤ × ℕ)) (m c s : ℝ) (n : ℕ) (h0 : |Gf cs t n - m| ≤ c + s * n)
    (h1 : |Gf cs t (n + 1 : ℕ) - m| ≤ c + s * (n + 1 : ℕ)) {x : ℝ} (hx : (n:ℝ) ≤ x) (hx' : x ≤ n + 1) :
    |Gf cs t x - m| ≤ c + s * x + m2 t / 8 := by
  obtain ⟨f1, f2, a1, a2, a3⟩ := Gf_deriv cs t
  have h0' := abs_le.1 h0
  have h1' := abs_le.1 h1
  push_cast at h1'
  have hl : ∀ x : ℝ, HasDerivAt (fun x => c + s * x) s x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul s).const_add c
  have u1 := interp_le (f := fun x => Gf cs t x - m - (c + s * x)) (f1 := fun x => f1 x - s) (f2 := f2)
    (fun x => ((a1 x).sub_const m).sub (hl x)) (fun x => (a2 x).sub_const s) a3 (a := n)
    (by linarith [h0'.2]) (by linarith [h1'.2]) hx hx'
  have u2 := interp_le (f := fun x => -(Gf cs t x - m) - (c + s * x)) (f1 := fun x => -f1 x - s) (f2 := fun x => -f2 x)
    (fun x => ((a1 x).sub_const m).neg.sub (hl x)) (fun x => (a2 x).neg.sub_const s) (fun x => by rw [abs_neg]; exact a3 x)
    (a := n) (by linarith [h0'.1]) (by linarith [h1'.1]) hx hx'
  rw [abs_le]; constructor <;> linarith

/-! ### Các đoạn của ngưỡng -/

/-- Kiểm các đoạn: liên tục/giảm tại chỗ nối và nằm dưới `√(Q x)`. -/
def pcs (Q e : ℤ) : ℤ → ℤ → List Pc → Bool
  | _, _, [] => true
  | K, pr, p :: r => decide (1 ≤ p.L) && decide (p.A ≤ pr) && decide (0 ≤ p.A + e) && decide (0 ≤ p.A + p.S * p.L + e) &&
    decide ((p.A + e) ^ 2 ≤ Q * K) && decide ((p.A + p.S * p.L + e) ^ 2 ≤ Q * (K + p.L)) &&
    pcs Q e (K + p.L) (p.A + p.S * p.L) r

theorem chord {a b Q K L x : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 ≤ Q * K) (h2 : b ^ 2 ≤ Q * (K + L))
    (hx : K ≤ x) (hx' : x ≤ K + L) : a + (b - a) / L * (x - K) ≤ √(Q * x) := by
  set θ := (x - K) / L with hθ
  have h0 : 0 ≤ θ := div_nonneg (by linarith) hL.le
  have h3 : θ ≤ 1 := (div_le_one hL).2 (by linarith)
  have hxe : x = K + θ * L := by rw [hθ]; field_simp; ring
  have e : a + (b - a) / L * (x - K) = (1 - θ) * a + θ * b := by rw [hθ]; field_simp; ring
  rw [e]
  apply Real.le_sqrt_of_sq_le
  have h4 : ((1 - θ) * a + θ * b) ^ 2 ≤ (1 - θ) * a ^ 2 + θ * b ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ 1 - θ)) (sq_nonneg (a - b))]
  have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - θ)
  have h6 := mul_le_mul_of_nonneg_left h2 h0
  calc _ ≤ (1 - θ) * (Q * K) + θ * (Q * (K + L)) := h4.trans (add_le_add h5 h6)
    _ = Q * x := by rw [hxe]; ring

theorem pcs_sound (cs : Bool) (t : Tr (ℤ × ℕ)) (m : ℝ) {Q e : ℤ} {er : ℝ} (her : 0 ≤ er) (he : er + m2 t / 8 ≤ e) :
    ∀ (ps : List Pc) (K : ℕ) (pr : ℤ), pcs Q e K pr ps = true →
    (∀ i < plen ps, |Gf cs t (K + i : ℕ) - m| ≤ line ps i + er) →
    ∀ x : ℝ, K ≤ x → x + 1 ≤ K + plen ps → |Gf cs t x - m| ≤ √(Q * x)
  | [], K, _, _, _, x, hx, hx' => by simp only [plen, Nat.cast_zero] at hx'; linarith
  | p :: r, K, pr, h, hg, x, hx, hx' => by
    have hm2 : 0 ≤ m2 t := t.sum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    simp only [pcs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hL, hpr⟩, p1⟩, p2⟩, p3⟩, p4⟩, h5⟩ := h
    have hpl : plen (p :: r) = p.L + plen r := rfl
    have hLr : (0:ℝ) < p.L := by exact_mod_cast hL
    have q1 : (0:ℝ) ≤ p.A + e := by exact_mod_cast p1
    have q2 : (0:ℝ) ≤ p.A + p.S * p.L + e := by exact_mod_cast p2
    have q3 : ((p.A:ℝ) + e) ^ 2 ≤ Q * K := by exact_mod_cast p3
    have q4 : ((p.A:ℝ) + p.S * p.L + e) ^ 2 ≤ Q * (K + p.L) := by exact_mod_cast p4
    rcases lt_or_ge x (K + p.L) with hc | hc
    · -- trong đoạn đầu
      have hch := chord hLr q1 q2 q3 q4 hx hc.le
      have e1 : ((p.A:ℝ) + p.S * p.L + e - (p.A + e)) / p.L = p.S := by field_simp; ring
      rw [e1] at hch
      refine le_trans ?_ hch
      set i := ⌊x - K⌋₊ with hi
      have hxK : 0 ≤ x - K := by linarith
      have i1 : (i:ℝ) ≤ x - K := Nat.floor_le hxK
      have i2 : x - K < i + 1 := Nat.lt_floor_add_one _
      have i3 : i < p.L := by exact_mod_cast (by linarith : (i:ℝ) < p.L)
      have g0 := hg i (by omega)
      have l0 : line (p :: r) i = p.A + p.S * i := by simp only [line]; rw [ite_eq_left i3]
      rw [l0] at g0
      push_cast at g0
      by_cases hend : i + 1 < plen (p :: r)
      · have g1 := hg (i + 1) hend
        have l1 : line (p :: r) (i + 1) ≤ p.A + p.S * (i + 1 : ℕ) := by
          simp only [line]
          by_cases hi1 : i + 1 < p.L
          · rw [ite_eq_left hi1]
          · rw [ite_eq_right hi1]
            have e2 : i + 1 = p.L := by omega
            rw [e2, Nat.sub_self]
            cases r with
            | nil => simp only [plen] at hend; omega
            | cons p' r' =>
              simp only [pcs, Bool.and_eq_true, decide_eq_true_eq] at h5
              simp only [line]
              rw [ite_eq_left (by omega)]
              simpa using h5.1.1.1.1.1.2
        have l1' : (line (p :: r) (i + 1) : ℝ) ≤ p.A + p.S * (i + 1) := by exact_mod_cast l1
        have := Gf_interp cs t m (p.A - p.S * K + er) p.S (K + i) (by push_cast; linarith)
          (by rw [show K + i + 1 = K + (i + 1) by ring]; push_cast at g1 ⊢; linarith) (x := x)
          (by push_cast; linarith) (by push_cast; linarith)
        linarith
      · have h6 : (plen (p :: r) : ℝ) ≤ i + 1 := by exact_mod_cast not_lt.1 hend
        have hxe : x = K + i := by linarith
        rw [hxe]
        have : (K:ℝ) + i - K = i := by ring
        rw [this]; linarith
    · have := pcs_sound cs t m her he r (K + p.L) (p.A + p.S * p.L) (by push_cast; exact h5) (fun i hi => by
        have g := hg (p.L + i) (by omega)
        have l0 : line (p :: r) (p.L + i) = line r i := by
          simp only [line]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
        rwa [l0, ← Nat.add_assoc] at g) x (by push_cast; linarith) (by rw [hpl] at hx'; push_cast at hx' ⊢; linarith)
      exact this

theorem plen_append : ∀ p q : List Pc, plen (p ++ q) = plen p + plen q
  | [], q => by simp [plen]
  | a :: p, q => by
    show a.L + plen (p ++ q) = a.L + plen p + plen q
    rw [plen_append p q, Nat.add_assoc]

theorem line_append : ∀ (p q : List Pc) (i : ℕ), line (p ++ q) i = if i < plen p then line p i else line q (i - plen p)
  | [], q, i => by simp [plen]
  | a :: p, q, i => by
    show (if i < a.L then a.A + a.S * i else line (p ++ q) (i - a.L)) = _
    have e : plen (a :: p) = a.L + plen p := rfl
    rw [line_append p q, e]
    by_cases h : i < a.L
    · rw [ite_eq_left h, ite_eq_left (by omega)]; simp only [line]; rw [ite_eq_left h]
    · rw [ite_eq_right h]
      by_cases h2 : i < a.L + plen p
      · rw [ite_eq_left h2, ite_eq_left (by omega)]; simp only [line]; rw [ite_eq_right h]
      · rw [ite_eq_right h2, ite_eq_right (by omega), Nat.sub_sub]

theorem plen_flatten {K : ℕ} : ∀ ts : List (List Pc), (∀ p ∈ ts, plen p = K) → plen ts.flatten = K * ts.length
  | [], _ => rfl
  | p :: ts, h => by
    rw [List.flatten_cons, plen_append, h p (by simp), plen_flatten ts fun q hq => h q (by simp [hq]), List.length_cons]
    ring

theorem line_flatten {K : ℕ} (hK : 0 < K) : ∀ (ts : List (List Pc)), (∀ p ∈ ts, plen p = K) →
    ∀ (i : ℕ), i < K * ts.length → ∃ ps, ts[i / K]? = some ps ∧ line ts.flatten i = line ps (i % K)
  | [], _, i, hi => by simp at hi
  | p :: ts, h, i, hi => by
    rw [List.flatten_cons, line_append, h p (by simp)]
    by_cases hc : i < K
    · exact ⟨p, by rw [Nat.div_eq_of_lt hc]; rfl, by rw [ite_eq_left hc, Nat.mod_eq_of_lt hc]⟩
    · obtain ⟨ps, h1, h2⟩ := line_flatten hK ts (fun q hq => h q (by simp [hq])) (i - K) (by
        rw [List.length_cons] at hi; rw [Nat.mul_succ] at hi; omega)
      refine ⟨ps, ?_, ?_⟩
      · rw [Nat.div_eq_sub_div hK (not_lt.1 hc)]; simpa using h1
      · rw [ite_eq_right hc, h2, ← Nat.mod_eq_sub_mod (not_lt.1 hc)]

/-! ### Tổng nguyên trên cây -/

noncomputable def Tr.isum {α : Type} (f : α → Int) (t : Tr α) : Int :=
  Tr.rec (motive := fun _ => Int) f (fun _ _ x y => Int.add x y) t

noncomputable def Tr.all {α : Type} (f : α → Bool) (t : Tr α) : Bool :=
  Tr.rec (motive := fun _ => Bool) f (fun _ _ x y => and x y) t

theorem isum_eq {α : Type} (f : α → ℤ) : ∀ t : Tr α, ((t.isum f : ℤ) : ℝ) = t.sum fun a => (f a : ℝ)
  | .lf _ => rfl
  | .nd l r => by
    have : (Tr.nd l r).isum f = l.isum f + r.isum f := rfl
    rw [this, Int.cast_add, isum_eq f l, isum_eq f r]; rfl

theorem all_eq {α : Type} (f : α → Bool) : ∀ t : Tr α, t.all f = true → t.All fun a => f a = true
  | .lf _, h => h
  | .nd l r, h => by
    have h' : (l.all f && r.all f) = true := h
    rw [Bool.and_eq_true] at h'
    exact ⟨all_eq f l h'.1, all_eq f r h'.2⟩

theorem sum_congr' {α : Type} {f g : α → ℝ} (h : ∀ a, f a = g a) (t : Tr α) : t.sum f = t.sum g := by
  rw [funext h]

theorem sum_mul' {α : Type} (f : α → ℝ) (c : ℝ) : ∀ t : Tr α, t.sum f * c = t.sum fun a => f a * c
  | .lf _ => rfl
  | .nd l r => by
    show (l.sum f + r.sum f) * c = _
    rw [add_mul, sum_mul' f c l, sum_mul' f c r]; rfl

/-- Nhân mọi `a_j` với `μ`. -/
noncomputable def scale (μ : ℕ) (t : Tr (ℤ × ℕ)) : Tr (ℤ × ℕ) := t.map fun p => (p.1, Nat.mul p.2 μ)

theorem sum_map {α β : Type} (f : α → β) (g : β → ℝ) : ∀ t : Tr α, (t.map f).sum g = t.sum (g ∘ f)
  | .lf _ => rfl
  | .nd l r => by
    show (l.map f).sum g + (r.map f).sum g = _
    rw [sum_map f g l, sum_map f g r]; rfl

theorem all_map {α β : Type} (f : α → β) (P : β → Prop) : ∀ t : Tr α, (t.map f).All P ↔ t.All (P ∘ f)
  | .lf _ => Iff.rfl
  | .nd l r => and_congr (all_map f P l) (all_map f P r)

theorem Gf_scale (cs : Bool) (μ : ℕ) (t : Tr (ℤ × ℕ)) (x : ℝ) : Gf cs (scale μ t) x = Gf cs t (μ * x) := by
  unfold Gf scale; rw [sum_map]
  refine sum_congr' (fun p => ?_) t
  show (p.1:ℝ) * cis cs (x * ((p.2 * μ : ℕ) : ℝ) / 2 ^ 24) = _
  congr 2; push_cast; ring

theorem ab_scale (μ : ℕ) (t : Tr (ℤ × ℕ)) : ab (scale μ t) = ab t := by unfold ab scale; rw [sum_map]; rfl

theorem ab_isum (t : Tr (ℤ × ℕ)) : ab t = ((t.isum fun p => |p.1| : ℤ) : ℝ) := by
  rw [isum_eq]; exact sum_congr' (fun p => by push_cast; rfl) t

theorem m2_isum (t : Tr (ℤ × ℕ)) : m2 t = ((t.isum fun p => |p.1| * (p.2 * p.2) : ℤ) : ℝ) / 2 ^ 48 := by
  rw [isum_eq, div_eq_mul_inv, sum_mul']; exact sum_congr' (fun p => by push_cast; ring) t

/-! ### Một mức lưới -/

/-- Các phép kiểm số học của một đoạn lưới: bước `μ`, chỉ số đầu `k0`, `n` khối dài `32 K2`. -/
structure Lvl (cs : Bool) (t : Tr (ℤ × ℕ)) (m0 Q e : ℤ) (K2 μ k0 n : ℕ) (ts : List (List Pc)) : Prop where
  run : run cs (32 * K2) 0 m0 ts ((scale μ t).map (init K2 k0)) = true
  pcs : pcs Q e k0 (2 ^ 60) ts.flatten = true
  len : (Nat.beq ts.length n && ts.all fun p => Nat.beq (plen p) (32 * K2) && small p) = true
  bnd : (scale μ t).all (fun p => Nat.ble 1 p.2 && Nat.ble ((k0 + 32 * K2 * n) * p.2) (2 ^ 40)) = true
  err : decide ((scale μ t).isum (fun p => |p.1|) * 2 ^ 15 + (scale μ t).isum (fun p => |p.1| * (p.2 * p.2)) ≤ e * 2 ^ 51) = true
  siz : decide ((scale μ t).isum (fun p => |p.1|) ≤ 2 ^ 52 ∧ |m0| ≤ 2 ^ 52 ∧ 1 ≤ K2 ∧ 1 ≤ k0 ∧ 1 ≤ n) = true

theorem Lvl.sound {cs : Bool} {t : Tr (ℤ × ℕ)} {m0 Q e : ℤ} {K2 μ k0 n : ℕ} {ts : List (List Pc)}
    (h : Lvl cs t m0 Q e K2 μ k0 n ts) {x : ℝ} (hx : k0 ≤ x) (hx' : x + 1 ≤ k0 + 32 * K2 * n) :
    |Gf cs t (μ * x) - m0| ≤ √(Q * x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨s1, s2, s3, s4, s5⟩ := of_decide_eq_true h6
  have h5 := of_decide_eq_true h5
  rw [Bool.and_eq_true] at h3
  have hn : ts.length = n := Nat.eq_of_beq_eq_true h3.1
  have hts : ∀ p ∈ ts, plen p = 32 * K2 ∧ small p = true := fun p hp => by
    have := List.all_eq_true.1 h3.2 p hp
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.eq_of_beq_eq_true this.1, this.2⟩
  set t' := scale μ t with ht'
  have hK : 1 ≤ 32 * K2 := by omega
  have hab : ab t' ≤ 2 ^ 52 := by rw [ab_isum]; exact_mod_cast s1
  have hbnd := all_eq _ t' h4
  have hF : t'.All fun p => Ok (32 * K2) k0 p (init K2 k0 p) ∧ 1 ≤ p.2 ∧ 32 * K2 * p.2 ≤ 2 ^ 40 ∧
      (k0 + 32 * K2 * ts.length) * p.2 ≤ 2 ^ 40 := All.imp (fun p hp => by
    rw [Bool.and_eq_true] at hp
    have a1 : 1 ≤ p.2 := Nat.le_of_ble_eq_true hp.1
    have a2 : (k0 + 32 * K2 * n) * p.2 ≤ 2 ^ 40 := Nat.le_of_ble_eq_true hp.2
    have a3 : 32 * K2 * p.2 ≤ 2 ^ 40 := le_trans (Nat.mul_le_mul_right _ (by nlinarith)) a2
    have a4 : k0 * p.2 ≤ 2 ^ 40 := le_trans (Nat.mul_le_mul_right _ (by omega)) a2
    exact ⟨init_ok s3 s4 a1 a3 a4, a1, a3, by rw [hn]; exact a2⟩) t' hbnd
  have hrs := run_sound cs hK 0 t' hab ts m0 k0 _ s4 hts (fun i _ => by simpa using s2) hF h1
  have hpl := plen_flatten ts fun p hp => (hts p hp).1
  have hgrid : ∀ i < plen ts.flatten, |Gf cs t' (k0 + i : ℕ) - m0| ≤ line ts.flatten i + ab t' * (1 / 2 ^ 36) := by
    intro i hi
    rw [hpl] at hi
    obtain ⟨ps, q1, q2⟩ := line_flatten (by omega) ts (fun p hp => (hts p hp).1) i hi
    have := hrs _ ps q1 (i % (32 * K2)) (Nat.mod_lt _ (by omega))
    rw [Nat.add_assoc, Nat.div_add_mod] at this
    rw [q2]; simpa using this
  have her : ab t' * (1 / 2 ^ 36) + m2 t' / 8 ≤ e := by
    rw [ab_isum, m2_isum]
    have h5' : ((t'.isum fun p => |p.1| : ℤ) : ℝ) * 2 ^ 15 + ((t'.isum fun p => |p.1| * (p.2 * p.2) : ℤ) : ℝ) ≤ e * 2 ^ 51 := by
      exact_mod_cast h5
    have e1 : ((t'.isum fun p => |p.1| : ℤ) : ℝ) * (1 / 2 ^ 36) + ((t'.isum fun p => |p.1| * (p.2 * p.2) : ℤ) : ℝ) / 2 ^ 48 / 8 =
      (((t'.isum fun p => |p.1| : ℤ) : ℝ) * 2 ^ 15 + ((t'.isum fun p => |p.1| * (p.2 * p.2) : ℤ) : ℝ)) / 2 ^ 51 := by ring
    rw [e1, div_le_iff₀ (by positivity)]; exact h5'
  have := pcs_sound cs t' m0 (mul_nonneg (ab_nonneg _) (by positivity)) her ts.flatten k0 _ h2 hgrid x hx
    (by rw [hpl, hn]; push_cast; exact hx')
  rwa [ht', Gf_scale] at this

end Goi

#print axioms Goi.Lvl.sound
