import KQ6_8c_BoTro_luoi_lien_tuc
import KQ6_8d_BoSung_beta_bang_nhau

/-!
# Nối các phép kiểm số nguyên với `β_{s,κ}`

* `beta_low_sin`, `beta_low_cos`: cận dưới của `β_{1/2,1}`, `β_{1/2,2}` từ bất đẳng thức với mọi tần số;
* `upper_half_two`: cận trên của `β_{1/2,2}` từ một biểu diễn tại các nút (nội suy tuyến tính và tổng Poisson),
  thay cho (jet:hatk) trong trường hợp này.
-/

open Real Finset

namespace Goi

/-! ### Tập chỉ số của cây -/

def Ix {α : Type} : Tr α → Type
  | .lf _ => Unit
  | .nd l r => Ix l ⊕ Ix r

instance ixFin {α : Type} : (t : Tr α) → Fintype (Ix t)
  | .lf _ => inferInstanceAs (Fintype Unit)
  | .nd l r => @instFintypeSum _ _ (ixFin l) (ixFin r)

def Tr.get {α : Type} : (t : Tr α) → Ix t → α
  | .lf a, _ => a
  | .nd l _, .inl i => l.get i
  | .nd _ r, .inr i => r.get i

theorem sum_ix {α : Type} (f : α → ℝ) : ∀ t : Tr α, ∑ i, f (t.get i) = t.sum f
  | .lf a => by
    show ∑ _i : Unit, f a = f a
    simp
  | .nd l r => by
    show ∑ i : Ix l ⊕ Ix r, f ((Tr.nd l r).get i) = l.sum f + r.sum f
    rw [Fintype.sum_sum_type, ← sum_ix f l, ← sum_ix f r]; rfl

theorem all_ix {α : Type} {P : α → Prop} : ∀ t : Tr α, t.All P → ∀ i, P (t.get i)
  | .lf _, h, _ => h
  | .nd l _, h, .inl i => all_ix l h.1 i
  | .nd _ r, h, .inr i => all_ix r h.2 i

/-! ### Cận dưới -/

theorem beta_low_sin (t : Tr (ℤ × ℕ)) {N : ℕ} (hN : 0 < N) (ha : t.All fun p => 2 * p.2 ≤ N)
    (h : ∀ z : ℝ, 0 < z → |Gf false t z| ≤ √((2 ^ 56 * N : ℝ) * z)) :
    |t.sum fun p => (p.1 : ℝ) * p.2| / (2 ^ 40 * N) ≤ AS.beta (1 / 2) 1 := by
  have : Fact ((0:ℝ) ≤ 1 / 2) := ⟨by norm_num⟩
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hb := AS.beta_lower_dual (s := 1 / 2) (κ := 1) (Nat.ceil_pos.2 (by norm_num)) (by norm_num)
    (fun i : Ix t => ((t.get i).1 : ℝ)) (fun i => ((t.get i).2 : ℝ) / N) (fun i => by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hNr]
      have := all_ix t ha i
      have : (2:ℝ) * (t.get i).2 ≤ N := by exact_mod_cast this
      linarith) (Q := 2 ^ 40) (by positivity) fun l hl => by
      have e : ∑ i, ((t.get i).1 : ℝ) * AS.Kf (1 / 2) 1 l (((t.get i).2 : ℝ) / N) =
          l ^ (-(1 / 2) : ℝ) * Gf false t (l * 2 ^ 24 / N) := by
        rw [sum_ix (fun p : ℤ × ℕ => (p.1 : ℝ) * AS.Kf (1 / 2) 1 l ((p.2 : ℝ) / N)) t, mul_comm]
        unfold Gf; rw [sum_mul']
        refine sum_congr' (fun p => ?_) t
        rw [AS.Kf_one (by norm_num) (by norm_num)]
        have : l * 2 ^ 24 / N * p.2 / 2 ^ 24 = l * (p.2 / N) := by ring
        show _ = (p.1 : ℝ) * sin _ * _
        rw [this]; ring
      rw [e, abs_mul, abs_of_pos (rpow_pos_of_pos hl _)]
      refine (mul_le_mul_of_nonneg_left (h _ (by positivity)) (rpow_pos_of_pos hl _).le).trans (le_of_eq ?_)
      have e2 : (2 ^ 56 * N : ℝ) * (l * 2 ^ 24 / N) = (2 ^ 40) ^ 2 * l := by field_simp
      rw [e2, sqrt_mul (by positivity), sqrt_sq (by positivity), rpow_neg hl.le, ← sqrt_eq_rpow]
      field_simp
  convert hb using 1
  rw [sum_ix (fun p : ℤ × ℕ => (p.1 : ℝ) * ((((p.2 : ℝ) / N) ^ 1) / ((Nat.factorial 1 : ℕ) : ℝ))) t]
  have : (t.sum fun p => (p.1 : ℝ) * ((((p.2 : ℝ) / N) ^ 1) / ((Nat.factorial 1 : ℕ) : ℝ))) =
      (t.sum fun p => (p.1 : ℝ) * p.2) * (1 / N) := by
    rw [sum_mul']; exact sum_congr' (fun p => by simp [Nat.factorial]; ring) t
  rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / N)]; field_simp

theorem beta_low_cos (t : Tr (ℤ × ℕ)) {N : ℕ} (hN : 0 < N) (ha : t.All fun p => 2 * p.2 ≤ N) {m : ℝ}
    (hm : (t.sum fun p => (p.1 : ℝ)) = m)
    (h : ∀ z : ℝ, 0 < z → |Gf true t z - m| ≤ √((2 ^ 56 * N : ℝ) * z)) :
    |t.sum fun p => (p.1 : ℝ) * p.2 ^ 2| / (2 ^ 41 * N ^ 2) ≤ AS.beta (1 / 2) 2 := by
  have : Fact ((0:ℝ) ≤ 1 / 2) := ⟨by norm_num⟩
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hsub : ∀ (f g : ℤ × ℕ → ℝ) (t : Tr (ℤ × ℕ)), (t.sum fun p => f p - g p) = t.sum f - t.sum g := fun f g t => by
    induction t with
    | lf a => rfl
    | nd l r h1 h2 =>
      show (l.sum fun p => f p - g p) + (r.sum fun p => f p - g p) = l.sum f + r.sum f - (l.sum g + r.sum g)
      rw [h1, h2]; ring
  have hb := AS.beta_lower_dual (s := 1 / 2) (κ := 2) (Nat.ceil_pos.2 (by norm_num)) (by norm_num)
    (fun i : Ix t => ((t.get i).1 : ℝ)) (fun i => ((t.get i).2 : ℝ) / N) (fun i => by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hNr]
      have := all_ix t ha i
      have : (2:ℝ) * (t.get i).2 ≤ N := by exact_mod_cast this
      linarith) (Q := 2 ^ 40) (by positivity) fun l hl => by
      have e : ∑ i, ((t.get i).1 : ℝ) * AS.Kf (1 / 2) 2 l (((t.get i).2 : ℝ) / N) =
          l ^ (-(1 / 2) : ℝ) * (Gf true t (l * 2 ^ 24 / N) - m) := by
        rw [sum_ix (fun p : ℤ × ℕ => (p.1 : ℝ) * AS.Kf (1 / 2) 2 l ((p.2 : ℝ) / N)) t, mul_comm, ← hm]
        unfold Gf; rw [← hsub, sum_mul']
        refine sum_congr' (fun p => ?_) t
        rw [AS.Kf_half_two]
        have : l * 2 ^ 24 / N * p.2 / 2 ^ 24 = l * (p.2 / N) := by ring
        show _ = ((p.1 : ℝ) * cos _ - _) * _
        rw [this]; ring
      rw [e, abs_mul, abs_of_pos (rpow_pos_of_pos hl _)]
      refine (mul_le_mul_of_nonneg_left (h _ (by positivity)) (rpow_pos_of_pos hl _).le).trans (le_of_eq ?_)
      have e2 : (2 ^ 56 * N : ℝ) * (l * 2 ^ 24 / N) = (2 ^ 40) ^ 2 * l := by field_simp
      rw [e2, sqrt_mul (by positivity), sqrt_sq (by positivity), rpow_neg hl.le, ← sqrt_eq_rpow]
      field_simp
  convert hb using 1
  rw [sum_ix (fun p : ℤ × ℕ => (p.1 : ℝ) * ((((p.2 : ℝ) / N) ^ 2) / ((Nat.factorial 2 : ℕ) : ℝ))) t]
  have : (t.sum fun p => (p.1 : ℝ) * ((((p.2 : ℝ) / N) ^ 2) / ((Nat.factorial 2 : ℕ) : ℝ))) =
      (t.sum fun p => (p.1 : ℝ) * p.2 ^ 2) * (1 / (2 * N ^ 2)) := by
    rw [sum_mul']; exact sum_congr' (fun p => by norm_num [Nat.factorial]; field_simp) t
  rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * N ^ 2))]; field_simp

/-- Một mức lưới, phát biểu theo `z = μ x`; `Q = C μ`. -/
theorem Lvl.z {cs : Bool} {t : Tr (ℤ × ℕ)} {m0 Q e : ℤ} {K2 μ k0 n : ℕ} {ts : List (List Pc)}
    (h : Lvl cs t m0 Q e K2 μ k0 n ts) {C : ℝ} (hμ : 0 < μ) (hC : (Q:ℝ) = C * μ) {z : ℝ} (h1 : (μ * k0 : ℕ) ≤ z)
    (h2 : z ≤ (μ * (k0 + 32 * K2 * n - 1) : ℕ)) : |Gf cs t z - m0| ≤ √(C * z) := by
  have hμr : (0:ℝ) < μ := by exact_mod_cast hμ
  obtain ⟨-, -, -, s4, -⟩ := of_decide_eq_true h.siz
  have e : ((k0 + 32 * K2 * n - 1 : ℕ) : ℝ) = k0 + 32 * K2 * n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [Nat.cast_mul, e] at h2
  rw [Nat.cast_mul] at h1
  have := h.sound (x := z / μ) ((le_div_iff₀ hμr).2 (by linarith)) (by
    have : z / μ ≤ k0 + 32 * K2 * n - 1 := (div_le_iff₀ hμr).2 (by linarith)
    linarith)
  rw [mul_div_cancel₀ _ hμr.ne', hC] at this
  convert this using 2; field_simp

/-- Tần số lớn. -/
theorem big_z {cs : Bool} {t : Tr (ℤ × ℕ)} {m0 : ℤ} {C z0 : ℕ}
    (h : decide ((t.isum (fun p => |p.1|) + |m0|) ^ 2 ≤ (C * z0 : ℕ)) = true) {z : ℝ} (hz : (z0:ℝ) ≤ z) :
    |Gf cs t z - m0| ≤ √(C * z) := by
  have h := of_decide_eq_true h
  apply Real.le_sqrt_of_sq_le
  have h1 : |Gf cs t z - m0| ≤ ab t + |(m0:ℝ)| := (abs_sub _ _).trans (add_le_add (Gf_le cs z t) le_rfl)
  have h2 : (ab t + |(m0:ℝ)|) ^ 2 ≤ C * z0 := by rw [ab_isum]; exact_mod_cast h
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (h2.trans (mul_le_mul_of_nonneg_left hz (by positivity)))

theorem sqrt_small {a b C z z0 : ℝ} (hz : 0 < z) (hz' : z ≤ z0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : z0 * (a + b * z0 ^ 2) ^ 2 ≤ C) : a * z + b * z ^ 3 ≤ √(C * z) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : a + b * z ^ 2 ≤ a + b * z0 ^ 2 := by gcongr
  have h2 : z * (a + b * z ^ 2) ^ 2 ≤ C := le_trans (mul_le_mul hz' (pow_le_pow_left₀ (by positivity) h1 2) (by positivity) (by linarith)) h
  calc _ = z * (z * (a + b * z ^ 2) ^ 2) := by ring
    _ ≤ z * C := mul_le_mul_of_nonneg_left h2 hz.le
    _ = C * z := mul_comm _ _

theorem sin_cube {x : ℝ} (hx : |x| ≤ 1) : |sin x - x| ≤ |x| ^ 3 / 4 := by
  have h := abs_le.1 (Real.sin_bound hx)
  have h3 : |x ^ 3| = |x| ^ 3 := abs_pow x 3
  have h4 := abs_le.1 h3.le
  have h5 : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) hx (by norm_num)
  have h6 : 0 ≤ |x| ^ 3 := by positivity
  rw [abs_le]; constructor <;> linarith [h.1, h.2, h4.1, h4.2]

/-- Tần số nhỏ, trường hợp `sin`. -/
theorem small_sin {t : Tr (ℤ × ℕ)} {C z0 : ℕ} (ha : t.all (fun p => Nat.ble (p.2 * z0) (2 ^ 24)) = true)
    (h : decide ((z0 : ℤ) * (|t.isum fun p => p.1 * p.2| * 2 ^ 50 + (t.isum fun p => |p.1| * (p.2 * (p.2 * p.2))) * (z0 * z0)) ^ 2
      ≤ C * 2 ^ 148) = true) {z : ℝ} (hz : 0 < z) (hz' : z ≤ z0) :
    |Gf false t z| ≤ √(C * z) := by
  have h := of_decide_eq_true h
  have ha := all_eq _ t ha
  have key : ∀ t : Tr (ℤ × ℕ), (t.All fun p => Nat.ble (p.2 * z0) (2 ^ 24) = true) →
      |Gf false t z - (t.sum fun p => (p.1:ℝ) * p.2) * (z / 2 ^ 24)| ≤
        (t.sum fun p => |(p.1:ℝ)| * p.2 ^ 3) * ((z / 2 ^ 24) ^ 3 / 4) := fun t => by
    induction t with
    | lf p =>
      intro hp
      have hp' : p.2 * z0 ≤ 2 ^ 24 := Nat.le_of_ble_eq_true hp
      have hp2 : (p.2:ℝ) * z0 ≤ 2 ^ 24 := by exact_mod_cast hp'
      show |(p.1:ℝ) * sin (z * p.2 / 2 ^ 24) - (p.1:ℝ) * p.2 * (z / 2 ^ 24)| ≤ |(p.1:ℝ)| * p.2 ^ 3 * _
      have hx0 : 0 ≤ z * p.2 / 2 ^ 24 := by positivity
      have hx : |z * p.2 / 2 ^ 24| ≤ 1 := by
        rw [abs_of_nonneg hx0, div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α := ℝ) p.2); linarith
      have := sin_cube hx
      rw [abs_of_nonneg hx0] at this
      rw [show (p.1:ℝ) * sin (z * p.2 / 2 ^ 24) - (p.1:ℝ) * p.2 * (z / 2 ^ 24) =
        p.1 * (sin (z * p.2 / 2 ^ 24) - z * p.2 / 2 ^ 24) by ring, abs_mul]
      refine (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans (le_of_eq (by ring))
    | nd l r h1 h2 =>
      intro hp
      have a1 := h1 hp.1
      have a2 := h2 hp.2
      show |Gf false l z + Gf false r z - ((l.sum fun p => (p.1:ℝ) * p.2) + r.sum fun p => (p.1:ℝ) * p.2) * (z / 2 ^ 24)| ≤
        ((l.sum fun p => |(p.1:ℝ)| * p.2 ^ 3) + r.sum fun p => |(p.1:ℝ)| * p.2 ^ 3) * _
      have := (abs_add_le _ _).trans (add_le_add a1 a2)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
      congr 1; ring
  have k := key t ha
  set L := t.sum fun p => (p.1:ℝ) * p.2 with hL
  set M := t.sum fun p => |(p.1:ℝ)| * p.2 ^ 3 with hM
  have eL : L = ((t.isum fun p => p.1 * p.2 : ℤ) : ℝ) := by rw [isum_eq]; exact sum_congr' (fun p => by push_cast; rfl) t
  have eM : M = ((t.isum fun p => |p.1| * (p.2 * (p.2 * p.2)) : ℤ) : ℝ) := by
    rw [isum_eq]; exact sum_congr' (fun p => by push_cast; ring) t
  have hM0 : 0 ≤ M := t.sum_nonneg fun _ => by positivity
  have h' : (z0:ℝ) * (|L| * 2 ^ 50 + M * (z0 * z0)) ^ 2 ≤ C * 2 ^ 148 := by rw [eL, eM]; exact_mod_cast h
  have h2 := sqrt_small (a := |L| / 2 ^ 24) (b := M / 2 ^ 74) (C := C) hz hz' (by positivity) (by positivity) (by
    have : (z0:ℝ) * (|L| / 2 ^ 24 + M / 2 ^ 74 * z0 ^ 2) ^ 2 = z0 * (|L| * 2 ^ 50 + M * (z0 * z0)) ^ 2 / 2 ^ 148 := by ring
    rw [this, div_le_iff₀ (by positivity)]; exact h')
  refine le_trans ?_ h2
  have h3 := abs_add_le (Gf false t z - L * (z / 2 ^ 24)) (L * (z / 2 ^ 24))
  rw [sub_add_cancel, abs_mul L, abs_of_pos (by positivity : 0 < z / 2 ^ 24)] at h3
  refine h3.trans ((add_le_add k le_rfl).trans (le_of_eq (by ring)))

/-- Tần số nhỏ, trường hợp `cos` (cận thô `|cos u - 1| ≤ u²/2` là đủ). -/
theorem small_cos {t : Tr (ℤ × ℕ)} {m0 : ℤ} (hm : t.isum (fun p => p.1) = m0) {C z0 : ℕ}
    (h : decide ((z0 : ℤ) ^ 3 * (t.isum fun p => |p.1| * (p.2 * p.2)) ^ 2 ≤ C * 2 ^ 98) = true)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ z0) : |Gf true t z - m0| ≤ √(C * z) := by
  have h := of_decide_eq_true h
  have key : ∀ t : Tr (ℤ × ℕ), |Gf true t z - t.sum fun p => (p.1:ℝ)| ≤
        (t.sum fun p => |(p.1:ℝ)| * p.2 ^ 2) * ((z / 2 ^ 24) ^ 2 / 2) := fun t => by
    induction t with
    | lf p =>
      show |(p.1:ℝ) * cos (z * p.2 / 2 ^ 24) - (p.1:ℝ)| ≤ |(p.1:ℝ)| * p.2 ^ 2 * _
      have a1 := Real.one_sub_sq_div_two_le_cos (x := z * p.2 / 2 ^ 24)
      have a2 := Real.cos_le_one (z * p.2 / 2 ^ 24)
      rw [show (p.1:ℝ) * cos (z * p.2 / 2 ^ 24) - p.1 = p.1 * (cos (z * p.2 / 2 ^ 24) - 1) by ring, abs_mul]
      have a3 : |cos (z * p.2 / 2 ^ 24) - 1| ≤ (z * p.2 / 2 ^ 24) ^ 2 / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z * p.2 / 2 ^ 24)]
      refine (mul_le_mul_of_nonneg_left a3 (abs_nonneg _)).trans (le_of_eq (by ring))
    | nd l r h1 h2 =>
      show |Gf true l z + Gf true r z - ((l.sum fun p => (p.1:ℝ)) + r.sum fun p => (p.1:ℝ))| ≤
        ((l.sum fun p => |(p.1:ℝ)| * p.2 ^ 2) + r.sum fun p => |(p.1:ℝ)| * p.2 ^ 2) * _
      have := (abs_add_le _ _).trans (add_le_add h1 h2)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
      congr 1; ring
  have k := key t
  set M := t.sum fun p => |(p.1:ℝ)| * p.2 ^ 2 with hM
  have eM : M = ((t.isum fun p => |p.1| * (p.2 * p.2) : ℤ) : ℝ) := by
    rw [isum_eq]; exact sum_congr' (fun p => by push_cast; ring) t
  have em : (t.sum fun p => (p.1:ℝ)) = m0 := by rw [← hm, isum_eq]
  rw [em] at k
  have hM0 : 0 ≤ M := t.sum_nonneg fun _ => by positivity
  have h' : (z0:ℝ) ^ 3 * M ^ 2 ≤ C * 2 ^ 98 := by rw [eM]; exact_mod_cast h
  refine k.trans (Real.le_sqrt_of_sq_le ?_)
  have h4 : z ^ 3 * M ^ 2 ≤ C * 2 ^ 98 := le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hz' 3) (sq_nonneg _)) h'
  calc _ = z * (z ^ 3 * M ^ 2) / 2 ^ 98 := by ring
    _ ≤ z * (C * 2 ^ 98) / 2 ^ 98 := by gcongr
    _ = C * z := by ring

/-! ### Cận trên cho `κ = 1`, `n = 512` -/

theorem beta_up_512 {ι : Type} [Fintype ι] (c l : ι → ℝ) (hl : ∀ i, l i ∈ Set.Icc 0 (π / AS.hn 512))
    (hc : ∑ i, |c i| ≤ 0.91778092)
    (he : ∀ j, |AS.xn 512 j - ∑ i, c i * AS.Av (1 / 2) 512 (l i) j| ≤ 2e-11) : AS.beta (1 / 2) 1 < 0.918230 := by
  have : Fact ((0:ℝ) ≤ 1 / 2) := ⟨by norm_num⟩
  have hs0 : (0:ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h : 1 ≤ 512 := by norm_num
  have hh : AS.hn 512 = 1 / 1024 := by unfold AS.hn; norm_num
  have h1 := AS.Ln_upper_primal hs0 h c l hl he
  have h2 := AS.upper_grid hs0 hs1 h (s := 1 / 2)
  have e1 : (π / AS.hn 512) ^ (1 / 2 : ℝ) * √(2 * (512 : ℕ)) ≤ 2000 := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by rw [hh]; positivity), hh]
    apply Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := Real.pi_lt_d2
    push_cast; nlinarith
  have e2 : (1 - AS.hn 512) ^ ((1 / 2 : ℝ) - 1) ≤ 1.0004889 := by
    rw [hh, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [inv_le_comm₀ (by apply Real.sqrt_pos.2; norm_num) (by norm_num)]
    apply Real.le_sqrt_of_sq_le; norm_num
  have h3 : AS.Ln (1 / 2) 512 (Set.Icc 0 (π / AS.hn 512)) ≤ 0.91778092 + 2000 * 2e-11 := by
    refine h1.trans (add_le_add hc (mul_le_mul_of_nonneg_right e1 (by norm_num)))
  have h4 := AS.Ln_nonneg (1 / 2) 512 (Set.Icc 0 (π / AS.hn 512))
  refine (h2.trans (mul_le_mul e2 h3 h4 (by norm_num))).trans_lt ?_
  norm_num

/-! ### Chứng chỉ gốc -/

theorem run_single {cs : Bool} {K : ℕ} {m1 m0 : ℤ} {p : List Pc} {st : Tr St} {T : ℤ} (hT : tot cs st = T)
    (h : and (nn K (2 ^ 120 * (tp p + (m0 * ones K + m1 * iota K)) - T))
      (nn K (2 ^ 120 * (tp p - (m0 * ones K + m1 * iota K)) + T)) = true) : run cs K m1 m0 [p] st = true := by
  rw [run_cons, hT, h]; rfl

/-- `l_i = a_i 2n Δ`: tần số của nút `(y,a)`. -/
noncomputable def frq (n : ℕ) (p : ℤ × ℕ) : ℝ := p.2 * (2 * n) / 2 ^ 24

theorem prim_sound {t : Tr (ℤ × ℕ)} {n K2 : ℕ} (hn : 1 ≤ n) (hK : n = 32 * K2) {m A : ℤ} (hm : m * (2 * n) = 2 ^ 50)
    (hsz : (decide (|A| ≤ 2 ^ 51) && decide ((t.isum fun p => |p.1|) ≤ 2 ^ 52) &&
      t.all fun p => Nat.ble 1 p.2 && Nat.ble ((1 + n) * p.2) (2 ^ 40)) = true)
    (h : run false n m m [[⟨n, A, 0⟩]] (t.map (init K2 1)) = true) (j : Fin n) :
    |AS.xn n j - ∑ i, ((t.get i).1 : ℝ) / 2 ^ 50 * sin (frq n (t.get i) * AS.xn n j)| ≤
      (A + ((t.isum fun p => |p.1| : ℤ) : ℝ) / 2 ^ 36) / 2 ^ 50 := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at hsz
  obtain ⟨⟨s1, s2⟩, s3⟩ := hsz
  have s1 := of_decide_eq_true s1
  have s2 := of_decide_eq_true s2
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hnz : (1:ℤ) ≤ n := by exact_mod_cast hn
  have hm0 : 0 ≤ m := by nlinarith [show (0:ℤ) < 2 ^ 50 by norm_num]
  have hF : t.All fun p => Ok n 1 p (init K2 1 p) ∧ 1 ≤ p.2 ∧ n * p.2 ≤ 2 ^ 40 ∧
      (1 + n * [[(⟨n, A, 0⟩ : Pc)]].length) * p.2 ≤ 2 ^ 40 := All.imp (fun p hp => by
    rw [Bool.and_eq_true] at hp
    have a1 : 1 ≤ p.2 := Nat.le_of_ble_eq_true hp.1
    have a2 : (1 + n) * p.2 ≤ 2 ^ 40 := Nat.le_of_ble_eq_true hp.2
    have a3 : n * p.2 ≤ 2 ^ 40 := le_trans (Nat.mul_le_mul_right _ (by omega)) a2
    have a4 : 1 * p.2 ≤ 2 ^ 40 := le_trans (Nat.mul_le_mul_right _ (by omega)) a2
    refine ⟨?_, a1, a3, by simpa using a2⟩
    have := init_ok (K2 := K2) (k0 := 1) (p := p) (by omega) le_rfl a1 (by rw [← hK]; exact a3) a4
    rwa [← hK] at this) t (all_eq _ t s3)
  have := run_sound false hn m t (by rw [ab_isum]; exact_mod_cast s2) _ m 1 _ le_rfl
    (fun ps hps => by
      rw [List.mem_singleton] at hps; subst hps
      exact ⟨by simp [plen], by simp only [small, abs_zero, zero_mul, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨s1, by norm_num⟩⟩)
    (fun i hi => by
      have hi' : (i:ℤ) + 1 ≤ 2 * n := by
        have : i < n := by simpa using hi
        omega
      rw [abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left hi' hm0
      rw [hm] at this
      have e : m + m * (i:ℤ) = m * (i + 1) := by ring
      rw [e]; exact this.trans (by norm_num)) hF h 0 _ rfl j j.2
  simp only [Nat.mul_zero, Nat.add_zero, line, ite_eq_left j.2, ab_isum] at this
  have hmr : (m:ℝ) = 2 ^ 50 / (2 * n) := by
    rw [eq_div_iff (by positivity)]; exact_mod_cast hm
  have e1 : ∑ i, ((t.get i).1 : ℝ) / 2 ^ 50 * sin (frq n (t.get i) * AS.xn n j) =
      Gf false t (1 + (j:ℕ) : ℕ) / 2 ^ 50 := by
    rw [sum_ix (fun p : ℤ × ℕ => (p.1 : ℝ) / 2 ^ 50 * sin (frq n p * AS.xn n j)) t, div_eq_mul_inv]
    unfold Gf; rw [sum_mul']
    refine sum_congr' (fun p => ?_) t
    show _ = (p.1:ℝ) * sin _ * _
    have : frq n p * AS.xn n j = ((1 + (j:ℕ) : ℕ) : ℝ) * p.2 / 2 ^ 24 := by
      unfold frq AS.xn AS.hn; push_cast; field_simp; ring
    rw [this]; ring
  have e2 : AS.xn n j = (m + m * (j:ℕ)) / 2 ^ 50 := by
    rw [hmr]; unfold AS.xn AS.hn; field_simp; ring
  rw [e1, e2, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 50), abs_sub_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast at this ⊢
  simp only [mul_zero, zero_add, zero_mul, add_zero] at this
  refine le_trans this (le_of_eq (by ring))

/-- Một bước Newton làm tròn lên cho `√a`. -/
def nw (a r : Nat) : Nat := Nat.add (Nat.div (Nat.add r (Nat.div a r)) 2) 1
def sq (a : Nat) : Nat := nw a (nw a (nw a (nw a (nw a (Nat.pow 2 (Nat.div (Nat.log2 a) 2))))))

theorem nw_pos (a r : ℕ) : 0 < nw a r := Nat.succ_pos _

theorem nw_sq (a : ℕ) {r : ℕ} (hr : 0 < r) : a ≤ nw a r ^ 2 := by
  have e : nw a r = (r + a / r) / 2 + 1 := rfl
  set q := a / r with hq
  have h1 : a < r * (q + 1) := by
    have := Nat.lt_mul_div_succ a hr; rwa [← hq] at this
  set w := (r + q) / 2 with hw
  have h2 : r + q ≤ 2 * w + 1 := by omega
  rw [e]
  have h3 : r * (q + 1) ≤ (w + 1) ^ 2 := by
    have h4 : 4 * (r * (q + 1)) ≤ (r + (q + 1)) ^ 2 := by
      zify; nlinarith [sq_nonneg ((r:ℤ) - (q + 1))]
    have h5 : (r + (q + 1)) ^ 2 ≤ (2 * (w + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  omega

theorem sq_ge (a : ℕ) : √(a:ℝ) ≤ sq a := by
  apply Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
  exact_mod_cast nw_sq a (nw_pos _ _)

theorem aux1 (X : ℤ) (h : X * 10 ^ 8 ≤ 91778092 * 2 ^ 77) : (X : ℝ) * (1 / 2 ^ 77) ≤ 0.91778092 := by
  have : (X : ℝ) * 10 ^ 8 ≤ 91778092 * 2 ^ 77 := by exact_mod_cast h
  rw [mul_one_div, div_le_iff₀ (by positivity)]; norm_num at *; linarith

theorem aux2 (X : ℤ) (h : X * 10 ^ 5 ≤ 21632 * 2 ^ 92) : (X : ℝ) * (1 / 2 ^ 92) ≤ 0.21632 := by
  have : (X : ℝ) * 10 ^ 5 ≤ 21632 * 2 ^ 92 := by exact_mod_cast h
  rw [mul_one_div, div_le_iff₀ (by positivity)]; norm_num at *; linarith

/-- `β_{1/2,1} < 0.918230` từ các phép kiểm số nguyên. -/
theorem up_sin {t : Tr (ℤ × ℕ)} {A : ℤ}
    (hsz : (decide (|A| ≤ 2 ^ 51) && decide ((t.isum fun p => |p.1|) ≤ 2 ^ 52) &&
      t.all fun p => Nat.ble 1 p.2 && Nat.ble ((1 + 512) * p.2) (2 ^ 40)) = true)
    (hrun : run false 512 (2 ^ 40) (2 ^ 40) [[⟨512, A, 0⟩]] (t.map (init 16 1)) = true)
    (hpi : t.all (fun p => Nat.ble (p.2 * 10000) (31415 * 2 ^ 24)) = true)
    (hcost : decide ((t.isum fun p => |p.1| * sq (p.2 * 2 ^ 40)) * 10 ^ 8 ≤ 91778092 * 2 ^ 77) = true)
    (hE : decide ((A * 2 ^ 36 + t.isum fun p => |p.1|) * 10 ^ 11 ≤ 2 * 2 ^ 86) = true) :
    AS.beta (1 / 2) 1 < 0.918230 := by
  have hcost := of_decide_eq_true hcost
  have hE := of_decide_eq_true hE
  have hp := prim_sound (n := 512) (K2 := 16) (by norm_num) (by norm_num) (by norm_num) hsz hrun
  have h1 : t.All fun p => 1 ≤ p.2 := by
    rw [Bool.and_eq_true] at hsz
    exact All.imp (fun p hp => by rw [Bool.and_eq_true] at hp; exact Nat.le_of_ble_eq_true hp.1) t (all_eq _ t hsz.2)
  have h2 := all_ix t h1
  have h3 := all_ix t (all_eq _ t hpi)
  have hfp : ∀ i, 0 < frq 512 (t.get i) := fun i => by
    have : (1:ℝ) ≤ (t.get i).2 := by exact_mod_cast h2 i
    unfold frq; positivity
  refine beta_up_512 (fun i => ((t.get i).1 : ℝ) / 2 ^ 50 * frq 512 (t.get i) ^ (1 / 2 : ℝ)) (fun i => frq 512 (t.get i))
    (fun i => ⟨(hfp i).le, ?_⟩) ?_ fun j => ?_
  · have : ((t.get i).2 : ℝ) * 10000 ≤ 31415 * 2 ^ 24 := by exact_mod_cast Nat.le_of_ble_eq_true (h3 i)
    unfold frq AS.hn
    have := Real.pi_gt_d4
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at *; nlinarith
  · have e1 : ∀ p : ℤ × ℕ, |(p.1 : ℝ) / 2 ^ 50 * frq 512 p ^ (1 / 2 : ℝ)| ≤ ((|p.1| * sq (p.2 * 2 ^ 40) : ℤ) : ℝ) * (1 / 2 ^ 77) := fun p => by
      have hs := sq_ge (p.2 * 2 ^ 40)
      have e2 : frq 512 p = (p.2 * 2 ^ 40 : ℕ) / (2 ^ 27) ^ 2 := by unfold frq; push_cast; ring
      have hnn : 0 ≤ frq 512 p := by unfold frq; positivity
      rw [abs_mul, abs_of_nonneg (rpow_nonneg hnn _), ← sqrt_eq_rpow, e2, sqrt_div (by positivity),
        sqrt_sq (by positivity), abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 50)]
      rw [Int.cast_mul, Int.cast_abs, Int.cast_natCast]
      calc |(p.1:ℝ)| / 2 ^ 50 * (√((p.2 * 2 ^ 40 : ℕ) : ℝ) / 2 ^ 27) ≤ |(p.1:ℝ)| / 2 ^ 50 * (sq (p.2 * 2 ^ 40) / 2 ^ 27) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ ∑ i, ((|(t.get i).1| * sq ((t.get i).2 * 2 ^ 40) : ℤ) : ℝ) * (1 / 2 ^ 77) := Finset.sum_le_sum fun i _ => e1 _
      _ = ((t.isum fun p => |p.1| * sq (p.2 * 2 ^ 40) : ℤ) : ℝ) * (1 / 2 ^ 77) := by
          rw [sum_ix (fun p : ℤ × ℕ => ((|p.1| * sq (p.2 * 2 ^ 40) : ℤ) : ℝ) * (1 / 2 ^ 77)) t, isum_eq, sum_mul']
      _ ≤ _ := aux1 _ hcost
  · have e : ∑ i, ((t.get i).1 : ℝ) / 2 ^ 50 * frq 512 (t.get i) ^ (1 / 2 : ℝ) * AS.Av (1 / 2) 512 (frq 512 (t.get i)) j =
        ∑ i, ((t.get i).1 : ℝ) / 2 ^ 50 * sin (frq 512 (t.get i) * AS.xn 512 j) := Finset.sum_congr rfl fun i _ => by
      unfold AS.Av
      have : frq 512 (t.get i) ^ (1 / 2 : ℝ) * frq 512 (t.get i) ^ (-(1 / 2) : ℝ) = 1 := by
        rw [← rpow_add (hfp i), add_neg_cancel, rpow_zero]
      linear_combination (((t.get i).1 : ℝ) / 2 ^ 50 * sin (frq 512 (t.get i) * AS.xn 512 j)) * this
    rw [e]
    refine (hp j).trans ?_
    have : ((A:ℝ) * 2 ^ 36 + ((t.isum fun p => |p.1| : ℤ) : ℝ)) * 10 ^ 11 ≤ 2 * 2 ^ 86 := by exact_mod_cast hE
    rw [div_le_iff₀ (by positivity)]
    have e3 : (A:ℝ) + ((t.isum fun p => |p.1| : ℤ) : ℝ) / 2 ^ 36 = (A * 2 ^ 36 + ((t.isum fun p => |p.1| : ℤ) : ℝ)) / 2 ^ 36 := by
      field_simp
    rw [e3, div_le_iff₀ (by positivity)]; norm_num at *; linarith

end Goi

/-! ### Cận trên cho `κ = 2` -/

namespace AS

theorem hat_id (u : ℝ) (T : Finset ℤ) (hT : ∀ j ∉ T, 1 ≤ |u - j|) : ∑ j ∈ T, (j:ℝ) * Hat.H (u - j) = u := by
  set m := ⌊u⌋
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have e1 : ∑' j : ℤ, (j:ℝ) * Hat.H (u - j) = ∑ j ∈ T, (j:ℝ) * Hat.H (u - j) :=
    tsum_eq_sum fun j hj => by rw [Hat.H_zero (hT j hj), mul_zero]
  have e2 : ∑' j : ℤ, (j:ℝ) * Hat.H (u - j) = ∑ j ∈ ({m, m + 1} : Finset ℤ), (j:ℝ) * Hat.H (u - j) :=
    tsum_eq_sum fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [Hat.H_zero, mul_zero]
      rcases lt_or_gt_of_ne hj.1 with h | h
      · have : (j:ℝ) ≤ m - 1 := by exact_mod_cast Int.le_sub_one_of_lt h
        exact le_trans (by linarith) (le_abs_self _)
      · have : (m:ℝ) + 2 ≤ j := by exact_mod_cast (by omega : m + 2 ≤ j)
        exact le_trans (by linarith) (neg_le_abs _)
  rw [← e1, e2, Finset.sum_pair (by omega)]
  have h3 : Hat.H (u - m) = 1 - (u - m) := by
    unfold Hat.H; rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  have h4 : Hat.H (u - (m + 1 : ℤ)) = u - m := by
    unfold Hat.H; push_cast; rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  rw [h3, h4]; push_cast; ring

theorem hat_sin {y : ℝ} (hy0 : 0 < y) (hyπ : y ≤ π) (u : ℝ) (T : Finset ℤ) (hT : ∀ j ∉ T, 1 ≤ |u - j|) :
    HasSum (fun k : ℤ => Hat.S (y + 2 * π * k) ^ 2 * sin ((y + 2 * π * k) * u)) (∑ j ∈ T, sin (y * j) * Hat.H (u - j)) := by
  have h := Hat.poisson Hat.H_cont (R := 1) (fun t => Hat.H_zero) le_rfl (fun v => Hat.H_int) (Hat.v_ne hy0 hyπ) u
  rw [tsum_eq_sum (s := T) fun j hj => by rw [Hat.H_zero (hT j hj), Complex.ofReal_zero, zero_mul]] at h
  have hs : Summable fun k : ℤ => ((Hat.S (y + 2 * π * k) ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((y + 2 * π * k : ℝ) : ℂ) * u) := by
    refine Summable.of_norm_bounded (Hat.S_summable y) fun k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      show Complex.I * ((y + 2 * π * k : ℝ) : ℂ) * u = (((y + 2 * π * k) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 := hs.hasSum
  rw [← h] at h2
  have h3 := Complex.hasSum_im h2
  have him : ∀ (r θ : ℝ), ((r:ℂ) * Complex.exp (θ * Complex.I)).im = r * sin θ := fun r θ => by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  convert h3 using 1
  · funext k
    rw [show Complex.I * ((y + 2 * π * k : ℝ) : ℂ) * u = (((y + 2 * π * k) * u : ℝ) : ℂ) * Complex.I by push_cast; ring, him]
  · rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Complex.I * y * j = ((y * j : ℝ) : ℂ) * Complex.I by push_cast; ring, him]; ring

theorem hat_far {n : ℕ} (h : 1 ≤ n) {x : ℝ} (hx : |x| ≤ 1 / 2) : ∀ j ∉ Finset.Icc (-(n:ℤ)) n, 1 ≤ |x / hn n - (j:ℝ)| := by
  intro j hj
  have h0 := hn_pos h
  have hu : |x / hn n| ≤ n := by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    have : (n:ℝ) * hn n = 1 / 2 := by
      have : (0:ℝ) < n := by exact_mod_cast h
      unfold hn; field_simp
    rw [this]; exact hx
  have hj1 : (n:ℤ) + 1 ≤ |j| := by
    by_contra h2
    have := abs_le.1 (Int.lt_add_one_iff.1 (not_le.1 h2))
    exact hj (Finset.mem_Icc.2 this)
  have hj2 : (n:ℝ) + 1 ≤ |(j:ℝ)| := by exact_mod_cast hj1
  have := abs_sub_abs_le_abs_sub (j:ℝ) (x / hn n)
  rw [abs_sub_comm] at this
  linarith

/-- Nội suy tuyến tính của `sin(λ·)` trên lưới bước `h`, lấy tích phân từ 0. -/
noncomputable def Vh (n : ℕ) (l x : ℝ) : ℝ := ∑ j ∈ Finset.Icc (-(n:ℤ)) n, sin (l * hn n * j) * Hat.H (x / hn n - j)

theorem Vh_cont (n : ℕ) (l : ℝ) : Continuous (Vh n l) := by
  unfold Vh
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (Hat.H_cont.comp (by fun_prop))

theorem InB_hat {n : ℕ} (h : 1 ≤ n) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ π / hn n) :
    InB (1 / 2) 2 (l ^ (-(1 / 2) : ℝ)) (fun x => ((∫ t in (0:ℝ)..x, Vh n l t : ℝ) : ℂ)) := by
  have : Fact ((0:ℝ) ≤ 1 / 2) := ⟨by norm_num⟩
  have hν : 0 < ⌈(1 / 2 : ℝ)⌉₊ := Nat.ceil_pos.2 (by norm_num)
  have h0 := hn_pos h
  have hπ := pi_pos
  set y := l * hn n with hyd
  have hy : 0 < y := by positivity
  have hyπ : y ≤ π := (le_div_iff₀ h0).1 hl1
  let v : ℤ → ℝ := fun k => y + 2 * π * k
  have hv : ∀ k, v k ≠ 0 := Hat.v_ne hy hyπ
  let μ : ℤ → ℝ := fun k => |v k| / hn n
  have hμ : ∀ k, 0 < μ k := fun k => div_pos (abs_pos.2 (hv k)) h0
  let σ : ℤ → ℝ := fun k => if v k < 0 then -1 else 1
  have hσ : ∀ k, |σ k| = 1 := fun k => by simp only [σ]; split_ifs <;> simp
  let b : ℤ → ℝ := fun k => -(Hat.S (v k) ^ 2 * σ k * μ k ^ (-(1 / 2) : ℝ))
  have hlμ : ∀ k, l ≤ μ k := fun k => by
    have hyv : y ≤ |v k| := by
      by_cases hk : k = 0
      · simp only [v, hk]; simp [abs_of_pos hy]
      · exact S6Hat.alias_ge y k hy hyπ hk
    exact (le_div_iff₀ h0).2 hyv
  have hbS : ∀ k, |b k| ≤ l ^ (-(1 / 2) : ℝ) * Hat.S (v k) ^ 2 := fun k => by
    simp only [b]
    rw [abs_neg, abs_mul, abs_mul, hσ, mul_one, abs_of_nonneg (sq_nonneg _), abs_of_pos (rpow_pos_of_pos (hμ k) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hl (hlμ k) (by norm_num)) (sq_nonneg _)
  have hS := (Hat.sinc_sq_sum hy hyπ).mul_left (l ^ (-(1 / 2) : ℝ))
  rw [mul_one] at hS
  have hbn : ∀ k, ‖((b k : ℝ) : ℂ)‖ = |b k| := fun k => by rw [Complex.norm_real, Real.norm_eq_abs]
  have hbs : Summable fun k => ‖((b k : ℝ) : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => by rw [hbn]; exact hbS k) hS.summable
  refine (InB.hasSum (s := 1 / 2) (κ := 2) hν (fun k => ((b k : ℝ) : ℂ)) μ hμ hbs fun x hx => ?_).mono ?_
  · have hint : HasSum (fun k : ℤ => ∫ t in (0:ℝ)..x, Hat.S (v k) ^ 2 * sin (v k * (t / hn n))) (∫ t in (0:ℝ)..x, Vh n l t) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => Hat.S (v k) ^ 2)
        (fun k => (Continuous.aestronglyMeasurable (by fun_prop))) (fun k => Filter.Eventually.of_forall fun t _ => ?_)
        (Filter.Eventually.of_forall fun t _ => Hat.S_summable y) (intervalIntegrable_const)
        (Filter.Eventually.of_forall fun t ht => ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (abs_sin_le_one _)
      · have ht' : |t| ≤ 1 / 2 := by
          have hx' := abs_le.1 hx
          rcases Set.mem_uIoc.1 ht with h1 | h1
          · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
          · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
        exact hat_sin hy hyπ (t / hn n) _ (hat_far h ht')
    have h3 := Complex.hasSum_ofReal.2 hint
    convert h3 using 1
    funext k
    rw [← Complex.ofReal_mul]; congr 1
    rw [Kf_half_two, intervalIntegral.integral_const_mul]
    have hvk : v k / hn n ≠ 0 := div_ne_zero (hv k) h0.ne'
    have e0 : (fun t : ℝ => sin (v k * (t / hn n))) = fun t => sin (v k / hn n * t) := by funext t; congr 1; ring
    have e1 : ∫ t in (0:ℝ)..x, sin (v k * (t / hn n)) = (1 - cos (v k / hn n * x)) / (v k / hn n) := by
      rw [e0, intervalIntegral.integral_comp_mul_left (fun t => sin t) hvk, integral_sin, mul_zero, cos_zero, smul_eq_mul]
      ring
    have e2 : μ k ^ (-(1 / 2) : ℝ) * μ k ^ (-(1 / 2) : ℝ) = (μ k)⁻¹ := by
      rw [← rpow_add (hμ k), ← rpow_neg_one]; norm_num
    have e3 : cos (μ k * x) = cos (v k / hn n * x) := by
      simp only [μ]
      rcases abs_choice (v k) with h4 | h4 <;> rw [h4]
      rw [show -v k / hn n * x = -(v k / hn n * x) by ring, cos_neg]
    have e4 : σ k * (μ k)⁻¹ = (v k / hn n)⁻¹ := by
      simp only [σ, μ]
      split_ifs with h4
      · rw [abs_of_neg h4, neg_div, inv_neg]; ring
      · rw [abs_of_nonneg (not_lt.1 h4), one_mul]
    have e5 : (1 - cos (v k / hn n * x)) / (v k / hn n) = (1 - cos (v k / hn n * x)) * (σ k * (μ k)⁻¹) := by
      rw [e4]; exact div_eq_mul_inv _ _
    rw [e1, e3, e5]
    simp only [b]
    linear_combination (-(Hat.S (v k) ^ 2 * σ k * (cos (v k / hn n * x) - 1))) * e2
  · rw [← hS.tsum_eq]
    exact hbs.tsum_le_tsum (fun k => by rw [hbn]; exact hbS k) hS.summable

/-- Cận trên của `β_{1/2,2}` từ biểu diễn đúng tại các nút `x_j = j/(2n)`. -/
theorem upper_half_two {n : ℕ} (h : 1 ≤ n) {ι : Type} [Fintype ι] (b l : ι → ℝ) (hl : ∀ i, 0 < l i)
    (hl1 : ∀ i, l i ≤ π / hn n) (hrep : ∀ j, xn n j = ∑ i, b i * sin (l i * xn n j)) :
    beta (1 / 2) 2 ≤ ∑ i, |b i| * l i ^ (-(1 / 2) : ℝ) := by
  have : Fact ((0:ℝ) ≤ 1 / 2) := ⟨by norm_num⟩
  have h0 := hn_pos h
  have hodd : ∀ j ∈ Finset.Icc (-(n:ℤ)) n, (j:ℝ) * hn n = ∑ i, b i * sin (l i * hn n * j) := by
    have hpos : ∀ j : ℕ, 1 ≤ j → j ≤ n → (j:ℝ) * hn n = ∑ i, b i * sin (l i * hn n * j) := by
      intro j j1 j2
      have h2 := hrep ⟨j - 1, by omega⟩
      have e : (((j - 1 : ℕ) : ℝ)) + 1 = j := by rw [Nat.cast_sub j1]; push_cast; ring
      unfold xn at h2
      simp only [e] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; ring
    intro j hj
    have hj' := Finset.mem_Icc.1 hj
    rcases lt_trichotomy j 0 with h2 | h2 | h2
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -j)
      have h3 := hpos m (by omega) (by omega)
      have e : (j:ℝ) = -(m:ℝ) := by have : j = -(m:ℤ) := by omega
                                    rw [this]; push_cast; ring
      rw [e, neg_mul, h3, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_neg, sin_neg]; ring
    · subst h2; simp
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h2.le
      have h3 := hpos m (by omega) (by omega)
      have e : (j:ℝ) = (m:ℝ) := by rw [hm]; simp
      rw [e]; exact h3
  have hV : ∀ t : ℝ, |t| ≤ 1 / 2 → ∑ i, b i * Vh n (l i) t = t := fun t ht => by
    have h2 := hat_id (t / hn n) _ (hat_far h ht)
    calc ∑ i, b i * Vh n (l i) t = ∑ j ∈ Finset.Icc (-(n:ℤ)) n, ((j:ℝ) * hn n) * Hat.H (t / hn n - j) := by
          unfold Vh; simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hodd j hj, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = hn n * ∑ j ∈ Finset.Icc (-(n:ℤ)) n, (j:ℝ) * Hat.H (t / hn n - j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = t := by rw [h2]; field_simp
  have hsum := InB.sum (s := 1 / 2) (κ := 2) (r := fun i => ‖((b i : ℝ) : ℂ)‖ * l i ^ (-(1 / 2) : ℝ))
    (V := fun i x => ((b i : ℝ) : ℂ) * ((∫ t in (0:ℝ)..x, Vh n (l i) t : ℝ) : ℂ)) Finset.univ
    fun i _ => (InB_hat h (hl i) (hl1 i)).smul ((b i : ℝ) : ℂ)
  have hfin : InB (1 / 2) 2 (∑ i, |b i| * l i ^ (-(1 / 2) : ℝ)) (pk 2) := by
    refine (hsum.mono (le_of_eq ?_)).congr fun x hx => ?_
    · exact Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
    · simp only [← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum]; unfold pk; congr 1
      have hx' := abs_le.1 hx
      calc ∑ i, b i * ∫ t in (0:ℝ)..x, Vh n (l i) t = ∫ t in (0:ℝ)..x, ∑ i, b i * Vh n (l i) t := by
            rw [intervalIntegral.integral_finsetSum fun i _ => ((Vh_cont n (l i)).const_mul _).intervalIntegrable _ _]
            exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_const_mul _ _).symm
        _ = ∫ t in (0:ℝ)..x, t := by
            refine intervalIntegral.integral_congr fun t ht => hV t ?_
            rcases Set.mem_uIcc.1 ht with h1 | h1
            · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
            · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
        _ = x ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) := by rw [integral_id]; norm_num [Nat.factorial]
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  have hc0 : 0 ≤ ∑ i, |b i| * l i ^ (-(1 / 2) : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (rpow_nonneg (hl i).le _)
  exact beta_le (by linarith) (hfin.mono (by linarith))

/-- Như trên, cho phép phần dư `≤ E` tại mỗi nút. -/
theorem upper_half_two_res {n : ℕ} (h : 1 ≤ n) {ι : Type} [Fintype ι] (b l : ι → ℝ) (hl : ∀ i, 0 < l i)
    (hl1 : ∀ i, l i ≤ π / hn n) {E : ℝ} (he : ∀ j, |xn n j - ∑ i, b i * sin (l i * xn n j)| ≤ E) :
    beta (1 / 2) 2 ≤ ∑ i, |b i| * l i ^ (-(1 / 2) : ℝ) + (π / hn n) ^ (1 / 2 : ℝ) * √(2 * n) * E := by
  obtain ⟨c, m1, m2⟩ := dst (s := 1 / 2) (by norm_num) h _ he
  have hz1 : ∀ i, 1 ≤ zt n i := fun i => by
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast h
    have e : zt n i = π * ((i:ℕ) + 1) * (2 * n / (n + 1)) := by unfold zt hn; field_simp
    have h3 : (1:ℝ) ≤ 2 * n / (n + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h4 : (1:ℝ) ≤ π * ((i:ℕ) + 1) := by
      have := pi_gt_three
      have : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
      nlinarith
    rw [e]; exact one_le_mul_of_one_le_of_one_le h4 h3
  have := upper_half_two h (Sum.elim b fun i => c i * zt n i ^ (-(1 / 2) : ℝ)) (Sum.elim l (zt n))
    (by rintro (i | i); exacts [hl i, zt_pos h i]) (by rintro (i | i); exacts [hl1 i, zt_le h i]) fun j => by
      have := m2 j
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      have e : ∑ i, c i * zt n i ^ (-(1 / 2) : ℝ) * sin (zt n i * xn n j) = ∑ i, c i * Av (1 / 2) n (zt n i) j :=
        Finset.sum_congr rfl fun i _ => by unfold Av; ring
      rw [e]; linarith
  refine this.trans ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine add_le_add le_rfl (le_trans (Finset.sum_le_sum fun i _ => ?_) m1)
  have hp := zt_pos h i
  have h5 : zt n i ^ (-(1 / 2) : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (hz1 i) (by norm_num)
  have h6 := rpow_nonneg hp.le (-(1 / 2) : ℝ)
  rw [abs_mul, abs_of_nonneg h6, mul_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith)

end AS

namespace Goi

/-- `β_{1/2,2} < 0.216383` từ các phép kiểm số nguyên. -/
theorem up_cos {t : Tr (ℤ × ℕ)} {A : ℤ}
    (hsz : (decide (|A| ≤ 2 ^ 51) && decide ((t.isum fun p => |p.1|) ≤ 2 ^ 52) &&
      t.all fun p => Nat.ble 1 p.2 && Nat.ble ((1 + 128) * p.2) (2 ^ 40)) = true)
    (hrun : run false 128 (2 ^ 42) (2 ^ 42) [[⟨128, A, 0⟩]] (t.map (init 4 1)) = true)
    (hpi : t.all (fun p => Nat.ble (p.2 * 10000) (31415 * 2 ^ 24)) = true)
    (hcost : decide ((t.isum fun p => |p.1| * (sq (p.2 * 2 ^ 40) * 2 ^ 30 / p.2 + 1 : ℕ)) * 10 ^ 5 ≤ 21632 * 2 ^ 92) = true)
    (hE : decide ((A * 2 ^ 36 + t.isum fun p => |p.1|) * 10 ^ 8 ≤ 2 ^ 86) = true) :
    AS.beta (1 / 2) 2 < 0.216383 := by
  have hcost := of_decide_eq_true hcost
  have hE := of_decide_eq_true hE
  have hp := prim_sound (n := 128) (K2 := 4) (by norm_num) (by norm_num) (by norm_num) hsz hrun
  have h1 : t.All fun p => 1 ≤ p.2 := by
    rw [Bool.and_eq_true] at hsz
    exact All.imp (fun p hp => by rw [Bool.and_eq_true] at hp; exact Nat.le_of_ble_eq_true hp.1) t (all_eq _ t hsz.2)
  have h2 := all_ix t h1
  have h3 := all_ix t (all_eq _ t hpi)
  have hfp : ∀ i, 0 < frq 128 (t.get i) := fun i => by
    have : (1:ℝ) ≤ (t.get i).2 := by exact_mod_cast h2 i
    unfold frq; positivity
  have hE' : ((A:ℝ) + ((t.isum fun p => |p.1| : ℤ) : ℝ) / 2 ^ 36) / 2 ^ 50 ≤ 1 / 10 ^ 8 := by
    have : ((A:ℝ) * 2 ^ 36 + ((t.isum fun p => |p.1| : ℤ) : ℝ)) * 10 ^ 8 ≤ 2 ^ 86 := by exact_mod_cast hE
    rw [div_le_iff₀ (by positivity)]
    have e3 : (A:ℝ) + ((t.isum fun p => |p.1| : ℤ) : ℝ) / 2 ^ 36 = (A * 2 ^ 36 + ((t.isum fun p => |p.1| : ℤ) : ℝ)) / 2 ^ 36 := by
      field_simp
    rw [e3, div_le_iff₀ (by positivity)]; norm_num at *; linarith
  have h4 := AS.upper_half_two_res (n := 128) (by norm_num) (fun i => ((t.get i).1 : ℝ) / 2 ^ 50)
    (fun i => frq 128 (t.get i)) hfp (fun i => by
      have : ((t.get i).2 : ℝ) * 10000 ≤ 31415 * 2 ^ 24 := by exact_mod_cast Nat.le_of_ble_eq_true (h3 i)
      unfold frq AS.hn
      have := Real.pi_gt_d4
      push_cast
      rw [div_le_iff₀ (by positivity)]
      norm_num at *; nlinarith) (fun j => (hp j).trans hE')
  have h5 : ∑ i, |((t.get i).1 : ℝ) / 2 ^ 50| * frq 128 (t.get i) ^ (-(1 / 2) : ℝ) ≤ 0.21632 := by
    have e1 : ∀ i, |((t.get i).1 : ℝ) / 2 ^ 50| * frq 128 (t.get i) ^ (-(1 / 2) : ℝ) ≤
        ((|(t.get i).1| * (sq ((t.get i).2 * 2 ^ 40) * 2 ^ 30 / (t.get i).2 + 1 : ℕ) : ℤ) : ℝ) * (1 / 2 ^ 92) := fun i => by
      set p := t.get i
      have hp1 : (0:ℝ) < p.2 := by exact_mod_cast h2 i
      have hs := sq_ge (p.2 * 2 ^ 40)
      have e2 : frq 128 p = (p.2 * 2 ^ 40 : ℕ) / (2 ^ 28) ^ 2 := by unfold frq; push_cast; ring
      have hq : (sq (p.2 * 2 ^ 40) : ℝ) * 2 ^ 30 / p.2 ≤ ((sq (p.2 * 2 ^ 40) * 2 ^ 30 / p.2 + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hp1]
        have := (Nat.lt_mul_div_succ (sq (p.2 * 2 ^ 40) * 2 ^ 30) (h2 i)).le
        have h6 : ((sq (p.2 * 2 ^ 40) * 2 ^ 30 : ℕ) : ℝ) ≤ ((p.2 * (sq (p.2 * 2 ^ 40) * 2 ^ 30 / p.2 + 1) : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at h6 ⊢; linarith
      have hpos : 0 < √((p.2 * 2 ^ 40 : ℕ) : ℝ) := sqrt_pos.2 (by push_cast; positivity)
      have h7 : frq 128 p ^ (-(1 / 2) : ℝ) ≤ sq (p.2 * 2 ^ 40) / p.2 / 2 ^ 12 := by
        rw [rpow_neg (hfp i).le, ← sqrt_eq_rpow, e2, sqrt_div (by positivity), sqrt_sq (by positivity), inv_div,
          div_le_iff₀ hpos]
        have h8 : √((p.2 * 2 ^ 40 : ℕ) : ℝ) * √((p.2 * 2 ^ 40 : ℕ) : ℝ) = p.2 * 2 ^ 40 := by
          rw [mul_self_sqrt (by positivity)]; push_cast; ring
        have h9 := mul_le_mul_of_nonneg_right hs hpos.le
        rw [h8] at h9
        calc (2:ℝ) ^ 28 = p.2 * 2 ^ 40 / p.2 / 2 ^ 12 := by field_simp
          _ ≤ sq (p.2 * 2 ^ 40) * √((p.2 * 2 ^ 40 : ℕ) : ℝ) / p.2 / 2 ^ 12 := by gcongr
          _ = _ := by ring
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 50), Int.cast_mul, Int.cast_abs, Int.cast_natCast]
      calc |(p.1:ℝ)| / 2 ^ 50 * frq 128 p ^ (-(1 / 2) : ℝ) ≤ |(p.1:ℝ)| / 2 ^ 50 * (sq (p.2 * 2 ^ 40) / p.2 / 2 ^ 12) := by gcongr
        _ = |(p.1:ℝ)| * (sq (p.2 * 2 ^ 40) * 2 ^ 30 / p.2) * (1 / 2 ^ 92) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ _ := Finset.sum_le_sum fun i _ => e1 i
      _ = ((t.isum fun p => |p.1| * (sq (p.2 * 2 ^ 40) * 2 ^ 30 / p.2 + 1 : ℕ) : ℤ) : ℝ) * (1 / 2 ^ 92) := by
          rw [sum_ix (fun p : ℤ × ℕ => ((|p.1| * (sq (p.2 * 2 ^ 40) * 2 ^ 30 / p.2 + 1 : ℕ) : ℤ) : ℝ) * (1 / 2 ^ 92)) t, isum_eq, sum_mul']
      _ ≤ _ := aux2 _ hcost
  have h6 : (π / AS.hn 128) ^ (1 / 2 : ℝ) * √(2 * (128 : ℕ)) ≤ 500 := by
    rw [← sqrt_eq_rpow, ← sqrt_mul (by unfold AS.hn; positivity)]
    apply Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := Real.pi_lt_d2
    unfold AS.hn; push_cast; norm_num; nlinarith
  have h7 := mul_le_mul_of_nonneg_right h6 (by norm_num : (0:ℝ) ≤ 1 / 10 ^ 8)
  norm_num at *; linarith

end Goi

#print axioms Goi.up_sin
#print axioms Goi.up_cos
#print axioms Goi.beta_low_sin
#print axioms Goi.beta_low_cos
#print axioms AS.upper_half_two
