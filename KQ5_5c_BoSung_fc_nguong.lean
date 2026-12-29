import KQ5_5_NhanXet
import KQ5_5b_BoSung_fc
import KQ5_3b_BoSung_vis

/-!
# Bổ sung cho Nhận xét 5.5: ngưỡng `f_c(𝕋)`

`fcT` là cận dưới đúng của các `δ > 0` sao cho mọi `v ∈ ℓ¹(ℤ)` với `‖v‖ ≤ 1`, `|v̂| ≥ δ` đều có một hệ số
môđun lớn hơn `1/2`. File này chứng minh `0,5814 ≤ fcT ≤ 0,585 < 2 − √2`, không trích dẫn [ohr].
-/

namespace S5Vis

open L1w S5Spec S5Resol DCP2.S5 Filter Topology

/-- `|a(m)| ≤ a(0) − δ²` với `a = v v*`, `m ≠ 0`. -/
theorem coef_le {v : A1} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ t, δ ≤ ‖ft t v‖) {m : ℤ} (hm : m ≠ 0) :
    ‖(v * st v : A1) m‖ ≤ ∑' n, ‖v n‖ ^ 2 - δ ^ 2 := by
  set a : A1 := v * st v
  have ea : ∀ t, ft t a = ((‖ft t v‖ ^ 2 : ℝ) : ℂ) := fun t => by
    show ft t (v * st v) = _
    rw [map_mul, ft_st, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set b : A1 := (a - ((δ ^ 2 : ℝ) : ℂ) • (1 : A1)) * E (-m)
  have hb0 : b 0 = a m := by
    show (∑' k, (a - ((δ ^ 2 : ℝ) : ℂ) • (1 : A1)) k * (E (-m) : A1) (0 - k)) = _
    rw [tsum_eq_single m]
    · rw [L1w.sub_apply, L1w.smul_apply, one_def, E_apply, E_apply, ite_eq_right hm, ite_eq_left (zero_sub m)]; ring
    · intro k hk
      rw [E_apply, ite_eq_right (by omega), mul_zero]
  have hbt : ∀ t, ‖ft t b‖ = ‖ft t v‖ ^ 2 - δ ^ 2 := fun t => by
    show ‖ft t ((a - ((δ ^ 2 : ℝ) : ℂ) • (1 : A1)) * E (-m))‖ = _
    rw [map_mul, ft_E, norm_mul, ze_norm, mul_one, map_sub, map_smul, map_one, ea, smul_eq_mul, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have := pow_le_pow_left₀ hδ (h t) 2; linarith
  have hc : Continuous fun t => ‖ft t v‖ ^ 2 := (ft_cont v).norm.pow 2
  have h1 : ‖∫ t in (0:ℝ)..(2 * Real.pi), ft t b‖ ≤ ∫ t in (0:ℝ)..(2 * Real.pi), ‖ft t b‖ :=
    intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
  rw [int_ft, hb0] at h1
  simp only [hbt] at h1
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const, parseval,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, norm_mul, ← mul_sub] at h1
  have h2 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  rw [h2] at h1
  exact le_of_mul_le_mul_left h1 Real.two_pi_pos

/-- Với `p ≠ q` có `t` để `|v̂(t)| ≤ ‖v‖ − 2|v(q)|` khi `|v(q)| ≤ |v(p)|`. -/
theorem opp {v : A1} {p q : ℤ} (hpq : p ≠ q) (hle : ‖v q‖ ≤ ‖v p‖) : ∃ t, ‖ft t v‖ ≤ ‖v‖ - 2 * ‖v q‖ := by
  set u : A1 := v - (v p • (E p : A1) + v q • (E q : A1)) with hu
  have hun : ‖u‖ = ‖v‖ - ‖v p‖ - ‖v q‖ := by
    have hs := summ1 v
    have h1 := hs.tsum_eq_add_tsum_ite p
    have hs2 : Summable fun n => if n = p then 0 else ‖v n‖ :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp) hs
    have h2 := hs2.tsum_eq_add_tsum_ite q
    rw [ite_eq_right hpq.symm] at h2
    rw [norm1, norm1 v, h1, h2]
    have : ∀ n, ‖u n‖ = if n = q then 0 else if n = p then 0 else ‖v n‖ := fun n => by
      rw [hu, L1w.sub_apply, L1w.add_apply, L1w.smul_apply, L1w.smul_apply, E_apply, E_apply]
      by_cases a : n = q
      · subst a; simp [hpq.symm]
      · by_cases b : n = p
        · subst b; simp [hpq]
        · simp [a, b]
    simp only [this]; ring
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ‖v p * ze t ^ p + v q * ze t ^ q‖ = ‖v p‖ - ‖v q‖ := by
    have hr : ((q - p : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hpq.symm
    refine ⟨((v p).arg - (v q).arg + Real.pi) / ((q - p : ℤ) : ℝ), ?_⟩
    set t := ((v p).arg - (v q).arg + Real.pi) / ((q - p : ℤ) : ℝ) with htd
    have e1 : (q : ℝ) * t = p * t + (v p).arg - (v q).arg + Real.pi := by
      have : ((q - p : ℤ) : ℝ) * t = (v p).arg - (v q).arg + Real.pi := by rw [htd]; field_simp
      push_cast at this; linarith
    have e2 : v p * ze t ^ p = (‖v p‖ : ℂ) * Complex.exp ((p * t + (v p).arg : ℝ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (v p)]
      rw [ze_zpow, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have e3 : v q * ze t ^ q = -(‖v q‖ : ℂ) * Complex.exp ((p * t + (v p).arg : ℝ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (v q)]
      rw [ze_zpow, mul_assoc, ← Complex.exp_add]
      have : ((v q).arg : ℂ) * Complex.I + (q : ℂ) * Complex.I * t =
          ((p * t + (v p).arg : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
        have := congrArg (fun x : ℝ => (x : ℂ)) e1
        push_cast at this ⊢; linear_combination Complex.I * this
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [e2, e3, ← add_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← sub_eq_add_neg,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  refine ⟨t, ?_⟩
  have e : ft t v = ft t u + (v p * ze t ^ p + v q * ze t ^ q) := by
    rw [hu, map_sub, map_add, map_smul, map_smul, ft_E, ft_E, smul_eq_mul, smul_eq_mul]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [ht]
  have := ft_le t u
  rw [hun] at this; linarith

/-- Bất đẳng thức số: `δ = 0,585`, `b = 0,2075`. -/
theorem num {x1 x2 x3 x4 T S : ℝ} (h1 : x1 ≤ 1 / 2) (h2 : x2 ≤ 83 / 400) (h12 : 0 ≤ x1) (h32 : x3 ≤ x2) (h43 : x4 ≤ x3)
    (h4 : 0 ≤ x4) (hT : 0 ≤ T) (hsum : x1 + x2 + x3 + x4 + T ≤ 1)
    (hS : S ≤ x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x4 * T) (hA : (117 / 200) ^ 2 ≤ S)
    (hB : x3 * x4 - T * (1 / 2 + 83 / 400) ≤ S - (117 / 200) ^ 2) : False := by
  -- khử `T`: với `s = 1 − x1 − x2 − x3`, tổ hợp (hA) + μ·(hB), `μ = 929/10000`
  have k1 : x4 * T ≤ x4 * (1 - x1 - x2 - x3 - x4) := mul_le_mul_of_nonneg_left (by linarith) h4
  have key : (117 / 200) ^ 2 ≤ x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 * (1 - x1 - x2 - x3) +
      929 / 10000 * (283 / 400 * (1 - x1 - x2 - x3 - x4) - x3 * x4) := by nlinarith
  have q1 : x1 ^ 2 ≤ x1 / 2 := by nlinarith
  have q2 : x2 ^ 2 ≤ 83 / 400 * x2 := by nlinarith
  have q3 : x3 ^ 2 ≤ 83 / 400 * x3 := by nlinarith
  have hx3 : 0 ≤ x3 := h4.trans h43
  rcases le_total (1 - x1 - x2 - x3) (929 / 10000 * (283 / 400 + x3)) with h | h
  · have : x4 * (1 - x1 - x2 - x3 - 929 / 10000 * (283 / 400 + x3)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h4 (by linarith)
    linarith
  · have k2 : x4 * (1 - x1 - x2 - x3 - 929 / 10000 * (283 / 400 + x3)) ≤
        x3 * (1 - x1 - x2 - x3 - 929 / 10000 * (283 / 400 + x3)) :=
      mul_le_mul_of_nonneg_right h43 (by linarith)
    have k3 : 0 ≤ (1 / 2 - x1) * (43 / 100 - x3) := mul_nonneg (by linarith) (by linarith)
    rcases le_total x3 (14175 / 100000) with h5 | h5
    · have k4 : 0 ≤ (83 / 400 - x2) * (14175 / 100000 - x3) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    · have k4 : 0 ≤ (x2 - x3) * (x3 - 14175 / 100000) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg hx3 (show (0:ℝ) ≤ 83 / 400 - x3 by linarith)]

set_option maxHeartbeats 2000000 in
/-- Nếu `‖v‖ ≤ 1`, mọi `|v(n)| ≤ 1/2` thì `|v̂|` nhận giá trị nhỏ hơn `0,585`. -/
theorem fc_upper_aux {v : A1} (hv : ‖v‖ ≤ 1) (hh : ∀ n, ‖v n‖ ≤ 1 / 2) : ∃ t, ‖ft t v‖ < 117 / 200 := by
  classical
  by_contra hcon
  push Not at hcon
  set δ : ℝ := 117 / 200
  have hinj := en_inj v
  have hb : ∀ p q, p ≠ q → ‖v q‖ ≤ ‖v p‖ → ‖v q‖ ≤ 83 / 400 := fun p q hpq hle => by
    obtain ⟨t, ht⟩ := opp hpq hle
    have := hcon t; simp only [δ] at this; linarith
  have hpair : ∀ p q, p ≠ q → ‖v p‖ + ‖v q‖ ≤ 1 / 2 + 83 / 400 := fun p q hpq => by
    rcases le_total ‖v q‖ ‖v p‖ with h | h
    · linarith [hb p q hpq h, hh p]
    · linarith [hb q p hpq.symm h, hh q]
  set x : ℕ → ℝ := fun k => ‖v (en v k)‖ with hx
  have hmono : ∀ i j, i < j → x j ≤ x i := fun i j hij => en_max v i (by
    rw [Fs_eq]; intro h
    obtain ⟨k, hk, he⟩ := Finset.mem_image.1 h
    have := Finset.mem_range.1 hk; have := hinj he; omega)
  set F := Fs v 4 with hF
  have hFe : F = (Finset.range 4).image (en v) := Fs_eq v 4
  have hmemF : ∀ n ∈ F, x 3 ≤ ‖v n‖ := fun n hn => by
    rw [hFe] at hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    have := Finset.mem_range.1 hk
    rcases Nat.lt_or_ge k 3 with h | h
    · exact hmono k 3 h
    · rw [show k = 3 by omega]
  have hout : ∀ n ∉ F, ‖v n‖ ≤ x 3 := fun n hn => en_max v 3 fun h => hn (by
    rw [hF]; exact Finset.mem_insert_of_mem h)
  have hsumF : ∀ f : ℤ → ℝ, ∑ n ∈ F, f n = f (en v 0) + f (en v 1) + f (en v 2) + f (en v 3) := fun f => by
    rw [hFe, Finset.sum_image fun _ _ _ _ h => hinj h]
    simp [Finset.sum_range_succ]
  -- phần đuôi
  set τ : ℤ → ℝ := fun n => if n ∈ F then 0 else ‖v n‖ with hτ
  have hτ0 : ∀ n, 0 ≤ τ n := fun n => by simp only [hτ]; split_ifs <;> positivity
  have hτs : Summable τ := Summable.of_nonneg_of_le hτ0 (fun n => by
    simp only [hτ]; split_ifs; exacts [norm_nonneg _, le_rfl]) (summ1 v)
  set T := ∑' n, τ n with hT
  have hT0 : 0 ≤ T := tsum_nonneg hτ0
  have split : ∀ g : ℤ → ℝ, Summable g → ∑' n, g n = ∑ n ∈ F, g n + ∑' n, if n ∈ F then 0 else g n := fun g hg => by
    have h1 : Summable fun n => if n ∈ F then g n else 0 :=
      summable_of_ne_finset_zero (s := F) fun n hn => ite_eq_right hn
    have h2 : Summable fun n => if n ∈ F then 0 else g n := by
      refine (hg.sub h1).congr fun n => ?_
      by_cases h : n ∈ F <;> simp [h]
    have h3 : ∑' n, (if n ∈ F then g n else 0) = ∑ n ∈ F, g n := by
      rw [tsum_eq_sum (s := F) fun n hn => ite_eq_right hn]
      exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
    rw [← h3, ← h1.tsum_add h2]
    refine tsum_congr fun n => ?_
    by_cases h : n ∈ F <;> simp [h]
  have hsum : x 0 + x 1 + x 2 + x 3 + T ≤ 1 := by
    have := split _ (summ1 v)
    rw [← norm1, hsumF] at this
    linarith
  set S := ∑' n, ‖v n‖ ^ 2 with hS
  have hSle : S ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 3 * T := by
    rw [hS, split _ (l2_summ v), hsumF]
    refine add_le_add le_rfl ?_
    rw [hT, ← tsum_mul_left]
    have hle : ∀ n, (if n ∈ F then 0 else ‖v n‖ ^ 2) ≤ x 3 * τ n := fun n => by
      simp only [hτ]
      by_cases h : n ∈ F
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right h, sq]
        exact mul_le_mul_of_nonneg_right (hout n h) (norm_nonneg _)
    refine Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun n => ?_) hle (hτs.mul_left _)) (hτs.mul_left _)
    split_ifs <;> positivity
  have hδ0 : (0:ℝ) ≤ δ := by norm_num [δ]
  have hA : δ ^ 2 ≤ S := l2_ge hδ0 hcon
  -- cặp tần số cách xa nhất
  have hne : F.Nonempty := ⟨_, by rw [hFe]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (by norm_num : 0 < 4))⟩
  set p := F.max' hne
  set q := F.min' hne
  have hpF : p ∈ F := F.max'_mem hne
  have hqF : q ∈ F := F.min'_mem hne
  have hcard : F.card = 4 := by
    rw [hFe, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hqp : q < p := Finset.min'_lt_max'_of_card _ (by omega)
  set m := p - q
  have hm : m ≠ 0 := by simp only [m]; omega
  have hprod : x 2 * x 3 ≤ ‖v p‖ * ‖v q‖ := by
    have hx3 : 0 ≤ x 3 := norm_nonneg _
    have key : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → x 2 * x 3 ≤ ‖v a‖ * ‖v b‖ := by
      intro a ha b hb hab
      by_cases h3 : a = en v 3
      · have : x 2 ≤ ‖v b‖ := by
          rw [hFe] at hb
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hb
          have := Finset.mem_range.1 hk
          have h4 : k ≠ 3 := fun h => hab (by rw [h3, h])
          rcases Nat.lt_or_ge k 2 with h | h
          · exact hmono k 2 h
          · rw [show k = 2 by omega]
        rw [mul_comm]
        exact mul_le_mul (hmemF a ha) this (norm_nonneg _) (norm_nonneg _)
      · have : x 2 ≤ ‖v a‖ := by
          rw [hFe] at ha
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
          have := Finset.mem_range.1 hk
          have h4 : k ≠ 3 := fun h => h3 (by rw [h])
          rcases Nat.lt_or_ge k 2 with h | h
          · exact hmono k 2 h
          · rw [show k = 2 by omega]
        exact mul_le_mul this (hmemF b hb) hx3 (norm_nonneg _)
    exact key p hpF q hqF hqp.ne'
  -- hệ số thứ `m` của `v v*`
  have hcoef : (v * st v : A1) m = ∑' k, v k * (starRingEnd ℂ) (v (k - m)) := by
    show ∑' k, v k * (starRingEnd ℂ) (v (-(m - k))) = _
    refine tsum_congr fun k => ?_
    rw [neg_sub]
  set g : ℤ → ℂ := fun k => v k * (starRingEnd ℂ) (v (k - m)) with hg
  have hgn : ∀ k, ‖g k‖ = ‖v k‖ * ‖v (k - m)‖ := fun k => by rw [hg]; simp only [norm_mul, RCLike.norm_conj]
  have hgs : Summable fun k => ‖g k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ((summ1 v).mul_right ‖v‖)
    rw [hgn]; exact mul_le_mul_of_nonneg_left (apply_le v _) (norm_nonneg _)
  -- chặn các số hạng `k ≠ p`
  have hτs2 : Summable fun k => τ (k - m) := (Equiv.subRight m).summable_iff.2 hτs
  have hrest : ∀ k, (if k = p then 0 else ‖g k‖) ≤ τ k * ‖v (k - m)‖ + τ (k - m) * ‖v k‖ := fun k => by
    have a1 := mul_nonneg (hτ0 k) (norm_nonneg (v (k - m)))
    have a2 := mul_nonneg (hτ0 (k - m)) (norm_nonneg (v k))
    by_cases hk : k = p
    · rw [ite_eq_left hk]; linarith
    rw [ite_eq_right hk, hgn]
    by_cases h1 : k ∈ F
    · have h2 : k - m ∉ F := fun h2 => by
        have b1 := F.le_max' k h1
        have b2 := F.min'_le (k - m) h2
        change k ≤ p at b1; change q ≤ k - m at b2
        simp only [m] at b2; omega
      have : τ (k - m) = ‖v (k - m)‖ := ite_eq_right h2
      rw [this] at a2 ⊢; linarith [mul_comm ‖v k‖ ‖v (k - m)‖]
    · have : τ k = ‖v k‖ := ite_eq_right h1
      rw [this]; linarith
  have hs1 : Summable fun k => τ k * ‖v (k - m)‖ :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hτ0 _) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (hh _) (hτ0 k)) (hτs.mul_right (1 / 2))
  have hs2 : Summable fun k => τ (k - m) * ‖v k‖ :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hτ0 _) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (hh _) (hτ0 _)) (hτs2.mul_right (1 / 2))
  have hs3 : Summable fun k => τ k * ‖v (k + m)‖ :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hτ0 _) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (hh _) (hτ0 k)) (hτs.mul_right (1 / 2))
  have hshift : ∑' k, τ (k - m) * ‖v k‖ = ∑' k, τ k * ‖v (k + m)‖ := by
    rw [← (Equiv.subRight m).tsum_eq (fun k => τ k * ‖v (k + m)‖)]
    refine tsum_congr fun k => ?_
    simp
  have hrs : Summable fun k => if k = p then 0 else ‖g k‖ :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) hrest (hs1.add hs2)
  have hR : ∑' k, (if k = p then 0 else ‖g k‖) ≤ T * (1 / 2 + 83 / 400) := by
    refine (hrs.tsum_le_tsum hrest (hs1.add hs2)).trans ?_
    rw [hs1.tsum_add hs2, hshift, ← hs1.tsum_add hs3, hT, ← tsum_mul_right]
    refine (hs1.add hs3).tsum_le_tsum (fun k => ?_) (hτs.mul_right _)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hpair _ _ (by omega)) (hτ0 k)
  have hlow : x 2 * x 3 - T * (1 / 2 + 83 / 400) ≤ ‖(v * st v : A1) m‖ := by
    rw [hcoef, hgs.of_norm.tsum_eq_add_tsum_ite p]
    have hgp : ‖g p‖ = ‖v p‖ * ‖v q‖ := by rw [hgn]; simp [m]
    have e2 : ‖∑' k, (if k = p then 0 else g k)‖ ≤ ∑' k, (if k = p then 0 else ‖g k‖) := by
      have e3 : ∀ k, ‖(if k = p then 0 else g k)‖ = if k = p then 0 else ‖g k‖ := fun k => by
        split_ifs <;> simp
      refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr e3))
      simpa only [e3] using hrs
    have e4 := norm_sub_le_norm_add (g p) (∑' k, (if k = p then 0 else g k))
    linarith
  have hB := hlow.trans (coef_le hδ0 hcon hm)
  exact num (hh _) (hb _ _ (hinj.ne (by norm_num : (0:ℕ) ≠ 1)) (hmono 0 1 (by norm_num))) (norm_nonneg _)
    (hmono 1 2 (by norm_num)) (hmono 2 3 (by norm_num)) (norm_nonneg _) hT0 hsum hSle hA hB

/-- Các `δ > 0` mà điều kiện `‖v‖ ≤ 1`, `|v̂| ≥ δ` buộc `v` có một hệ số môđun lớn hơn `1/2`. -/
def FcSet : Set ℝ := {δ | 0 < δ ∧ ∀ v : A1, ‖v‖ ≤ 1 → (∀ t, δ ≤ ‖ft t v‖) → ∃ n, 1 / 2 < ‖v n‖}

/-- Ngưỡng `f_c(𝕋)` của Nhận xét 5.5. -/
noncomputable def fcT : ℝ := sInf FcSet

theorem mem_FcSet : (117 / 200 : ℝ) ∈ FcSet := by
  refine ⟨by norm_num, fun v hv h => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := fc_upper_aux hv hcon
  exact absurd (h t) (not_le.2 ht)

/-- Hàm thử của Nhận xét 5.5 như phần tử của `ℓ¹(ℤ)`. -/
noncomputable def vTest : A1 := ∑ n ∈ suppTest, cTest n • (E n : A1)

theorem vTest_apply (n : ℤ) : vTest n = cTest n := by
  unfold vTest
  rw [sum_apply']
  simp only [L1w.smul_apply, E_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (cTest_eq_zero h).symm

theorem vTest_norm : ‖vTest‖ = 1 := by
  rw [norm1, tsum_eq_sum (s := suppTest) fun n hn => by rw [vTest_apply, cTest_eq_zero hn, norm_zero],
    ← cTest_norm_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [vTest_apply]

theorem vTest_ft (t : ℝ) : ft t vTest = fTest t := by
  unfold vTest
  rw [map_sum, fTest_fourier]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, ft_E, smul_eq_mul, ze_zpow]; congr 2; ring

theorem fTest_periodic : Function.Periodic (fun t => ‖ft t vTest‖) (2 * Real.pi) := fun t => by
  have : ze (t + 2 * Real.pi) = ze t := by
    unfold ze; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [ft_apply, this]

/-- `min |f| > 0,5814`, giá trị nhỏ nhất đạt được. -/
theorem vTest_min : ∃ δ : ℝ, 2907 / 5000 < δ ∧ ∀ t, δ ≤ ‖ft t vTest‖ := by
  obtain ⟨t₀, _, h⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc (0:ℝ) (2 * Real.pi))
    ⟨0, le_rfl, Real.two_pi_pos.le⟩ (ft_cont vTest).norm.continuousOn
  refine ⟨‖ft t₀ vTest‖, by rw [vTest_ft]; exact fTest_lower t₀, fun t => ?_⟩
  obtain ⟨y, hy, e⟩ := fTest_periodic.exists_mem_Ico₀ Real.two_pi_pos t
  have := h (Set.Ico_subset_Icc_self hy)
  exact (show ‖ft t₀ vTest‖ ≤ ‖ft y vTest‖ from this).trans e.ge

/-- [Nhận xét 5.5, đầy đủ và mạnh hơn] `0,5814 < f_c(𝕋) ≤ 0,585 < 2 − √2`. Bài chỉ nêu
`0,5814 < f_c(𝕋) < 2 − √2`, không có khoảng cách tường minh. -/
theorem fc_threshold : (2907 / 5000 : ℝ) < fcT ∧ fcT ≤ 117 / 200 ∧ (117 / 200 : ℝ) < 2 - √2 := by
  obtain ⟨δ, h1, h2⟩ := vTest_min
  refine ⟨h1.trans_le (le_csInf ⟨_, mem_FcSet⟩ fun d hd => ?_),
    csInf_le ⟨0, fun d hd => hd.1.le⟩ mem_FcSet, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := hd.2 vTest vTest_norm.le fun t => hlt.le.trans (h2 t)
    rw [vTest_apply] at hn
    exact absurd (cTest_max.2 n) (not_le.2 hn)
  · have : √2 < 1.415 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith

/-- Tập `FcSet` đóng lên, nên `fcT` đúng là một ngưỡng. -/
theorem FcSet_up {d d' : ℝ} (h : d ∈ FcSet) (hd : d ≤ d') : d' ∈ FcSet :=
  ⟨h.1.trans_le hd, fun v hv ht => h.2 v hv fun t => hd.trans (ht t)⟩

end S5Vis

#print axioms S5Vis.fc_threshold
#print axioms S5Vis.mem_FcSet
