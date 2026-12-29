import KQ6_9b_BoSung_gan_nguyen

/-!
# `s ↦ β_{s,κ}` liên tục trên `(m, m+1)`

* Nửa liên tục trên: (jet:hatk), vì chi phí trên một lưới hữu hạn cố định phụ thuộc liên tục vào `s`.
* Nửa liên tục dưới: bỏ các tần số quá nhỏ hoặc quá lớn, ở đó `‖K_λ‖` nhỏ đều.
-/

open Real Finset Filter Topology

namespace AS

variable {m κ : ℕ}

theorem Kf_change {s t : ℝ} (h : ⌈s⌉₊ = ⌈t⌉₊) (κ : ℕ) {l : ℝ} (hl : 0 < l) (x : ℝ) :
    Kf t κ l x = l ^ (s - t) * Kf s κ l x := by
  rw [Kf_tay, Kf_tay, h, ← mul_assoc, ← rpow_add hl]; congr 2; ring

theorem ceil_mid {s : ℝ} (hm : (m:ℝ) < s) (hm1 : s < m + 1) : ⌈s⌉₊ = m + 1 :=
  (Nat.ceil_eq_iff (Nat.succ_ne_zero m)).2 ⟨by simpa using hm, by push_cast; exact hm1.le⟩

theorem beta_usc {s₀ : ℝ} (hm : (m:ℝ) < s₀) (hm1 : s₀ < m + 1) (hsκ : s₀ < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝 s₀, beta s κ < beta s₀ κ + η := by
  have hs0 : 0 < s₀ := (Nat.cast_nonneg m).trans_lt hm
  have : Fact (0 ≤ s₀) := ⟨hs0.le⟩
  obtain ⟨α, C, hC, hα, hmain⟩ := jet_hatk hm hm1 hsκ
  set r := max (κ - 1) (m + 1) with hr
  have hκ0 : 0 < κ := by have : (0:ℝ) < κ := hs0.trans hsκ; exact_mod_cast this
  -- chọn `n`
  have hh : Tendsto (fun n : ℕ => hn n) atTop (𝓝 0) := by
    have : (fun n : ℕ => hn n) = fun n : ℕ => 1 / 2 * (1 / (n:ℝ)) := by
      funext n; unfold hn; rw [one_div, one_div, mul_inv, one_div]
    rw [this]
    have h2 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    rwa [mul_zero] at h2
  have hlim : Tendsto (fun n : ℕ => (1 - (r:ℝ) * hn n) ^ (s₀ - κ) * (beta s₀ κ + C * hn n ^ 2)) atTop (𝓝 (beta s₀ κ)) := by
    have hc : ContinuousAt (fun h : ℝ => (1 - (r:ℝ) * h) ^ (s₀ - κ) * (beta s₀ κ + C * h ^ 2)) 0 :=
      (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))).mul (by fun_prop)
    have h2 := hc.tendsto.comp hh
    have e : (1 - (r:ℝ) * 0) ^ (s₀ - κ) * (beta s₀ κ + C * 0 ^ 2) = beta s₀ κ := by simp
    rw [e] at h2; exact h2
  have hrh : ∀ᶠ n : ℕ in atTop, (r:ℝ) * hn n < 1 := by
    have := hh.const_mul (r:ℝ); rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((hrh.and (eventually_ge_atTop 1)).and
    (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (beta s₀ κ) hη)))).exists
  obtain ⟨k1, k2, -, k4⟩ := hmain n h2 h1
  set a := 1 - (r:ℝ) * hn n with ha
  have ha0 : 0 < a := by linarith
  have hap : 0 < a ^ (s₀ - κ) := rpow_pos_of_pos ha0 _
  have h5 : a ^ (s₀ - κ) * Lk s₀ κ n (fun j => qh κ α (hn n) (xn n j)) < beta s₀ κ + η :=
    (k4.trans (mul_le_mul_of_nonneg_left (by linarith) hap.le)).trans_lt h3
  obtain ⟨t, ⟨R, c, l, l1, l2, rfl⟩, h6⟩ := exists_lt_of_csInf_lt (Rk.ne s₀ κ h2 (fun j => qh κ α (hn n) (xn n j)))
    ((lt_div_iff₀' hap).2 h5)
  rw [lt_div_iff₀' hap] at h6
  have hcost : Tendsto (fun s : ℝ => a ^ (s - κ) * ∑ i, |c i * l i ^ (s - s₀)|) (𝓝 s₀) (𝓝 (a ^ (s₀ - κ) * ∑ i, |c i|)) := by
    have hc : Continuous fun s : ℝ => a ^ (s - κ) * ∑ i, |c i * l i ^ (s - s₀)| :=
      (continuous_const.rpow (continuous_id.sub continuous_const) fun _ => Or.inl ha0.ne').mul
        (continuous_finsetSum _ fun i _ => (continuous_const.mul
          (continuous_const.rpow (continuous_id.sub continuous_const) fun _ => Or.inl (l1 i).ne')).abs)
    have := hc.tendsto s₀
    simpa only [sub_self, rpow_zero, mul_one] using this
  filter_upwards [hcost.eventually (gt_mem_nhds h6), Ioo_mem_nhds hm hm1, gt_mem_nhds hsκ] with s g1 g2 g3
  have : Fact (0 ≤ s) := ⟨(Nat.cast_nonneg m).trans g2.1.le⟩
  have hcs := ceil_mid g2.1 g2.2
  have hcs0 := ceil_mid hm hm1
  have hrep : ∑ i, |c i * l i ^ (s - s₀)| ∈ Rk s κ n (fun j => qh κ α (hn n) (xn n j)) := by
    refine Rk.of _ l l1 fun j => (l2 j).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Kf_change (s := s₀) (t := s) (hcs0.trans hcs.symm) κ (l1 i)]
    have : l i ^ (s - s₀) * l i ^ (s₀ - s) = 1 := by rw [← rpow_add (l1 i)]; simp
    linear_combination -(c i * Kf s₀ κ (l i) (xn n j)) * this
  have hup := beta_upper (s := s) (κ := κ) (r := r) (n := n) (by omega) g3 (by rw [hcs]; exact le_max_right _ _) h2 h1
    (q := qh κ α (hn n)) (by
      unfold qh
      rw [zero_pow hκ0.ne', zero_div, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : α i = 0
      · rw [h1]; ring
      · rw [zero_pow (by have := hα i h1; omega), mul_zero]) (fun x => by
      unfold qh
      rw [neg_pow, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : α i = 0
        · rw [h1]; ring
        · rw [neg_pow x i, neg_one_pow_eq_pow_mod_two i, (hα i h1).2.2, ← neg_one_pow_eq_pow_mod_two]; ring)
    (by rw [hcs]; exact k1)
  exact (hup.trans (mul_le_mul_of_nonneg_left (csInf_le (Rk.bdd s κ n _) hrep) (rpow_nonneg ha0.le _))).trans_lt g1

theorem beta_lsc {s₀ : ℝ} (hm : (m:ℝ) < s₀) (hm1 : s₀ < m + 1) (hsκ : s₀ < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝 s₀, beta s₀ κ - η < beta s κ := by
  have hs0 : 0 < s₀ := (Nat.cast_nonneg m).trans_lt hm
  have : Fact (0 ≤ s₀) := ⟨hs0.le⟩
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  set B := beta s₀ κ - η + η / 2 with hB
  have hcs0 := ceil_mid hm hm1
  have hB0 : 0 < B := by
    obtain ⟨s, h1, h2⟩ := (hcon.and_eventually (Ioo_mem_nhds hm hm1)).exists
    have : Fact (0 ≤ s) := ⟨(Nat.cast_nonneg m).trans h2.1.le⟩
    have := beta_nonneg (s := s) κ
    linarith [not_lt.1 h1]
  -- với mọi `τ > 0`: `p ∈ B(1+τ) B_{s₀}`
  have key : ∀ τ > 0, InB s₀ κ (B * (1 + τ)) (pk κ) := fun τ hτ => InB.of_real fun e he => by
    set ρ := min (s₀ - m) (m + 1 - s₀) / 2 with hρd
    have hρ : 0 < ρ := by have := lt_min (sub_pos.2 hm) (sub_pos.2 hm1); positivity
    have hρ1 : 2 * ρ ≤ s₀ - m := by rw [hρd]; linarith [min_le_left (s₀ - m) (m + 1 - s₀)]
    have hρ2 : 2 * ρ ≤ m + 1 - s₀ := by rw [hρd]; linarith [min_le_right (s₀ - m) (m + 1 - s₀)]
    -- chọn `d`
    obtain ⟨d, hd0, hd1, hd⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ B * ((m + 2) * d ^ ρ) ≤ e / 2 := by
      have hc : ContinuousAt (fun d : ℝ => B * ((m + 2) * d ^ ρ)) 0 :=
        continuousAt_const.mul (continuousAt_const.mul (continuousAt_rpow_const _ _ (Or.inr hρ.le)))
      have := hc.tendsto
      rw [zero_rpow hρ.ne', mul_zero, mul_zero] at this
      obtain ⟨d, h1, h2⟩ := (((this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (half_pos he))).and
        (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
      exact ⟨d, h2.1, h2.2, h1.le⟩
    -- chọn `s` gần `s₀`
    have hexp : ∀ᶠ s in 𝓝 s₀, d ^ (-|s - s₀|) < 1 + τ := by
      have hc : Continuous fun s : ℝ => d ^ (-|s - s₀|) :=
        continuous_const.rpow (by fun_prop) fun _ => Or.inl hd0.ne'
      have := hc.tendsto s₀
      rw [sub_self, abs_zero, neg_zero, rpow_zero] at this
      exact this.eventually (gt_mem_nhds (by linarith))
    obtain ⟨s, h1, ⟨h2, h3⟩, h4⟩ := (hcon.and_eventually ((hexp.and (Metric.ball_mem_nhds s₀ hρ)).and (gt_mem_nhds hsκ))).exists
    rw [Real.dist_eq] at h3
    have h3' := abs_lt.1 h3
    have g1 : (m:ℝ) < s := by linarith
    have g2 : s < m + 1 := by linarith
    have : Fact (0 ≤ s) := ⟨(Nat.cast_nonneg m).trans g1.le⟩
    have hcs := ceil_mid g1 g2
    obtain ⟨r, ⟨hr0, hrB⟩, hr⟩ := exists_lt_of_csInf_lt (beta_ne (s := s) (κ := κ) (by omega) h4)
      (show beta s κ < B by linarith [not_lt.1 h1])
    obtain ⟨N, a, l, l1, l2, l3⟩ := hrB.real (half_pos he)
    have hbad : ∀ j, ¬ (d ≤ l j ∧ l j ≤ d⁻¹) → ∀ x : ℝ, |x| ≤ 1 / 2 → |Kf s κ (l j) x| ≤ (m + 2) * d ^ ρ := fun j hj x hx => by
      have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
      have hdp : 0 < d ^ ρ := rpow_pos_of_pos hd0 _
      rw [not_and_or, not_le, not_le] at hj
      rcases hj with hj | hj
      · refine (K_lo g1 g2 (l1 j) (hj.le.trans hd1.le) hx).trans ?_
        have c1 : l j ^ ((m:ℝ) + 1 - s) ≤ d ^ ((m:ℝ) + 1 - s) := rpow_le_rpow (l1 j).le hj.le (by linarith)
        have c2 : d ^ ((m:ℝ) + 1 - s) ≤ d ^ ρ := rpow_le_rpow_of_exponent_ge hd0 hd1.le (by linarith)
        nlinarith
      · have hl1 : 1 ≤ l j := ((one_le_inv₀ hd0).2 hd1.le).trans hj.le
        refine (K_hi g1 g2 hl1 hx).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have c1 : l j ^ ((m:ℝ) - s) ≤ (d⁻¹) ^ ((m:ℝ) - s) :=
          rpow_le_rpow_of_nonpos (inv_pos.2 hd0) hj.le (by linarith)
        rw [inv_rpow hd0.le, ← rpow_neg hd0.le] at c1
        exact c1.trans (rpow_le_rpow_of_exponent_ge hd0 hd1.le (by linarith))
    classical
    let b : Fin N → ℝ := fun j => if d ≤ l j ∧ l j ≤ d⁻¹ then a j * l j ^ (s₀ - s) else 0
    have hchg : ∀ j x, b j * Kf s₀ κ (l j) x = if d ≤ l j ∧ l j ≤ d⁻¹ then a j * Kf s κ (l j) x else 0 := fun j x => by
      simp only [b]
      split_ifs
      · rw [Kf_change (s := s) (t := s₀) (hcs.trans hcs0.symm) κ (l1 j)]
        have : l j ^ (s₀ - s) * l j ^ (s - s₀) = 1 := by rw [← rpow_add (l1 j)]; simp
        linear_combination (a j * Kf s κ (l j) x) * this
      · rw [zero_mul]
    refine ⟨N, b, l, l1, ?_, fun x hx => ?_⟩
    · have hb : ∀ j, |b j| ≤ |a j| * (1 + τ) := fun j => by
        simp only [b]
        split_ifs with hj
        · rw [abs_mul, abs_of_pos (rpow_pos_of_pos (l1 j) _)]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ h2.le) (abs_nonneg _)
          rcases le_total 0 (s₀ - s) with h0 | h0
          · have : l j ^ (s₀ - s) ≤ (d⁻¹) ^ (s₀ - s) := rpow_le_rpow (l1 j).le hj.2 h0
            rw [inv_rpow hd0.le, ← rpow_neg hd0.le] at this
            rwa [abs_sub_comm, abs_of_nonneg h0]
          · have : l j ^ (s₀ - s) ≤ d ^ (s₀ - s) := rpow_le_rpow_of_nonpos hd0 hj.1 h0
            rwa [abs_of_nonneg (by linarith), neg_sub]
        · rw [abs_zero]; positivity
      refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (l2.trans hr.le) (by linarith)
    · have e1 : ∑ j, b j * Kf s₀ κ (l j) x - pr κ x = (∑ j, a j * Kf s κ (l j) x - pr κ x) -
          ∑ j, (if d ≤ l j ∧ l j ≤ d⁻¹ then 0 else a j * Kf s κ (l j) x) := by
        rw [sub_right_comm, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hchg]; split_ifs <;> ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      have e2 : |∑ j, (if d ≤ l j ∧ l j ≤ d⁻¹ then 0 else a j * Kf s κ (l j) x)| ≤ B * ((m + 2) * d ^ ρ) := by
        have hdp : 0 < d ^ ρ := rpow_pos_of_pos hd0 _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun j => |a j| * ((m + 2) * d ^ ρ)) fun j _ => ?_).trans ?_)
        · split_ifs with hj
          · rw [abs_zero]; positivity
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbad j hj x hx) (abs_nonneg _)
        · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (l2.trans hr.le) (by positivity)
      linarith [l3 x hx]
  have hfin : beta s₀ κ ≤ B := by
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    have := beta_le (by positivity) (key (τ / B) (by positivity))
    have e : B * (1 + τ / B) = B + τ := by field_simp
    rwa [e] at this
  linarith

/-- [Tính liên tục] `s ↦ β_{s,κ}` liên tục tại mọi `s₀ ∈ (m, m+1)`, `s₀ < κ`. -/
theorem beta_continuousAt {s₀ : ℝ} (hm : (m:ℝ) < s₀) (hm1 : s₀ < m + 1) (hsκ : s₀ < κ) :
    ContinuousAt (fun s => beta s κ) s₀ := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  filter_upwards [beta_usc hm hm1 hsκ hη, beta_lsc hm hm1 hsκ hη] with s h1 h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end AS

#print axioms AS.beta_continuousAt
