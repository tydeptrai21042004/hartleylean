import KQ3_4_DinhLy_odd_univ

/-!
# Hệ quả 3.5 (truncate)

`ν_k` là hằng số tốt nhất trong `‖u₁ ⋆ ⋯ ⋆ u_k‖ ≤ ν ∏‖uᵢ‖`, `K_w` là phần tử nhỏ nhất của
`KBounds w`. Với `Γ = max{1, (2C−1)/C^{3/2}}` và `M_n = max_{k≤n} ν_k^{1/k}`:
`M_n ≤ K_w ≤ max{M_n, √C Γ^{1/(n+1)}}`, và nếu `K_w > √C` thì `K_w = ν_k^{1/k}` với một `k` lẻ;
ngoài ra chỉ cần xét các bộ không chứa `e_0`.
-/

namespace S2S3a.OddUniv

open S2S3a.Bilin S2S3a.Sign S2S3a.OddSharp S2S3a.Univ

variable {w : ℤ → ℝ} {C : ℝ}

/-- Các hằng số `ν ≥ 0` cho tích `k` thừa số. -/
def nuB (w : ℤ → ℝ) (k : ℕ) : Set ℝ :=
  {M | 0 ≤ M ∧ ∀ us : List L, us.length = k → wn w (hpL us) ≤ M * (us.map (wn w)).prod}

/-- `ν_k`. -/
noncomputable def nu (w : ℤ → ℝ) (k : ℕ) : ℝ := sInf (nuB w k)

theorem prodn_nonneg (hw : ∀ n, 0 ≤ w n) (us : List L) : 0 ≤ (us.map (wn w)).prod :=
  List.prod_nonneg (by simpa using fun a _ => wn_nonneg hw a)

theorem prodw_nonneg (hw : ∀ n, 0 ≤ w n) (ms : List ℤ) : 0 ≤ (ms.map w).prod :=
  List.prod_nonneg (by simpa using fun a _ => hw a)

theorem nuB_bdd (w : ℤ → ℝ) (k : ℕ) : BddBelow (nuB w k) := ⟨0, fun _ h => h.1⟩

/-- `ν_k` là phần tử nhỏ nhất của `nuB w k` (đạt được). -/
theorem Hyp.nu_least (H : Hyp w C) (k : ℕ) : IsLeast (nuB w k) (nu w k) := by
  have hne : (nuB w k).Nonempty :=
    ⟨Mc C ^ k, pow_nonneg H.Mc_mem.1 k, fun us h => by rw [← h]; exact H.Mc_mem.2 us⟩
  refine ⟨⟨le_csInf hne fun _ h => h.1, fun us hus => ?_⟩, fun M hM => csInf_le (nuB_bdd w k) hM⟩
  have hP := prodn_nonneg H.nn us
  rcases hP.eq_or_lt with h0 | h0
  · obtain ⟨M, hM⟩ := hne
    have := hM.2 us hus
    rw [← h0, mul_zero] at this ⊢; exact this
  · rw [← div_le_iff₀ h0]
    exact le_csInf hne fun M hM => (div_le_iff₀ h0).2 (hM.2 us hus)

/-- Để `M ∈ nuB w k` chỉ cần xét nguyên tử. -/
theorem nuB_of_atoms (hw : ∀ n, 0 ≤ w n) {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ ms : List ℤ, ms.length = k → wn w (hpL (ms.map e)) ≤ M * (ms.map w).prod) :
    M ∈ nuB w k := ⟨hM, multi_of_atoms hw k M h⟩

theorem filter_nz (ms : List ℤ) : ∀ m ∈ ms.filter (fun m => m ≠ 0), m ≠ 0 := fun m hm => by
  simpa using (List.mem_filter.1 hm).2

/-- Bỏ `e_0`: nếu cận `f k'` không giảm theo `k'` đúng cho các bộ khác không thì đúng cho mọi bộ. -/
theorem drop_zero (hw : ∀ n, 0 ≤ w n) (hw0 : w 0 = 1) (f : ℕ → ℝ) (hf : Monotone f)
    (h : ∀ ms : List ℤ, (∀ m ∈ ms, m ≠ 0) → wn w (hpL (ms.map e)) ≤ f ms.length * (ms.map w).prod)
    (ms : List ℤ) : wn w (hpL (ms.map e)) ≤ f ms.length * (ms.map w).prod := by
  rw [hpL_filter]
  refine (h _ (filter_nz ms)).trans ?_
  rw [← prod_filter hw0]
  exact mul_le_mul_of_nonneg_right (hf (List.length_filter_le _ _)) (prodw_nonneg hw ms)

/-- Chỉ cần xét các bộ không chứa `e_0`. -/
theorem mem_KBounds_of_nz (hw : ∀ n, 0 ≤ w n) (hw0 : w 0 = 1) {M : ℝ} (hM : 1 ≤ M)
    (h : ∀ ms : List ℤ, (∀ m ∈ ms, m ≠ 0) →
      wn w (hpL (ms.map e)) ≤ M ^ ms.length * (ms.map w).prod) : M ∈ KBounds w :=
  ⟨by linarith, fun us => multi_of_atoms hw us.length _ (fun ms hms => by
    rw [← hms]; exact drop_zero hw hw0 (fun k => M ^ k) (pow_right_mono₀ hM) h ms) us rfl⟩

/-- `Γ = max{1, (2C−1)/C^{3/2}}`. -/
noncomputable def Gam (C : ℝ) : ℝ := max 1 ((2 * C - 1) / C ^ ((3 : ℝ) / 2))

theorem sqrt_pow_three {C : ℝ} (hC : 0 ≤ C) : Real.sqrt C ^ 3 = C ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hC]; norm_num

theorem Gm_eq {C : ℝ} (hC : 1 ≤ C) : Gm C = Real.sqrt C ^ 3 * Gam C := by
  have hp : 0 < C ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  rw [sqrt_pow_three (by linarith), Gam, mul_max_of_nonneg _ _ hp.le, mul_one,
    mul_div_cancel₀ _ hp.ne', Gm, max_comm]

theorem one_le_Gam (C : ℝ) : 1 ≤ Gam C := le_max_left _ _

theorem sqrt_pow_even {C : ℝ} (hC : 0 ≤ C) (j : ℕ) : Real.sqrt C ^ (2 * j) = C ^ j := by
  rw [pow_mul, Real.sq_sqrt hC]

/-- Các bộ `k` nguyên tử khác đơn vị: tỉ số không quá `C^{k/2} Γ`. -/
theorem Hyp.atoms_Gam (H : Hyp w C) (ms : List ℤ) (hnz : ∀ m ∈ ms, m ≠ 0) :
    wn w (hpL (ms.map e)) ≤ Real.sqrt C ^ ms.length * Gam C * (ms.map w).prod := by
  have hC0 : 0 ≤ C := by linarith [H.C1]
  have hs : 1 ≤ Real.sqrt C := Real.one_le_sqrt.2 H.C1
  have hP0 := prodw_nonneg H.nn ms
  have hG := one_le_Gam C
  rcases Nat.even_or_odd' ms.length with ⟨j, hj | hj⟩
  · refine ((H.inv_even j ms hj hnz).norm_le H.nn).trans (mul_le_mul_of_nonneg_right ?_ hP0)
    rw [hj, sqrt_pow_even hC0]
    exact le_mul_of_one_le_right (pow_nonneg hC0 j) hG
  · rw [hj]
    cases j with
    | zero =>
      obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 (by omega : ms.length = 1)
      simp only [List.map_cons, List.map_nil, hpL, hp_one_right, wn_e, List.prod_cons,
        List.prod_nil, mul_one, Nat.mul_zero, Nat.zero_add, pow_one]
      exact le_mul_of_one_le_left (H.nn z) (one_le_mul_of_one_le_of_one_le hs hG)
    | succ j =>
      refine (H.odd_atoms j ms hj hnz).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) hP0)
      rw [Gm_eq H.C1, ← sqrt_pow_even hC0]; ring

theorem Hyp.nu_le_Gam (H : Hyp w C) (k : ℕ) : nu w k ≤ Real.sqrt C ^ k * Gam C := by
  have hs : 1 ≤ Real.sqrt C := Real.one_le_sqrt.2 H.C1
  have hG := one_le_Gam C
  refine (H.nu_least k).2 (nuB_of_atoms H.nn (by positivity) fun ms hms => ?_)
  rw [← hms]
  exact drop_zero H.nn H.zero (fun k => Real.sqrt C ^ k * Gam C)
    (fun a b h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs h) (by linarith))
    H.atoms_Gam ms

/-- `a_k = ν_k^{1/k}`. -/
noncomputable def ak (w : ℤ → ℝ) (k : ℕ) : ℝ := nu w k ^ ((1 : ℝ) / k)

theorem Hyp.nu_nonneg (H : Hyp w C) (k : ℕ) : 0 ≤ nu w k := (H.nu_least k).1.1

theorem root_le_iff {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) {k : ℕ} (hk : 1 ≤ k) :
    x ^ ((1 : ℝ) / k) ≤ K ↔ x ≤ K ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [one_div, Real.rpow_inv_le_iff_of_pos hx hK hk0, Real.rpow_natCast]

/-- (lambda): `K_w = sup_k ν_k^{1/k}`. -/
theorem Hyp.K_lub (H : Hyp w C) {K : ℝ} (hK : IsLeast (KBounds w) K) :
    IsLUB {x | ∃ k, 1 ≤ k ∧ x = ak w k} K := by
  constructor
  · rintro _ ⟨k, hk, rfl⟩
    refine (root_le_iff (H.nu_nonneg k) hK.1.1 hk).2 ((H.nu_least k).2 ⟨pow_nonneg hK.1.1 k, ?_⟩)
    intro us h; rw [← h]; exact hK.1.2 us
  · intro b hb
    have hb0 : 0 ≤ b := (Real.rpow_nonneg (H.nu_nonneg 1) _).trans (hb ⟨1, le_rfl, rfl⟩)
    refine hK.2 ⟨hb0, fun us => ?_⟩
    rcases Nat.eq_zero_or_pos us.length with h0 | h0
    · have : us = [] := List.length_eq_zero_iff.1 h0
      subst this
      simp only [hpL, List.length_nil, pow_zero, List.map_nil, List.prod_nil, mul_one]
      rw [← e_zero, wn_e, H.zero]
    · refine ((H.nu_least us.length).1.2 us rfl).trans
        (mul_le_mul_of_nonneg_right ?_ (prodn_nonneg H.nn us))
      exact (root_le_iff (H.nu_nonneg _) hb0 h0).1 (hb ⟨_, h0, rfl⟩)

theorem Hyp.ak_le (H : Hyp w C) (k : ℕ) (hk : 1 ≤ k) :
    ak w k ≤ Real.sqrt C * Gam C ^ ((1 : ℝ) / k) := by
  have hG : 0 ≤ Gam C := by linarith [one_le_Gam C]
  refine (root_le_iff (H.nu_nonneg k)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hG _)) hk).2 ((H.nu_le_Gam k).trans ?_)
  rw [mul_pow, ← Real.rpow_natCast (Gam C ^ _), ← Real.rpow_mul hG,
    one_div_mul_cancel (by exact_mod_cast (by omega : k ≠ 0)), Real.rpow_one]

/-- [Hệ quả 3.5, (trunc)] `M_n ≤ K_w ≤ max{M_n, √C Γ^{1/(n+1)}}`. -/
theorem truncate (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hC : IsLeast (bilinBounds w) C) {K : ℝ} (hK : IsLeast (KBounds w) K) (n : ℕ) (hn : 1 ≤ n)
    {Mn : ℝ} (hMn : IsGreatest {x | ∃ k, 1 ≤ k ∧ k ≤ n ∧ x = ak w k} Mn) :
    Mn ≤ K ∧ K ≤ max Mn (Real.sqrt C * Gam C ^ ((1 : ℝ) / (n + 1 : ℕ))) := by
  have H := Hyp.of_least hw hw0 hsub hC
  exact truncate_bound (ak w) (one_le_Gam C) (by linarith [H.C1]) H.ak_le (H.K_lub hK) n hn hMn

/-- `M_n` tồn tại. -/
theorem exists_Mn (w : ℤ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ Mn, IsGreatest {x | ∃ k, 1 ≤ k ∧ k ≤ n ∧ x = ak w k} Mn := by
  obtain ⟨k, hk, h⟩ := Finset.exists_max_image (Finset.Icc 1 n) (ak w) ⟨1, by simp [hn]⟩
  rw [Finset.mem_Icc] at hk
  exact ⟨ak w k, ⟨k, hk.1, hk.2, rfl⟩, by
    rintro _ ⟨i, h1, h2, rfl⟩; exact h i (Finset.mem_Icc.2 ⟨h1, h2⟩)⟩

/-- Bậc chẵn: `ν_{2j} ≤ max(C^j, ν_{2j−1})`. -/
theorem Hyp.nu_even_le (H : Hyp w C) (j : ℕ) :
    nu w (2 * (j + 1)) ≤ max (C ^ (j + 1)) (nu w (2 * j + 1)) := by
  have hC0 : 0 ≤ C := by linarith [H.C1]
  refine (H.nu_least _).2 (nuB_of_atoms H.nn (le_max_of_le_left (pow_nonneg hC0 _)) fun ms hms => ?_)
  have hP0 := prodw_nonneg H.nn ms
  by_cases hnz : ∀ m ∈ ms, m ≠ 0
  · exact ((H.inv_even (j + 1) ms hms hnz).norm_le H.nn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0)
  · push Not at hnz
    obtain ⟨m, hm, rfl⟩ := hnz
    have hp := List.perm_cons_erase hm
    rw [hpL_perm (hp.map e), (hp.map w).prod_eq]
    rw [(hp.map w).prod_eq] at hP0
    simp only [List.map_cons, hpL, List.prod_cons, e_zero, hp_one_left, H.zero, one_mul] at hP0 ⊢
    have hl : ((ms.erase 0).map e).length = 2 * j + 1 := by
      have := hp.length_eq; simp only [List.length_cons] at this; rw [List.length_map]; omega
    have h := (H.nu_least (2 * j + 1)).1.2 _ hl
    rw [List.map_map, show wn w ∘ e = w from funext fun n => wn_e w n] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0)

/-- [Hệ quả 3.5] Nếu `K_w > √C` thì `K_w = ν_k^{1/k}` với một số lẻ `k`. -/
theorem truncate_odd (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hC : IsLeast (bilinBounds w) C) {K : ℝ} (hK : IsLeast (KBounds w) K)
    (hgt : Real.sqrt C < K) : ∃ k, Odd k ∧ ak w k = K := by
  have H := Hyp.of_least hw hw0 hsub hC
  have hC0 : 0 ≤ C := by linarith [H.C1]
  have hs : 1 ≤ Real.sqrt C := Real.one_le_sqrt.2 H.C1
  have hK1 : 1 < K := by linarith
  have hlub := H.K_lub hK
  -- dãy chỉ giữ các bậc lẻ
  set a : ℕ → ℝ := fun k => if Odd k then ak w k else 0 with ha
  have hak0 : ∀ k, 0 ≤ ak w k := fun k => Real.rpow_nonneg (H.nu_nonneg k) _
  have a_le : ∀ k, a k ≤ ak w k := fun k => by simp only [ha]; split_ifs; exacts [le_rfl, hak0 k]
  have hlub' : IsLUB {x | ∃ k, 1 ≤ k ∧ x = a k} K := by
    constructor
    · rintro _ ⟨k, hk, rfl⟩; exact (a_le k).trans (hlub.1 ⟨k, hk, rfl⟩)
    · intro b hb
      have hodd : ∀ k, Odd k → ak w k ≤ b := fun k hk => by
        have := hb ⟨k, hk.pos, rfl⟩; simpa only [ha, if_pos hk] using this
      by_contra hbK
      push Not at hbK
      -- mọi `a_k ≤ max b' ` với `b' = max(b, √C) < K`
      set b' := max b (Real.sqrt C)
      have hb'K : b' < K := max_lt hbK hgt
      have hb'1 : 1 ≤ b' := hs.trans (le_max_right _ _)
      refine absurd (hlub.2 (?_ : b' ∈ _)) (not_le.2 hb'K)
      rintro _ ⟨k, hk, rfl⟩
      rcases Nat.even_or_odd k with he | ho
      · obtain ⟨j, hj⟩ := he
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have hk' : k = 2 * (i + 1) := by omega
        subst hk'
        refine (root_le_iff (H.nu_nonneg _) (by linarith) hk).2 ((H.nu_even_le i).trans (max_le ?_ ?_))
        · rw [← sqrt_pow_even hC0]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
        · have h1 := (root_le_iff (H.nu_nonneg _) (by linarith : 0 ≤ b') (by omega)).1
            ((hodd (2 * i + 1) ⟨i, rfl⟩).trans (le_max_left _ _))
          exact h1.trans (pow_le_pow_right₀ hb'1 (by omega))
      · exact (hodd k ho).trans (le_max_left _ _)
  obtain ⟨k, -, ho, h⟩ := truncate_attained a (one_le_Gam C) hC0
    (fun k hk => (a_le k).trans (H.ak_le k hk))
    (fun k _ he => by
      simp only [ha, if_neg (Nat.not_odd_iff_even.2 he)]; exact Real.sqrt_nonneg _) hlub' hgt
  exact ⟨k, ho, by simpa only [ha, if_pos ho] using h⟩

end S2S3a.OddUniv

#print axioms S2S3a.OddUniv.truncate
#print axioms S2S3a.OddUniv.exists_Mn
#print axioms S2S3a.OddUniv.truncate_odd
#print axioms S2S3a.OddUniv.mem_KBounds_of_nz
