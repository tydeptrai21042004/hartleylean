import KQ3_7b_BoSung_ton_tai
import KQ4_1b_BoSung_mix_khong_dat
import Mathlib.Topology.DenseEmbedding

/-!
# Mục 2–4 trên toàn `ℓ¹_w(ℤ)`

Các mục 2–4 định nghĩa `C_w`, `K_w`, `ν_k`, `‖R‖`, `‖J^{±1}‖` trên các dãy có giá hữu hạn. File này chứng minh, bằng
tính trù mật, các hằng số đó trùng với các hằng số trên toàn `ℓ¹_w(ℤ)` như trong bài (`w` tựa đối xứng, `ρ_w < ∞`):

* `bil_l1w`, `nu_l1w`, `K_l1w`, `op_l1w` (cho `R` và `J^{±1}`): các tập hằng số bằng nhau;
* `K_l1w` dùng đúng định nghĩa (norm): `N` là chuẩn trên `ℓ¹_w` với `‖u‖ ≤ N(u) ≤ K‖u‖`, `N(u⋆v) ≤ N(u)N(v)`;
* `odd_univ_l1w`: Định lý 3.4 và Mệnh đề 3.6 trên `ℓ¹_w`.
-/

namespace S4Ext

open L1w S5Spec
open S2S3a.Bilin (hp refl refl_single bilinBounds opBounds rhoSet wn)
open S2S3a.Sign (hpL KBounds)
open S2S3a.OddUniv (nuB)
open DCP2.S5 (QuasiSym)

/-- Dãy có giá hữu hạn. -/
local notation "L₀" => S2S3a.Bilin.L

variable {w : ℤ → ℝ} [hw : Fact (IsW w)] [hq : Fact (∃ ρ, QuasiSym w ρ)]

/-- Nhúng dãy giá hữu hạn vào `ℓ¹_w`. -/
noncomputable def emb (w : ℤ → ℝ) [Fact (IsW w)] : L₀ →ₐ[ℂ] A w :=
  AddMonoidAlgebra.lift ℂ (A w) ℤ
    { toFun := fun n => (E (Multiplicative.toAdd n) : A w)
      map_one' := rfl
      map_mul' := fun a b => (E_mul _ _).symm }

omit hq in
theorem emb_single (n : ℤ) (c : ℂ) : emb w (AddMonoidAlgebra.single n c) = c • (E n : A w) := by
  unfold emb; rw [AddMonoidAlgebra.lift_single]; rfl

omit hq in
theorem emb_apply (u : L₀) (n : ℤ) : (emb w u : A w) n = u.coeff n := by
  induction u using AddMonoidAlgebra.induction with
  | zero => rw [map_zero]; rfl
  | single_add a b f _ _ ih =>
    rw [map_add, L1w.add_apply, ih, emb_single, L1w.smul_apply, E_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : n = a
    · subst h; simp
    · simp [h, Ne.symm h]

omit hq in
theorem emb_norm (u : L₀) : ‖emb w u‖ = wn w u := by
  rw [norm_def, tsum_eq_sum (s := u.coeff.support) fun n hn => by
    rw [emb_apply, Finsupp.notMem_support_iff.1 hn, norm_zero, zero_mul]]
  exact Finset.sum_congr rfl fun n _ => by rw [emb_apply]

theorem emb_refl (u : L₀) : emb w (refl u) = R (emb w u) := by
  induction u using AddMonoidAlgebra.induction with
  | zero => simp only [map_zero]
  | single_add a b f _ _ ih =>
    rw [map_add, map_add, map_add, map_add, ih, refl_single, emb_single, emb_single, map_smul, MixStrict.R_E]

theorem emb_hp (u v : L₀) : emb w (hp u v) = hs (emb w u) (emb w v) := by
  unfold hp hs
  rw [map_smul, map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_mul, emb_refl, emb_refl]

omit hq in
theorem emb_dense : DenseRange (emb w) := fun u => by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨T, hT⟩ := ((hasSum_E u).eventually (Metric.ball_mem_nhds u hε)).exists
  refine ⟨_, ⟨∑ n ∈ T, AddMonoidAlgebra.single n (u n), rfl⟩, ?_⟩
  rw [map_sum, dist_comm]
  simp only [emb_single]
  exact hT

theorem R_cont : Continuous (R : A w → A w) := by
  obtain ⟨ρ, _, h⟩ := MixStrict.R_bdd (w := w)
  exact (LinearMap.mkContinuous (R : A w →ₗ[ℂ] A w) ρ h).continuous

theorem hs_cont2 : Continuous fun p : A w × A w => hs p.1 p.2 := by
  have h1 := R_cont (w := w)
  unfold hs
  have a : Continuous fun p : A w × A w => R p.1 := h1.comp continuous_fst
  have b : Continuous fun p : A w × A w => R p.2 := h1.comp continuous_snd
  have c : Continuous fun p : A w × A w => p.1 * p.2 + R p.1 * p.2 + p.1 * R p.2 - R p.1 * R p.2 :=
    ((continuous_fst.mul continuous_snd).add (a.mul continuous_snd)).add (continuous_fst.mul b) |>.sub (a.mul b)
  exact Continuous.const_smul c (1 / 2 : ℂ)

/-- Hằng số song tuyến tính trên toàn `ℓ¹_w`. -/
def BilB (w : ℤ → ℝ) [Fact (IsW w)] [Fact (∃ ρ, QuasiSym w ρ)] : Set ℝ :=
  {M | ∀ u v : A w, ‖hs u v‖ ≤ M * ‖u‖ * ‖v‖}

/-- `C_w` trên `ℓ¹_w` trùng với `C_w` trên dãy giá hữu hạn. -/
theorem bil_l1w : bilinBounds w = BilB w := by
  ext M
  constructor
  · intro h u v
    refine emb_dense.induction_on₂ (p := fun u v : A w => ‖hs u v‖ ≤ M * ‖u‖ * ‖v‖) ?_ (fun a b => ?_) u v
    · exact isClosed_le hs_cont2.norm
        ((continuous_const.mul continuous_fst.norm).mul continuous_snd.norm)
    · rw [← emb_hp, emb_norm, emb_norm, emb_norm]; exact h a b
  · intro h u v
    have := h (emb w u) (emb w v)
    rwa [← emb_hp, emb_norm, emb_norm, emb_norm] at this

/-- `u₁ ⋆ ⋯ ⋆ u_k` trên `ℓ¹_w`. -/
noncomputable def hsL : List (A w) → A w
  | [] => E 0
  | u :: us => hs u (hsL us)

theorem emb_hpL (us : List L₀) : emb w (hpL us) = hsL (us.map (emb w)) := by
  induction us with
  | nil => exact map_one _
  | cons u us ih => show emb w (hp u (hpL us)) = hs _ _; rw [emb_hp, ih]

theorem hsL_cont (k : ℕ) : Continuous fun f : Fin k → A w => hsL (List.ofFn f) := by
  induction k with
  | zero => simp only [List.ofFn_zero]; exact continuous_const
  | succ k ih =>
    have h1 : Continuous fun f : Fin (k + 1) → A w => fun i : Fin k => f i.succ :=
      continuous_pi fun i => continuous_apply (Fin.succ i)
    have h2 : Continuous fun f : Fin (k + 1) → A w => hsL (List.ofFn fun i : Fin k => f i.succ) := ih.comp h1
    have h3 : Continuous fun f : Fin (k + 1) → A w => (f 0, hsL (List.ofFn fun i : Fin k => f i.succ)) :=
      (continuous_apply 0).prodMk h2
    have h4 := hs_cont2.comp h3
    refine h4.congr fun f => ?_
    rw [List.ofFn_succ]; rfl

/-- Cận `‖u₁⋆⋯⋆u_k‖ ≤ M ∏‖u_i‖` chuyển từ dãy giá hữu hạn sang `ℓ¹_w` và ngược lại. -/
theorem multi (k : ℕ) (M : ℝ) :
    (∀ us : List L₀, us.length = k → wn w (hpL us) ≤ M * (us.map (wn w)).prod) ↔
      ∀ us : List (A w), us.length = k → ‖hsL us‖ ≤ M * (us.map norm).prod := by
  constructor
  · intro h us hus
    subst hus
    have key : ∀ f : Fin us.length → A w, ‖hsL (List.ofFn f)‖ ≤ M * ∏ i, ‖f i‖ := fun f => by
      have hd : DenseRange (Pi.map fun _ : Fin us.length => (emb w : L₀ → A w)) :=
        DenseRange.piMap fun _ => emb_dense
      refine hd.induction_on (p := fun f => ‖hsL (List.ofFn f)‖ ≤ M * ∏ i, ‖f i‖) f ?_ fun g => ?_
      · exact isClosed_le (hsL_cont _).norm
          (continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).norm))
      · have h1 := h (List.ofFn g) (List.length_ofFn)
        rw [← emb_norm, emb_hpL, List.map_ofFn, List.map_ofFn, List.prod_ofFn] at h1
        have h2 : ∏ i, ‖Pi.map (fun _ : Fin us.length => (emb w : L₀ → A w)) g i‖ = ∏ i, (wn w ∘ g) i :=
          Finset.prod_congr rfl fun i _ => emb_norm (w := w) (g i)
        rw [h2]; exact h1
    have := key us.get
    rw [List.ofFn_get] at this
    rw [← List.prod_ofFn] at this
    convert this using 3
    conv_lhs => rw [← List.ofFn_get us]
    rw [List.map_ofFn]; rfl
  · intro h us hus
    have := h (us.map (emb w)) (by simpa using hus)
    rw [← emb_hpL, emb_norm, List.map_map] at this
    convert this using 4
    funext u; exact (emb_norm u).symm

/-- `ν_k` trên `ℓ¹_w`. -/
theorem nu_l1w (k : ℕ) : nuB w k =
    {M | 0 ≤ M ∧ ∀ us : List (A w), us.length = k → ‖hsL us‖ ≤ M * (us.map norm).prod} := by
  ext M; exact and_congr_right fun _ => multi k M

/-- Các `K` có chuẩn `N` trên `ℓ¹_w` thỏa (norm). -/
def NormB (w : ℤ → ℝ) [Fact (IsW w)] [Fact (∃ ρ, QuasiSym w ρ)] : Set ℝ :=
  {K | ∃ N : A w → ℝ, (∀ u, ‖u‖ ≤ N u) ∧ (∀ u, N u ≤ K * ‖u‖) ∧ (∀ u v, N (hs u v) ≤ N u * N v) ∧
    (∀ u v, N (u + v) ≤ N u + N v) ∧ (∀ (c : ℂ) u, N (c • u) = ‖c‖ * N u) ∧ N (E 0) = 1}

noncomputable instance : Algebra ℂ (H w) := JH.algebra ℂ

/-- Đồng nhất tập nền của `H w` với `A w`. -/
def toA (u : H w) : A w := u
def toH (u : A w) : H w := u

theorem toH_mul (u v : A w) : toH u * toH v = toH (hs u v) := (H_ops (w := w) u v).1
theorem toH_add (u v : A w) : toH u + toH v = toH (u + v) := (H_ops (w := w) u v).2.1
theorem toH_one : (1 : H w) = toH (E 0) := (H_ops (w := w) (toH 0) (toH 0)).2.2
theorem toH_zero : (0 : H w) = toH 0 := map_zero (J (w := w)).symm
theorem toH_smul (c : ℂ) (u : A w) : c • toH u = toH (c • u) := by
  have h : J.symm (c • J u) = c • u := by rw [map_smul, LinearEquiv.symm_apply_apply]
  exact h

/-- Chuẩn `‖·‖_{1,w}` trên vành `(ℓ¹_w, ⋆)`. -/
noncomputable def nH (u : H w) : ℝ := ‖toA u‖

theorem nH_hyp : S2S3a.Normlem.NormHyp (nH (w := w)) where
  zero := by rw [toH_zero]; exact norm_zero
  one := by rw [toH_one]; exact (norm_E (w := w) 0).trans hw.out.zero
  nonneg u := norm_nonneg (toA u)
  pos u h := by
    refine norm_pos_iff.2 fun h1 => h ?_
    rw [toH_zero]; exact h1
  tri u v := by
    have := norm_add_le (toA u) (toA v)
    have e : u + v = toH (toA u + toA v) := toH_add (toA u) (toA v)
    rw [e]; exact this
  smul c u := by
    have e : c • u = toH (c • toA u) := toH_smul c (toA u)
    rw [e]; exact norm_smul c (toA u)

theorem H_prod (us : List (H w)) : us.prod = toH (hsL (us.map toA)) := by
  induction us with
  | nil => exact toH_one
  | cons u us ih => rw [List.prod_cons, ih]; exact toH_mul (toA u) (hsL (us.map toA))

/-- `K_w` trên `ℓ¹_w`, đúng định nghĩa (norm) của bài, trùng với `KBounds w`. -/
theorem K_l1w : KBounds w = NormB w := by
  ext K
  have hnt : Nontrivial (H w) := inferInstanceAs (Nontrivial (A w))
  have h1 : S2S3a.Normlem.NuBound (nH (w := w)) K ↔
      ∀ us : List (A w), ‖hsL us‖ ≤ K ^ us.length * (us.map norm).prod := by
    have e : ∀ us : List (H w), nH us.prod = ‖hsL (us.map toA)‖ := fun us => by rw [H_prod]; rfl
    constructor
    · intro h us
      have := h (us.map toH)
      rw [e, List.map_map, List.map_map, List.length_map] at this
      have e2 : (toA ∘ toH : A w → A w) = id := rfl
      have e3 : (nH ∘ toH : A w → ℝ) = norm := rfl
      rwa [e2, e3, List.map_id] at this
    · intro h us
      have := h (us.map toA)
      rw [← e, List.map_map, List.length_map] at this
      exact this
  have h2 : K ∈ KBounds w ↔ S2S3a.Normlem.NuBound (nH (w := w)) K := by
    rw [h1]
    constructor
    · rintro ⟨_, h⟩ us
      exact (multi us.length (K ^ us.length)).1 (fun vs hvs => by rw [← hvs]; exact h vs) us rfl
    · intro h
      refine ⟨zero_le_one.trans (S2S3a.Normlem.one_le_of_nu nH_hyp (h1.2 h)), fun us => ?_⟩
      exact (multi (w := w) us.length (K ^ us.length)).2 (fun vs hvs => by rw [← hvs]; exact h vs) us rfl
  rw [h2]
  constructor
  · intro h
    have hK : 0 < K := one_pos.trans_le (S2S3a.Normlem.one_le_of_nu nH_hyp h)
    obtain ⟨a, b⟩ := S2S3a.Normlem.adm_of_nu nH_hyp hK h
    refine ⟨fun u => S2S3a.Normlem.N nH K (toH u), fun u => a.ge (toH u), fun u => a.le (toH u),
      fun u v => ?_, fun u v => ?_, fun c u => ?_, ?_⟩
    · have := a.mul (toH u) (toH v); rwa [toH_mul] at this
    · have := a.tri (toH u) (toH v); rwa [toH_add] at this
    · have := a.smul c (toH u); rwa [toH_smul] at this
    · rwa [toH_one] at b
  · rintro ⟨N, a1, a2, a3, a4, a5, -⟩
    refine S2S3a.Normlem.nu_of_adm nH_hyp (N := fun u => N (toA u)) ⟨fun u => a1 (toA u), fun u => a2 (toA u),
      fun u v => ?_, fun u v => ?_, fun c u => ?_⟩
    · have e : u * v = toH (hs (toA u) (toA v)) := toH_mul (toA u) (toA v)
      rw [e]; exact a3 (toA u) (toA v)
    · have e : u + v = toH (toA u + toA v) := toH_add (toA u) (toA v)
      rw [e]; exact a4 (toA u) (toA v)
    · have e : c • u = toH (c • toA u) := toH_smul c (toA u)
      rw [e]; exact a5 c (toA u)

/-- Hằng số của toán tử `aI + bR`. -/
theorem op_l1w (a b : ℂ) : opBounds w (fun u => a • u + b • refl u) =
    {M | ∀ u : A w, ‖a • u + b • R u‖ ≤ M * ‖u‖} := by
  ext M
  have e : ∀ u : L₀, emb w (a • u + b • refl u) = a • emb w u + b • R (emb w u) := fun u => by
    rw [map_add, map_smul, map_smul, emb_refl]
  constructor
  · intro h u
    refine emb_dense.induction_on (p := fun u : A w => ‖a • u + b • R u‖ ≤ M * ‖u‖) u ?_ fun v => ?_
    · exact isClosed_le ((continuous_id.const_smul a).add (R_cont.const_smul b)).norm
        (continuous_const.mul continuous_norm)
    · rw [← e, emb_norm, emb_norm]; exact h v
  · intro h u
    have := h (emb w u)
    rwa [← e, emb_norm, emb_norm] at this

theorem quasi_bdd : BddAbove (rhoSet w) := by
  obtain ⟨ρ, h⟩ := hq.out
  refine ⟨ρ, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (div_le_iff₀ (hw.out.pos n)).2 (h n)

/-- [Bổ đề 3.1, Định lý 3.4, Mệnh đề 3.6 trên `ℓ¹_w`] `C_w`, `K_w` tồn tại (đều đạt được) và
`√C_w ≤ K_w ≤ max{√C_w, (2C_w−1)^{1/3}}`, `K_w < (32/27)^{1/6} √C_w`. -/
theorem odd_univ_l1w : ∃ C K, IsLeast (BilB w) C ∧ IsLeast (NormB w) K ∧ Real.sqrt C ≤ K ∧
    K ≤ max (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3)) ∧ K < (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C := by
  obtain ⟨C, K, h1, h2, h3, h4, -⟩ :=
    S2S3a.OddUniv.odd_univ_full hw.out.one_le hw.out.zero hw.out.submul (quasi_bdd (w := w))
  obtain ⟨C', K', k1, k2, k3⟩ :=
    S2S3a.OddUniv.strict_full hw.out.one_le hw.out.zero hw.out.submul (quasi_bdd (w := w))
  rw [h1.unique k1, h2.unique k2] at *
  rw [bil_l1w] at k1; rw [K_l1w] at k2
  exact ⟨C', K', k1, k2, h3, h4, k3⟩

end S4Ext

#print axioms S4Ext.bil_l1w
#print axioms S4Ext.nu_l1w
#print axioms S4Ext.K_l1w
#print axioms S4Ext.op_l1w
#print axioms S4Ext.odd_univ_l1w
