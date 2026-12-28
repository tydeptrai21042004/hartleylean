import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Basic.Real.Pointwise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bổ đề normlem (Mục 3)

Bối cảnh trừu tượng: `A` là một đại số giao hoán trên `ℂ` (với `A = (ℓ¹_w, ⋆)`, nhờ Bổ đề JL
phép `⋆` giao hoán, kết hợp, có đơn vị `e₀`), `nrm = ‖·‖_{1,w}` là một chuẩn với `nrm 1 = 1`.
Gọi `ν k` là chuẩn của ánh xạ `k`-tuyến tính `(u₁,…,u_k) ↦ u₁⋯u_k` (hằng số nhỏ nhất).
Ta chứng minh:
* mọi chuẩn `N` thỏa (norm) với hằng số `K` cho `ν_k ≤ K^k`;
* ngược lại, nếu `ν_k ≤ Λ^k` với mọi `k` thì có chuẩn `N` thỏa (norm) với `K = Λ`, `N(1) = 1`;
* do đó `K_w = sup_k ν_k^{1/k}` và giá trị này đạt được; `ν_k ≤ C_w^{k-1}`; `K_w ≥ √C_w`.
-/

namespace S2S3a.Normlem

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Giả thiết về chuẩn nền `nrm`. -/
structure NormHyp (nrm : A → ℝ) : Prop where
  zero : nrm 0 = 0
  one : nrm 1 = 1
  nonneg : ∀ a, 0 ≤ nrm a
  pos : ∀ a, a ≠ 0 → 0 < nrm a
  tri : ∀ a b, nrm (a + b) ≤ nrm a + nrm b
  smul : ∀ (c : ℂ) a, nrm (c • a) = ‖c‖ * nrm a

/-- `ν_k ≤ K^k` với mọi `k`, tức `nrm(a₁⋯a_k) ≤ K^k ∏ nrm aᵢ`. -/
def NuBound (nrm : A → ℝ) (K : ℝ) : Prop :=
  ∀ l : List A, nrm l.prod ≤ K ^ l.length * (l.map nrm).prod

/-- `N` là chuẩn thỏa (norm) với hằng số `K`. -/
structure Adm (nrm : A → ℝ) (K : ℝ) (N : A → ℝ) : Prop where
  ge : ∀ a, nrm a ≤ N a
  le : ∀ a, N a ≤ K * nrm a
  mul : ∀ a b, N (a * b) ≤ N a * N b
  tri : ∀ a b, N (a + b) ≤ N a + N b
  smul : ∀ (c : ℂ) a, N (c • a) = ‖c‖ * N a

/-- Tập các `K` có chuẩn tương đương dưới nhân; `K_w` là cận dưới đúng của tập này. -/
def Kset (nrm : A → ℝ) : Set ℝ := {K | ∃ N, Adm nrm K N}

variable {nrm : A → ℝ}

/-- Chiều thuận: mỗi chuẩn thỏa (norm) cho `ν_k ≤ K^k`. -/
theorem nu_of_adm (H : NormHyp nrm) {K : ℝ} {N : A → ℝ} (hN : Adm nrm K N) : NuBound nrm K := by
  have hN0 : ∀ a, 0 ≤ N a := fun a => (H.nonneg a).trans (hN.ge a)
  have key : ∀ l : List A, l ≠ [] → N l.prod ≤ K ^ l.length * (l.map nrm).prod := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a l ih =>
      intro _
      by_cases hl : l = []
      · subst hl; simpa using hN.le a
      · have := ih hl
        simp only [List.prod_cons, List.length_cons, List.map_cons]
        calc N (a * l.prod) ≤ N a * N l.prod := hN.mul _ _
          _ ≤ (K * nrm a) * (K ^ l.length * (l.map nrm).prod) :=
            mul_le_mul (hN.le a) this (hN0 _) (le_trans (hN0 a) (hN.le a))
          _ = K ^ (l.length + 1) * (nrm a * (l.map nrm).prod) := by ring
  intro l
  by_cases hl : l = []
  · subst hl; simp [H.one]
  · exact (hN.ge _).trans (key l hl)

/-! ### Chiều đảo: dựng chuẩn `N` (theo `N₀` và chuẩn toán tử nhân trái). -/

section Construction

variable (nrm) (Λ : ℝ)

noncomputable def T (a : A) (l : List {b : A // b ≠ 0}) : ℝ :=
  nrm (a * (l.map Subtype.val).prod) / (Λ ^ l.length * (l.map fun b => nrm b.1).prod)

noncomputable def N0 (a : A) : ℝ := ⨆ l : List {b : A // b ≠ 0}, T nrm Λ a l

noncomputable def N (a : A) : ℝ := ⨆ c : {c : A // c ≠ 0}, N0 nrm Λ (a * c.1) / N0 nrm Λ c.1

variable {nrm Λ}

variable (H : NormHyp nrm) (hΛ : 0 < Λ) (hν : NuBound nrm Λ)
include H hΛ hν

lemma den_pos (l : List {b : A // b ≠ 0}) :
    0 < Λ ^ l.length * (l.map fun b => nrm b.1).prod := by
  apply mul_pos (pow_pos hΛ _)
  apply List.prod_pos
  intro x hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
  exact H.pos b.1 b.2

lemma T_le (a : A) (l : List {b : A // b ≠ 0}) : T nrm Λ a l ≤ Λ * nrm a := by
  unfold T
  rw [div_le_iff₀ (den_pos H hΛ hν l)]
  have h := hν (a :: l.map Subtype.val)
  simp only [List.prod_cons, List.length_cons, List.length_map, List.map_cons,
    List.map_map] at h
  calc nrm (a * (l.map Subtype.val).prod)
      ≤ Λ ^ (l.length + 1) * (nrm a * (l.map (nrm ∘ Subtype.val)).prod) := h
    _ = Λ * nrm a * (Λ ^ l.length * (l.map fun b => nrm b.1).prod) := by
        rw [pow_succ]; simp only [Function.comp_def]; ring

lemma bdd (a : A) : BddAbove (Set.range (T nrm Λ a)) :=
  ⟨Λ * nrm a, by rintro _ ⟨l, rfl⟩; exact T_le H hΛ hν a l⟩

lemma N0_ge (a : A) : nrm a ≤ N0 nrm Λ a := by
  have h := le_ciSup (bdd H hΛ hν a) ([] : List {b : A // b ≠ 0})
  have e : T nrm Λ a [] = nrm a := by simp [T]
  rw [e] at h; exact h

lemma N0_le (a : A) : N0 nrm Λ a ≤ Λ * nrm a :=
  ciSup_le fun l => T_le H hΛ hν a l

lemma N0_nonneg (a : A) : 0 ≤ N0 nrm Λ a := (H.nonneg a).trans (N0_ge H hΛ hν a)

lemma N0_pos (a : A) (ha : a ≠ 0) : 0 < N0 nrm Λ a := (H.pos a ha).trans_le (N0_ge H hΛ hν a)

lemma N0_zero : N0 nrm Λ (0 : A) = 0 :=
  le_antisymm ((N0_le H hΛ hν 0).trans (by rw [H.zero, mul_zero])) (N0_nonneg H hΛ hν 0)

lemma N0_mul_le (a b : A) : N0 nrm Λ (a * b) ≤ Λ * nrm b * N0 nrm Λ a := by
  by_cases hb : b = 0
  · subst hb; rw [mul_zero, N0_zero H hΛ hν, H.zero]; simp
  · apply ciSup_le
    intro l
    have hd := den_pos H hΛ hν l
    have hb' := H.pos b hb
    have key : T nrm Λ (a * b) l = Λ * nrm b * T nrm Λ a (⟨b, hb⟩ :: l) := by
      unfold T
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [pow_succ, mul_assoc a b]
      have hΛ' := hΛ.ne'
      have hb'' := hb'.ne'
      have hd' := hd.ne'
      field_simp
      try ring
    rw [key]
    exact mul_le_mul_of_nonneg_left (le_ciSup (bdd H hΛ hν a) _)
      (mul_nonneg hΛ.le (H.nonneg b))

lemma N0_one : N0 nrm Λ (1 : A) = 1 := by
  apply le_antisymm
  · apply ciSup_le
    intro l
    unfold T
    rw [div_le_one (den_pos H hΛ hν l), one_mul]
    have h := hν (l.map Subtype.val)
    simp only [List.length_map, List.map_map] at h
    simpa [Function.comp_def] using h
  · have := N0_ge H hΛ hν (1 : A); rwa [H.one] at this

lemma N0_tri (a b : A) : N0 nrm Λ (a + b) ≤ N0 nrm Λ a + N0 nrm Λ b := by
  apply ciSup_le
  intro l
  have hd := den_pos H hΛ hν l
  have h1 : T nrm Λ a l ≤ N0 nrm Λ a := le_ciSup (bdd H hΛ hν a) l
  have h2 : T nrm Λ b l ≤ N0 nrm Λ b := le_ciSup (bdd H hΛ hν b) l
  have : T nrm Λ (a + b) l ≤ T nrm Λ a l + T nrm Λ b l := by
    unfold T
    rw [← add_div, add_mul]
    exact div_le_div_of_nonneg_right (H.tri _ _) hd.le
  linarith

lemma T_smul (c : ℂ) (a : A) (l : List {b : A // b ≠ 0}) :
    T nrm Λ (c • a) l = ‖c‖ * T nrm Λ a l := by
  unfold T; rw [smul_mul_assoc, H.smul, mul_div_assoc]

lemma N0_smul (c : ℂ) (a : A) : N0 nrm Λ (c • a) = ‖c‖ * N0 nrm Λ a := by
  unfold N0
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  exact congrArg _ (funext fun l => T_smul H hΛ hν c a l)

lemma ratio_le (a : A) (c : {c : A // c ≠ 0}) :
    N0 nrm Λ (a * c.1) / N0 nrm Λ c.1 ≤ Λ * nrm a := by
  rw [div_le_iff₀ (N0_pos H hΛ hν c.1 c.2), mul_comm a]
  exact N0_mul_le H hΛ hν c.1 a

lemma bddN (a : A) :
    BddAbove (Set.range fun c : {c : A // c ≠ 0} => N0 nrm Λ (a * c.1) / N0 nrm Λ c.1) :=
  ⟨Λ * nrm a, by rintro _ ⟨c, rfl⟩; exact ratio_le H hΛ hν a c⟩

variable [Nontrivial A]

omit H hΛ hν in
lemma nonempty_nz : Nonempty {c : A // c ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩

theorem N_le (a : A) : N nrm Λ a ≤ Λ * nrm a :=
  haveI := nonempty_nz (A := A)
  ciSup_le fun c => ratio_le H hΛ hν a c

theorem N_ge (a : A) : nrm a ≤ N nrm Λ a := by
  have h := le_ciSup (bddN H hΛ hν a) ⟨1, one_ne_zero⟩
  simp only [mul_one, N0_one H hΛ hν, div_one] at h
  exact (N0_ge H hΛ hν a).trans h

lemma N_nonneg (a : A) : 0 ≤ N nrm Λ a := (H.nonneg a).trans (N_ge H hΛ hν a)

theorem N_one : N nrm Λ (1 : A) = 1 := by
  haveI := nonempty_nz (A := A)
  apply le_antisymm
  · apply ciSup_le; intro c
    rw [one_mul, div_self (N0_pos H hΛ hν c.1 c.2).ne']
  · have := N_ge H hΛ hν (1 : A); rwa [H.one] at this

theorem N_mul_le (a b : A) : N nrm Λ (a * b) ≤ N nrm Λ a * N nrm Λ b := by
  haveI := nonempty_nz (A := A)
  apply ciSup_le
  intro c
  have hc := N0_pos H hΛ hν c.1 c.2
  by_cases hbc : b * c.1 = 0
  · rw [mul_assoc, hbc, mul_zero, N0_zero H hΛ hν, zero_div]
    exact mul_nonneg (N_nonneg H hΛ hν a) (N_nonneg H hΛ hν b)
  · have hbc' := N0_pos H hΛ hν _ hbc
    have e : N0 nrm Λ (a * b * c.1) / N0 nrm Λ c.1 =
        (N0 nrm Λ (a * (b * c.1)) / N0 nrm Λ (b * c.1)) *
          (N0 nrm Λ (b * c.1) / N0 nrm Λ c.1) := by
      rw [mul_assoc]; field_simp
    rw [e]
    exact mul_le_mul (le_ciSup (bddN H hΛ hν a) ⟨b * c.1, hbc⟩) (le_ciSup (bddN H hΛ hν b) c)
      (div_nonneg (N0_nonneg H hΛ hν _) hc.le) (N_nonneg H hΛ hν a)

theorem N_tri (a b : A) : N nrm Λ (a + b) ≤ N nrm Λ a + N nrm Λ b := by
  haveI := nonempty_nz (A := A)
  apply ciSup_le
  intro c
  have hc := N0_pos H hΛ hν c.1 c.2
  have h1 : N0 nrm Λ (a * c.1) / N0 nrm Λ c.1 ≤ N nrm Λ a := le_ciSup (bddN H hΛ hν a) c
  have h2 : N0 nrm Λ (b * c.1) / N0 nrm Λ c.1 ≤ N nrm Λ b := le_ciSup (bddN H hΛ hν b) c
  have : N0 nrm Λ ((a + b) * c.1) / N0 nrm Λ c.1 ≤
      N0 nrm Λ (a * c.1) / N0 nrm Λ c.1 + N0 nrm Λ (b * c.1) / N0 nrm Λ c.1 := by
    rw [← add_div, add_mul]
    exact div_le_div_of_nonneg_right (N0_tri H hΛ hν _ _) hc.le
  linarith

theorem N_smul (c : ℂ) (a : A) : N nrm Λ (c • a) = ‖c‖ * N nrm Λ a := by
  unfold N
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  refine congrArg _ (funext fun x => ?_)
  rw [smul_mul_assoc, N0_smul H hΛ hν, mul_div_assoc]

/-- Chiều đảo: `ν_k ≤ Λ^k ∀k` cho một chuẩn `N` thỏa (norm) với `K = Λ` và `N(1) = 1`. -/
theorem adm_of_nu : Adm nrm Λ (N nrm Λ) ∧ N nrm Λ 1 = 1 :=
  ⟨⟨N_ge H hΛ hν, N_le H hΛ hν, N_mul_le H hΛ hν, N_tri H hΛ hν, N_smul H hΛ hν⟩, N_one H hΛ hν⟩

end Construction

/-! ### Kết luận của Bổ đề normlem -/

theorem one_le_of_nu (H : NormHyp nrm) {K : ℝ} (h : NuBound nrm K) : 1 ≤ K := by
  have := h [1]; simpa [H.one] using this

/-- `Kset = {K | ν_k ≤ K^k ∀ k}`. -/
theorem mem_Kset_iff [Nontrivial A] (H : NormHyp nrm) (K : ℝ) :
    K ∈ Kset nrm ↔ NuBound nrm K := by
  constructor
  · rintro ⟨N, hN⟩; exact nu_of_adm H hN
  · intro h
    have hK : 0 < K := lt_of_lt_of_le one_pos (one_le_of_nu H h)
    exact ⟨_, (adm_of_nu H hK h).1⟩

/-- [Bổ đề normlem] Giả sử `ν k` là chuẩn của tích `k` thừa số (hằng số nhỏ nhất) và
`Λ = sup_{k ≥ 1} ν_k^{1/k}`. Khi đó `K_w = Λ` (tức `Λ` là phần tử nhỏ nhất của `Kset`), và có
chuẩn `N` thỏa (norm) với `K = K_w`, `N(e₀) = 1`. -/
theorem normlem [Nontrivial A] (H : NormHyp nrm) (ν : ℕ → ℝ)
    (hν : ∀ k, IsLeast {M | ∀ l : List A, l.length = k → nrm l.prod ≤ M * (l.map nrm).prod}
      (ν k))
    {Λ : ℝ} (hΛ : IsLUB (Set.range fun k : ℕ => ν (k + 1) ^ (1 / ((k : ℝ) + 1))) Λ) :
    IsLeast (Kset nrm) Λ ∧ ∃ N : A → ℝ, Adm nrm Λ N ∧ N 1 = 1 := by
  -- `ν_k ≥ 1`
  have hν1 : ∀ k, 1 ≤ ν k := by
    intro k
    have h := (hν k).1 (List.replicate k 1) (by simp)
    simpa [H.one] using h
  -- `NuBound K ↔ ∀ k, ν_k ≤ K^k`
  have iff1 : ∀ K, NuBound nrm K ↔ ∀ k, ν k ≤ K ^ k := by
    intro K
    constructor
    · intro h k
      apply (hν k).2
      intro l hl
      rw [← hl]; exact h l
    · intro h l
      have h1 := (hν l.length).1 l rfl
      have hP : 0 ≤ (l.map nrm).prod :=
        List.prod_nonneg (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact H.nonneg y)
      exact h1.trans (mul_le_mul_of_nonneg_right (h l.length) hP)
  have hΛ1 : 1 ≤ Λ := by
    have := hΛ.1 ⟨0, rfl⟩
    simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one] at this
    exact (hν1 1).trans this
  -- `∀ k, ν_k ≤ K^k ↔ Λ ≤ K` (với `K ≥ 0`)
  have iff2 : ∀ K, 0 ≤ K → ((∀ k, ν k ≤ K ^ k) ↔ Λ ≤ K) := by
    intro K hK
    have step : ∀ k : ℕ, (ν (k + 1) ≤ K ^ (k + 1) ↔ ν (k + 1) ^ (1 / ((k : ℝ) + 1)) ≤ K) := by
      intro k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [one_div, Real.rpow_inv_le_iff_of_pos (by linarith [hν1 (k + 1)]) hK hk]
      norm_cast
    constructor
    · intro h
      apply hΛ.2
      rintro _ ⟨k, rfl⟩
      exact (step k).1 (h (k + 1))
    · intro h k
      cases k with
      | zero =>
        simp only [pow_zero]
        refine (hν 0).2 ?_
        show ∀ l : List A, l.length = 0 → nrm l.prod ≤ 1 * (l.map nrm).prod
        intro l hl
        rw [List.length_eq_zero_iff] at hl; subst hl; simp [H.one]
      | succ k => exact (step k).2 ((hΛ.1 ⟨k, rfl⟩).trans h)
  have hmem : Λ ∈ Kset nrm := by
    rw [mem_Kset_iff H, iff1]; exact (iff2 Λ (by linarith)).2 le_rfl
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · intro K hK
    rw [mem_Kset_iff H, iff1] at hK
    have hK1 : 1 ≤ K := (hν1 1).trans (by simpa using hK 1)
    exact (iff2 K (by linarith)).1 hK
  · rw [mem_Kset_iff H] at hmem
    exact ⟨_, adm_of_nu H (by linarith) hmem⟩

/-- [Bổ đề normlem] `ν_k ≤ C^{k-1}` với `C` là hằng số song tuyến tính (`ν_2 ≤ C`). -/
theorem nu_le_pow (H : NormHyp nrm) {C : ℝ} (hC : ∀ a b, nrm (a * b) ≤ C * nrm a * nrm b) :
    ∀ l : List A, l ≠ [] → nrm l.prod ≤ C ^ (l.length - 1) * (l.map nrm).prod := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _
    by_cases hl : l = []
    · subst hl; simp
    · have h1 := ih hl
      have hlen : l.length ≠ 0 := by simpa using hl
      have hC0 : 0 ≤ C := by
        have := hC 1 1; simp [H.one] at this; linarith
      simp only [List.prod_cons, List.length_cons, List.map_cons, Nat.add_sub_cancel]
      calc nrm (a * l.prod) ≤ C * nrm a * nrm l.prod := hC _ _
        _ ≤ C * nrm a * (C ^ (l.length - 1) * (l.map nrm).prod) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hC0 (H.nonneg a))
        _ = C ^ (l.length - 1 + 1) * (nrm a * (l.map nrm).prod) := by ring
        _ = C ^ l.length * (nrm a * (l.map nrm).prod) := by
          rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hlen)]

/-- [Bổ đề normlem] `K_w ≥ √C_w`: mọi `K ∈ Kset` thỏa `ν₂ ≤ K²`, tức
`nrm(ab) ≤ K² nrm a nrm b`. -/
theorem sq_ge_C [Nontrivial A] (H : NormHyp nrm) {K : ℝ} (hK : K ∈ Kset nrm) (a b : A) :
    nrm (a * b) ≤ K ^ 2 * nrm a * nrm b := by
  rw [mem_Kset_iff H] at hK
  have := hK [a, b]
  simpa [mul_assoc] using this

end S2S3a.Normlem

#print axioms S2S3a.Normlem.nu_of_adm
#print axioms S2S3a.Normlem.adm_of_nu
#print axioms S2S3a.Normlem.mem_Kset_iff
#print axioms S2S3a.Normlem.normlem
#print axioms S2S3a.Normlem.nu_le_pow
#print axioms S2S3a.Normlem.sq_ge_C
