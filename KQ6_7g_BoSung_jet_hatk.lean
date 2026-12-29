import KQ6_7_DinhLy_jet_hat
import KQ6_7f_BoTro_Bspline

/-!
# (jet:hatk) với mọi `κ > s`

`h = 1/(2n)`, `r = max(κ − 1, m + 1)`, `m < s < m + 1`, `Lk s κ n Y = L_n^κ(Y)`: chi phí nhỏ nhất của
`Y = Σ c_i A_κ(λ_i)`, `λ_i > 0`, `A_κ(λ) = (K_λ(x_j))_{j=1}^n`.

`AS.jet_hatk`: tồn tại các hệ số `α_i` (chỉ phụ thuộc `s, κ`; khác 0 chỉ khi `m < i < κ`, `i ≡ κ (mod 2)`) và `C`
sao cho với `q(x) = x^κ/κ! + Σ α_i h^{κ−i} x^i` và mọi `n` với `rh < 1`:

`L(p(X)) ≤ β_{s,κ} ≤ (1−rh)^{s−κ} L(q(X)) ≤ (1−rh)^{s−κ} (L(p(X)) + C h²)`.
-/

namespace AS

open Real Finset

/-! ### Chi phí biểu diễn -/

def Rk (s : ℝ) (κ n : ℕ) (Y : Fin n → ℝ) : Set ℝ :=
  {t | ∃ (r : ℕ) (c l : Fin r → ℝ), (∀ i, 0 < l i) ∧ (∀ j, Y j = ∑ i, c i * Kf s κ (l i) (xn n j)) ∧ t = ∑ i, |c i|}

/-- `L_n^κ(Y)`. -/
noncomputable def Lk (s : ℝ) (κ n : ℕ) (Y : Fin n → ℝ) : ℝ := sInf (Rk s κ n Y)

theorem Rk.of {s : ℝ} {κ n : ℕ} {Y : Fin n → ℝ} {ι : Type} [Fintype ι] (c l : ι → ℝ) (h1 : ∀ i, 0 < l i)
    (h2 : ∀ j, Y j = ∑ i, c i * Kf s κ (l i) (xn n j)) : ∑ i, |c i| ∈ Rk s κ n Y := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, c ∘ e, l ∘ e, fun i => h1 _, fun j => (h2 j).trans (e.sum_comp fun i => c i * Kf s κ (l i) (xn n j)).symm,
    (e.sum_comp fun i => |c i|).symm⟩

theorem Rk.bdd (s : ℝ) (κ n : ℕ) (Y : Fin n → ℝ) : BddBelow (Rk s κ n Y) :=
  ⟨0, by rintro _ ⟨r, c, l, -, -, rfl⟩; exact Finset.sum_nonneg fun _ _ => abs_nonneg _⟩

theorem Lk_nonneg (s : ℝ) (κ n : ℕ) (Y : Fin n → ℝ) : 0 ≤ Lk s κ n Y :=
  Real.sInf_nonneg (by rintro _ ⟨r, c, l, -, -, rfl⟩; exact Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem Rk.zero (s : ℝ) (κ n : ℕ) : 0 ∈ Rk s κ n 0 :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun j => by simp, by simp⟩

theorem Rk.add {s : ℝ} {κ n : ℕ} {Y Z : Fin n → ℝ} {t u : ℝ} (ht : t ∈ Rk s κ n Y) (hu : u ∈ Rk s κ n Z) :
    t + u ∈ Rk s κ n (Y + Z) := by
  obtain ⟨r, c, l, h1, h2, rfl⟩ := ht
  obtain ⟨r', c', l', h1', h2', rfl⟩ := hu
  have := Rk.of (s := s) (κ := κ) (n := n) (Y := Y + Z) (ι := Fin r ⊕ Fin r') (Sum.elim c c') (Sum.elim l l')
    (by rintro (i | i); exacts [h1 i, h1' i]) fun j => by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]; rw [h2, h2']
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using this

theorem Rk.smul {s : ℝ} {κ n : ℕ} {Y : Fin n → ℝ} {t : ℝ} (a : ℝ) (ht : t ∈ Rk s κ n Y) :
    |a| * t ∈ Rk s κ n (a • Y) := by
  obtain ⟨r, c, l, h1, h2, rfl⟩ := ht
  refine ⟨r, fun i => a * c i, l, h1, fun j => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (abs_mul _ _).symm

theorem Rk.sum {s : ℝ} {κ n : ℕ} {ι : Type*} (T : Finset ι) {Y : ι → Fin n → ℝ} {t : ι → ℝ}
    (h : ∀ i ∈ T, t i ∈ Rk s κ n (Y i)) : ∑ i ∈ T, t i ∈ Rk s κ n (∑ i ∈ T, Y i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Rk.zero s κ n
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Rk.add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### Các `A_κ(λ)` sinh ra `ℝⁿ` -/

/-- Sai phân đối xứng. -/
noncomputable def Dop {V : Type*} [AddCommGroup V] (δ : ℝ) (f : ℝ → V) (l : ℝ) : V := f (l + δ / 2) - f (l - δ / 2)

theorem Dop_poly {k N : ℕ} (δ : ℝ) (h : k ≤ N) {f : ℝ → ℝ} (hf : f ∈ Hat.PL k) : (Dop δ)^[N] f = 0 := by
  induction N generalizing k f with
  | zero =>
    obtain ⟨c, hc⟩ := Hat.PL.coef hf
    obtain rfl : k = 0 := by omega
    funext u; rw [Function.iterate_zero, id, hc]; simp
  | succ N ih =>
    rw [Function.iterate_succ_apply]
    rcases k with _ | k
    · refine ih (k := 0) (by omega) ?_
      obtain ⟨c, hc⟩ := Hat.PL.coef hf
      have : Dop δ f = 0 := by funext u; show f _ - f _ = 0; rw [hc, hc]; simp
      rw [this]; exact Submodule.zero_mem _
    · refine ih (k := k) (by omega) ?_
      have h1 := Hat.PL.tr (-(δ / 2)) (Hat.PL.diff δ hf)
      convert h1 using 1
      funext u
      show f (u + δ / 2) - f (u - δ / 2) = f (u + -(δ / 2) + δ) - f (u + -(δ / 2))
      congr 2 <;> ring

theorem Pk_diff (κ : ℕ) (u v : ℝ) : Pk κ (u + v) - Pk κ (u - v) = 2 * sin v * Pk κ (u + π / 2) := by
  unfold Pk
  split_ifs
  · rw [cos_add, cos_sub, cos_add_pi_div_two]; ring
  · rw [sin_add, sin_sub, sin_add_pi_div_two]; ring

theorem Dop_Pk (κ N : ℕ) (δ x : ℝ) : (Dop δ)^[N] (fun l => Pk κ (l * x)) =
    fun l => (2 * sin (δ * x / 2)) ^ N * Pk κ (l * x + N * (π / 2)) := by
  induction N with
  | zero => funext l; simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih]
    funext l
    show _ * Pk κ ((l + δ / 2) * x + N * (π / 2)) - _ * Pk κ ((l - δ / 2) * x + N * (π / 2)) = _
    have := Pk_diff κ (l * x + N * (π / 2)) (δ * x / 2)
    rw [← mul_sub, show (l + δ / 2) * x + N * (π / 2) = l * x + N * (π / 2) + δ * x / 2 by ring,
      show (l - δ / 2) * x + N * (π / 2) = l * x + N * (π / 2) - δ * x / 2 by ring, this]
    push_cast
    rw [show l * x + ((N:ℝ) + 1) * (π / 2) = l * x + N * (π / 2) + π / 2 by ring]; ring

theorem Pk_shift (κ N : ℕ) (h : (κ + N) % 2 = 1) : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ u, Pk κ (u + N * (π / 2)) = ε * sin u := by
  by_cases hκ : Even κ
  · obtain ⟨k, rfl⟩ : ∃ k, N = 2 * k + 1 := ⟨N / 2, by have := Nat.even_iff.1 hκ; omega⟩
    refine ⟨-(-1) ^ k, neg_ne_zero.2 (pow_ne_zero _ (by norm_num)), fun u => ?_⟩
    unfold Pk; rw [ite_eq_left hκ]
    rw [show u + ((2 * k + 1 : ℕ) : ℝ) * (π / 2) = u + π / 2 + k * π by push_cast; ring, cos_add_nat_mul_pi,
      cos_add_pi_div_two]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, N = 2 * k := ⟨N / 2, by have := Nat.not_even_iff.1 hκ; omega⟩
    refine ⟨(-1) ^ k, pow_ne_zero _ (by norm_num), fun u => ?_⟩
    unfold Pk; rw [ite_eq_right hκ]
    rw [show u + ((2 * k : ℕ) : ℝ) * (π / 2) = u + k * π by push_cast; ring, sin_add_nat_mul_pi]

/-- Các `A_κ(λ)`, `λ > 0`, sinh ra `ℝⁿ`. -/
theorem span_top (s : ℝ) (κ : ℕ) {n : ℕ} (h : 1 ≤ n) :
    Submodule.span ℝ {A | ∃ l : ℝ, 0 < l ∧ A = fun j : Fin n => Kf s κ l (xn n j)} = ⊤ := by
  set W := Submodule.span ℝ {A | ∃ l : ℝ, 0 < l ∧ A = fun j : Fin n => Kf s κ l (xn n j)}
  set ν := ⌈s⌉₊
  obtain ⟨N, hN, hpar⟩ : ∃ N, ν ≤ N ∧ (κ + N) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (κ + ν) with h1 | h1
    · exact ⟨ν + 1, by omega, by omega⟩
    · exact ⟨ν, le_rfl, h1⟩
  obtain ⟨ε, hε, hP⟩ := Pk_shift κ N hpar
  set T : Fin n → ℝ → ℝ := fun j l => ∑ i ∈ Finset.range ν, iteratedDeriv i (Pk κ) 0 * (l * xn n j) ^ i / (i.factorial : ℝ)
  set g : ℝ → Fin n → ℝ := fun l j => Pk κ (l * xn n j) - T j l with hg
  have hgW : ∀ l, 0 < l → g l ∈ W := fun l hl => by
    have h1 : g l = l ^ s • fun j : Fin n => Kf s κ l (xn n j) := by
      funext j
      have : l ^ s * l ^ (-s) = 1 := by rw [← rpow_add hl, add_neg_cancel, rpow_zero]
      show Pk κ (l * xn n j) - T j l = l ^ s * (l ^ (-s) * (Pk κ (l * xn n j) - T j l))
      rw [← mul_assoc, this, one_mul]
    rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  set δ : ℝ := 1 / (N + 1)
  have hN0 : (0:ℝ) < N + 1 := by positivity
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [div_le_one hN0]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hDW : ∀ M : ℕ, ∀ l, M * (δ / 2) < l → (Dop δ)^[M] g l ∈ W := fun M => by
    induction M with
    | zero => intro l hl; exact hgW l (by simpa using hl)
    | succ M ih =>
      intro l hl
      push_cast at hl
      rw [Function.iterate_succ_apply']
      exact Submodule.sub_mem _ (ih _ (by linarith)) (ih _ (by linarith))
  have hcoord : ∀ M : ℕ, ∀ l j, (Dop δ)^[M] g l j = (Dop δ)^[M] (fun l => g l j) l := fun M => by
    induction M with
    | zero => intro l j; rfl
    | succ M ih =>
      intro l j
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      show (Dop δ)^[M] g _ j - (Dop δ)^[M] g _ j = _
      rw [ih, ih]; rfl
  have hsub : ∀ M : ℕ, ∀ a b : ℝ → ℝ, (Dop δ)^[M] (a - b) = (Dop δ)^[M] a - (Dop δ)^[M] b := fun M => by
    induction M with
    | zero => intro a b; rfl
    | succ M ih =>
      intro a b
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      congr 1; funext l; show a _ - b _ - (a _ - b _) = a _ - a _ - (b _ - b _); ring
  have hTPL : ∀ j, T j ∈ Hat.PL ν := fun j => by
    have : T j = ∑ i ∈ Finset.range ν, (iteratedDeriv i (Pk κ) 0 * xn n j ^ i / (i.factorial : ℝ)) •
        fun u : ℝ => u ^ i := by
      funext l
      simp only [T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Hat.PL.pow (Finset.mem_range.1 hi))
  have hval : ∀ l j, (Dop δ)^[N] g l j = (2 * sin (δ * xn n j / 2)) ^ N * (ε * sin (l * xn n j)) := fun l j => by
    rw [hcoord, show (fun l => g l j) = (fun l => Pk κ (l * xn n j)) - T j from rfl, hsub, Dop_Pk,
      Dop_poly δ hN (hTPL j), sub_zero, hP]
  rw [eq_top_iff]
  intro e _
  have hx0 : ∀ j : Fin n, 0 < xn n j := fun j => by have := hn_pos h; unfold xn; positivity
  have hsin : ∀ j : Fin n, sin (δ * xn n j / 2) ≠ 0 := fun j => by
    have h1 := hx0 j; have h2 := (xn_bd h j).2
    refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    have : δ * xn n j ≤ 1 * (1 / 2) := mul_le_mul hδ1 h2 h1.le zero_le_one
    linarith [pi_gt_three]
  set e' : Fin n → ℝ := fun j => e j / ((2 * sin (δ * xn n j / 2)) ^ N * ε) with he'
  obtain ⟨c, _, hc⟩ := dst (s := 0) le_rfl h e' (E := ∑ j, |e' j|) fun j =>
    Finset.single_le_sum (f := fun j => |e' j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hzt : ∀ l : Fin n, N * (δ / 2) < zt n l := fun l => by
    have h1 : N * (δ / 2) ≤ 1 / 2 := by
      have : (N:ℝ) * δ ≤ 1 := by
        rw [show (N:ℝ) * δ = N / (N + 1) by simp only [δ]; ring, div_le_one hN0]; linarith
      linarith
    have h2 : 1 ≤ zt n l := by
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h
      have h4 := hn_n h
      have h5 := hn_pos h
      unfold zt
      rw [le_div_iff₀ (by positivity)]
      have h3 : ((n:ℝ) + 1) * hn n ≤ 1 := by nlinarith [hn_le h]
      have h6 : (0:ℝ) ≤ (l:ℕ) := Nat.cast_nonneg _
      nlinarith [pi_gt_three]
    linarith
  have hfin : e = ∑ l, c l • (Dop δ)^[N] g (zt n l) := by
    funext j
    rw [Finset.sum_apply]
    have h1 : ∀ l, (c l • (Dop δ)^[N] g (zt n l)) j =
        (2 * sin (δ * xn n j / 2)) ^ N * ε * (c l * Av 0 n (zt n l) j) := fun l => by
      rw [Pi.smul_apply, smul_eq_mul, hval]; unfold Av; rw [neg_zero, rpow_zero]; ring
    simp only [h1]
    rw [← Finset.mul_sum, ← hc]
    have := mul_ne_zero (pow_ne_zero N (mul_ne_zero two_ne_zero (hsin j))) hε
    exact (mul_div_cancel₀ (e j) this).symm
  rw [hfin]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hDW N _ (hzt l))

theorem Rk.ne (s : ℝ) (κ : ℕ) {n : ℕ} (h : 1 ≤ n) (Y : Fin n → ℝ) : (Rk s κ n Y).Nonempty := by
  have hY : Y ∈ Submodule.span ℝ {A | ∃ l : ℝ, 0 < l ∧ A = fun j : Fin n => Kf s κ l (xn n j)} := by
    rw [span_top s κ h]; trivial
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hY
  choose l hl hg using fun i => (g i).2
  refine ⟨_, r, f, l, hl, fun j => ?_, rfl⟩
  rw [← hfg, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, hg]

theorem Rk.small (s : ℝ) (κ : ℕ) {n : ℕ} (h : 1 ≤ n) : ∃ K, 0 ≤ K ∧ ∀ (Y : Fin n → ℝ) (E : ℝ), 0 ≤ E →
    (∀ j, |Y j| ≤ E) → ∃ t ∈ Rk s κ n Y, t ≤ K * E := by
  choose t ht using fun j : Fin n => Rk.ne s κ h (Pi.single j 1)
  have ht0 : ∀ j, 0 ≤ t j := fun j => by
    obtain ⟨r, c, l, -, -, e⟩ := ht j; rw [e]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ j, t j, Finset.sum_nonneg fun j _ => ht0 j, fun Y E hE hY => ⟨∑ j, |Y j| * t j, ?_, ?_⟩⟩
  · have := Rk.sum (s := s) (κ := κ) (n := n) Finset.univ fun j _ => Rk.smul (Y j) (ht j)
    convert this using 2
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hY j) (ht0 j)

theorem Lk_add {s : ℝ} {κ n : ℕ} (h : 1 ≤ n) (Y Z : Fin n → ℝ) : Lk s κ n (Y + Z) ≤ Lk s κ n Y + Lk s κ n Z := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt (Rk.ne s κ h Y) (lt_add_of_pos_right (Lk s κ n Y) (half_pos hη))
  obtain ⟨u, hu, h2⟩ := exists_lt_of_csInf_lt (Rk.ne s κ h Z) (lt_add_of_pos_right (Lk s κ n Z) (half_pos hη))
  have := csInf_le (Rk.bdd s κ n _) (Rk.add ht hu)
  exact this.trans (by linarith)

theorem Lk_smul_le {s : ℝ} {κ n : ℕ} (h : 1 ≤ n) (a : ℝ) (Y : Fin n → ℝ) : Lk s κ n (a • Y) ≤ |a| * Lk s κ n Y := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, abs_zero, zero_mul]; exact csInf_le (Rk.bdd s κ n _) (Rk.zero s κ n)
  rw [← div_le_iff₀' (abs_pos.2 ha)]
  refine le_csInf (Rk.ne s κ h Y) fun t ht => ?_
  rw [div_le_iff₀' (abs_pos.2 ha)]
  exact csInf_le (Rk.bdd s κ n _) (Rk.smul a ht)

theorem Lk_sum {s : ℝ} {κ n : ℕ} (h : 1 ≤ n) (T : Finset ℕ) (w : ℕ → ℝ) (Z : ℕ → Fin n → ℝ) :
    Lk s κ n (∑ i ∈ T, w i • Z i) ≤ ∑ i ∈ T, |w i| * Lk s κ n (Z i) := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact csInf_le (Rk.bdd s κ n _) (Rk.zero s κ n)
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Lk_add h _ _).trans (add_le_add (Lk_smul_le h _ _) ih)

/-! ### Cận dưới -/

theorem Lk_le_of_InB {s r : ℝ} {κ n : ℕ} (h : 1 ≤ n) {V : ℝ → ℂ} {Y : Fin n → ℝ} (hV : InB s κ r V)
    (hY : ∀ j, V (xn n j) = (Y j : ℂ)) : Lk s κ n Y ≤ r := by
  obtain ⟨K, hK, hsmall⟩ := Rk.small s κ h
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  obtain ⟨N, a, l, k1, k2, k3⟩ := hV (τ / (K + 1)) (by positivity)
  set Z : Fin n → ℝ := fun i => ∑ j, (a j).re * Kf s κ (l j) (xn n i)
  have hZ : ∑ j, |(a j).re| ∈ Rk s κ n Z := Rk.of _ l k1 fun i => rfl
  obtain ⟨t, ht, ht1⟩ := hsmall (Y - Z) (τ / (K + 1)) (by positivity) fun i => by
    have hx := xn_bd h i
    have h1 := (Complex.abs_re_le_norm _).trans (k3 (xn n i) (by rw [abs_of_nonneg hx.1]; exact hx.2))
    have e : (∑ j, a j * (Kf s κ (l j) (xn n i) : ℂ) - V (xn n i)).re = Z i - Y i := by
      rw [hY, Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
      simp only [Complex.re_mul_ofReal]; rfl
    rwa [e, abs_sub_comm] at h1
  have hmem := Rk.add hZ ht
  rw [add_sub_cancel] at hmem
  refine (csInf_le (Rk.bdd s κ n _) hmem).trans (add_le_add
    ((Finset.sum_le_sum fun j _ => Complex.abs_re_le_norm _).trans k2) (ht1.trans ?_))
  calc K * (τ / (K + 1)) ≤ (K + 1) * (τ / (K + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = τ := by field_simp

theorem Kf_congr {κ i : ℕ} (h : i % 2 = κ % 2) (s : ℝ) : Kf s i = Kf s κ := by
  have : Pk i = Pk κ := by
    funext u; unfold Pk
    have : Even i ↔ Even κ := by rw [Nat.even_iff, Nat.even_iff, h]
    simp only [this]
  unfold Kf; rw [this]

section
variable {s : ℝ} [hs : Fact (0 ≤ s)]

theorem Lk_pow_le {κ i n : ℕ} (hν : 0 < ⌈s⌉₊) (h : 1 ≤ n) (hi : i % 2 = κ % 2) (hsi : s < i) :
    Lk s κ n (fun j => xn n j ^ i / (i.factorial : ℝ)) ≤ beta s i := by
  refine le_csInf (beta_ne hν hsi) ?_
  rintro r ⟨-, hB⟩
  have hB' : InB s κ r (pk i) := by unfold InB at hB ⊢; rwa [Kf_congr hi] at hB
  exact Lk_le_of_InB h hB' fun j => rfl

/-! ### Cận trên -/

theorem Kf_neg (κ : ℕ) (l x : ℝ) : Kf s κ l (-x) = (-1) ^ κ * Kf s κ l x := by
  have h1 := it_Kf (s := s) κ l (-x)
  have h2 := it_Kf (s := s) κ l x
  rw [mul_neg, gp_neg] at h1
  have h3 : it κ * (Kf s κ l (-x) : ℂ) = it κ * (((-1) ^ κ * Kf s κ l x : ℝ) : ℂ) := by
    rw [h1]; push_cast; linear_combination -((-1:ℂ) ^ κ) * h2
  exact Complex.ofReal_injective (mul_left_cancel₀ (it_ne κ) h3)

theorem Kf_pow_le (κ : ℕ) {l : ℝ} (hl : 0 < l) (x : ℝ) :
    |Kf s κ l x| ≤ l ^ (-s) * ((3 + ⌈s⌉₊) * (l * |x|) ^ ⌈s⌉₊) := by
  have h1 := congrArg norm (it_Kf (s := s) κ l x)
  rw [norm_mul, it_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hl _)] at h1
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_pos_of_pos hl _).le
  have h2 := gr_pow ⌈s⌉₊ (l * x)
  have h3 := gr_pow ⌈s⌉₊ (-(l * x))
  rw [abs_neg] at h3
  rw [abs_mul, abs_of_pos hl] at h2 h3
  unfold gp
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  push_cast at *; linarith

omit hs in
/-- Đa thức bậc `< k` mà `O(|x|^k)` thì bằng 0. -/
theorem PL_zero {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ Hat.PL k) {C : ℝ}
    (h : ∀ x, 0 < |x| → |x| ≤ 1 / 2 → |f x| ≤ C * |x| ^ k) (x : ℝ) : f x = 0 := by
  obtain ⟨c, hc⟩ := Hat.PL.coef hf
  clear hf
  suffices hz : ∀ i, c i = 0 by rw [hc]; simp [hz]
  induction k generalizing f with
  | zero => exact fun i => i.elim0
  | succ k ih =>
    have hcont : Continuous f := by rw [show f = _ from funext hc]; fun_prop
    have h0 : c 0 = 0 := by
      have e : f 0 = c 0 := by rw [hc, Fin.sum_univ_succ]; simp
      have t1 : Filter.Tendsto (fun x => |f x|) (nhdsWithin 0 {0}ᶜ) (nhds |f 0|) :=
        (hcont.abs.tendsto 0).mono_left nhdsWithin_le_nhds
      have t2 : Filter.Tendsto (fun x : ℝ => C * |x| ^ (k + 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hc2 : Continuous fun x : ℝ => C * |x| ^ (k + 1) := by fun_prop
        have := hc2.tendsto 0
        rw [abs_zero, zero_pow (by omega), mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h3 := le_of_tendsto_of_tendsto t1 t2 (by
        have hb : Metric.ball (0:ℝ) (1 / 2) ∈ nhdsWithin (0:ℝ) {0}ᶜ :=
          nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num))
        filter_upwards [hb, self_mem_nhdsWithin] with x hx hx0
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
        exact h x (abs_pos.2 hx0) hx.le)
      rw [← e]; exact abs_nonpos_iff.1 h3
    have hs := ih (f := fun x : ℝ => ∑ i : Fin k, c i.succ * x ^ (i:ℕ)) (fun x hx hx2 => by
      have h1 := h x hx hx2
      have e : f x = x * ∑ i : Fin k, c i.succ * x ^ (i:ℕ) := by
        rw [hc, Fin.sum_univ_succ, h0, zero_mul, zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
      rw [e, abs_mul, pow_succ, ← mul_assoc, mul_comm (|x|)] at h1
      exact le_of_mul_le_mul_right h1 hx) (fun i => c i.succ) (fun u => rfl)
    intro i
    refine Fin.cases h0 (fun i => hs i) i

omit hs in
theorem S_mul_pow_le {ν r : ℕ} (h : ν ≤ r) {v : ℝ} (hv : v ≠ 0) :
    |Hat.S v| ^ (r + 2) * |v| ^ ν ≤ 2 ^ ν * Hat.S v ^ 2 := by
  have h1 : |Hat.S v| * |v| ≤ 2 := by
    have hv' : 0 < |v| := abs_pos.2 hv
    unfold Hat.S
    rw [abs_div, abs_div v, abs_two, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_sin_le_one (v / 2)]
  have h2 := Hat.S_le v
  have h0 := abs_nonneg (Hat.S v)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  calc |Hat.S v| ^ (ν + k + 2) * |v| ^ ν = (|Hat.S v| * |v|) ^ ν * |Hat.S v| ^ k * |Hat.S v| ^ 2 := by
        rw [mul_pow, pow_add, pow_add]; ring
    _ ≤ 2 ^ ν * 1 * |Hat.S v| ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _)
          (pow_le_one₀ h0 h2) (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [mul_one, sq_abs]

omit hs in
/-- Tổng Poisson cho `P = cos` hoặc `sin`. -/
theorem Pk_poisson (κ r : ℕ) {y : ℝ} (hy : ∀ k : ℤ, y + 2 * π * k ≠ 0) (u : ℝ) :
    HasSum (fun k : ℤ => Hat.S (y + 2 * π * k) ^ (r + 2) * Pk κ ((y + 2 * π * k) * u))
      (Hat.Ip r (fun j => Pk κ (y * j)) u) := by
  have h := Hat.Bs_poisson r hy u
  have hfin : ∀ j ∉ Icc (⌊u⌋ - (r + 4 : ℤ)) (⌊u⌋ + (r + 4 : ℤ)), Hat.Bs r (u - j) = 0 := fun j hj =>
    Hat.Bs_out r (by simp) hj
  rw [tsum_eq_sum fun j hj => by rw [hfin j hj, Complex.ofReal_zero, zero_mul]] at h
  rw [Hat.Ip_fin r _ hfin]
  have e1 : ∀ k : ℤ, ((Hat.S (y + 2 * π * k) ^ (r + 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((y + 2 * π * k : ℝ) : ℂ) * u) =
      ((Hat.S (y + 2 * π * k) ^ (r + 2) : ℝ) : ℂ) * Complex.exp ((((y + 2 * π * k) * u : ℝ) : ℂ) * Complex.I) :=
    fun k => by congr 2; push_cast; ring
  have e2 : ∀ j : ℤ, Complex.exp (Complex.I * y * j) = Complex.exp (((y * j : ℝ) : ℂ) * Complex.I) := fun j => by
    congr 1; push_cast; ring
  simp only [e1, e2] at h
  unfold Pk
  split_ifs
  · have h3 := Complex.hasSum_re h
    rw [Complex.re_sum] at h3
    simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h3
    convert h3 using 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · have h3 := Complex.hasSum_im h
    rw [Complex.im_sum] at h3
    simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h3
    convert h3 using 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit hs in
theorem Pk_abs (κ : ℕ) (v u : ℝ) : ∃ σ : ℝ, |σ| = 1 ∧ ∀ u, σ * Pk κ (|v| * u) = Pk κ (v * u) := by
  rcases le_or_gt 0 v with h | h
  · exact ⟨1, abs_one, fun u => by rw [abs_of_nonneg h, one_mul]⟩
  · unfold Pk
    rw [abs_of_neg h]
    split_ifs
    · exact ⟨1, abs_one, fun u => by rw [neg_mul, cos_neg, one_mul]⟩
    · exact ⟨-1, by simp, fun u => by rw [show -v * u = -(v * u) by ring, sin_neg]; ring⟩

/-- Mở rộng một hạt nhân từ lưới, bậc bất kỳ. -/
theorem extend {κ r : ℕ} (hν : 0 < ⌈s⌉₊) (hr : ⌈s⌉₊ ≤ r) {h a l : ℝ} (h0 : 0 < h) (ha : 0 < a) (hl : 0 < l) :
    ∃ V : ℝ → ℝ, InB s κ (a ^ s) (fun x => (V x : ℂ)) ∧ (∃ C, ∀ x, |x| ≤ 1 / 2 → |V x| ≤ C * |x| ^ ⌈s⌉₊) ∧
      ∃ f ∈ Hat.PL ⌈s⌉₊, ∀ x, |x| ≤ 1 / 2 →
        Hat.Ip r (fun j => Kf s κ l (h * j)) (a * x / h) = V x + f x := by
  set ν := ⌈s⌉₊ with hνd
  have hsr : s ≤ r := (Nat.le_ceil s).trans (by exact_mod_cast hr)
  set y := l * h with hyd
  have hy : 0 < y := by positivity
  have hlp : 0 < l ^ (-s) := rpow_pos_of_pos hl _
  -- phần đa thức
  set tp : ℝ → ℝ := fun j => ∑ i ∈ Finset.range ν, iteratedDeriv i (Pk κ) 0 * (y * j) ^ i / (i.factorial : ℝ)
  have htp : tp ∈ Hat.PL ν := by
    have : tp = ∑ i ∈ Finset.range ν, (iteratedDeriv i (Pk κ) 0 * y ^ i / (i.factorial : ℝ)) • fun u : ℝ => u ^ i := by
      funext j
      simp only [tp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Hat.PL.pow (Finset.mem_range.1 hi))
  have hK : (fun j : ℝ => Kf s κ l (h * j)) = l ^ (-s) • ((fun j => Pk κ (y * j)) - tp) := by
    funext j
    show l ^ (-s) * (Pk κ (l * (h * j)) - ∑ i ∈ Finset.range ν, _) = l ^ (-s) * (Pk κ (y * j) - tp j)
    simp only [tp, hyd, mul_assoc]
  have hItp : Hat.Ip r tp ∈ Hat.PL ν := Hat.Ip_low (by omega) htp
  have hIK : ∀ u, Hat.Ip r (fun j => Kf s κ l (h * j)) u =
      l ^ (-s) * (Hat.Ip r (fun j => Pk κ (y * j)) u - Hat.Ip r tp u) := fun u => by
    rw [hK]
    have h1 := (Hat.IpL r).map_smul (l ^ (-s)) ((fun j => Pk κ (y * j)) - tp)
    rw [(Hat.IpL r).map_sub] at h1
    exact congrFun h1 u
  have hsc : ∀ {g : ℝ → ℝ}, g ∈ Hat.PL ν → (fun x => g (a * x / h)) ∈ Hat.PL ν := fun {g} hg => by
    convert Hat.PL.dl (a / h) hg using 1
    funext x; show g _ = g _; congr 1; ring
  by_cases hz : ∃ k : ℤ, y + 2 * π * k = 0
  · -- mọi nút cho cùng giá trị
    obtain ⟨k, hk⟩ := hz
    have hc : ∀ j : ℤ, Pk κ (y * j) = Pk κ 0 := fun j => by
      have : y * j = 0 + ((-k * j : ℤ) : ℝ) * (2 * π) := by push_cast; linear_combination (j:ℝ) * hk
      rw [this]; unfold Pk
      split_ifs
      · exact cos_add_int_mul_two_pi _ _
      · exact sin_add_int_mul_two_pi _ _
    refine ⟨fun _ => 0, ?_, ⟨0, fun x _ => by simp⟩, fun x => l ^ (-s) * (Pk κ 0 - Hat.Ip r tp (a * x / h)), ?_, fun x _ => ?_⟩
    · simpa using (InB.zero κ (s := s)).mono (rpow_nonneg ha.le _)
    · have h1 := Submodule.smul_mem _ (l ^ (-s)) (Submodule.sub_mem _
        (Submodule.smul_mem _ (Pk κ 0) (Hat.PL.pow (k := ν) hν)) (hsc hItp))
      convert h1 using 1
      funext x; show _ = l ^ (-s) * (Pk κ 0 * x ^ 0 - _); rw [pow_zero, mul_one]
    · rw [hIK, zero_add]; congr 2
      have h1 : Hat.Ip r (fun j => Pk κ (y * j)) (a * x / h) = Hat.Ip r (Pk κ 0 • fun _ => (1:ℝ)) (a * x / h) := by
        unfold Hat.Ip
        refine tsum_congr fun j => ?_
        show Pk κ (y * j) * _ = Pk κ 0 * 1 * _
        rw [hc, mul_one]
      rw [h1]
      have h2 := congrFun ((Hat.IpL r).map_smul (Pk κ 0) fun _ => (1:ℝ)) (a * x / h)
      refine h2.trans ?_
      show Pk κ 0 * Hat.Ip r (fun _ => 1) _ = _
      rw [Hat.Ip_one, mul_one]
  push Not at hz
  let v : ℤ → ℝ := fun k => y + 2 * π * k
  have hv : ∀ k, v k ≠ 0 := hz
  let μ : ℤ → ℝ := fun k => |v k| * a / h
  have hμ : ∀ k, 0 < μ k := fun k => div_pos (mul_pos (abs_pos.2 (hv k)) ha) h0
  choose σ hσ hσP using fun k => Pk_abs κ (v k) 0
  let b : ℤ → ℝ := fun k => l ^ (-s) * Hat.S (v k) ^ (r + 2) * σ k * μ k ^ s
  have hS := Hat.sinc_sq_sum' hz
  have hμs : ∀ k, μ k ^ s * μ k ^ (-s) = 1 := fun k => by rw [← rpow_add (hμ k), add_neg_cancel, rpow_zero]
  have hbS : ∀ k, |b k| ≤ a ^ s * Hat.S (v k) ^ 2 := fun k => by
    have hv0 := abs_pos.2 (hv k)
    have h2 : (|v k| / y) ^ s * |Hat.S (v k)| ^ r ≤ 1 := by
      rcases le_total y |v k| with hyv | hyv
      · obtain ⟨w1, w2⟩ := S6Hat.sinc_weight r hy hyv (S6Hat.sin_alias y k hy.le) hs.out hsr
        exact w1.trans w2
      · exact (mul_le_mul (rpow_le_one (by positivity) ((div_le_one hy).2 hyv) hs.out)
          (pow_le_one₀ (abs_nonneg _) (Hat.S_le _)) (by positivity) zero_le_one).trans_eq (mul_one 1)
    have h3 : l ^ (-s) * μ k ^ s = a ^ s * (|v k| / y) ^ s := by
      rw [rpow_neg hl.le, ← div_eq_inv_mul, ← div_rpow (hμ k).le hl.le, ← mul_rpow ha.le (by positivity)]
      congr 1; simp only [μ, y]; field_simp
    have h4 : |b k| = a ^ s * ((|v k| / y) ^ s * |Hat.S (v k)| ^ r) * Hat.S (v k) ^ 2 := by
      simp only [b]
      rw [abs_mul, abs_mul, abs_mul, hσ, abs_of_pos hlp, abs_of_pos (rpow_pos_of_pos (hμ k) _),
        abs_pow, ← sq_abs (Hat.S (v k)), pow_add]
      linear_combination |Hat.S (v k)| ^ r * |Hat.S (v k)| ^ 2 * h3
    rw [h4]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_of_le_one_right (rpow_nonneg ha.le _) h2
  have hS2 := hS.mul_left (a ^ s)
  rw [mul_one] at hS2
  have hbn : ∀ k, ‖((b k : ℝ) : ℂ)‖ = |b k| := fun k => by rw [Complex.norm_real, Real.norm_eq_abs]
  have hbs : Summable fun k => ‖((b k : ℝ) : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => by rw [hbn]; exact hbS k) hS2.summable
  -- cận `O(|x|^ν)` từng số hạng
  set C0 : ℝ := l ^ (-s) * (3 + ν) * (a / h) ^ ν * 2 ^ ν with hC0
  have hterm : ∀ k x, |b k * Kf s κ (μ k) x| ≤ C0 * |x| ^ ν * Hat.S (v k) ^ 2 := fun k x => by
    have h1 := Kf_pow_le (s := s) κ (hμ k) x
    have h2 := S_mul_pow_le hr (hv k)
    rw [abs_mul]
    have h3 : |b k| = l ^ (-s) * |Hat.S (v k)| ^ (r + 2) * μ k ^ s := by
      simp only [b]
      rw [abs_mul, abs_mul, abs_mul, hσ, abs_of_pos hlp, abs_of_pos (rpow_pos_of_pos (hμ k) _), abs_pow, mul_one]
    calc |b k| * |Kf s κ (μ k) x| ≤ |b k| * (μ k ^ (-s) * ((3 + ν) * (μ k * |x|) ^ ν)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = l ^ (-s) * (3 + ν) * (a / h) ^ ν * |x| ^ ν * (|Hat.S (v k)| ^ (r + 2) * |v k| ^ ν) := by
          rw [h3, show μ k * |x| = |v k| * (a / h) * |x| by simp only [μ]; ring, mul_pow, mul_pow]
          linear_combination (l ^ (-s) * |Hat.S (v k)| ^ (r + 2) * ((3 + ν) * (|v k| ^ ν * (a / h) ^ ν * |x| ^ ν))) * hμs k
      _ ≤ l ^ (-s) * (3 + ν) * (a / h) ^ ν * |x| ^ ν * (2 ^ ν * Hat.S (v k) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [hC0]; ring
  have hsumV : ∀ x, Summable fun k => b k * Kf s κ (μ k) x := fun x =>
    Summable.of_norm_bounded (hS.summable.mul_left (C0 * |x| ^ ν)) fun k => by
      rw [Real.norm_eq_abs]; exact hterm k x
  set V : ℝ → ℝ := fun x => ∑' k, b k * Kf s κ (μ k) x with hVd
  -- hệ số đa thức
  let cf : ℕ → ℤ → ℝ := fun i k => l ^ (-s) * Hat.S (v k) ^ (r + 2) * σ k * (iteratedDeriv i (Pk κ) 0 * |v k| ^ i / (i.factorial : ℝ))
  have hcf : ∀ i ∈ Finset.range ν, Summable (cf i) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    refine Summable.of_norm_bounded (hS.summable.mul_left (l ^ (-s) * |iteratedDeriv i (Pk κ) 0| * 2 ^ i)) fun k => ?_
    have h2 := S_mul_pow_le (hi'.le.trans hr) (hv k)
    have hfac : (1:ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero i)
    rw [Real.norm_eq_abs]
    have e : |cf i k| = l ^ (-s) * |iteratedDeriv i (Pk κ) 0| * (|Hat.S (v k)| ^ (r + 2) * |v k| ^ i) / (i.factorial : ℝ) := by
      simp only [cf]
      rw [abs_mul, abs_mul, abs_mul, hσ, abs_of_pos hlp, abs_div, abs_mul, abs_pow, abs_pow, abs_abs, Nat.abs_cast]; ring
    rw [e]
    refine (div_le_self (by positivity) hfac).trans ?_
    rw [mul_assoc (l ^ (-s) * _)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hVx : ∀ x, V x = l ^ (-s) * Hat.Ip r (fun j => Pk κ (y * j)) (a * x / h) -
      ∑ i ∈ Finset.range ν, (∑' k, cf i k) * (a * x / h) ^ i := fun x => by
    have h1 := (Pk_poisson κ r hz (a * x / h)).mul_left (l ^ (-s))
    have h2 := hasSum_sum fun i (hi : i ∈ Finset.range ν) => (hcf i hi).hasSum.mul_right ((a * x / h) ^ i)
    refine (h1.sub h2).unique ?_ |>.symm
    refine (hsumV x).hasSum.congr_fun ?_ |> id
    intro k
    have e1 := hσP k (a * x / h)
    have e2 : μ k * x = |v k| * (a * x / h) := by simp only [μ]; ring
    show l ^ (-s) * (Hat.S (v k) ^ (r + 2) * Pk κ (v k * (a * x / h))) - ∑ i ∈ Finset.range ν, cf i k * (a * x / h) ^ i =
      b k * (μ k ^ (-s) * (Pk κ (μ k * x) - ∑ i ∈ Finset.range ν, iteratedDeriv i (Pk κ) 0 * (μ k * x) ^ i / (i.factorial : ℝ)))
    have e3 : ∑ i ∈ Finset.range ν, cf i k * (a * x / h) ^ i = l ^ (-s) * Hat.S (v k) ^ (r + 2) * σ k *
        ∑ i ∈ Finset.range ν, iteratedDeriv i (Pk κ) 0 * (μ k * x) ^ i / (i.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e2, mul_pow]; simp only [cf]; ring
    rw [e3, ← e1, e2]
    simp only [b]
    linear_combination -(l ^ (-s) * Hat.S (v k) ^ (r + 2) * σ k * (Pk κ (|v k| * (a * x / h)) -
      ∑ i ∈ Finset.range ν, iteratedDeriv i (Pk κ) 0 * (|v k| * (a * x / h)) ^ i / (i.factorial : ℝ))) * hμs k
  refine ⟨V, ?_, ⟨C0, fun x _ => ?_⟩, fun x => (∑ i ∈ Finset.range ν, (∑' k, cf i k) * (a * x / h) ^ i) -
    l ^ (-s) * Hat.Ip r tp (a * x / h), ?_, fun x _ => ?_⟩
  · refine (InB.hasSum (s := s) (κ := κ) hν (fun k => ((b k : ℝ) : ℂ)) μ hμ hbs fun x _ => ?_).mono ?_
    · have := Complex.hasSum_ofReal.2 (hsumV x).hasSum
      convert this using 1
      funext k; push_cast; rfl
    · rw [← hS2.tsum_eq]
      exact hbs.tsum_le_tsum (fun k => by rw [hbn]; exact hbS k) hS2.summable
  · have h1 : HasSum (fun k => C0 * |x| ^ ν * Hat.S (v k) ^ 2) (C0 * |x| ^ ν) := by
      have := hS.mul_left (C0 * |x| ^ ν); rwa [mul_one] at this
    have := tsum_of_norm_bounded h1 fun k => by rw [Real.norm_eq_abs]; exact hterm k x
    rwa [Real.norm_eq_abs] at this
  · refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ (hsc hItp))
    have h1 := hsc (g := ∑ i ∈ Finset.range ν, (∑' k, cf i k) • fun u : ℝ => u ^ i)
      (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Hat.PL.pow (Finset.mem_range.1 hi)))
    convert h1 using 1
    funext x; simp [Finset.sum_apply]
  · rw [hIK, hVx]; ring

/-! ### Đa thức `q` -/

/-- Đơn thức bậc `i`, `ν ≤ i < d`, `i ≡ d (mod 2)`. -/
def PM (ν p d : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun i : Fin d => if ν ≤ (i:ℕ) ∧ (i:ℕ) % 2 = p then fun u : ℝ => u ^ (i:ℕ) else 0)

omit hs in
theorem PM.pow {ν p d i : ℕ} (h : i < d) (h1 : ν ≤ i) (h2 : i % 2 = p) : (fun u : ℝ => u ^ i) ∈ PM ν p d :=
  Submodule.subset_span ⟨⟨i, h⟩, ite_eq_left ⟨h1, h2⟩⟩

omit hs in
theorem PM.mono {ν p d e : ℕ} (h : d ≤ e) : PM ν p d ≤ PM ν p e := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  show (if _ then _ else _) ∈ _
  split_ifs with h1
  · exact PM.pow (i.2.trans_le h) h1.1 h1.2
  · exact Submodule.zero_mem _

omit hs in
/-- Tồn tại `g` gồm các đơn thức bậc `≥ ν` cùng tính chẵn lẻ, để spline của `x^d + g` là `u^d` modulo bậc `< ν`. -/
theorem exists_q (ν r : ℕ) : ∀ d, d < r + 2 → ∃ g ∈ PM ν (d % 2) d,
    (Hat.Ip r ((fun x => x ^ d) + g) - fun u => u ^ d) ∈ Hat.PL ν := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    obtain ⟨b, hb⟩ := Hat.Bs_poly r hd
    have ih' : ∀ i : ℕ, ∃ g : ℝ → ℝ, i < d → g ∈ PM ν (i % 2) i ∧
        (Hat.Ip r ((fun x => x ^ i) + g) - fun u => u ^ i) ∈ Hat.PL ν := fun i => by
      by_cases hi : i < d
      · obtain ⟨g, h1, h2⟩ := ih i hi (by omega); exact ⟨g, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose G hG using ih'
    let B : ℕ → ℝ := fun i => if i % 2 = d % 2 then b i else 0
    let B' : ℕ → ℝ := fun i => if ν ≤ i then B i else 0
    refine ⟨-∑ i ∈ Finset.range d, B' i • ((fun x : ℝ => x ^ i) + G i), ?_, ?_⟩
    · refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      simp only [B', B]
      split_ifs with h1 h2
      · refine Submodule.smul_mem _ _ (Submodule.add_mem _ (PM.pow hi' h1 h2) ?_)
        have := (hG i hi').1; rw [h2] at this
        exact PM.mono hi'.le this
      · rw [zero_smul]; exact Submodule.zero_mem _
      · rw [zero_smul]; exact Submodule.zero_mem _
    · have h1 : Hat.Ip r ((fun x => x ^ d) + -∑ i ∈ Finset.range d, B' i • ((fun x : ℝ => x ^ i) + G i)) =
          Hat.Ip r (fun x => x ^ d) - ∑ i ∈ Finset.range d, B' i • Hat.Ip r ((fun x : ℝ => x ^ i) + G i) := by
        have := (Hat.IpL r).map_sub (fun x => x ^ d) (∑ i ∈ Finset.range d, B' i • ((fun x : ℝ => x ^ i) + G i))
        rw [map_sum] at this
        simp only [map_smul] at this
        rw [← sub_eq_add_neg]; exact this
      have h2 : (Hat.Ip r ((fun x => x ^ d) + -∑ i ∈ Finset.range d, B' i • ((fun x : ℝ => x ^ i) + G i)) - fun u => u ^ d) =
          ∑ i ∈ Finset.range d, ((B i - B' i) • (fun u : ℝ => u ^ i) -
            B' i • (Hat.Ip r ((fun x : ℝ => x ^ i) + G i) - fun u => u ^ i)) := by
        rw [h1]; funext u
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hb, show ∀ A S Y : ℝ, A + S - Y - A = S - Y from fun A S Y => by ring, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
      refine Submodule.sum_mem _ fun i hi => Submodule.sub_mem _ ?_
        (Submodule.smul_mem _ _ (hG i (Finset.mem_range.1 hi)).2)
      by_cases h3 : ν ≤ i
      · rw [show B i - B' i = 0 by simp only [B']; rw [ite_eq_left h3, sub_self], zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Hat.PL.pow (not_le.1 h3))

/-! ### Cận trên -/

theorem beta_upper {κ r n : ℕ} (hν : 0 < ⌈s⌉₊) (hsκ : s < κ) (hr : ⌈s⌉₊ ≤ r) (h : 1 ≤ n)
    (hrh : r * hn n < 1) {q : ℝ → ℝ} (hq0 : q 0 = 0) (hqp : ∀ x, q (-x) = (-1) ^ κ * q x)
    (hq : (fun u => Hat.Ip r (fun j => q (hn n * j)) u - (hn n * u) ^ κ / (κ.factorial : ℝ)) ∈ Hat.PL ⌈s⌉₊) :
    beta s κ ≤ (1 - r * hn n) ^ (s - κ) * Lk s κ n (fun j => q (xn n j)) := by
  set ν := ⌈s⌉₊ with hνd
  have h0 := hn_pos h
  set a := 1 - r * hn n with had
  have ha : 0 < a := by linarith
  have hap : 0 < a ^ (s - κ) := rpow_pos_of_pos ha _
  have hνκ : ν ≤ κ := Nat.ceil_le.2 hsκ.le
  rw [← div_le_iff₀' hap]
  refine le_csInf (Rk.ne s κ h _) ?_
  rintro _ ⟨R, c, l, k1, k2, rfl⟩
  rw [div_le_iff₀' hap]
  -- đẳng thức trên mọi nút `|j| ≤ n`
  have hK0 : ∀ i, Kf s κ (l i) 0 = 0 := fun i => by
    have := Kf_pow_le (s := s) κ (k1 i) 0
    rw [abs_zero, mul_zero, zero_pow (by omega), mul_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  have hpos : ∀ j : ℕ, 1 ≤ j → j ≤ n → q (hn n * j) = ∑ i, c i * Kf s κ (l i) (hn n * j) := by
    intro j j1 j2
    have h2 := k2 ⟨j - 1, by omega⟩
    have e : xn n ⟨j - 1, by omega⟩ = hn n * j := by
      unfold xn
      have : (((j - 1 : ℕ) : ℝ)) + 1 = j := by rw [Nat.cast_sub j1]; push_cast; ring
      simp only [this]; ring
    simp only [e] at h2; exact h2
  have hall : ∀ j ∈ Finset.Icc (-(n:ℤ)) n, q (hn n * j) = ∑ i, c i * Kf s κ (l i) (hn n * j) := by
    intro j hj
    have hj' := Finset.mem_Icc.1 hj
    rcases lt_trichotomy j 0 with h2 | h2 | h2
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -j)
      have h3 := hpos m (by omega) (by omega)
      have e : (j:ℝ) = -(m:ℝ) := by have : j = -(m:ℤ) := by omega
                                    rw [this]; push_cast; ring
      rw [e, mul_neg, hqp, h3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Kf_neg]; ring
    · subst h2; simp [hq0, hK0]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h2.le
      have h3 := hpos m (by omega) (by omega)
      have e : (j:ℝ) = (m:ℝ) := by rw [hm]; simp
      rw [e]; exact h3
  have hfar : ∀ x : ℝ, |x| ≤ 1 / 2 → ∀ j ∉ Finset.Icc (-(n:ℤ)) n, Hat.Bs r (a * x / hn n - j) = 0 := by
    intro x hx j hj
    refine Hat.Bs_zero r ?_
    have hu : |a * x / hn n| ≤ n - r / 2 := by
      rw [abs_div, abs_mul, abs_of_pos h0, abs_of_pos ha, div_le_iff₀ h0]
      have h2 := hn_n h
      nlinarith
    have hj1 : (n:ℤ) + 1 ≤ |j| := by
      by_contra h2
      exact hj (Finset.mem_Icc.2 (abs_le.1 (Int.lt_add_one_iff.1 (not_le.1 h2))))
    have hj2 : (n:ℝ) + 1 ≤ |(j:ℝ)| := by exact_mod_cast hj1
    have := abs_sub_abs_le_abs_sub (j:ℝ) (a * x / hn n)
    rw [abs_sub_comm] at this
    linarith
  have hIp : ∀ x : ℝ, |x| ≤ 1 / 2 → Hat.Ip r (fun j => q (hn n * j)) (a * x / hn n) =
      ∑ i, c i * Hat.Ip r (fun j => Kf s κ (l i) (hn n * j)) (a * x / hn n) := fun x hx => by
    rw [Hat.Ip_fin r _ (hfar x hx)]
    simp only [Hat.Ip_fin r _ (hfar x hx), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hall j hj, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  choose V hV1 hV2 f hf hVf using fun i => extend (κ := κ) hν hr h0 ha (k1 i)
  choose C hC using hV2
  -- phần dư là đa thức bậc `< ν` và là `O(|x|^ν)`
  set D : ℝ → ℝ := fun x => (∑ i, c i * f i x) -
    (Hat.Ip r (fun j => q (hn n * j)) (a / hn n * x) - (hn n * (a / hn n * x)) ^ κ / (κ.factorial : ℝ))
  have hD : D ∈ Hat.PL ν := by
    have h1 := Submodule.sub_mem _ (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) =>
      Submodule.smul_mem _ (c i) (hf i)) (Hat.PL.dl (a / hn n) hq)
    convert h1 using 1
    funext x; simp only [D, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
  have hDx : ∀ x : ℝ, |x| ≤ 1 / 2 → D x = a ^ κ * (x ^ κ / (κ.factorial : ℝ)) - ∑ i, c i * V i x := fun x hx => by
    have h1 := hIp x hx
    simp only [hVf _ x hx, mul_add, Finset.sum_add_distrib] at h1
    have e1 : a / hn n * x = a * x / hn n := by ring
    have e2 : hn n * (a * x / hn n) = a * x := by field_simp
    simp only [D]
    rw [e1, h1, e2, mul_pow]; ring
  have hz := PL_zero hD (C := a ^ κ + ∑ i, |c i| * C i) fun x _ hx => by
    rw [hDx x hx]
    refine (abs_sub _ _).trans ?_
    rw [add_mul, Finset.sum_mul]
    refine add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    · rw [abs_mul, abs_of_pos (pow_pos ha κ), abs_div, abs_pow, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (pow_pos ha κ).le
      have hfac : (1:ℝ) ≤ (κ.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero κ)
      exact (div_le_self (by positivity) hfac).trans (pow_le_pow_of_le_one (abs_nonneg _) (by linarith) hνκ)
    · rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC i x hx) (abs_nonneg _)
  have hsum := InB.sum (s := s) (κ := κ) (r := fun i => ‖((c i * (a ^ κ)⁻¹ : ℝ) : ℂ)‖ * a ^ s)
    (V := fun i x => ((c i * (a ^ κ)⁻¹ : ℝ) : ℂ) * (V i x : ℂ)) Finset.univ fun i _ =>
      (hV1 i).smul ((c i * (a ^ κ)⁻¹ : ℝ) : ℂ)
  have haκ := pow_pos ha κ
  have hfin : InB s κ (a ^ (s - κ) * ∑ i, |c i|) (pk κ) := by
    refine (hsum.mono (le_of_eq ?_)).congr fun x hx => ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 haκ), rpow_sub ha, rpow_natCast]; ring
    · have h1 := hDx x hx
      rw [hz x] at h1
      have h2 : ∑ i, (c i * (a ^ κ)⁻¹) * V i x = x ^ κ / (κ.factorial : ℝ) := by
        have : ∑ i, (c i * (a ^ κ)⁻¹) * V i x = (a ^ κ)⁻¹ * ∑ i, c i * V i x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, ← sub_eq_zero.1 h1.symm]; field_simp
      simp only [← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum, h2]; rfl
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  have hc0 : 0 ≤ a ^ (s - κ) * ∑ i, |c i| := mul_nonneg hap.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact beta_le (by linarith) (hfin.mono (by linarith))

/-! ### Định lý -/

/-- `q(x) = x^κ/κ! + Σ_{i<κ} α_i h^{κ−i} x^i`. -/
noncomputable def qh (κ : ℕ) (α : ℕ → ℝ) (h x : ℝ) : ℝ :=
  x ^ κ / (κ.factorial : ℝ) + ∑ i ∈ Finset.range κ, α i * h ^ (κ - i) * x ^ i

/-- [(jet:hatk)] với `m < s < m + 1`, `κ > s`, `r = max(κ − 1, m + 1)`, `h = 1/(2n)`, `rh < 1`. Các `α_i` không
phụ thuộc `n`, chỉ khác 0 khi `m < i < κ`, `i ≡ κ (mod 2)`; spline bậc `r + 1` của `q` trên lưới `hℤ` bằng `p` cộng
một đa thức bậc `≤ m`. -/
theorem jet_hatk {m κ : ℕ} (hm : (m:ℝ) < s) (hm1 : s < m + 1) (hsκ : s < κ) :
    ∃ (α : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ i, α i ≠ 0 → m < i ∧ i < κ ∧ i % 2 = κ % 2) ∧
      ∀ n : ℕ, 1 ≤ n → ((max (κ - 1) (m + 1) : ℕ) : ℝ) * hn n < 1 →
        ((fun u => Hat.Ip (max (κ - 1) (m + 1)) (fun j => qh κ α (hn n) (hn n * j)) u -
          (hn n * u) ^ κ / (κ.factorial : ℝ)) ∈ Hat.PL (m + 1)) ∧
        Lk s κ n (fun j => xn n j ^ κ / (κ.factorial : ℝ)) ≤ beta s κ ∧
        beta s κ ≤ (1 - ((max (κ - 1) (m + 1) : ℕ) : ℝ) * hn n) ^ (s - κ) * Lk s κ n (fun j => qh κ α (hn n) (xn n j)) ∧
        (1 - ((max (κ - 1) (m + 1) : ℕ) : ℝ) * hn n) ^ (s - κ) * Lk s κ n (fun j => qh κ α (hn n) (xn n j)) ≤
          (1 - ((max (κ - 1) (m + 1) : ℕ) : ℝ) * hn n) ^ (s - κ) *
            (Lk s κ n (fun j => xn n j ^ κ / (κ.factorial : ℝ)) + C * hn n ^ 2) := by
  have hν : ⌈s⌉₊ = m + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero m)).2 ⟨by simpa using hm, by push_cast; exact hm1.le⟩
  have hν0 : 0 < ⌈s⌉₊ := by omega
  set r := max (κ - 1) (m + 1) with hr
  have hκ0 : 0 < κ := by
    have : (0:ℝ) < κ := hs.out.trans_lt hsκ
    exact_mod_cast this
  have hκm : m + 1 ≤ κ := by rw [← hν]; exact Nat.ceil_le.2 hsκ.le
  obtain ⟨g, hg, hgP⟩ := exists_q (m + 1) r κ (by have := le_max_left (κ - 1) (m + 1); omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hg
  set F : ℝ := (κ.factorial : ℝ)
  have hF : 0 < F := by positivity
  let α : ℕ → ℝ := fun i => if h : i < κ then (if m + 1 ≤ i ∧ i % 2 = κ % 2 then c ⟨i, h⟩ / F else 0) else 0
  have hα : ∀ i, α i ≠ 0 → m < i ∧ i < κ ∧ i % 2 = κ % 2 := fun i hi => by
    simp only [α] at hi
    split_ifs at hi with h1 h2
    · exact ⟨h2.1, h1, h2.2⟩
    · exact absurd rfl hi
    · exact absurd rfl hi
  have hgα : ∀ x, g x / F = ∑ i ∈ Finset.range κ, α i * x ^ i := fun x => by
    rw [← hc, Finset.sum_apply, Finset.sum_div, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α, i.2, dite_true, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp <;> ring
  -- `q(hx) = h^κ (x^κ + g(x))/κ!`
  have hqh : ∀ h x : ℝ, qh κ α h (h * x) = h ^ κ / F * (x ^ κ + g x) := fun h x => by
    unfold qh
    have : ∑ i ∈ Finset.range κ, α i * h ^ (κ - i) * (h * x) ^ i = h ^ κ * (g x / F) := by
      rw [hgα, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : h ^ κ = h ^ (κ - i) * h ^ i := by rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
      rw [this, mul_pow]; ring
    rw [this, mul_pow]; ring
  refine ⟨α, ∑ i ∈ Finset.range κ, |α i| * ((i.factorial : ℝ) * beta s i), ?_, hα, fun n h hrh => ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (beta_nonneg i))
  have h0 := hn_pos h
  have hPL : (fun u => Hat.Ip r (fun j => qh κ α (hn n) (hn n * j)) u - (hn n * u) ^ κ / F) ∈ Hat.PL (m + 1) := by
    have h1 := Submodule.smul_mem _ (hn n ^ κ / F) hgP
    convert h1 using 1
    funext u
    have h2 : (fun j => qh κ α (hn n) (hn n * j)) = (hn n ^ κ / F) • ((fun x => x ^ κ) + g) := by
      funext j; rw [hqh]; rfl
    rw [h2]
    have h3 := congrFun ((Hat.IpL r).map_smul (hn n ^ κ / F) ((fun x => x ^ κ) + g)) u
    have h4 : Hat.Ip r ((hn n ^ κ / F) • ((fun x => x ^ κ) + g)) u = hn n ^ κ / F * Hat.Ip r ((fun x => x ^ κ) + g) u := h3
    rw [h4, mul_pow]
    show _ = hn n ^ κ / F * (_ - u ^ κ)
    ring
  have ha : 0 < 1 - (r:ℝ) * hn n := by linarith
  refine ⟨hPL, ?_, ?_, ?_⟩
  · exact Lk_pow_le hν0 h rfl hsκ
  · refine beta_upper hν0 hsκ (by rw [hν]; exact le_max_right _ _) h hrh ?_ (fun x => ?_) (by rw [hν]; exact hPL)
    · unfold qh
      rw [zero_pow hκ0.ne', zero_div, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : α i = 0
      · rw [h1]; ring
      · rw [zero_pow (by have := hα i h1; omega), mul_zero]
    · unfold qh
      rw [neg_pow, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : α i = 0
        · rw [h1]; ring
        · rw [neg_pow x i, neg_one_pow_eq_pow_mod_two i, (hα i h1).2.2, ← neg_one_pow_eq_pow_mod_two]; ring
  · refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg ha.le _)
    have e : (fun j => qh κ α (hn n) (xn n j)) = (fun j => xn n j ^ κ / F) +
        ∑ i ∈ Finset.range κ, (α i * hn n ^ (κ - i) * (i.factorial : ℝ)) • fun j : Fin n => xn n j ^ i / (i.factorial : ℝ) := by
      funext j
      rw [Pi.add_apply, Finset.sum_apply]
      unfold qh
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (i.factorial : ℝ) ≠ 0 := by positivity
      rw [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e]
    refine (Lk_add h _ _).trans (add_le_add le_rfl ((Lk_sum h _ _ _).trans ?_))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : α i = 0
    · rw [h1]; simp
    obtain ⟨a1, a2, a3⟩ := hα i h1
    have hsi : s < i := hm1.trans_le (by exact_mod_cast a1)
    have hL := Lk_pow_le (s := s) hν0 h a3 hsi
    have hh : hn n ^ (κ - i) ≤ hn n ^ 2 :=
      pow_le_pow_of_le_one h0.le ((hn_le h).trans (by norm_num)) (by omega)
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos h0 _), Nat.abs_cast]
    calc |α i| * hn n ^ (κ - i) * (i.factorial : ℝ) * Lk s κ n (fun j => xn n j ^ i / (i.factorial : ℝ)) ≤
          |α i| * hn n ^ 2 * (i.factorial : ℝ) * beta s i :=
          mul_le_mul (by gcongr) hL (Lk_nonneg _ _ _ _) (by positivity)
      _ = _ := by ring

/-- [(jet:hatk), trường hợp `q = p`] `κ = 2`, hoặc `κ = 3` và `s > 1`; tổng quát khi không có `i` với `m < i < κ`,
`i ≡ κ (mod 2)`, tức `κ ≤ m + 2`. -/
theorem jet_hatk_eq {m κ : ℕ} (hm : (m:ℝ) < s) (hm1 : s < m + 1) (hsκ : s < κ) (hκ : κ ≤ m + 2) {n : ℕ} (h : 1 ≤ n)
    (hrh : ((max (κ - 1) (m + 1) : ℕ) : ℝ) * hn n < 1) :
    Lk s κ n (fun j => xn n j ^ κ / (κ.factorial : ℝ)) ≤ beta s κ ∧
    beta s κ ≤ (1 - ((max (κ - 1) (m + 1) : ℕ) : ℝ) * hn n) ^ (s - κ) *
      Lk s κ n (fun j => xn n j ^ κ / (κ.factorial : ℝ)) := by
  obtain ⟨α, C, -, h2, h3⟩ := jet_hatk hm hm1 hsκ
  obtain ⟨-, k1, k2, -⟩ := h3 n h hrh
  have hα : ∀ i, α i = 0 := fun i => by
    by_contra hne; obtain ⟨a1, a2, a3⟩ := h2 i hne; omega
  have e : (fun j => qh κ α (hn n) (xn n j)) = fun j => xn n j ^ κ / (κ.factorial : ℝ) := by
    funext j; unfold qh; simp [hα]
  rw [e] at k2
  exact ⟨k1, k2⟩

end
end AS

#print axioms AS.jet_hatk
#print axioms AS.jet_hatk_eq
