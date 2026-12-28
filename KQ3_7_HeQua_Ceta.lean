import KQ3_6_MenhDe_strict

/-!
# Hệ quả 3.7

Nếu `1 ≤ C = C_w ≤ 2` và `η = ρ_w/(1+ρ_w)` thì `K_w ≤ max{√C, (C−1+Cη)^{1/3}}`.
Đặc biệt `K_w = √C` khi `Cη ≤ 1`.
-/

namespace S2S3a.OddUniv

open S2S3a.Bilin S2S3a.Sign S2S3a.OddSharp S2S3a.Univ

variable {w : ℤ → ℝ} {C ρ g : ℝ}

/-- `C ≥ 1`, (odd:pair), và ghép với `−z`: `‖O_u * e_{−z}‖ ≤ g d(u) w(z)`, `g = Cη`. -/
structure HypG (w : ℤ → ℝ) (C g : ℝ) : Prop extends Hyp w C where
  g0 : 0 ≤ g
  shift : ∀ u z, u ≠ 0 → z ≠ 0 → wn w (Od u * e (-z)) ≤ g * d w u * w z

theorem HypG.of (H : Hyp w C) (hρ0 : 0 ≤ ρ) (hρ : ∀ n, w (-n) ≤ ρ * w n) :
    HypG w C (C * (ρ / (1 + ρ))) := by
  have hC := H.C1
  have hp : 0 < 1 + ρ := by linarith
  refine ⟨H, mul_nonneg (by linarith) (div_nonneg hρ0 hp.le), fun u z hu hz => ?_⟩
  have h1 := wn_Od_mul H.nn u z
  have h2 := H.pair u z hu hz
  have a1 := hρ (z - u)
  have a2 := hρ (u + z)
  rw [show -(z - u) = u - z by ring] at a1
  rw [show -(u + z) = -u - z by ring] at a2
  unfold D at h2
  have h3 : d w u * d w z ≤ d w u * w z :=
    mul_le_mul_of_nonneg_left (d_le w z) (d_pos H.one_le u).le
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * C)
  have h5 := mul_le_mul_of_nonneg_left (h2.trans (by linarith : _ ≤ 2 * C * (d w u * w z))) hρ0
  have h6 : (w (u - z) + w (-u - z)) / 2 ≤ C * (ρ / (1 + ρ)) * d w u * w z := by
    rw [show C * (ρ / (1 + ρ)) * d w u * w z = ρ * (C * (d w u * w z)) / (1 + ρ) by
      field_simp, le_div_iff₀ hp]
    linarith
  exact h1.trans h6

/-- `q = ½(w(x−y)+w(y−x))`, `o = ½(w(x+y)+w(−x−y))`. -/
noncomputable def qq (w : ℤ → ℝ) (x y : ℤ) : ℝ := (w (x - y) + w (-(x - y))) / 2
noncomputable def oo (w : ℤ → ℝ) (x y : ℤ) : ℝ := (w (x + y) + w (-(x + y))) / 2

theorem Hyp.qo (H : Hyp w C) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    qq w x y + oo w x y ≤ C * (w x * w y) := by
  have h := H.pair' hx hy
  unfold D at h; unfold qq oo
  rw [show -(x - y) = y - x by ring, show -(x + y) = -x - y by ring]; linarith

theorem Hyp.qq_nonneg (H : Hyp w C) (x y : ℤ) : 0 ≤ qq w x y := by
  unfold qq; linarith [H.nn (x - y), H.nn (-(x - y))]

theorem Hyp.oo_nonneg (H : Hyp w C) (x y : ℤ) : 0 ≤ oo w x y := by
  unfold oo; linarith [H.nn (x + y), H.nn (-(x + y))]

theorem d_le_oo (w : ℤ → ℝ) (x y : ℤ) : d w (x + y) ≤ oo w x y := by
  have := d_le w (x + y); have := d_le' w (x + y); unfold oo; linarith

theorem Od_zero : Od 0 = 0 := by rw [Od, neg_zero, sub_self, smul_zero]

theorem HypG.shift' (H : HypG w C g) (u : ℤ) {z : ℤ} (hz : z ≠ 0) :
    wn w (Od u * e (-z)) ≤ g * d w u * w z := by
  by_cases hu : u = 0
  · subst hu; rw [Od_zero, zero_mul, wn_zero]
    exact mul_nonneg (mul_nonneg H.g0 (d_pos H.one_le 0).le) (H.nn z)
  · exact H.shift u z hu hz

/-- Dữ liệu của tích `Y = E + O` các cặp. `bad`: mọi cặp đều có `q > w(x)w(y)`, khi đó `b ≤ a`. -/
def InvG (w : ℤ → ℝ) (g : ℝ) (z : ℤ) (Y : L) (B : ℝ) (bad : Prop) : Prop :=
  ∃ (E O : L) (a b : ℝ), Y = E + O ∧ refl E = E ∧ refl O = -O ∧ 0 ≤ a ∧ 0 ≤ b ∧ wn w E ≤ a ∧
    wn w O ≤ b ∧ wn w (O * e (-z)) ≤ g * b * w z ∧ a + b ≤ B ∧ (bad → b ≤ a)

/-- Thêm một cặp vào tích. -/
theorem HypG.step (H : HypG w C g) {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) {Y : L}
    {B : ℝ} {bad bad' : Prop} (hb : bad' → bad ∧ oo w x y ≤ qq w x y) (h : InvG w g z Y B bad) :
    InvG w g z (hp (hp (e x) (e y)) Y) (C * (w x * w y) * B) bad' := by
  obtain ⟨E, O, a, b, hY, hE, hO, ha, hb0, hEa, hOb, hOz, hab, hbad⟩ := h
  have nn := H.nn
  have q0 := H.qq_nonneg x y
  have o0 := H.oo_nonneg x y
  have hqo := H.qo hx hy
  have e1 : wn w (Ev (x - y)) ≤ qq w x y := wn_Ev nn (x - y)
  have o1 : wn w (Od (x + y)) ≤ oo w x y := wn_Od nn (x + y)
  have nE := wn_nonneg nn E
  have nO := wn_nonneg nn O
  refine ⟨Ev (x - y) * E - Od (x + y) * O, Ev (x - y) * O + Od (x + y) * E,
    qq w x y * a + oo w x y * b, qq w x y * b + oo w x y * a, ?_, ?_, ?_, by positivity,
    by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp_split, hY]; exact split_hp (refl_Ev _) (refl_Od _) hE hO
  · simp only [map_sub, map_mul, refl_Ev, refl_Od, hE, hO]; ring
  · simp only [map_add, map_mul, refl_Ev, refl_Od, hE, hO]; ring
  · have := wn_sub_le nn (Ev (x - y) * E) (Od (x + y) * O)
    have := (wn_mul_le nn H.sub (Ev (x - y)) E).trans (mul_le_mul e1 hEa nE q0)
    have := (wn_mul_le nn H.sub (Od (x + y)) O).trans (mul_le_mul o1 hOb nO o0)
    linarith
  · have := wn_add_le nn (Ev (x - y) * O) (Od (x + y) * E)
    have := (wn_mul_le nn H.sub (Ev (x - y)) O).trans (mul_le_mul e1 hOb nO q0)
    have := (wn_mul_le nn H.sub (Od (x + y)) E).trans (mul_le_mul o1 hEa nE o0)
    linarith
  · have s := H.shift' (x + y) hz
    have s' : wn w (Od (x + y) * e (-z)) ≤ g * oo w x y * w z :=
      s.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d_le_oo w x y) H.g0) (nn z))
    rw [show (Ev (x - y) * O + Od (x + y) * E) * e (-z) =
      Ev (x - y) * (O * e (-z)) + E * (Od (x + y) * e (-z)) by ring]
    have a1 := wn_add_le nn (Ev (x - y) * (O * e (-z))) (E * (Od (x + y) * e (-z)))
    have a2 := (wn_mul_le nn H.sub (Ev (x - y)) (O * e (-z))).trans
      (mul_le_mul e1 hOz (wn_nonneg nn _) q0)
    have a3 := (wn_mul_le nn H.sub E (Od (x + y) * e (-z))).trans
      (mul_le_mul hEa s' (wn_nonneg nn _) ha)
    calc _ ≤ qq w x y * (g * b * w z) + a * (g * oo w x y * w z) := by linarith
      _ = _ := by ring
  · calc _ = (qq w x y + oo w x y) * (a + b) := by ring
      _ ≤ _ := mul_le_mul hqo hab (by linarith) (by linarith)
  · intro h
    obtain ⟨h1, h2⟩ := hb h
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (hbad h1))]

theorem HypG.inv (H : HypG w C g) {z : ℤ} (hz : z ≠ 0) : ∀ (j : ℕ) (l : List ℤ),
    l.length = 2 * j → (∀ m ∈ l, m ≠ 0) →
      InvG w g z (hpL (l.map e)) (C ^ j * (l.map w).prod) False := by
  intro j
  induction j with
  | zero =>
    intro l h _
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    refine ⟨1, 0, 1, 0, by simp [hpL], map_one _, by simp, zero_le_one, le_rfl, ?_, ?_, ?_, ?_,
      False.elim⟩
    · rw [← e_zero, wn_e, H.zero]
    · rw [wn_zero]
    · rw [zero_mul, wn_zero]; simp
    · simp
  | succ j ih =>
    intro l h hnz
    match l, h, hnz with
    | x :: y :: l, h, hnz =>
      have hl : l.length = 2 * j := by simp only [List.length_cons] at h; omega
      have I := H.step (hnz x (by simp)) (hnz y (by simp)) hz (bad' := False) False.elim
        (ih l hl fun m hm => hnz m (by simp [hm]))
      simp only [List.map_cons, hpL, List.prod_cons]
      rw [← hp_assoc]
      convert I using 1
      ring
    | [_], h, _ => simp only [List.length_cons, List.length_nil] at h; omega
    | [], h, _ => simp only [List.length_nil] at h; omega

/-- Hoặc có một cặp (sau khi hoán vị) với `q ≤ w(x)w(y)`, hoặc `b ≤ a`. -/
theorem HypG.dich (H : HypG w C g) (hC2 : C ≤ 2) {z : ℤ} (hz : z ≠ 0) : ∀ (j : ℕ) (l : List ℤ),
    l.length = 2 * j → (∀ m ∈ l, m ≠ 0) →
      (∃ x y l', l.Perm (x :: y :: l') ∧ qq w x y ≤ w x * w y) ∨
      InvG w g z (hpL (l.map e)) (C ^ j * (l.map w).prod) True := by
  intro j
  induction j with
  | zero =>
    intro l h _
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    right
    refine ⟨1, 0, 1, 0, by simp [hpL], map_one _, by simp, zero_le_one, le_rfl, ?_, ?_, ?_, ?_,
      fun _ => zero_le_one⟩
    · rw [← e_zero, wn_e, H.zero]
    · rw [wn_zero]
    · rw [zero_mul, wn_zero]; simp
    · simp
  | succ j ih =>
    intro l h hnz
    match l, h, hnz with
    | x :: y :: l, h, hnz =>
      have hl : l.length = 2 * j := by simp only [List.length_cons] at h; omega
      have hx := hnz x (by simp)
      have hy := hnz y (by simp)
      by_cases hq : qq w x y ≤ w x * w y
      · exact Or.inl ⟨x, y, l, List.Perm.refl _, hq⟩
      push Not at hq
      rcases ih l hl fun m hm => hnz m (by simp [hm]) with ⟨x', y', l', hp, hq'⟩ | I
      · refine Or.inl ⟨x', y', l' ++ [x, y], ?_, hq'⟩
        have a : (x :: y :: l).Perm ([x, y] ++ (x' :: y' :: l')) :=
          (List.Perm.refl [x, y]).append hp
        exact a.trans List.perm_append_comm
      · right
        have hqo := H.qo hx hy
        have hW : 0 ≤ w x * w y := mul_nonneg (H.nn x) (H.nn y)
        have ho : oo w x y ≤ qq w x y := by nlinarith
        have I' := H.step hx hy hz (bad' := True) (fun _ => ⟨trivial, ho⟩) I
        simp only [List.map_cons, hpL, List.prod_cons]
        rw [← hp_assoc]
        convert I' using 1
        ring
    | [_], h, _ => simp only [List.length_cons, List.length_nil] at h; omega
    | [], h, _ => simp only [List.length_nil] at h; omega

/-- `‖Y ⋆ e_z‖ ≤ (a + g b) w(z)`. -/
theorem InvG.bound (hw : ∀ n, 0 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n) {z : ℤ} {Y : L}
    {B : ℝ} {bad : Prop} (h : InvG w g z Y B bad) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ B ∧ (bad → b ≤ a) ∧
      wn w (hp Y (e z)) ≤ (a + g * b) * w z := by
  obtain ⟨E, O, a, b, rfl, hE, hO, ha, hb, hEa, hOb, hOz, hab, hbad⟩ := h
  refine ⟨a, b, ha, hb, hab, hbad, ?_⟩
  rw [hp_add_left, hp_even hE, hp_odd hO, refl_e]
  have h1 := wn_add_le hw (E * e z) (O * e (-z))
  have h2 := wn_mul_le hw hsub E (e z)
  rw [wn_e] at h2
  have h3 := mul_le_mul_of_nonneg_right hEa (hw z)
  linarith

/-- Tích lẻ bậc `2j+1`, `j ≥ 1`: tỉ số không quá `C^{j−1} max(C, C−1+g)`. -/
theorem HypG.odd (H : HypG w C g) (hC2 : C ≤ 2) (j : ℕ) {z : ℤ} (hz : z ≠ 0) (l : List ℤ)
    (hl : l.length = 2 * (j + 1)) (hnz : ∀ m ∈ l, m ≠ 0) :
    wn w (hp (hpL (l.map e)) (e z)) ≤ C ^ j * max C (C - 1 + g) * ((l.map w).prod * w z) := by
  have nn := H.nn
  have hC := H.C1
  have hC0 : 0 ≤ C := by linarith
  have hP0 := prodw_nonneg nn l
  have wz := nn z
  have hCj : 0 ≤ C ^ j := pow_nonneg hC0 j
  rcases le_or_gt g 1 with hg | hg
  · -- `g ≤ 1`
    obtain ⟨a, b, ha, hb, hab, -, h⟩ := (H.inv hz (j + 1) l hl hnz).bound nn H.sub
    refine h.trans ?_
    have h1 : a + g * b ≤ C ^ (j + 1) * (l.map w).prod := by nlinarith
    calc _ ≤ C ^ (j + 1) * (l.map w).prod * w z := mul_le_mul_of_nonneg_right h1 wz
      _ = C ^ j * C * ((l.map w).prod * w z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hCj)
          (mul_nonneg hP0 wz)
  suffices h : wn w (hp (hpL (l.map e)) (e z)) ≤ C ^ j * (C - 1 + g) * ((l.map w).prod * w z) from
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hCj)
      (mul_nonneg hP0 wz))
  rcases H.dich hC2 hz (j + 1) l hl hnz with ⟨x, y, l', hp', hq⟩ | I
  · -- có cặp với `q ≤ W`
    rw [hpL_perm (hp'.map e), (hp'.map w).prod_eq]
    have hx := hnz x (hp'.mem_iff.2 (by simp))
    have hy := hnz y (hp'.mem_iff.2 (by simp))
    have hl' : l'.length = 2 * j := by
      have := hp'.length_eq; simp only [List.length_cons] at this; omega
    obtain ⟨E, O, a, b, hY, hE, hO, ha, hb, hEa, hOb, hOz, hab, -⟩ :=
      H.inv hz j l' hl' fun m hm => hnz m (hp'.mem_iff.2 (by simp [hm]))
    simp only [List.map_cons, hpL, List.prod_cons]
    rw [← hp_assoc]
    set W := w x * w y with hW
    have hWn : 0 ≤ W := mul_nonneg (nn x) (nn y)
    set q := qq w x y
    set o := oo w x y
    set δ := d w (x + y)
    have q0 : 0 ≤ q := H.qq_nonneg x y
    have o0 : 0 ≤ o := H.oo_nonneg x y
    have hqo : q + o ≤ C * W := H.qo hx hy
    have hδo : δ ≤ o := d_le_oo w x y
    have hδW : δ ≤ W := (d_le w (x + y)).trans (H.sub x y)
    have e1 : wn w (Ev (x - y)) ≤ q := wn_Ev nn (x - y)
    have o1 : wn w (Od (x + y)) ≤ o := wn_Od nn (x + y)
    have s := H.shift' (x + y) hz
    have eq : hp (hp (hp (e x) (e y)) (hpL (l'.map e))) (e z) =
        E * (Ev (x - y) * e z + Od (x + y) * e (-z)) +
          (Ev (x - y) * (O * e (-z)) - O * (Od (x + y) * e z)) := by
      rw [hp_split, hY, split_hp (refl_Ev _) (refl_Od _) hE hO, hp_add_left, hp_even, hp_odd,
        refl_e]
      · ring
      · simp only [map_add, map_mul, refl_Ev, hE, hO, refl_Od]; ring
      · simp only [map_sub, map_mul, refl_Ev, hE, hO, refl_Od]; ring
    rw [eq]
    have p1 : wn w (Ev (x - y) * e z) ≤ q * w z := by
      have := wn_mul_le nn H.sub (Ev (x - y)) (e z); rw [wn_e] at this
      exact this.trans (mul_le_mul_of_nonneg_right e1 wz)
    have p2 : wn w (Od (x + y) * e z) ≤ o * w z := by
      have := wn_mul_le nn H.sub (Od (x + y)) (e z); rw [wn_e] at this
      exact this.trans (mul_le_mul_of_nonneg_right o1 wz)
    have n1 : wn w (Ev (x - y) * e z + Od (x + y) * e (-z)) ≤ (q + g * δ) * w z := by
      have := wn_add_le nn (Ev (x - y) * e z) (Od (x + y) * e (-z)); linarith
    have m1 := (wn_mul_le nn H.sub E _).trans (mul_le_mul hEa n1 (wn_nonneg nn _) ha)
    have m2 := (wn_mul_le nn H.sub (Ev (x - y)) _).trans (mul_le_mul e1 hOz (wn_nonneg nn _) q0)
    have m3 := (wn_mul_le nn H.sub O _).trans (mul_le_mul hOb p2 (wn_nonneg nn _) hb)
    have m4 := wn_add_le nn (E * (Ev (x - y) * e z + Od (x + y) * e (-z)))
      (Ev (x - y) * (O * e (-z)) - O * (Od (x + y) * e z))
    have m5 := wn_sub_le nn (Ev (x - y) * (O * e (-z))) (O * (Od (x + y) * e z))
    have k1 : q + g * δ ≤ (C - 1 + g) * W := by
      have := mul_le_mul_of_nonneg_left hδW (by linarith : 0 ≤ g - 1); linarith
    have k2 : o + q * g ≤ (C - 1 + g) * W := by
      have := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ g - 1); linarith
    have k1' := mul_le_mul_of_nonneg_left k1 (mul_nonneg ha wz)
    have k2' := mul_le_mul_of_nonneg_left k2 (mul_nonneg hb wz)
    have k3 := mul_le_mul_of_nonneg_left hab
      (mul_nonneg (mul_nonneg (by linarith : 0 ≤ C - 1 + g) hWn) wz)
    calc _ ≤ a * ((q + g * δ) * w z) + (q * (g * b * w z) + b * (o * w z)) := by linarith
      _ = a * w z * (q + g * δ) + b * w z * (o + q * g) := by ring
      _ ≤ (C - 1 + g) * W * w z * (a + b) := by linarith
      _ ≤ _ := k3
      _ = _ := by rw [hW]; ring
  · -- mọi cặp có `q > W`: `b ≤ a`
    obtain ⟨a, b, ha, hb, hab, hba, h⟩ := I.bound nn H.sub
    have hba := hba trivial
    refine h.trans ?_
    set P := (l.map w).prod
    have h0 : 0 ≤ C ^ j * P := mul_nonneg hCj hP0
    have h1 : b ≤ C ^ j * P := by
      have : C ^ (j + 1) * P ≤ 2 * (C ^ j * P) := by
        rw [pow_succ]; nlinarith
      linarith
    have h2 : a + g * b ≤ C ^ j * (C - 1 + g) * P := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ g - 1)
      rw [pow_succ] at hab
      linarith
    calc _ ≤ C ^ j * (C - 1 + g) * P * w z := mul_le_mul_of_nonneg_right h2 wz
      _ = _ := by ring

/-- `m = max{√C, (C−1+g)^{1/3}}` là một hằng số của (norm). -/
theorem HypG.mem (H : HypG w C g) (hC2 : C ≤ 2) :
    max (Real.sqrt C) ((C - 1 + g) ^ ((1 : ℝ) / 3)) ∈ KBounds w := by
  have hC := H.C1
  have hC0 : 0 ≤ C := by linarith
  have hs : 1 ≤ Real.sqrt C := Real.one_le_sqrt.2 hC
  have hg0 : 0 ≤ C - 1 + g := by linarith [H.g0]
  set M := max (Real.sqrt C) ((C - 1 + g) ^ ((1 : ℝ) / 3))
  have hM1 : 1 ≤ M := hs.trans (le_max_left _ _)
  have hM0 : 0 ≤ M := by linarith
  have hMs : ∀ i, C ^ i ≤ M ^ (2 * i) := fun i => by
    rw [← sqrt_pow_even hC0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) _
  have hM3 : max C (C - 1 + g) ≤ M ^ 3 := by
    refine max_le ?_ ((root_le_iff (k := 3) hg0 hM0 (by norm_num)).1
      (by exact_mod_cast le_max_right (Real.sqrt C) _))
    have h1 := hMs 1
    rw [pow_one] at h1
    exact h1.trans (pow_le_pow_right₀ hM1 (by norm_num))
  refine mem_KBounds_of_nz H.nn H.zero hM1 fun ms hnz => ?_
  have hP0 := prodw_nonneg H.nn ms
  rcases Nat.even_or_odd' ms.length with ⟨j, hj | hj⟩
  · refine ((H.inv_even j ms hj hnz).norm_le H.nn).trans (mul_le_mul_of_nonneg_right ?_ hP0)
    rw [hj]; exact hMs j
  · match ms, hj, hnz with
    | z :: l, hj, hnz =>
      have hl : l.length = 2 * j := by simp only [List.length_cons] at hj; omega
      have hz := hnz z (by simp)
      have hP := mul_nonneg (prodw_nonneg H.nn l) (H.nn z)
      simp only [List.map_cons, hpL, List.prod_cons, List.length_cons, hl]
      rw [hp_comm]
      cases j with
      | zero =>
        have : l = [] := List.length_eq_zero_iff.1 (by omega)
        subst this
        simp only [List.map_nil, hpL, hp_one_left, wn_e, List.prod_nil, mul_one, Nat.mul_zero,
          Nat.zero_add, pow_one]
        exact le_mul_of_one_le_left (H.nn z) hM1
      | succ j =>
        refine (H.odd hC2 j hz l hl fun m hm => hnz m (by simp [hm])).trans ?_
        calc _ ≤ M ^ (2 * j) * M ^ 3 * ((l.map w).prod * w z) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hMs j) hM3
                (le_max_of_le_left hC0) (pow_nonneg hM0 _)) hP
          _ = _ := by ring

/-- [Hệ quả 3.7] `K_w ≤ max{√C, (C−1+Cη)^{1/3}}` khi `1 ≤ C_w ≤ 2`, `η = ρ_w/(1+ρ_w)`. -/
theorem cor_Ceta (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hC : IsLeast (bilinBounds w) C) (hC2 : C ≤ 2) (hρ : IsLUB (rhoSet w) ρ) {K : ℝ}
    (hK : IsLeast (KBounds w) K) :
    K ≤ max (Real.sqrt C) ((C - 1 + C * (ρ / (1 + ρ))) ^ ((1 : ℝ) / 3)) := by
  have H := Hyp.of_least hw hw0 hsub hC
  exact hK.2 ((HypG.of H (zero_le_one.trans (one_le_rho hw hρ)) (le_rho_mul hw hρ)).mem hC2)

/-- [Hệ quả 3.7] `K_w = √C` khi `Cη ≤ 1` (và `C_w ≤ 2`). -/
theorem cor_Ceta_eq (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hC : IsLeast (bilinBounds w) C) (hC2 : C ≤ 2) (hρ : IsLUB (rhoSet w) ρ)
    (hη : C * (ρ / (1 + ρ)) ≤ 1) {K : ℝ} (hK : IsLeast (KBounds w) K) : K = Real.sqrt C := by
  have H := Hyp.of_least hw hw0 hsub hC
  have hC0 : 0 ≤ C := by linarith [H.C1]
  have hs : 1 ≤ Real.sqrt C := Real.one_le_sqrt.2 H.C1
  have hg0 := (HypG.of H (zero_le_one.trans (one_le_rho hw hρ)) (le_rho_mul hw hρ)).g0
  refine le_antisymm ((cor_Ceta hw hw0 hsub hC hC2 hρ hK).trans (max_le le_rfl ?_))
    (odd_univ hw hw0 hsub hC hK).1
  refine (root_le_iff (k := 3) (by linarith [H.C1]) (by linarith) (by norm_num) |>.2 ?_ :
    (C - 1 + C * (ρ / (1 + ρ))) ^ ((1 : ℝ) / (3 : ℕ)) ≤ Real.sqrt C) |> fun h => by exact_mod_cast h
  have h2 : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC0
  have : Real.sqrt C ^ 2 ≤ Real.sqrt C ^ 3 := pow_le_pow_right₀ hs (by norm_num)
  linarith

end S2S3a.OddUniv

#print axioms S2S3a.OddUniv.cor_Ceta
#print axioms S2S3a.OddUniv.cor_Ceta_eq
