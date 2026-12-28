import KQ2_2_DinhLy_bilin

/-!
# Định lý 3.3 (odd:sharp), kèm cận trên của `ν₃` dùng cho Mệnh đề 3.6

* `nu3_le`: nếu `C_w = C` thì `‖u ⋆ v ⋆ t‖ ≤ (2C − 1)‖u‖‖v‖‖t‖`.
* `nu3_strict`: `ν₃ ≤ max(C, C − 1 + Cρ/(1+ρ)) < 2C − 1` khi `C > 1`.
* `odd_sharp`: với mọi `c ≥ 1` và `δ > 0` có trọng (odd:weight) đạt `C_w = c` và tỉ số
  `≥ 2c − 1 − δ` trên `e_1 ⋆ e_10 ⋆ e_100`.
-/

open Complex

namespace S2S3a.OddSharp

open S2S3a.Bilin

/-! ## Tích ba nguyên tử -/

theorem hp_sub_left (u u' v : L) : hp (u - u') v = hp u v - hp u' v := by
  simp only [hp, map_sub, sub_mul, mul_sub]; rw [← smul_sub]; congr 1; ring

/-- (odd:triple): `2 e_x ⋆ e_y ⋆ e_z = e_{x+y−z} − e_{−x−y−z} + e_{x−y+z} + e_{−x+y+z}`. -/
theorem hp3_e (x y z : ℤ) :
    hp (hp (e x) (e y)) (e z) =
      (1 / 2 : ℂ) • (e (x + y - z) - e (-x - y - z) + e (x - y + z) + e (-x + y + z)) := by
  rw [hp_e_e, hp_smul_left, hp_sub_left, hp_add_left, hp_add_left, hp_e_e, hp_e_e, hp_e_e,
    hp_e_e]
  simp only [show z - (x + y) = -x - y + z by ring, show -(x + y) - z = -x - y - z by ring,
    show z - (x - y) = -x + y + z by ring, show -(x - y) - z = -x + y - z by ring,
    show y - x + z = -x + y + z by ring, show y - x - z = -x + y - z by ring,
    show z - (y - x) = x - y + z by ring, show -(y - x) - z = x - y - z by ring,
    show z - (-x - y) = x + y + z by ring, show -(-x - y) - z = x + y - z by ring]
  module

/-- Cận tam giác: `‖e_x ⋆ e_y ⋆ e_z‖ ≤ ½ F(x,y,z)`. -/
theorem wn_hp3_le {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (x y z : ℤ) :
    wn w (hp (hp (e x) (e y)) (e z)) ≤
      (w (x + y - z) + w (-x - y - z) + w (x - y + z) + w (-x + y + z)) / 2 := by
  rw [hp3_e, wn_smul]
  have h1 := wn_add_le hw (e (x + y - z) - e (-x - y - z) + e (x - y + z)) (e (-x + y + z))
  have h2 := wn_add_le hw (e (x + y - z) - e (-x - y - z)) (e (x - y + z))
  have h3 := wn_sub_le hw (e (x + y - z)) (e (-x - y - z))
  simp only [wn_e] at h1 h2 h3
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hn]; linarith

/-- Mở rộng ba tuyến tính: cận trên các nguyên tử kéo theo cận cho mọi dãy có giá hữu hạn. -/
theorem tri_of_atoms {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (M : ℝ)
    (h : ∀ x y z, wn w (hp (hp (e x) (e y)) (e z)) ≤ M * w x * w y * w z) (u v t : L) :
    wn w (hp (hp u v) t) ≤ M * wn w u * wn w v * wn w t := by
  have s1 : ∀ x y (t : L), wn w (hp (hp (e x) (e y)) t) ≤ M * w x * w y * wn w t := by
    intro x y t
    exact lin_bound hw (fun t => hp (hp (e x) (e y)) t) (hp_add_right _)
      (fun c t => hp_smul_right c _ t) (M * w x * w y) (h x y) t
  have s2 : ∀ x (v t : L), wn w (hp (hp (e x) v) t) ≤ M * w x * wn w v * wn w t := by
    intro x v t
    have := lin_bound hw (fun v => hp (hp (e x) v) t)
      (fun a b => by simp only [hp_add_right, hp_add_left])
      (fun c a => by simp only [hp_smul_right, hp_smul_left]) (M * w x * wn w t)
      (fun y => by have := s1 x y t; nlinarith [this]) v
    linarith [show M * w x * wn w t * wn w v = M * w x * wn w v * wn w t by ring]
  have := lin_bound hw (fun u => hp (hp u v) t)
    (fun a b => by simp only [hp_add_left])
    (fun c a => by simp only [hp_smul_left]) (M * wn w v * wn w t)
    (fun x => by have := s2 x v t; nlinarith [this]) u
  linarith [show M * wn w v * wn w t * wn w u = M * wn w u * wn w v * wn w t by ring]

/-! ## Ước lượng trọng của bộ ba -/

/-- Bước chính của cận trên (odd:sup) và của Mệnh đề strict: với `x+y ≠ 0`, `z ≠ 0` và
`w(x+y−z) + w(−x−y−z) ≤ 2Cθ d(x+y) w(z)`, ta có
`F(x,y,z) ≤ 2 w(z) [C w(x)w(y) + (Cθ − 1) d(x+y)]`. -/
theorem triple_core {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    {C θ : ℝ} (hpair : ∀ x y, x ≠ 0 → y ≠ 0 → D w x y ≤ 2 * C * d w x * d w y)
    (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hkept : w (x + y - z) + w (-x - y - z) ≤ 2 * C * θ * d w (x + y) * w z) :
    w (x + y - z) + w (-x - y - z) + w (x - y + z) + w (-x + y + z) ≤
      2 * w z * (C * (w x * w y) + (C * θ - 1) * d w (x + y)) := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  have b1 : w (x - y + z) ≤ w (x - y) * w z := hsub _ _
  have b2 : w (-x + y + z) ≤ w (y - x) * w z := by
    have := hsub (y - x) z; rwa [show y - x + z = -x + y + z by ring] at this
  have A2 := hpair x y hx hy
  unfold D at A2
  have dd : d w x * d w y ≤ w x * w y :=
    mul_le_mul (d_le w x) (d_le w y) (d_pos hw y).le (hw' x)
  have hC0 : 0 ≤ C := by
    have := d_pos hw x; have := d_pos hw y
    by_contra hc; push Not at hc
    have : 2 * C * d w x * d w y < 0 := by
      have : 0 < d w x * d w y := by positivity
      nlinarith
    linarith [hw' (x + y), hw' (x - y), hw' (y - x), hw' (-x - y)]
  have u1 : d w (x + y) ≤ w (x + y) := d_le w _
  have u2 : d w (x + y) ≤ w (-x - y) := by
    have := d_le' w (x + y); rwa [show -(x + y) = -x - y by ring] at this
  have hxy : w (x - y) + w (y - x) ≤ 2 * C * (w x * w y) - 2 * d w (x + y) := by
    have : 2 * C * d w x * d w y ≤ 2 * C * (w x * w y) := by
      have := mul_le_mul_of_nonneg_left dd (by linarith : (0:ℝ) ≤ 2 * C); linarith
    linarith
  have hz := hw' z
  have := mul_le_mul_of_nonneg_right hxy hz
  nlinarith

/-- Trường hợp `θ = 1`: `F(x,y,z) ≤ 2(2C−1) w(x)w(y)w(z)` (với `x+y ≠ 0`). -/
theorem triple_bound {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    {C : ℝ} (hC1 : 1 ≤ C)
    (hpair : ∀ x y, x ≠ 0 → y ≠ 0 → D w x y ≤ 2 * C * d w x * d w y)
    (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x + y ≠ 0) :
    w (x + y - z) + w (-x - y - z) + w (x - y + z) + w (-x + y + z) ≤
      2 * (2 * C - 1) * w x * w y * w z := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  have A1 := hpair (x + y) z hxy hz
  unfold D at A1
  rw [show -(x + y) - z = -x - y - z by ring] at A1
  have hkept : w (x + y - z) + w (-x - y - z) ≤ 2 * C * 1 * d w (x + y) * w z := by
    have := mul_le_mul_of_nonneg_left (d_le w z)
      (by have := d_pos hw (x + y); positivity : (0:ℝ) ≤ 2 * C * d w (x + y))
    nlinarith [hw' (x + y + z), hw' (z - (x + y))]
  have h := triple_core hw hsub hpair x y z hx hy hkept
  have hd : d w (x + y) ≤ w x * w y := (d_le w _).trans (hsub x y)
  have h2 := mul_le_mul_of_nonneg_left hd (by linarith : (0:ℝ) ≤ C * 1 - 1)
  have k : C * (w x * w y) + (C * 1 - 1) * d w (x + y) ≤ (2 * C - 1) * (w x * w y) := by
    linarith
  have hz' := hw' z
  have := mul_le_mul_of_nonneg_left k (by linarith : (0:ℝ) ≤ 2 * w z)
  linarith

/-- Trường hợp `θ = η = ρ/(1+ρ)`: `F(x,y,z) ≤ 2 max(C, C−1+Cη) w(x)w(y)w(z)`. -/
theorem triple_bound_eta {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    {C ρ : ℝ} (hC1 : 1 ≤ C) (hρ0 : 0 ≤ ρ) (hρ : ∀ n, w (-n) ≤ ρ * w n)
    (hpair : ∀ x y, x ≠ 0 → y ≠ 0 → D w x y ≤ 2 * C * d w x * d w y)
    (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x + y ≠ 0) :
    w (x + y - z) + w (-x - y - z) + w (x - y + z) + w (-x + y + z) ≤
      2 * max C (C - 1 + C * (ρ / (1 + ρ))) * w x * w y * w z := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  set η := ρ / (1 + ρ) with hη
  have A1 := hpair (x + y) z hxy hz
  unfold D at A1
  rw [show -(x + y) - z = -x - y - z by ring] at A1
  -- hai trọng giữ lại có tổng không quá `η D(x+y,z)`
  have r1 : w (x + y - z) ≤ ρ * w (z - (x + y)) := by
    have := hρ (z - (x + y)); rwa [show -(z - (x + y)) = x + y - z by ring] at this
  have r2 : w (-x - y - z) ≤ ρ * w (x + y + z) := by
    have := hρ (x + y + z); rwa [show -(x + y + z) = -x - y - z by ring] at this
  have hρ1 : 0 < 1 + ρ := by linarith
  have hP : w (x + y - z) + w (-x - y - z) ≤
      η * (w (x + y + z) + w (x + y - z) + w (z - (x + y)) + w (-x - y - z)) := by
    rw [hη, div_mul_eq_mul_div, le_div_iff₀ hρ1]; nlinarith
  have hη0 : 0 ≤ η := div_nonneg hρ0 hρ1.le
  have hkept : w (x + y - z) + w (-x - y - z) ≤ 2 * C * η * d w (x + y) * w z := by
    have h1 := mul_le_mul_of_nonneg_left A1 hη0
    have h2 := mul_le_mul_of_nonneg_left (d_le w z)
      (by have := d_pos hw (x + y); positivity : (0:ℝ) ≤ 2 * C * η * d w (x + y))
    nlinarith
  have h := triple_core hw hsub hpair x y z hx hy hkept
  have hd : d w (x + y) ≤ w x * w y := (d_le w _).trans (hsub x y)
  have hd0 := (d_pos hw (x + y)).le
  have hz' := hw' z
  have hW : 0 ≤ w x * w y := mul_nonneg (hw' x) (hw' y)
  have key : C * (w x * w y) + (C * η - 1) * d w (x + y) ≤
      max C (C - 1 + C * η) * (w x * w y) := by
    by_cases hc : 0 ≤ C * η - 1
    · have := mul_le_mul_of_nonneg_left hd hc
      have := le_max_right C (C - 1 + C * η)
      nlinarith
    · push Not at hc
      have := mul_le_mul_of_nonneg_left hd0 (by linarith : (0:ℝ) ≤ -(C * η - 1))
      have := le_max_left C (C - 1 + C * η)
      nlinarith
  have := mul_le_mul_of_nonneg_left key (by linarith : (0:ℝ) ≤ 2 * w z)
  nlinarith

/-- Ba đối xứng của `F(x,y,z)`. -/
theorem F_perm1 (w : ℤ → ℝ) (x y z : ℤ) :
    w (x + z - y) + w (-x - z - y) + w (x - z + y) + w (-x + z + y) =
      w (x + y - z) + w (-x - y - z) + w (x - y + z) + w (-x + y + z) := by
  rw [show x + z - y = x - y + z by ring, show -x - z - y = -x - y - z by ring,
    show x - z + y = x + y - z by ring, show -x + z + y = -x + y + z by ring]; ring

theorem F_perm2 (w : ℤ → ℝ) (x y z : ℤ) :
    w (y + z - x) + w (-y - z - x) + w (y - z + x) + w (-y + z + x) =
      w (x + y - z) + w (-x - y - z) + w (x - y + z) + w (-x + y + z) := by
  rw [show y + z - x = -x + y + z by ring, show -y - z - x = -x - y - z by ring,
    show y - z + x = x + y - z by ring, show -y + z + x = x - y + z by ring]; ring

/-- Cận trên tích ba nguyên tử với hằng số `K ≥ C`, nhận từ cận của `F` khi `x+y ≠ 0`. -/
theorem atoms3_of {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) {C K : ℝ}
    (hC1 : 1 ≤ C) (hCK : C ≤ K)
    (hpair : ∀ x y, x ≠ 0 → y ≠ 0 → D w x y ≤ 2 * C * d w x * d w y)
    (hF : ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y ≠ 0 →
      w (x + y - z) + w (-x - y - z) + w (x - y + z) + w (-x + y + z) ≤ 2 * K * w x * w y * w z)
    (x y z : ℤ) : wn w (hp (hp (e x) (e y)) (e z)) ≤ K * w x * w y * w z := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  have hCb : C ∈ bilinBounds w := mem_bilinBounds_of hw hw0 hC1 (by
    rintro r ⟨a, b, ha, hb, rfl⟩
    have := hpair a b ha hb
    have := d_pos hw a; have := d_pos hw b
    rw [div_le_iff₀ (by positivity)]; linarith)
  have two : ∀ a b : ℤ, wn w (hp (e a) (e b)) ≤ K * w a * w b := by
    intro a b
    have := hCb (e a) (e b)
    rw [wn_e, wn_e] at this
    have := mul_le_mul_of_nonneg_right hCK (mul_nonneg (hw' a) (hw' b))
    nlinarith
  by_cases hx : x = 0
  · subst hx; rw [e_zero, hp_one_left, hw0]
    have := two y z; linarith
  by_cases hy : y = 0
  · subst hy; rw [e_zero, hp_one_right, hw0]
    have := two x z; linarith
  by_cases hz : z = 0
  · subst hz; rw [e_zero, hp_one_right, hw0]
    have := two x y; linarith
  refine (wn_hp3_le hw' x y z).trans ?_
  by_cases h1 : x + y ≠ 0
  · have := hF x y z hx hy hz h1; linarith
  push Not at h1
  by_cases h2 : x + z ≠ 0
  · have := hF x z y hx hz hy h2; rw [F_perm1] at this; linarith
  push Not at h2
  have h3 : y + z ≠ 0 := by omega
  have := hF y z x hy hz hx h3; rw [F_perm2] at this; linarith

/-- [Định lý odd:sharp] Cận trên: với `C = C_w` (hữu hạn), `ν₃ ≤ 2C − 1`, tức
`‖u ⋆ v ⋆ t‖_{1,w} ≤ (2C−1)‖u‖‖v‖‖t‖` với mọi dãy có giá hữu hạn. -/
theorem nu3_le {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) {C : ℝ} (hC : IsLeast (bilinBounds w) C)
    (u v t : L) : wn w (hp (hp u v) t) ≤ (2 * C - 1) * wn w u * wn w v * wn w t := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  obtain ⟨hC1, hr⟩ := ratio_le_of_mem hw hw0 hC.1
  have hpair : ∀ x y, x ≠ 0 → y ≠ 0 → D w x y ≤ 2 * C * d w x * d w y := by
    intro x y hx hy
    have h := hr _ ⟨x, y, hx, hy, rfl⟩
    have := d_pos hw x; have := d_pos hw y
    rw [div_le_iff₀ (by positivity)] at h; linarith
  apply tri_of_atoms hw' _ _ u v t
  exact atoms3_of hw hw0 hC1 (by linarith) hpair
    (fun x y z hx hy hz hxy => triple_bound hw hsub hC1 hpair x y z hx hy hz hxy)

/-- [Mệnh đề strict] Với `C = C_w`, `ρ = ρ_w` và `η = ρ/(1+ρ)`:
`ν₃ ≤ max{C, C − 1 + Cη}`, và `max{C, C−1+Cη} < 2C − 1` khi `C > 1`; do đó `ν₃ < 2C − 1`. -/
theorem nu3_strict {w : ℤ → ℝ} (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1)
    (hsub : ∀ m n, w (m + n) ≤ w m * w n) {C : ℝ} (hC : IsLeast (bilinBounds w) C)
    {ρ : ℝ} (hρ : IsLUB (rhoSet w) ρ) :
    (∀ u v t : L, wn w (hp (hp u v) t) ≤
      max C (C - 1 + C * (ρ / (1 + ρ))) * wn w u * wn w v * wn w t) ∧
    (1 < C → max C (C - 1 + C * (ρ / (1 + ρ))) < 2 * C - 1) := by
  have hw' : ∀ n, 0 ≤ w n := fun n => le_trans zero_le_one (hw n)
  obtain ⟨hC1, hr⟩ := ratio_le_of_mem hw hw0 hC.1
  have hρ1 := one_le_rho hw hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hpair : ∀ x y, x ≠ 0 → y ≠ 0 → D w x y ≤ 2 * C * d w x * d w y := by
    intro x y hx hy
    have h := hr _ ⟨x, y, hx, hy, rfl⟩
    have := d_pos hw x; have := d_pos hw y
    rw [div_le_iff₀ (by positivity)] at h; linarith
  refine ⟨fun u v t => ?_, fun h1 => ?_⟩
  · apply tri_of_atoms hw' _ _ u v t
    exact atoms3_of hw hw0 hC1 (le_max_left _ _) hpair
      (fun x y z hx hy hz hxy =>
        triple_bound_eta hw hsub hC1 hρ0 (le_rho_mul hw hρ) hpair x y z hx hy hz hxy)
  · have hη : ρ / (1 + ρ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact max_lt (by linarith) (by nlinarith)


/-! ## Định lý odd:sharp — dựng trọng (odd:weight)

`g = (1, 10, 100)`, `G = 111`. Lớp của một chỉ số:
`0` (`n = 0`), `1` (`g_i`), `2` (`−g_i`), `3` (`±(g_i+g_j)`, `i ≤ j`), `4` (`g_i − g_j`, `i ≠ j`),
`5` (`−G`), `6` (`G − 2g_i`), `7` (còn lại). -/

def P1 : List ℤ := [1, 10, 100]
def N1 : List ℤ := [-1, -10, -100]
def S2 : List ℤ := [2, 20, 200, 11, 101, 110, -2, -20, -200, -11, -101, -110]
def S2d : List ℤ := [-9, -99, -90, 9, 99, 90]
def S6 : List ℤ := [109, 91, -89]
def Ls : List ℤ := P1 ++ N1 ++ S2 ++ S2d

def cls (n : ℤ) : ℕ :=
  if n = 0 then 0 else if n ∈ P1 then 1 else if n ∈ N1 then 2 else if n ∈ S2 then 3
  else if n ∈ S2d then 4 else if n = -111 then 5 else if n ∈ S6 then 6 else 7

/-- bậc của lớp. -/
def dg (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k ≤ 2 then 1 else if k ≤ 4 then 2 else 3

theorem cls_eq_zero (n : ℤ) : cls n = 0 ↔ n = 0 := by
  unfold cls; split_ifs <;> simp_all

theorem cls_le (n : ℤ) : cls n ≤ 7 := by
  unfold cls; split_ifs <;> omega

theorem cls_big (n : ℤ) (h0 : n ≠ 0) (h : n ∉ Ls) : 5 ≤ cls n := by
  simp only [Ls, List.mem_append, not_or] at h
  unfold cls; split_ifs <;> simp_all

/-- Tham số: `t = c − 1 > 0`, `0 < ε < min(1, t, t²)` (tức `ε < min(r, t²)`), `2b ≤ ε² A`. -/
structure Par where
  t : ℝ
  ε : ℝ
  A : ℝ
  ht : 0 < t
  hε0 : 0 < ε
  hε1 : ε < 1
  hεt : ε < t
  hεt2 : ε < t ^ 2
  hA : 2 * (t + 2) ≤ ε ^ 2 * A

namespace Par

variable (P : Par)

/-- `c = t + 1`, `b = c + 1 = t + 2`. -/
def c : ℝ := P.t + 1

/-- hệ số của lớp: `1, 1, b, 1, t, b − 2ε, t, ε`. -/
def co (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then 1 else if k = 2 then P.t + 2 else if k = 3 then 1
  else if k = 4 then P.t else if k = 5 then P.t + 2 - 2 * P.ε else if k = 6 then P.t else P.ε

/-- giá trị của trọng trên một lớp: `co k · A^{dg k}`. -/
def val (k : ℕ) : ℝ := P.co k * P.A ^ dg k

/-- Trọng (odd:weight). -/
def wt (n : ℤ) : ℝ := P.val (cls n)

theorem A_pos : 0 < P.A := by
  have h := P.hA; have := P.ht; have := P.hε0
  by_contra hc; push Not at hc
  have : P.ε ^ 2 * P.A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
  linarith

theorem eps_sq_lt : P.ε ^ 2 < 1 := by
  have := P.hε0; have := P.hε1; nlinarith

theorem A_ge : 4 ≤ P.A := by
  have h := P.hA; have := P.ht; have := P.A_pos; have := P.eps_sq_lt
  nlinarith

theorem one_le_A : 1 ≤ P.A := by linarith [P.A_ge]

theorem epsA : 2 * (P.t + 2) ≤ P.ε * P.A := by
  have h := P.hA; have := P.A_pos; have := P.hε0; have := P.hε1
  have : P.ε ^ 2 * P.A ≤ P.ε * P.A := by
    have : P.ε ^ 2 ≤ P.ε := by nlinarith
    exact mul_le_mul_of_nonneg_right this P.A_pos.le
  linarith

theorem tA : 2 * (P.t + 2) ≤ P.t * P.A :=
  P.epsA.trans (mul_le_mul_of_nonneg_right P.hεt.le P.A_pos.le)

theorem co_le (k : ℕ) : P.co k ≤ P.t + 2 := by
  have := P.ht; have := P.hε0; have := P.hε1
  unfold co; split_ifs <;> linarith

theorem co_ge (k : ℕ) : P.ε ≤ P.co k := by
  have := P.ht; have := P.hε0; have := P.hε1; have := P.hεt
  unfold co; split_ifs <;> linarith

theorem pow_mono {m n : ℕ} (h : m ≤ n) : P.A ^ m ≤ P.A ^ n :=
  pow_le_pow_right₀ P.one_le_A h

theorem val_le (k : ℕ) : P.val k ≤ (P.t + 2) * P.A ^ dg k :=
  mul_le_mul_of_nonneg_right (P.co_le k) (pow_nonneg P.A_pos.le _)

theorem val_ge (k : ℕ) : P.ε * P.A ^ dg k ≤ P.val k :=
  mul_le_mul_of_nonneg_right (P.co_ge k) (pow_nonneg P.A_pos.le _)

theorem dg_le (k : ℕ) : dg k ≤ 3 := by unfold dg; split_ifs <;> omega

theorem val_le_top (k : ℕ) : P.val k ≤ (P.t + 2) * P.A ^ 3 :=
  (P.val_le k).trans (mul_le_mul_of_nonneg_left (P.pow_mono (dg_le k)) (by linarith [P.ht]))

theorem val_nonneg (k : ℕ) : 0 ≤ P.val k :=
  le_trans (mul_nonneg P.hε0.le (pow_nonneg P.A_pos.le _)) (P.val_ge k)

theorem val_ge_one (k : ℕ) : 1 ≤ P.val k := by
  by_cases hk : k = 0
  · subst hk; simp [val, co, dg]
  · have hd : 1 ≤ dg k := by unfold dg; split_ifs <;> omega
    have h1 := P.val_ge k
    have h2 : P.ε * P.A ^ 1 ≤ P.ε * P.A ^ dg k :=
      mul_le_mul_of_nonneg_left (P.pow_mono hd) P.hε0.le
    have := P.epsA; have := P.ht
    rw [pow_one] at h2; linarith

theorem wt_zero : P.wt 0 = 1 := by simp [wt, cls, val, co, dg]

theorem wt_ge_one (n : ℤ) : 1 ≤ P.wt n := P.val_ge_one _

theorem wt_ge_epsA (n : ℤ) (hn : n ≠ 0) : P.ε * P.A ≤ P.wt n := by
  have hk : cls n ≠ 0 := fun h => hn ((cls_eq_zero n).1 h)
  have hd : 1 ≤ dg (cls n) := by unfold dg; split_ifs <;> omega
  have := mul_le_mul_of_nonneg_left (P.pow_mono hd) P.hε0.le
  rw [pow_one] at this
  exact this.trans (P.val_ge _)

theorem wt_big (n : ℤ) (h0 : n ≠ 0) (h : n ∉ Ls) : P.ε * P.A ^ 3 ≤ P.wt n := by
  have h5 := cls_big n h0 h
  have hd : dg (cls n) = 3 := by unfold dg; split_ifs <;> omega
  have := P.val_ge (cls n); rw [hd] at this; exact this

/-! ### Kiểm tra hữu hạn và các bất đẳng thức theo lớp -/

/-- Bất đẳng thức `D(x,y) ≤ 2c w(x)w(y)` theo chữ ký lớp. -/
def SigIneq (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  P.val s.2.2.1 + P.val s.2.2.2.1 + P.val s.2.2.2.2.1 + P.val s.2.2.2.2.2 ≤
    2 * P.c * P.val s.1 * P.val s.2.1

/-- Bất đẳng thức dưới nhân theo lớp. -/
def TriIneq (s : ℕ × ℕ × ℕ) : Prop := P.val s.2.2 ≤ P.val s.1 * P.val s.2.1

end Par

def maxdg4 (a b c d : ℕ) : ℕ := max (max (dg a) (dg b)) (max (dg c) (dg d))


def tightSig : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 3, 0, 0, 3),
    (1, 1, 3, 4, 4, 3),
    (1, 2, 0, 3, 3, 0),
    (1, 2, 4, 3, 3, 4),
    (1, 3, 2, 7, 7, 1),
    (1, 3, 7, 2, 1, 7),
    (1, 3, 7, 7, 5, 6),
    (1, 3, 7, 7, 6, 5),
    (1, 3, 7, 7, 7, 7),
    (1, 4, 1, 7, 7, 2),
    (1, 4, 6, 6, 7, 7),
    (1, 4, 7, 1, 2, 7),
    (2, 1, 0, 3, 3, 0),
    (2, 1, 4, 3, 3, 4),
    (2, 2, 3, 0, 0, 3),
    (2, 2, 3, 4, 4, 3),
    (2, 3, 1, 7, 7, 2),
    (2, 3, 5, 6, 7, 7),
    (2, 3, 6, 5, 7, 7),
    (2, 3, 7, 1, 2, 7),
    (2, 3, 7, 7, 7, 7),
    (2, 4, 2, 7, 7, 1),
    (2, 4, 7, 2, 1, 7),
    (2, 4, 7, 7, 6, 6),
    (3, 1, 2, 7, 7, 1),
    (3, 1, 7, 1, 2, 7),
    (3, 1, 7, 5, 7, 6),
    (3, 1, 7, 6, 7, 5),
    (3, 1, 7, 7, 7, 7),
    (3, 2, 1, 7, 7, 2),
    (3, 2, 5, 7, 6, 7),
    (3, 2, 6, 7, 5, 7),
    (3, 2, 7, 2, 1, 7),
    (3, 2, 7, 7, 7, 7),
    (4, 1, 1, 7, 7, 2),
    (4, 1, 6, 7, 6, 7),
    (4, 1, 7, 2, 1, 7),
    (4, 2, 2, 7, 7, 1),
    (4, 2, 7, 1, 2, 7),
    (4, 2, 7, 6, 7, 6)]

def tightTri : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 3),
    (1, 2, 4),
    (1, 3, 7),
    (1, 4, 6),
    (1, 4, 7),
    (2, 1, 4),
    (2, 2, 3),
    (2, 3, 5),
    (2, 3, 6),
    (2, 3, 7),
    (2, 4, 7),
    (3, 1, 7),
    (3, 2, 5),
    (3, 2, 6),
    (3, 2, 7),
    (4, 1, 6),
    (4, 1, 7),
    (4, 2, 7)]


def sigOK (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (maxdg4 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 + 1 ≤ dg s.1 + dg s.2.1) ||
    decide (s ∈ tightSig)

def triOK (s : ℕ × ℕ × ℕ) : Bool :=
  decide (dg s.2.2 + 1 ≤ dg s.1 + dg s.2.1) || decide (s ∈ tightTri)

/-- Kiểm tra hữu hạn (576 cặp chỉ số bậc một/hai). -/
theorem sig_check : ∀ x ∈ Ls, ∀ y ∈ Ls,
    sigOK (cls x, cls y, cls (x + y), cls (x - y), cls (y - x), cls (-x - y)) = true := by
  decide +kernel

theorem tri_check : ∀ x ∈ Ls, ∀ y ∈ Ls, triOK (cls x, cls y, cls (x + y)) = true := by
  decide +kernel

namespace Par

variable (P : Par)

theorem facts :
    1 ≤ P.t * P.A ^ 2 ∧ P.t * P.A ≤ P.t * P.A ^ 3 ∧ 3 * P.A ≤ P.t * P.A ^ 3 ∧
    P.ε * P.A ^ 3 ≤ P.A ^ 3 ∧ 2 * P.ε * P.A ^ 3 ≤ P.A ^ 3 + P.t * P.A ^ 3 ∧
    P.ε * P.A ^ 3 ≤ P.t ^ 2 * P.A ^ 3 ∧ P.ε * P.A ^ 3 ≤ P.t * P.A ^ 3 ∧
    0 ≤ P.t * P.A ^ 2 ∧ 0 ≤ P.t ^ 2 * P.A ^ 2 ∧ 0 ≤ P.t ^ 3 * P.A ^ 2 ∧
    0 ≤ P.t * P.A ^ 3 ∧ 0 ≤ P.t ^ 2 * P.A ^ 3 ∧ 0 ≤ P.t ^ 3 * P.A ^ 3 ∧
    0 ≤ P.ε * P.A ^ 3 ∧ 1 ≤ P.A ^ 2 ∧ 0 ≤ P.A ∧ 0 ≤ P.A ^ 3 := by
  have hA := P.A_pos
  have hA1 := P.one_le_A
  have ht := P.ht
  have hε := P.hε0
  have tA := P.tA
  have A23 : P.A ≤ P.A ^ 3 := le_self_pow₀ hA1 (by norm_num)
  have A2 : 1 ≤ P.A ^ 2 := one_le_pow₀ hA1
  have A3 : 0 ≤ P.A ^ 3 := by positivity
  refine ⟨?_, mul_le_mul_of_nonneg_left A23 ht.le, ?_,
    by nlinarith [mul_le_mul_of_nonneg_right P.hε1.le A3],
    by nlinarith [mul_le_mul_of_nonneg_right P.hε1.le A3, mul_le_mul_of_nonneg_right P.hεt.le A3],
    mul_le_mul_of_nonneg_right P.hεt2.le A3, mul_le_mul_of_nonneg_right P.hεt.le A3,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, A2, hA.le, A3⟩
  · have : 4 ≤ P.t * P.A := by linarith
    nlinarith
  · have h4 : 4 ≤ P.t * P.A := by linarith
    have : P.t * P.A ^ 3 = (P.t * P.A) * P.A ^ 2 := by ring
    nlinarith

theorem tight_sig_sound : ∀ s ∈ tightSig, P.SigIneq s := by
  obtain ⟨f1, f5, f7, f8, f10, f11, f14, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := P.facts
  simp only [tightSig, List.forall_mem_cons, List.forall_mem_nil]
  repeat' apply And.intro
  all_goals (try trivial)
  all_goals (simp only [SigIneq, val, co, dg, c]; norm_num <;> linarith)

theorem tight_tri_sound : ∀ s ∈ tightTri, P.TriIneq s := by
  obtain ⟨f1, f5, f7, f8, f10, f11, f14, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := P.facts
  simp only [tightTri, List.forall_mem_cons, List.forall_mem_nil]
  repeat' apply And.intro
  all_goals (try trivial)
  all_goals (simp only [TriIneq, val, co, dg]; norm_num <;> nlinarith)

theorem loose_sig (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : maxdg4 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 + 1 ≤ dg s.1 + dg s.2.1) :
    P.SigIneq s := by
  obtain ⟨k1, k2, a, b, c', d'⟩ := s
  simp only at h ⊢
  unfold SigIneq
  simp only
  set m := maxdg4 a b c' d'
  have ha : dg a ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : dg b ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc : dg c' ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd : dg d' ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have ht := P.ht
  have bnd : ∀ k, dg k ≤ m → P.val k ≤ (P.t + 2) * P.A ^ m := fun k hk =>
    (P.val_le k).trans (mul_le_mul_of_nonneg_left (P.pow_mono hk) (by linarith))
  have L := add_le_add (add_le_add (add_le_add (bnd a ha) (bnd b hb)) (bnd c' hc)) (bnd d' hd)
  have hA0 := P.A_pos
  have hpq : P.A ^ (m + 1) ≤ P.A ^ dg k1 * P.A ^ dg k2 := by
    rw [← pow_add]; exact P.pow_mono h
  have r1 := P.val_ge k1
  have r2 := P.val_ge k2
  have hε := P.hε0
  have prod : P.ε ^ 2 * P.A ^ (m + 1) ≤ P.val k1 * P.val k2 := by
    calc P.ε ^ 2 * P.A ^ (m + 1) ≤ P.ε ^ 2 * (P.A ^ dg k1 * P.A ^ dg k2) :=
          mul_le_mul_of_nonneg_left hpq (by positivity)
      _ = (P.ε * P.A ^ dg k1) * (P.ε * P.A ^ dg k2) := by ring
      _ ≤ P.val k1 * P.val k2 :=
          mul_le_mul r1 r2 (by positivity) (P.val_nonneg k1)
  have key : 4 * ((P.t + 2) * P.A ^ m) ≤ 2 * P.ε ^ 2 * P.A ^ (m + 1) := by
    rw [pow_succ P.A]
    have := mul_le_mul_of_nonneg_left P.hA (pow_nonneg hA0.le m)
    nlinarith
  have hc1 : 1 ≤ P.c := by unfold c; linarith
  have hv := mul_nonneg (P.val_nonneg k1) (P.val_nonneg k2)
  have : 2 * (P.val k1 * P.val k2) ≤ 2 * P.c * P.val k1 * P.val k2 := by nlinarith
  linarith

theorem loose_tri (s : ℕ × ℕ × ℕ) (h : dg s.2.2 + 1 ≤ dg s.1 + dg s.2.1) : P.TriIneq s := by
  obtain ⟨k1, k2, a⟩ := s
  simp only at h ⊢
  unfold TriIneq
  simp only
  have hA0 := P.A_pos
  have ht := P.ht
  have hε := P.hε0
  have hpq : P.A ^ (dg a + 1) ≤ P.A ^ dg k1 * P.A ^ dg k2 := by
    rw [← pow_add]; exact P.pow_mono h
  have prod : P.ε ^ 2 * P.A ^ (dg a + 1) ≤ P.val k1 * P.val k2 := by
    calc P.ε ^ 2 * P.A ^ (dg a + 1) ≤ P.ε ^ 2 * (P.A ^ dg k1 * P.A ^ dg k2) :=
          mul_le_mul_of_nonneg_left hpq (by positivity)
      _ = (P.ε * P.A ^ dg k1) * (P.ε * P.A ^ dg k2) := by ring
      _ ≤ P.val k1 * P.val k2 :=
          mul_le_mul (P.val_ge k1) (P.val_ge k2) (by positivity) (P.val_nonneg k1)
  have key : (P.t + 2) * P.A ^ dg a ≤ P.ε ^ 2 * P.A ^ (dg a + 1) := by
    rw [pow_succ P.A]
    have := mul_le_mul_of_nonneg_left P.hA (pow_nonneg hA0.le (dg a))
    nlinarith [pow_nonneg hA0.le (dg a)]
  linarith [P.val_le a]

theorem sigOK_sound (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (h : sigOK s = true) : P.SigIneq s := by
  unfold sigOK at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact P.loose_sig s (of_decide_eq_true h)
  · exact P.tight_sig_sound s (of_decide_eq_true h)

theorem triOK_sound (s : ℕ × ℕ × ℕ) (h : triOK s = true) : P.TriIneq s := by
  unfold triOK at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact P.loose_tri s (of_decide_eq_true h)
  · exact P.tight_tri_sound s (of_decide_eq_true h)

/-! ### Tính dưới nhân và `C_w = c` -/

/-- [Định lý odd:sharp] Trọng (odd:weight) dưới nhân. -/
theorem wt_submul (a b : ℤ) : P.wt (a + b) ≤ P.wt a * P.wt b := by
  have ht := P.ht
  by_cases ha : a = 0
  · subst ha; rw [zero_add, P.wt_zero, one_mul]
  by_cases hb : b = 0
  · subst hb; rw [add_zero, P.wt_zero, mul_one]
  by_cases hs : a ∈ Ls ∧ b ∈ Ls
  · exact P.triOK_sound _ (tri_check a hs.1 b hs.2)
  · have hA0 := P.A_pos
    have hε := P.hε0
    have top := P.val_le_top (cls (a + b))
    have big : P.ε * P.A ^ 3 * (P.ε * P.A) ≤ P.wt a * P.wt b := by
      rcases not_and_or.1 hs with h | h
      · have := mul_le_mul (P.wt_big a ha h) (P.wt_ge_epsA b hb) (by positivity)
          (by linarith [P.wt_ge_one a])
        exact this
      · have := mul_le_mul (P.wt_big b hb h) (P.wt_ge_epsA a ha) (by positivity)
          (by linarith [P.wt_ge_one b])
        linarith [mul_comm (P.wt a) (P.wt b)]
    have key : (P.t + 2) * P.A ^ 3 ≤ P.ε * P.A ^ 3 * (P.ε * P.A) := by
      have := mul_le_mul_of_nonneg_left P.hA (pow_nonneg hA0.le 3)
      nlinarith [mul_nonneg (by linarith : 0 ≤ P.t + 2) (pow_nonneg hA0.le 3)]
    unfold wt at *; linarith

/-- [Định lý odd:sharp] `D(x,y) ≤ 2c w(x) w(y)` với mọi `x, y ≠ 0`. -/
theorem wt_pair (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    D P.wt x y ≤ 2 * P.c * P.wt x * P.wt y := by
  have ht := P.ht
  by_cases hs : x ∈ Ls ∧ y ∈ Ls
  · exact P.sigOK_sound _ (sig_check x hs.1 y hs.2)
  · have hA0 := P.A_pos
    have hε := P.hε0
    have big : P.ε * P.A ^ 3 * (P.ε * P.A) ≤ P.wt x * P.wt y := by
      rcases not_and_or.1 hs with h | h
      · exact mul_le_mul (P.wt_big x hx h) (P.wt_ge_epsA y hy) (by positivity)
          (by linarith [P.wt_ge_one x])
      · have := mul_le_mul (P.wt_big y hy h) (P.wt_ge_epsA x hx) (by positivity)
          (by linarith [P.wt_ge_one y])
        linarith [mul_comm (P.wt x) (P.wt y)]
    have key : 2 * ((P.t + 2) * P.A ^ 3) ≤ P.ε * P.A ^ 3 * (P.ε * P.A) := by
      have := mul_le_mul_of_nonneg_left P.hA (pow_nonneg hA0.le 3)
      nlinarith
    have t1 := P.val_le_top (cls (x + y))
    have t2 := P.val_le_top (cls (x - y))
    have t3 := P.val_le_top (cls (y - x))
    have t4 := P.val_le_top (cls (-x - y))
    have hc1 : 1 ≤ P.c := by unfold c; linarith
    have hv : 0 ≤ P.wt x * P.wt y := mul_nonneg (by linarith [P.wt_ge_one x])
      (by linarith [P.wt_ge_one y])
    have : 2 * (P.wt x * P.wt y) ≤ 2 * P.c * P.wt x * P.wt y := by nlinarith
    unfold D; unfold wt at *; linarith

theorem wt_pair_d (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    D P.wt x y ≤ 2 * P.c * d P.wt x * d P.wt y := by
  obtain ⟨x', hx', wx⟩ := exists_sign P.wt x
  obtain ⟨y', hy', wy⟩ := exists_sign P.wt y
  have hx0 : x' ≠ 0 := by rcases hx' with rfl | rfl <;> omega
  have hy0 : y' ≠ 0 := by rcases hy' with rfl | rfl <;> omega
  rw [← D_sign P.wt x y x' y' hx' hy', ← wx, ← wy]
  exact P.wt_pair x' y' hx0 hy0

theorem wt_D_1_10 : D P.wt 1 10 / (2 * d P.wt 1 * d P.wt 10) = P.c := by
  have h11 : cls 11 = 3 := by decide
  have h9 : cls (-9) = 4 := by decide
  have h9' : cls 9 = 4 := by decide
  have h11' : cls (-11) = 3 := by decide
  have c1 : cls 1 = 1 := by decide
  have c1' : cls (-1) = 2 := by decide
  have c10 : cls 10 = 1 := by decide
  have c10' : cls (-10) = 2 := by decide
  have hA0 := P.A_pos
  have ht := P.ht
  have v1 : P.val 1 = P.A := by simp [val, co, dg]
  have v2 : P.val 2 = (P.t + 2) * P.A := by simp [val, co, dg]
  have d1 : d P.wt 1 = P.A := by
    unfold d wt; rw [c1, c1', v1, v2]
    exact min_eq_left (by nlinarith [mul_le_mul_of_nonneg_left P.tA hA0.le, P.one_le_A, mul_pos ht hA0])
  have d10 : d P.wt 10 = P.A := by
    unfold d wt; rw [c10, c10', v1, v2]
    exact min_eq_left (by nlinarith [mul_le_mul_of_nonneg_left P.tA hA0.le, P.one_le_A, mul_pos ht hA0])
  rw [d1, d10]
  unfold D wt
  norm_num
  rw [h11, h9, h9', h11']
  simp only [val, co, dg, c]; norm_num
  field_simp; ring

/-- [Định lý odd:sharp] Kiểm tra `C_w = c`. -/
theorem wt_Cw : IsLeast (bilinBounds P.wt) P.c := by
  have hL : IsLUB (ratioSet P.wt) P.c := by
    refine IsGreatest.isLUB ⟨⟨1, 10, by norm_num, by norm_num, P.wt_D_1_10.symm⟩, ?_⟩
    rintro r ⟨x, y, hx, hy, rfl⟩
    have := P.wt_pair_d x y hx hy
    have := d_pos P.wt_ge_one x; have := d_pos P.wt_ge_one y
    rw [div_le_iff₀ (by positivity)]; linarith
  have := bilin_formula P.wt_ge_one P.wt_zero hL
  rwa [max_eq_right (by unfold c; linarith [P.ht])] at this

theorem wt_rho_bdd : BddAbove (rhoSet P.wt) := by
  refine ⟨(P.t + 2) * P.A ^ 3, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 := P.wt_ge_one n
  rw [div_le_iff₀ (by linarith)]
  have := P.val_le_top (cls (-n))
  have hp : 0 ≤ (P.t + 2) * P.A ^ 3 := by have := P.ht; have := P.A_pos; positivity
  unfold wt at *; nlinarith

/-- (odd:lower): `‖e_{g₁} ⋆ e_{g₂} ⋆ e_{g₃}‖ = (2c − 1 − ε) w(g₁)w(g₂)w(g₃)`. -/
theorem wt_nu3 :
    wn P.wt (hp (hp (e 1) (e 10)) (e 100)) = (2 * P.c - 1 - P.ε) * P.wt 1 * P.wt 10 * P.wt 100 := by
  have E : hp (hp (e 1) (e 10)) (e 100) = AddMonoidAlgebra.single (-89) (1 / 2 : ℂ) +
      (AddMonoidAlgebra.single (-111) (-1 / 2 : ℂ) + (AddMonoidAlgebra.single 91 (1 / 2 : ℂ) +
        AddMonoidAlgebra.single 109 (1 / 2 : ℂ))) := by
    rw [hp3_e, show (1:ℤ) + 10 - 100 = -89 by norm_num, show (-1:ℤ) - 10 - 100 = -111 by norm_num,
      show (1:ℤ) - 10 + 100 = 91 by norm_num, show (-1:ℤ) + 10 + 100 = 109 by norm_num]
    simp only [e, smul_sub, smul_add, AddMonoidAlgebra.smul_single', mul_one]
    rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, AddMonoidAlgebra.single_neg]
    abel
  rw [E, wn_single_add, wn_single_add, wn_single_add, wn_single]
  · have e89 : cls (-89) = 6 := by decide
    have e111 : cls (-111) = 5 := by decide
    have e91 : cls 91 = 6 := by decide
    have e109 : cls 109 = 6 := by decide
    have c1 : cls 1 = 1 := by decide
    have c10 : cls 10 = 1 := by decide
    have c100 : cls 100 = 1 := by decide
    unfold wt; rw [e89, e111, e91, e109, c1, c10, c100]
    simp only [val, co, dg, c]; norm_num; ring
  · exact notMem_supp_single (by norm_num)
  · exact notMem_supp_single_add (by norm_num) (notMem_supp_single (by norm_num))
  · exact notMem_supp_single_add (by norm_num)
      (notMem_supp_single_add (by norm_num) (notMem_supp_single (by norm_num)))

end Par

/-! ### Trường hợp `c = 1` -/

noncomputable def w2 (n : ℤ) : ℝ := if n = 0 then 1 else 2

theorem w2_ge_one (n : ℤ) : 1 ≤ w2 n := by unfold w2; split_ifs <;> norm_num

theorem w2_submul (a b : ℤ) : w2 (a + b) ≤ w2 a * w2 b := by
  unfold w2; split_ifs <;> first | omega | norm_num

theorem w2_Cw : IsLeast (bilinBounds w2) 1 := by
  refine ⟨mem_bilinBounds_of w2_ge_one (by simp [w2]) le_rfl ?_,
    fun M hM => (ratio_le_of_mem w2_ge_one (by simp [w2]) hM).1⟩
  rintro r ⟨x, y, hx, hy, rfl⟩
  have dx : d w2 x = 2 := by unfold d w2; rw [if_neg hx, if_neg (by omega)]; norm_num
  have dy : d w2 y = 2 := by unfold d w2; rw [if_neg hy, if_neg (by omega)]; norm_num
  rw [dx, dy, div_le_one (by norm_num)]
  have : ∀ n, w2 n ≤ 2 := fun n => by unfold w2; split_ifs <;> norm_num
  unfold D; linarith [this (x + y), this (x - y), this (y - x), this (-x - y)]

theorem w2_rho_bdd : BddAbove (rhoSet w2) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 := w2_ge_one n
  rw [div_le_iff₀ (by linarith)]
  have : w2 (-n) ≤ 2 := by unfold w2; split_ifs <;> norm_num
  linarith

/-! ### Định lý odd:sharp -/

/-- [Định lý odd:sharp] Với mọi `c ≥ 1`, trên lớp các trọng dưới nhân tựa đối xứng,
`sup_{C_w = c} ν₃ = 2c − 1`:
(i) mọi trọng với `C_w = c` cho `‖u ⋆ v ⋆ t‖ ≤ (2c−1)‖u‖‖v‖‖t‖`;
(ii) với mọi `δ > 0` có trọng dưới nhân tựa đối xứng với `C_w = c` và một bộ ba nguyên tử có
tỉ số chuẩn `≥ 2c − 1 − δ`. -/
theorem odd_sharp (c : ℝ) (hc : 1 ≤ c) :
    (∀ w : ℤ → ℝ, (∀ n, 1 ≤ w n) → w 0 = 1 → (∀ m n, w (m + n) ≤ w m * w n) →
      IsLeast (bilinBounds w) c →
      ∀ u v t : L, wn w (hp (hp u v) t) ≤ (2 * c - 1) * wn w u * wn w v * wn w t) ∧
    (∀ δ > 0, ∃ w : ℤ → ℝ, (∀ n, 1 ≤ w n) ∧ w 0 = 1 ∧ (∀ m n, w (m + n) ≤ w m * w n) ∧
      BddAbove (rhoSet w) ∧ IsLeast (bilinBounds w) c ∧
      ∃ x y z : ℤ, (2 * c - 1 - δ) * w x * w y * w z ≤ wn w (hp (hp (e x) (e y)) (e z))) := by
  refine ⟨fun w hw hw0 hsub hC u v t => nu3_le hw hw0 hsub hC u v t, ?_⟩
  intro δ hδ
  rcases eq_or_lt_of_le hc with h1 | h1
  · subst h1
    refine ⟨w2, w2_ge_one, by simp [w2], w2_submul, w2_rho_bdd, w2_Cw, 0, 0, 0, ?_⟩
    rw [e_zero, hp_one_left, hp_one_left]
    have : wn w2 1 = 1 := by rw [← e_zero, wn_e]; simp [w2]
    have h0 : w2 0 = 1 := by simp [w2]
    rw [this, h0]; linarith
  · set t := c - 1 with htdef
    have ht : 0 < t := by linarith
    set m := min 1 (min t (t ^ 2)) with hm
    have hm0 : 0 < m := lt_min one_pos (lt_min ht (by positivity))
    set ε := min δ (m / 2) with hεdef
    have hε0 : 0 < ε := lt_min hδ (by linarith)
    have hεm : ε ≤ m / 2 := min_le_right _ _
    have hm1 : m ≤ 1 := min_le_left _ _
    have hmt : m ≤ t := (min_le_right _ _).trans (min_le_left _ _)
    have hmt2 : m ≤ t ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have a1 : ε < 1 := by linarith
    have a2 : ε < t := by linarith
    have a3 : ε < t ^ 2 := by linarith
    have a4 : 2 * (t + 2) ≤ ε ^ 2 * (2 * (t + 2) / ε ^ 2) := by
      rw [mul_div_cancel₀ _ (by positivity)]
    let P : Par := ⟨t, ε, 2 * (t + 2) / ε ^ 2, ht, hε0, a1, a2, a3, a4⟩
    have hPc : P.c = c := by simp only [Par.c, P, htdef]; ring
    refine ⟨P.wt, P.wt_ge_one, P.wt_zero, P.wt_submul, P.wt_rho_bdd, hPc ▸ P.wt_Cw, 1, 10, 100, ?_⟩
    rw [P.wt_nu3, hPc]
    have hεδ : ε ≤ δ := min_le_left _ _
    have hpos : 0 ≤ P.wt 1 * P.wt 10 * P.wt 100 := by
      have := P.wt_ge_one 1; have := P.wt_ge_one 10; have := P.wt_ge_one 100; positivity
    have : (2 * c - 1 - δ) ≤ (2 * c - 1 - P.ε) := by simp only [P]; linarith
    have := mul_le_mul_of_nonneg_right this hpos
    linarith [show (2 * c - 1 - δ) * P.wt 1 * P.wt 10 * P.wt 100 =
      (2 * c - 1 - δ) * (P.wt 1 * P.wt 10 * P.wt 100) by ring,
      show (2 * c - 1 - P.ε) * P.wt 1 * P.wt 10 * P.wt 100 =
      (2 * c - 1 - P.ε) * (P.wt 1 * P.wt 10 * P.wt 100) by ring]


#print axioms nu3_le
#print axioms nu3_strict
#print axioms Par.wt_Cw
#print axioms Par.wt_nu3
#print axioms odd_sharp

end S2S3a.OddSharp
