import KQ3_7_HeQua_Ceta
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.OrderClosed

/-!
# Bổ sung cho 2.2 và 3.4–3.7: `C_w` và `K_w` tồn tại

Các định lý 3.4–3.7 nhận "`C` là phần tử nhỏ nhất của `bilinBounds w`" và "`K` là phần tử nhỏ nhất
của `KBounds w`" làm giả thiết. File này chứng minh các phần tử đó luôn tồn tại khi `w` dưới nhân,
`w ≥ 1`, `w(0) = 1` và `ρ_w < ∞`: cả hai tập đều đóng, khác rỗng và bị chặn dưới.

* `exists_Cw`, `exists_Kw`, `exists_rho`: sự tồn tại;
* `odd_univ_full`: Định lý 3.4 không còn giả thiết tồn tại;
* `strict_full`: Mệnh đề 3.6 không còn giả thiết tồn tại.
-/

namespace S2S3a.OddUniv

open S2S3a.Bilin S2S3a.Sign S2S3a.OddSharp S2S3a.Univ

variable {w : ℤ → ℝ} {C : ℝ}

theorem isClosed_bilinBounds (w : ℤ → ℝ) : IsClosed (bilinBounds w) := by
  have h : bilinBounds w = ⋂ u : L, ⋂ v : L, {M : ℝ | wn w (hp u v) ≤ M * wn w u * wn w v} := by
    ext M; simp only [bilinBounds, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact isClosed_iInter fun u => isClosed_iInter fun v =>
    isClosed_le continuous_const ((continuous_id.mul continuous_const).mul continuous_const)

theorem isClosed_KBounds (w : ℤ → ℝ) : IsClosed (KBounds w) := by
  have h : KBounds w = Set.Ici 0 ∩
      ⋂ us : List L, {K : ℝ | wn w (hpL us) ≤ K ^ us.length * (us.map (wn w)).prod} := by
    ext K; simp only [KBounds, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
  rw [h]
  exact isClosed_Ici.inter (isClosed_iInter fun us =>
    isClosed_le continuous_const ((continuous_pow _).mul continuous_const))

/-- `C_w` tồn tại khi `ρ_w < ∞`. -/
theorem exists_Cw (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hρ : BddAbove (rhoSet w)) : ∃ C, IsLeast (bilinBounds w) C := by
  have hb : BddBelow (bilinBounds w) := ⟨1, fun M hM => (ratio_le_of_mem hw hw0 hM).1⟩
  exact ⟨_, (isClosed_bilinBounds w).csInf_mem ((bounded_iff hw hw0 hsub).2 hρ) hb,
    fun M hM => csInf_le hb hM⟩

/-- `K_w` tồn tại: `KBounds w` có phần tử nhỏ nhất. -/
theorem exists_Kw (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hC : IsLeast (bilinBounds w) C) : ∃ K, IsLeast (KBounds w) K := by
  have hb : BddBelow (KBounds w) := ⟨0, fun K hK => hK.1⟩
  exact ⟨_, (isClosed_KBounds w).csInf_mem ⟨_, (Hyp.of_least hw hw0 hsub hC).Mc_mem⟩ hb,
    fun K hK => csInf_le hb hK⟩

/-- `ρ_w` (cận trên đúng) tồn tại khi `rhoSet w` bị chặn. -/
theorem exists_rho (hρ : BddAbove (rhoSet w)) : ∃ ρ, IsLUB (rhoSet w) ρ :=
  ⟨_, isLUB_csSup ⟨_, 0, rfl⟩ hρ⟩

/-- [Định lý 3.4, đầy đủ] Chỉ giả thiết `w` là trọng dưới nhân tựa đối xứng: `C_w`, `K_w` tồn tại và
`√C_w ≤ K_w ≤ max{√C_w, (2C_w−1)^{1/3}}`, `K_w ≤ (32/27)^{1/6} √C_w`. -/
theorem odd_univ_full (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hρ : BddAbove (rhoSet w)) :
    ∃ C K, IsLeast (bilinBounds w) C ∧ IsLeast (KBounds w) K ∧
      Real.sqrt C ≤ K ∧ K ≤ max (Real.sqrt C) ((2 * C - 1) ^ ((1 : ℝ) / 3)) ∧
      K ≤ (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C := by
  obtain ⟨C, hC⟩ := exists_Cw hw hw0 hsub hρ
  obtain ⟨K, hK⟩ := exists_Kw hw hw0 hsub hC
  exact ⟨C, K, hC, hK, odd_univ hw hw0 hsub hC hK⟩

/-- [Mệnh đề 3.6, đầy đủ] `C_w`, `K_w` tồn tại và `K_w < (32/27)^{1/6} √C_w`. -/
theorem strict_full (hw : ∀ n, 1 ≤ w n) (hw0 : w 0 = 1) (hsub : ∀ m n, w (m + n) ≤ w m * w n)
    (hρ : BddAbove (rhoSet w)) :
    ∃ C K, IsLeast (bilinBounds w) C ∧ IsLeast (KBounds w) K ∧
      K < (32 / 27 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt C := by
  obtain ⟨C, hC⟩ := exists_Cw hw hw0 hsub hρ
  obtain ⟨K, hK⟩ := exists_Kw hw hw0 hsub hC
  obtain ⟨ρ, hρ'⟩ := exists_rho hρ
  exact ⟨C, K, hC, hK, strict_not_attained hw hw0 hsub hC hρ' hK⟩

end S2S3a.OddUniv

#print axioms S2S3a.OddUniv.exists_Cw
#print axioms S2S3a.OddUniv.exists_Kw
#print axioms S2S3a.OddUniv.odd_univ_full
#print axioms S2S3a.OddUniv.strict_full
