import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.LinearCombination

/-!
# Mệnh đề 5.3 (nik)

Hai bất đẳng thức (vis) được chứng minh trong `KQ5_3b_BoSung_vis` (`S5Vis.nik_full`), không cần trích dẫn.
Phần được kiểm chứng: từ cận dưới `V(δ) ≥ (2δ-1)⁻¹` với `δ > 1/2` (đưa vào làm giả thiết) và tính
đơn điệu của `V`, suy ra `V(δ) = +∞` với `δ ≤ 1/2`.
-/

open Filter Topology

namespace DCP2.S5.Threshold

/-- [Mệnh đề nik, phần suy ra] Cho `V : ℝ → ℝ≥0∞` không tăng trên `(0,1]` với
`V(δ) ≥ (2δ − 1)⁻¹` khi `1/2 < δ ≤ 1` (cận dưới trích từ [nik, Định lý A]). Khi đó
`V(δ) = +∞` với `0 < δ ≤ 1/2`. -/
theorem nik_infinite (V : ℝ → ENNReal)
    (hmono : ∀ δ₁ δ₂, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ ≤ 1 → V δ₂ ≤ V δ₁)
    (hlow : ∀ δ, 1 / 2 < δ → δ ≤ 1 → ENNReal.ofReal (1 / (2 * δ - 1)) ≤ V δ)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) : V δ = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  set d : ℝ := 1 / 2 + 1 / (2 * ((M : ℝ) + 1))
  have hM : (0 : ℝ) ≤ M := M.2
  have hd1 : 1 / 2 < d := by
    have : 0 < 1 / (2 * ((M : ℝ) + 1)) := by positivity
    simp only [d]; linarith
  have hd2 : d ≤ 1 := by
    simp only [d]
    have : 1 / (2 * ((M : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hval : 1 / (2 * d - 1) = (M : ℝ) + 1 := by
    simp only [d]; field_simp; ring
  calc (M : ENNReal) ≤ ENNReal.ofReal ((M : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (1 / (2 * d - 1)) := by rw [hval]
    _ ≤ V d := hlow d hd1 hd2
    _ ≤ V δ := hmono δ d h0 (by linarith) hd2

end DCP2.S5.Threshold

#print axioms DCP2.S5.Threshold.nik_infinite
