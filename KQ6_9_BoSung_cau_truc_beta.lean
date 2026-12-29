import KQ6_9c_BoSung_lien_tuc
import KQ6_8_BoSung_bao_so_beta
import KQ6_5_DinhLy_jet_fracthm

/-!
# Cấu trúc của `β_{s,κ}`: các hệ quả

* `jet_fracthm_reduced`: trong Định lý 6.5, hằng số chỉ phụ thuộc phần lẻ `s − m` và `κ − m`;
* `beta_half_all_one`, `beta_half_all_two`: hai bao số của `β_{1/2,1}`, `β_{1/2,2}` đúng cho `β_{m+1/2,m+1}`,
  `β_{m+1/2,m+2}` với mọi `m`.
-/

open Real Filter Topology L1w S5Spec DCP2.S5

namespace AS

/-- [Định lý 6.5, dạng rút gọn] `lim ε^{s−κ} d_ε(f;E) = β_{s−m,κ−m} γ_E(v)`. -/
theorem jet_fracthm_reduced {s : ℝ} [Fact (0 ≤ s)] {m : ℕ} (hm : (m:ℝ) < s) (hm1 : s < m + 1) {E : Finset ℝ}
    (hE : Set.InjOn ze E) {κ : ℕ} (hsκ : s < κ) (f : As (κ:ℝ))
    (hf : ∀ ξ ∈ E, ∀ j < κ, iteratedDeriv j (fun t => fs t (J.symm f)) ξ = 0) :
    Tendsto (fun ε => ε ^ (s - κ) * dE E ε (incl hsκ.le (J.symm f))) (𝓝[>] 0)
      (𝓝 (beta (s - m) (κ - m) * gam (fun ξ : E => iteratedDeriv κ (fun t => fs t (J.symm f)) ξ))) := by
  rw [← beta_reduce hm hsκ]
  exact jet_fracthm hm hm1 hE hsκ f hf

theorem beta_half_shift (m q : ℕ) (hq : 0 < q) : beta (m + 1 / 2) (m + q) = beta (1 / 2) q := by
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have := beta_shift_iter (s := 1 / 2) (by norm_num) (κ := q) (by linarith) m
  rwa [add_comm (1 / 2 : ℝ), add_comm q] at this

/-- `0,917777 < β_{m+1/2,m+1} < 0,918230` với mọi `m`. -/
theorem beta_half_all_one (m : ℕ) : 0.917777 < beta (m + 1 / 2) (m + 1) ∧ beta (m + 1 / 2) (m + 1) < 0.918230 := by
  rw [beta_half_shift m 1 one_pos]; exact beta_half_one_bounds

/-- `0,215069 < β_{m+1/2,m+2} < 0,216383` với mọi `m`. -/
theorem beta_half_all_two (m : ℕ) : 0.215069 < beta (m + 1 / 2) (m + 2) ∧ beta (m + 1 / 2) (m + 2) < 0.216383 := by
  rw [beta_half_shift m 2 two_pos]; exact beta_half_two_bounds

end AS

#print axioms AS.jet_fracthm_reduced
#print axioms AS.beta_half_all_one
#print axioms AS.beta_half_all_two
