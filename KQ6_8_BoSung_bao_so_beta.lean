import KQ6_8h_ChungChi_beta2

/-!
# Các bao số của `β_{s,κ}`, chứng minh hoàn toàn trong Lean

* `beta_half_one`: `0.917777 < β_{1/2,1} < 0.918230`;
* `beta_half_two`: `0.215069 < β_{1/2,2} < 0.216383` (mạnh hơn `0.214848`–`0.217398`);
* `beta_three_halves_three`: `0.215069 < β_{3/2,3} < 0.216383`.

Không còn giả thiết số nào và không dùng Arb hay Python: chứng chỉ là số nguyên ghi trong các file
`KQ6_8f`–`KQ6_8h`, được nhân Lean kiểm bằng `decide +kernel` (không dùng `native_decide`).
-/

set_option maxRecDepth 100000

namespace Goi

theorem L1all (z : ℝ) (hz : 0 < z) : |Gf false L1 z - ((0:ℤ) : ℤ)| ≤ √((2 ^ 56 * 2048 : ℝ) * z) := by
  have eC : (2 ^ 56 * 2048 : ℝ) = ((147573952589676412928 : ℕ) : ℝ) := by norm_num
  rw [eC]
  rcases le_total z (2048 : ℕ) with h0 | h0
  · rw [Int.cast_zero, sub_zero]; exact small_sin (z0 := 2048) (by decide +kernel) (by decide +kernel) hz (by exact_mod_cast h0)
  rcases le_total z (264160 : ℕ) with h1 | h1
  · exact L1V0.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h0) (h1.trans (by norm_num))
  rcases le_total z (2473920 : ℕ) with h2 | h2
  · exact L1V1.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h1) (h2.trans (by norm_num))
  rcases le_total z (7700352 : ℕ) with h3 | h3
  · exact L1V2.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h2) (h3.trans (by norm_num))
  rcases le_total z (12943104 : ℕ) with h4 | h4
  · exact L1V3.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h3) (h4.trans (by norm_num))
  rcases le_total z (18185856 : ℕ) with h5 | h5
  · exact L1V4.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h4) (h5.trans (by norm_num))
  rcases le_total z (23428608 : ℕ) with h6 | h6
  · exact L1V5.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h5) (h6.trans (by norm_num))
  rcases le_total z (24608128 : ℕ) with h7 | h7
  · exact L1V6.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h6) (h7.trans (by norm_num))
  rcases le_total z (35061504 : ℕ) with h8 | h8
  · exact L1V7.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h7) (h8.trans (by norm_num))
  rcases le_total z (45547008 : ℕ) with h9 | h9
  · exact L1V8.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h8) (h9.trans (by norm_num))
  rcases le_total z (56032512 : ℕ) with h10 | h10
  · exact L1V9.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h9) (h10.trans (by norm_num))
  rcases le_total z (66518016 : ℕ) with h11 | h11
  · exact L1V10.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h10) (h11.trans (by norm_num))
  rcases le_total z (71498496 : ℕ) with h12 | h12
  · exact L1V11.z (C := ((147573952589676412928 : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h11) (h12.trans (by norm_num))
  · exact big_z (z0 := 71498496) (by decide +kernel) h12

theorem L1obj : L1.isum (fun p => p.1 * p.2) = 2066662129580297 := by decide +kernel

theorem L1ok : 0.917777 < AS.beta (1 / 2) 1 := by
  have h := beta_low_sin L1 (N := 2048) (by norm_num) (All.imp (fun p hp => Nat.le_of_ble_eq_true hp) _ (all_eq (fun p => Nat.ble (2 * p.2) 2048) L1 (by decide +kernel)))
    (fun z hz => by have := L1all z hz; rwa [Int.cast_zero, sub_zero] at this)
  have e : (L1.sum fun p => (p.1 : ℝ) * p.2) = ((2066662129580297 : ℤ) : ℝ) := by
    rw [← L1obj, isum_eq]; exact sum_congr' (fun p => by push_cast; ring) L1
  rw [e] at h
  refine lt_of_lt_of_le ?_ h
  rw [lt_div_iff₀ (by positivity), ← Int.cast_abs]; norm_num

end Goi

namespace AS

/-- `0.917777 < β_{1/2,1} < 0.918230`. -/
theorem beta_half_one_bounds : 0.917777 < beta (1 / 2) 1 ∧ beta (1 / 2) 1 < 0.918230 := ⟨Goi.L1ok, Goi.U1ok⟩

/-- `0.215069 < β_{1/2,2} < 0.216383`. -/
theorem beta_half_two_bounds : 0.215069 < beta (1 / 2) 2 ∧ beta (1 / 2) 2 < 0.216383 := ⟨Goi.L2ok, Goi.U2ok⟩

/-- `0.215069 < β_{3/2,3} < 0.216383`. -/
theorem beta_three_halves_three_bounds : 0.215069 < beta (3 / 2) 3 ∧ beta (3 / 2) 3 < 0.216383 := by
  rw [beta_eq]; exact beta_half_two_bounds

/-- Bao của bài cho `β_{1/2,2}`: `0.214848 < β_{1/2,2} < 0.217398`. -/
theorem beta_half_two_paper : 0.214848 < beta (1 / 2) 2 ∧ beta (1 / 2) 2 < 0.217398 :=
  ⟨lt_trans (by norm_num) beta_half_two_bounds.1, lt_trans beta_half_two_bounds.2 (by norm_num)⟩

end AS

#print axioms AS.beta_half_one_bounds
#print axioms AS.beta_half_two_bounds
#print axioms AS.beta_three_halves_three_bounds
#print axioms AS.beta_half_two_paper
