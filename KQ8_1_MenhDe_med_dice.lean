import Mathlib.Data.List.Sort
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mục 8: Mệnh đề med:dice (cận dưới đúng của Dice dưới nhiễu đầu ra)

Tập điểm ảnh là kiểu hữu hạn `α`; `Ω ≠ ∅` là mặt nạ tham chiếu; `z : α → ℝ` là điểm số;
`Q(w) = {k : w_k ≥ 0}`; `D_Ω(w) = 2|Ω∩Q(w)|/(|Ω|+|Q(w)|)`; nhiễu `e` có `∑ e_k² ≤ ε²`.

Tập `𝓘` của bài báo dùng các tổng tiền tố `A_i`, `B_j` của các số `z_k²` đã sắp xếp. Vì tổng
`i` số nhỏ nhất bằng cực tiểu của `∑_{k∈A} z_k²` trên các tập con `A` có `i` phần tử, điều
kiện `(i,j) ∈ 𝓘` tương đương với việc tồn tại `A ⊆ Ω∩Q(z)`, `B ⊆ (Ω∪Q(z))ᶜ`, `|A| = i`,
`|B| = j` với `∑_B z² ≤ ε²` (khi `i = 0`) hoặc `∑_A z² + ∑_B z² < ε²` (khi `i > 0`).
Phần đầu file dùng mô tả qua tập con (`feasible`); cuối file có `𝓘` theo tổng tiền tố (`memI`), sự tương
đương `feasible_iff` và phát biểu đầy đủ `med_dice`.
-/

open Finset

namespace S7S8Dice

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Q(w) = {k : w_k ≥ 0}`. -/
def Q (w : α → ℝ) : Finset α := univ.filter (fun k => 0 ≤ w k)

/-- Hệ số Dice `D_Ω(w)`. -/
noncomputable def dice (Ω : Finset α) (w : α → ℝ) : ℝ :=
  2 * (#(Ω ∩ Q w) : ℝ) / ((#Ω : ℝ) + #(Q w))

/-- IoU `|Ω∩Q(w)|/|Ω∪Q(w)|`. -/
noncomputable def iou (Ω : Finset α) (w : α → ℝ) : ℝ :=
  (#(Ω ∩ Q w) : ℝ) / #(Ω ∪ Q w)

/-- Dương tính đúng `Ω ∩ Q(z)`. -/
def TP (Ω : Finset α) (z : α → ℝ) : Finset α := Ω ∩ Q z

/-- Âm tính đúng `(Ω ∪ Q(z))ᶜ`. -/
def U (Ω : Finset α) (z : α → ℝ) : Finset α := univ.filter (fun k => k ∉ Ω ∧ z k < 0)

/-- `(i, j) ∈ 𝓘`. -/
def feasible (Ω : Finset α) (z : α → ℝ) (ε : ℝ) (i j : ℕ) : Prop :=
  ∃ A B : Finset α, A ⊆ TP Ω z ∧ B ⊆ U Ω z ∧ #A = i ∧ #B = j ∧
    (A = ∅ → ∑ k ∈ B, z k ^ 2 ≤ ε ^ 2) ∧
    (A.Nonempty → ∑ k ∈ A, z k ^ 2 + ∑ k ∈ B, z k ^ 2 < ε ^ 2)

/-- Vế phải `2(t₀-i)/(g+p-i+j)`. -/
noncomputable def ratio (Ω : Finset α) (z : α → ℝ) (i j : ℕ) : ℝ :=
  2 * ((#(TP Ω z) : ℝ) - i) / ((#Ω : ℝ) + #(Q z) - i + j)

lemma card_ind (s : Finset α) : (#s : ℝ) = ∑ k, if k ∈ s then (1 : ℝ) else 0 := by
  rw [sum_ite_mem, univ_inter]; simp

lemma mem_Q (w : α → ℝ) (k : α) : k ∈ Q w ↔ 0 ≤ w k := by simp [Q]

/-- Bổ đề số học: `(t-1)l ≤ t(l-1)` khi `1 ≤ t ≤ l` (bỏ một dương tính đúng không tăng Dice). -/
theorem del_one (t l : ℝ) (h1 : 1 ≤ t) (h2 : t ≤ l) : (t - 1) * l ≤ t * (l - 1) := by nlinarith

/-- Bổ đề số học dùng cho chứng minh: thêm `f` vào cả tử và mẫu và giảm mẫu không làm
giảm tỉ số `2T/L`. -/
lemma frac_mono (T0 L0 f T L : ℝ) (hT0 : 0 ≤ T0) (hTL : T0 ≤ L0) (hL0 : 0 < L0) (hf : 0 ≤ f)
    (hT : T = T0 + f) (hL : L ≤ L0 + f) (hLpos : 0 < L) : 2 * T0 / L0 ≤ 2 * T / L := by
  rw [div_le_div_iff₀ hL0 hLpos, hT]
  nlinarith [mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ 2 * T0),
    mul_le_mul_of_nonneg_left hTL hf]

/-- [Mệnh đề med:dice, cận dưới] Với mọi nhiễu `‖e‖₂ ≤ ε` tồn tại `(i,j) ∈ 𝓘` sao cho
`2(t₀-i)/(g+p-i+j) ≤ D_Ω(z+e)`. -/
theorem dice_lower (Ω : Finset α) (hΩ : Ω.Nonempty) (z : α → ℝ) (ε : ℝ) (e : α → ℝ)
    (he : ∑ k, e k ^ 2 ≤ ε ^ 2) :
    ∃ i j, feasible Ω z ε i j ∧ ratio Ω z i j ≤ dice Ω (z + e) := by
  set Q' := Q (z + e) with hQ'
  set A := TP Ω z \ Q' with hA
  set B := U Ω z ∩ Q' with hB
  set Fs := (Ω \ Q z) ∩ Q' with hFs
  have memA : ∀ k, k ∈ A ↔ k ∈ Ω ∧ 0 ≤ z k ∧ ¬ 0 ≤ z k + e k := by
    intro k; simp [hA, TP, hQ', Q, and_assoc]
  have memB : ∀ k, k ∈ B ↔ k ∉ Ω ∧ z k < 0 ∧ 0 ≤ z k + e k := by
    intro k; simp [hB, U, hQ', Q, and_assoc]
  have hAz : ∀ k ∈ A, z k ^ 2 < e k ^ 2 := by
    intro k hk; obtain ⟨-, h1, h2⟩ := (memA k).mp hk; push Not at h2; nlinarith
  have hBz : ∀ k ∈ B, z k ^ 2 ≤ e k ^ 2 := by
    intro k hk; obtain ⟨-, h1, h2⟩ := (memB k).mp hk; nlinarith
  have hdisj : Disjoint A B := by
    rw [disjoint_left]; intro k h1 h2
    exact ((memB k).mp h2).1 ((memA k).mp h1).1
  have hsumAB : ∑ k ∈ A, e k ^ 2 + ∑ k ∈ B, e k ^ 2 ≤ ε ^ 2 := by
    rw [← sum_union hdisj]
    exact le_trans (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) he
  have hBle : ∑ k ∈ B, z k ^ 2 ≤ ∑ k ∈ B, e k ^ 2 := sum_le_sum hBz
  have hAle : ∑ k ∈ A, z k ^ 2 ≤ ∑ k ∈ A, e k ^ 2 := sum_le_sum fun k hk => (hAz k hk).le
  have hA0 : 0 ≤ ∑ k ∈ A, e k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨#A, #B, ⟨A, B, sdiff_subset, inter_subset_left, rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro _; linarith
  · intro hne
    have := sum_lt_sum_of_nonempty hne hAz
    linarith
  · -- đếm
    have mI : ∀ k, k ∈ Ω ∩ Q' ↔ k ∈ Ω ∧ 0 ≤ z k + e k := by intro k; simp [hQ', Q]
    have mT : ∀ k, k ∈ TP Ω z ↔ k ∈ Ω ∧ 0 ≤ z k := by intro k; simp [TP, Q]
    have mF : ∀ k, k ∈ Fs ↔ k ∈ Ω ∧ ¬ 0 ≤ z k ∧ 0 ≤ z k + e k := by
      intro k; simp [hFs, hQ', Q, and_assoc]
    have mQ' : ∀ k, k ∈ Q' ↔ 0 ≤ z k + e k := by intro k; simp [hQ', Q]
    have mQ : ∀ k, k ∈ Q z ↔ 0 ≤ z k := by intro k; simp [Q]
    have h1 : (#(Ω ∩ Q') : ℝ) + #A = #(TP Ω z) + #Fs := by
      rw [card_ind, card_ind A, card_ind (TP Ω z), card_ind Fs, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases h1 : k ∈ Ω <;> by_cases h2 : 0 ≤ z k <;> by_cases h3 : 0 ≤ z k + e k <;>
        simp [mI, mT, mF, memA, h1, h2, h3] <;> norm_num
    have h2 : (#Q' : ℝ) + #A ≤ #(Q z) + #Fs + #B := by
      rw [card_ind, card_ind A, card_ind (Q z), card_ind Fs, card_ind B, ← sum_add_distrib,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      by_cases h1 : k ∈ Ω <;> by_cases h2 : 0 ≤ z k <;> by_cases h3 : 0 ≤ z k + e k <;>
        simp [mQ', mQ, mF, memA, memB, h1, h2, h3] <;> split_ifs <;> first | (exfalso; simp only [not_le, not_lt] at *; linarith) | norm_num
    have hAt : (#A : ℝ) ≤ #(TP Ω z) := by exact_mod_cast card_le_card sdiff_subset
    have htg : (#(TP Ω z) : ℝ) ≤ #Ω := by exact_mod_cast card_le_card inter_subset_left
    have htp : (#(TP Ω z) : ℝ) ≤ #(Q z) := by exact_mod_cast card_le_card inter_subset_right
    have hg : (1 : ℝ) ≤ #Ω := by exact_mod_cast hΩ.card_pos
    have hf0 : (0 : ℝ) ≤ #Fs := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
    have hQ0 : (0 : ℝ) ≤ #Q' := Nat.cast_nonneg _
    unfold ratio dice
    rw [← hQ']
    apply frac_mono ((#(TP Ω z) : ℝ) - #A) ((#Ω : ℝ) + #(Q z) - #A + #B) #Fs
    · linarith
    · linarith
    · linarith
    · exact hf0
    · linarith
    · linarith
    · linarith

/-- [Mệnh đề med:dice, tính đạt] Mọi `(i,j) ∈ 𝓘` được thực hiện bởi một nhiễu `‖e‖₂ ≤ ε`
với `D_Ω(z+e) = 2(t₀-i)/(g+p-i+j)`. -/
theorem dice_attain (Ω : Finset α) (z : α → ℝ) (ε : ℝ) (i j : ℕ)
    (hij : feasible Ω z ε i j) :
    ∃ e : α → ℝ, ∑ k, e k ^ 2 ≤ ε ^ 2 ∧ dice Ω (z + e) = ratio Ω z i j := by
  obtain ⟨A, B, hAT, hBU, hAi, hBj, hc0, hc1⟩ := hij
  have memA : ∀ k ∈ A, k ∈ Ω ∧ 0 ≤ z k := by
    intro k hk; have := hAT hk; simp [TP, Q] at this; exact this
  have memB : ∀ k ∈ B, k ∉ Ω ∧ z k < 0 := by
    intro k hk; have := hBU hk; simp [U] at this; exact this
  have hdisj : ∀ k, k ∈ A → k ∉ B := fun k ha hb => (memB k hb).1 (memA k ha).1
  set SA := ∑ k ∈ A, z k ^ 2
  set SB := ∑ k ∈ B, z k ^ 2
  set gap := ε ^ 2 - SA - SB with hgap
  have hgap0 : 0 ≤ gap := by
    rcases A.eq_empty_or_nonempty with h | h
    · have := hc0 h; simp only [hgap, SA, h, sum_empty]; linarith
    · have := hc1 h; simp only [hgap]; linarith
  set M := ∑ k ∈ A, (2 * z k + 1) + 1 with hM
  have hM0 : 1 ≤ M := by
    have : 0 ≤ ∑ k ∈ A, (2 * z k + 1) := sum_nonneg fun k hk => by linarith [(memA k hk).2]
    linarith
  set lam := min 1 (gap / M) with hlam
  have hl1 : lam ≤ 1 := min_le_left _ _
  have hl0 : 0 ≤ lam := le_min zero_le_one (div_nonneg hgap0 (by linarith))
  have hlM : lam * M ≤ gap := by
    have : lam ≤ gap / M := min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have hlpos : A.Nonempty → 0 < lam := by
    intro h
    have := hc1 h
    exact lt_min one_pos (div_pos (by simp only [hgap]; linarith) (by linarith))
  let e : α → ℝ := fun k => if k ∈ B then -z k else if k ∈ A then -z k - lam else 0
  refine ⟨e, ?_, ?_⟩
  · have hpt : ∀ k, e k ^ 2 = (if k ∈ B then z k ^ 2 else 0) +
        (if k ∈ A then (z k + lam) ^ 2 else 0) := by
      intro k
      by_cases hb : k ∈ B
      · have : k ∉ A := fun ha => hdisj k ha hb
        simp [e, hb, this]
      · by_cases ha : k ∈ A
        · simp [e, hb, ha]; ring
        · simp [e, hb, ha]
    rw [sum_congr rfl fun k _ => hpt k, sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter,
      univ_inter]
    have hAq : ∑ k ∈ A, (z k + lam) ^ 2 ≤ SA + lam * (M - 1) := by
      have : ∀ k ∈ A, (z k + lam) ^ 2 ≤ z k ^ 2 + lam * (2 * z k + 1) := by
        intro k hk
        have hz := (memA k hk).2
        nlinarith
      calc ∑ k ∈ A, (z k + lam) ^ 2 ≤ ∑ k ∈ A, (z k ^ 2 + lam * (2 * z k + 1)) := sum_le_sum this
        _ = SA + lam * (M - 1) := by rw [sum_add_distrib, ← mul_sum]; simp only [hM]; ring
    nlinarith
  · -- tính Dice
    have hQ' : ∀ k, k ∈ Q (z + e) ↔ (k ∈ B ∨ (k ∉ A ∧ 0 ≤ z k)) := by
      intro k
      rw [mem_Q, Pi.add_apply]
      by_cases hb : k ∈ B
      · simp [e, hb]
      · by_cases ha : k ∈ A
        · have := hlpos ⟨k, ha⟩
          simp only [e, hb, ha, if_false, if_true, false_or, not_true_eq_false, false_and,
            iff_false]
          linarith
        · simp [e, hb, ha]
    have mI : ∀ k, k ∈ Ω ∩ Q (z + e) ↔ k ∈ Ω ∧ k ∈ Q (z + e) := fun k => mem_inter
    have mT : ∀ k, k ∈ TP Ω z ↔ k ∈ Ω ∧ 0 ≤ z k := by intro k; simp [TP, Q]
    have c1' : (#(Ω ∩ Q (z + e)) : ℝ) + #A = #(TP Ω z) := by
      rw [card_ind, card_ind A, card_ind (TP Ω z), ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases hb : k ∈ B
      · have hnA : k ∉ A := fun ha => hdisj k ha hb
        have hm := memB k hb
        have hnT : k ∉ TP Ω z := fun h => hm.1 ((mT k).mp h).1
        have hnI : k ∉ Ω ∩ Q (z + e) := fun h => hm.1 ((mI k).mp h).1
        rw [if_neg hnI, if_neg hnA, if_neg hnT]; ring
      · by_cases ha : k ∈ A
        · have hm := memA k ha
          have hT : k ∈ TP Ω z := (mT k).mpr hm
          have hnq : k ∉ Q (z + e) := fun h => by
            rcases (hQ' k).mp h with h | h
            · exact hb h
            · exact h.1 ha
          have hnI : k ∉ Ω ∩ Q (z + e) := fun h => hnq ((mI k).mp h).2
          rw [if_neg hnI, if_pos ha, if_pos hT]; ring
        · have hiff : k ∈ Ω ∩ Q (z + e) ↔ k ∈ TP Ω z := by
            rw [mI, mT, hQ']; simp [hb, ha]
          by_cases hT : k ∈ TP Ω z
          · rw [if_pos (hiff.mpr hT), if_neg ha, if_pos hT]; ring
          · rw [if_neg (fun h => hT (hiff.mp h)), if_neg ha, if_neg hT]; ring
    have c2' : (#(Q (z + e)) : ℝ) + #A = #(Q z) + #B := by
      rw [card_ind, card_ind A, card_ind (Q z), card_ind B, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases hb : k ∈ B
      · have hnA : k ∉ A := fun ha => hdisj k ha hb
        have hm := memB k hb
        have hq : k ∈ Q (z + e) := (hQ' k).mpr (Or.inl hb)
        have hnz : k ∉ Q z := by rw [mem_Q]; linarith [hm.2]
        rw [if_pos hq, if_neg hnA, if_neg hnz, if_pos hb]; ring
      · by_cases ha : k ∈ A
        · have hm := memA k ha
          have hnq : k ∉ Q (z + e) := fun h => by
            rcases (hQ' k).mp h with h | h
            · exact hb h
            · exact h.1 ha
          have hz : k ∈ Q z := (mem_Q z k).mpr hm.2
          rw [if_neg hnq, if_pos ha, if_pos hz, if_neg hb]; ring
        · have hiff : k ∈ Q (z + e) ↔ k ∈ Q z := by
            rw [hQ', mem_Q]; simp [hb, ha]
          by_cases hz : k ∈ Q z
          · rw [if_pos (hiff.mpr hz), if_neg ha, if_pos hz, if_neg hb]
          · rw [if_neg (fun h => hz (hiff.mp h)), if_neg ha, if_neg hz, if_neg hb]
    have c1 : (#(Ω ∩ Q (z + e)) : ℝ) = #(TP Ω z) - #A := by linarith
    have c2 : (#(Q (z + e)) : ℝ) = #(Q z) - #A + #B := by linarith
    unfold dice ratio
    rw [c1, c2, hAi, hBj]
    ring_nf

/-- [Mệnh đề med:dice] `(0,0) ∈ 𝓘` khi `ε ≥ 0`, nên vế phải là cực tiểu trên tập khác rỗng. -/
theorem feasible_zero (Ω : Finset α) (z : α → ℝ) (ε : ℝ) : feasible Ω z ε 0 0 :=
  ⟨∅, ∅, empty_subset _, empty_subset _, rfl, rfl, fun _ => by simp; positivity,
    fun h => absurd h (by simp)⟩

/-- Với `i` cố định, tỉ số giảm theo `j` (cơ sở của thuật toán quét). -/
theorem ratio_antitone_j (Ω : Finset α) (hΩ : Ω.Nonempty) (z : α → ℝ) (i j j' : ℕ)
    (hi : i ≤ #(TP Ω z)) (hj : j ≤ j') : ratio Ω z i j' ≤ ratio Ω z i j := by
  unfold ratio
  have hg : (1 : ℝ) ≤ #Ω := by exact_mod_cast hΩ.card_pos
  have htp : (#(TP Ω z) : ℝ) ≤ #(Q z) := by exact_mod_cast card_le_card inter_subset_right
  have hi' : (i : ℝ) ≤ #(TP Ω z) := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ j' := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-- `D ≤ 1`. -/
lemma dice_le_one (Ω : Finset α) (hΩ : Ω.Nonempty) (w : α → ℝ) : dice Ω w ≤ 1 := by
  unfold dice
  have hg : (1 : ℝ) ≤ #Ω := by exact_mod_cast hΩ.card_pos
  have h1 : (#(Ω ∩ Q w) : ℝ) ≤ #Ω := by exact_mod_cast card_le_card inter_subset_left
  have h2 : (#(Ω ∩ Q w) : ℝ) ≤ #(Q w) := by exact_mod_cast card_le_card inter_subset_right
  rw [div_le_one (by positivity)]; linarith

/-- [Mệnh đề med:dice] `IoU = D/(2-D)`. -/
theorem iou_eq (Ω : Finset α) (hΩ : Ω.Nonempty) (w : α → ℝ) :
    iou Ω w = dice Ω w / (2 - dice Ω w) := by
  unfold iou dice
  have hu := card_union_add_card_inter Ω (Q w)
  have hu' : (#(Ω ∪ Q w) : ℝ) = #Ω + #(Q w) - #(Ω ∩ Q w) := by
    have : ((#(Ω ∪ Q w) + #(Ω ∩ Q w) : ℕ) : ℝ) = ((#Ω + #(Q w) : ℕ) : ℝ) := by rw [hu]
    push_cast at this; linarith
  have hg : (1 : ℝ) ≤ #Ω := by exact_mod_cast hΩ.card_pos
  have h2 : (#(Ω ∩ Q w) : ℝ) ≤ #(Q w) := by exact_mod_cast card_le_card inter_subset_right
  have hpos : (0 : ℝ) < #Ω + #(Q w) - #(Ω ∩ Q w) := by linarith
  rw [hu']
  have hS : (0 : ℝ) < #Ω + #(Q w) := by positivity
  field_simp
  try ring

/-- [Mệnh đề med:dice] Cận dưới đúng của IoU là `D_*/(2-D_*)` với `D_*` là cận dưới đúng của
Dice (đạt được). -/
theorem iou_min (Ω : Finset α) (hΩ : Ω.Nonempty) (z : α → ℝ) (ε Dstar : ℝ)
    (hlow : ∀ e : α → ℝ, ∑ k, e k ^ 2 ≤ ε ^ 2 → Dstar ≤ dice Ω (z + e))
    (hatt : ∃ e : α → ℝ, ∑ k, e k ^ 2 ≤ ε ^ 2 ∧ dice Ω (z + e) = Dstar) :
    (∀ e : α → ℝ, ∑ k, e k ^ 2 ≤ ε ^ 2 → Dstar / (2 - Dstar) ≤ iou Ω (z + e)) ∧
    (∃ e : α → ℝ, ∑ k, e k ^ 2 ≤ ε ^ 2 ∧ iou Ω (z + e) = Dstar / (2 - Dstar)) := by
  obtain ⟨e0, he0, hD0⟩ := hatt
  have hD1 : Dstar ≤ 1 := hD0 ▸ dice_le_one Ω hΩ _
  constructor
  · intro e he
    rw [iou_eq Ω hΩ]
    have h1 := hlow e he
    have h2 := dice_le_one Ω hΩ (z + e)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · exact ⟨e0, he0, by rw [iou_eq Ω hΩ, hD0]⟩

end

end S7S8Dice

#print axioms S7S8Dice.del_one
#print axioms S7S8Dice.dice_lower
#print axioms S7S8Dice.dice_attain
#print axioms S7S8Dice.feasible_zero
#print axioms S7S8Dice.ratio_antitone_j
#print axioms S7S8Dice.iou_eq
#print axioms S7S8Dice.iou_min

/-! # Mệnh đề 8.1 đầy đủ: `𝓘` theo tổng tiền tố của các dãy `z_k²` đã sắp -/

namespace S7S8Dice

open Finset

/-- Trong danh sách không giảm, tổng `i` số đầu không vượt tổng của mọi danh sách con có `i` số. -/
theorem take_sum_le {l l' : List ℝ} (h : l'.Sublist l) (hs : l.Pairwise (· ≤ ·)) :
    (l.take l'.length).sum ≤ l'.sum := by
  induction h with
  | slnil => simp
  | @cons l₁ l₂ a h ih =>
    have hs' := List.pairwise_cons.1 hs
    refine le_trans ?_ (ih hs'.2)
    rcases Nat.eq_zero_or_pos l₁.length with h0 | h0
    · rw [h0]; simp
    · obtain ⟨j, hj⟩ : ∃ j, l₁.length = j + 1 := ⟨l₁.length - 1, by omega⟩
      have hlen : j < l₂.length := by have := h.length_le; omega
      rw [hj, List.take_succ_cons, List.sum_cons, List.take_succ_eq_append_getElem hlen, List.sum_append]
      have := hs'.1 _ (List.getElem_mem hlen)
      simp only [List.sum_cons, List.sum_nil, add_zero]; linarith
  | @cons_cons l₁ l₂ a h ih =>
    have := ih (List.pairwise_cons.1 hs).2
    simp only [List.length_cons, List.take_succ_cons, List.sum_cons]; linarith

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Các điểm của `s` xếp theo `z_k²` không giảm. -/
noncomputable def srt (z : α → ℝ) (s : Finset α) : List α :=
  s.toList.mergeSort fun a b => decide (z a ^ 2 ≤ z b ^ 2)

/-- Tổng `i` số đầu của dãy `z_k²`, `k ∈ s`, đã sắp không giảm (`A_i` hoặc `B_j` của bài). -/
noncomputable def pre (z : α → ℝ) (s : Finset α) (i : ℕ) : ℝ :=
  (((srt z s).map fun k => z k ^ 2).take i).sum

theorem srt_perm (z : α → ℝ) (s : Finset α) : (srt z s).Perm s.toList := List.mergeSort_perm _ _

theorem srt_sorted (z : α → ℝ) (s : Finset α) :
    ((srt z s).map fun k => z k ^ 2).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  have := List.pairwise_mergeSort (le := fun a b => decide (z a ^ 2 ≤ z b ^ 2))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2)
    (fun a b => by simpa using le_total (z a ^ 2) (z b ^ 2)) s.toList
  exact this.imp fun h => by simpa using h

theorem pre_le (z : α → ℝ) {s A : Finset α} (h : A ⊆ s) : pre z s #A ≤ ∑ k ∈ A, z k ^ 2 := by
  have h1 : A.toList.Subperm (srt z s) := by
    refine List.subperm_of_subset A.nodup_toList fun k hk => ?_
    rw [(srt_perm z s).mem_iff, mem_toList]; exact h (mem_toList.1 hk)
  obtain ⟨l, hl, hsub⟩ := h1
  have h2 := take_sum_le (hsub.map fun k => z k ^ 2) (srt_sorted z s)
  rw [List.length_map, hl.length_eq, length_toList] at h2
  refine h2.trans (le_of_eq ?_)
  rw [(hl.map _).sum_eq, sum_map_toList]

theorem pre_attain (z : α → ℝ) {s : Finset α} {i : ℕ} (h : i ≤ #s) :
    ∃ A ⊆ s, #A = i ∧ ∑ k ∈ A, z k ^ 2 = pre z s i := by
  have hnd : (srt z s).Nodup := (srt_perm z s).nodup_iff.2 s.nodup_toList
  have hn : ((srt z s).take i).Nodup := hnd.sublist (List.take_sublist _ _)
  refine ⟨((srt z s).take i).toFinset, fun k hk => ?_, ?_, ?_⟩
  · have := List.mem_of_mem_take (List.mem_toFinset.1 hk)
    rwa [(srt_perm z s).mem_iff, mem_toList] at this
  · rw [List.toFinset_card_of_nodup hn, List.length_take, (srt_perm z s).length_eq, length_toList]; omega
  · rw [List.sum_toFinset _ hn]; unfold pre; rw [List.map_take]

/-- `(i,j) ∈ 𝓘`, đúng như trong bài. -/
def memI (Ω : Finset α) (z : α → ℝ) (ε : ℝ) (i j : ℕ) : Prop :=
  i ≤ #(TP Ω z) ∧ j ≤ #(U Ω z) ∧ (i = 0 → pre z (U Ω z) j ≤ ε ^ 2) ∧
    (0 < i → pre z (TP Ω z) i + pre z (U Ω z) j < ε ^ 2)

theorem feasible_iff (Ω : Finset α) (z : α → ℝ) (ε : ℝ) (i j : ℕ) :
    feasible Ω z ε i j ↔ memI Ω z ε i j := by
  constructor
  · rintro ⟨A, B, hA, hB, rfl, rfl, h0, h1⟩
    refine ⟨card_le_card hA, card_le_card hB, fun h => (pre_le z hB).trans (h0 (card_eq_zero.1 h)),
      fun h => ?_⟩
    linarith [pre_le z hA, pre_le z hB, h1 (card_pos.1 h)]
  · rintro ⟨hi, hj, h0, h1⟩
    obtain ⟨A, hA, rfl, eA⟩ := pre_attain z hi
    obtain ⟨B, hB, rfl, eB⟩ := pre_attain z hj
    refine ⟨A, B, hA, hB, rfl, rfl, fun h => ?_, fun h => ?_⟩
    · rw [eB]; exact h0 (card_eq_zero.2 h)
    · rw [eA, eB]; exact h1 (card_pos.2 h)

/-- `u₀ = n - g - p + t₀`. -/
theorem card_U (Ω : Finset α) (z : α → ℝ) :
    #(U Ω z) + #Ω + #(Q z) = Fintype.card α + #(TP Ω z) := by
  have h1 : U Ω z = (Ω ∪ Q z)ᶜ := by ext k; simp [U, Q]
  have h2 := card_compl_add_card (Ω ∪ Q z)
  have h3 := card_union_add_card_inter Ω (Q z)
  rw [h1]; unfold TP; omega

/-- [Mệnh đề 8.1] (med:bound): hai cực tiểu tồn tại và bằng nhau; cực tiểu của IoU là
`D_*/(2-D_*)`. -/
theorem med_dice (Ω : Finset α) (hΩ : Ω.Nonempty) (z : α → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ Ds : ℝ, IsLeast {D | ∃ e : α → ℝ, √(∑ k, e k ^ 2) ≤ ε ∧ dice Ω (z + e) = D} Ds ∧
      IsLeast {D | ∃ i j, memI Ω z ε i j ∧ 2 * ((#(TP Ω z) : ℝ) - i) / ((#Ω : ℝ) + #(Q z) - i + j) = D} Ds ∧
      IsLeast {D | ∃ e : α → ℝ, √(∑ k, e k ^ 2) ≤ ε ∧ iou Ω (z + e) = D} (Ds / (2 - Ds)) := by
  classical
  have hn : ∀ e : α → ℝ, √(∑ k, e k ^ 2) ≤ ε ↔ ∑ k, e k ^ 2 ≤ ε ^ 2 := fun e => Real.sqrt_le_left hε
  let I := (range (#(TP Ω z) + 1) ×ˢ range (#(U Ω z) + 1)).filter fun p => memI Ω z ε p.1 p.2
  have hI : ∀ p : ℕ × ℕ, p ∈ I ↔ memI Ω z ε p.1 p.2 := fun p => by
    simp only [I, mem_filter, mem_product, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨⟨by have := h.1; omega, by have := h.2.1; omega⟩, h⟩⟩
  have hne : I.Nonempty := ⟨(0, 0), (hI _).2 ((feasible_iff ..).1 (feasible_zero Ω z ε))⟩
  obtain ⟨p, hp, hmin⟩ := exists_min_image I (fun p => ratio Ω z p.1 p.2) hne
  have hp' := (hI p).1 hp
  obtain ⟨e0, he0, hd0⟩ := dice_attain Ω z ε p.1 p.2 ((feasible_iff ..).2 hp')
  have low : ∀ e : α → ℝ, ∑ k, e k ^ 2 ≤ ε ^ 2 → ratio Ω z p.1 p.2 ≤ dice Ω (z + e) := fun e he => by
    obtain ⟨i, j, hij, h⟩ := dice_lower Ω hΩ z ε e he
    exact (hmin (i, j) ((hI _).2 ((feasible_iff ..).1 hij))).trans h
  obtain ⟨i1, e1, he1, hi1⟩ := iou_min Ω hΩ z ε _ low ⟨e0, he0, hd0⟩
  refine ⟨ratio Ω z p.1 p.2, ⟨⟨e0, (hn _).2 he0, hd0⟩, ?_⟩, ⟨⟨p.1, p.2, hp', rfl⟩, ?_⟩,
    ⟨⟨e1, (hn _).2 he1, hi1⟩, ?_⟩⟩
  · rintro _ ⟨e, he, rfl⟩; exact low e ((hn _).1 he)
  · rintro _ ⟨i, j, hij, rfl⟩; exact hmin (i, j) ((hI _).2 hij)
  · rintro _ ⟨e, he, rfl⟩; exact i1 e ((hn _).1 he)

end S7S8Dice

#print axioms S7S8Dice.pre_le
#print axioms S7S8Dice.pre_attain
#print axioms S7S8Dice.feasible_iff
#print axioms S7S8Dice.card_U
#print axioms S7S8Dice.med_dice
