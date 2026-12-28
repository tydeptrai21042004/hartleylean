import Mathlib.Algebra.BigOperators.Intervals

/-!
# Bộ kiểm chứng chỉ bằng số nguyên gói (phần tính toán)

Hàng nghìn giá trị được gói vào một số nguyên lớn `Σ_k v_k B^k`, `B = 2^176`, để nhân của Lean
tính đồng thời `Σ_j y_j sin(k a_j Δ)` (hoặc `cos`), `Δ = 2^{-24}`, trên cả một khối `k`.
Tính đúng được chứng minh ở `KQ6_8b`; ở đây chỉ có định nghĩa. Các phép toán viết dưới dạng
`Int.mul`, `Int.add`… để nhân rút gọn nhanh.
-/

namespace Goi

/-- Số phức với phần thực, phần ảo nguyên (dấu phẩy tĩnh), hoặc hai véc-tơ gói. -/
abbrev Z2 := Int × Int

def P96 : Nat := 79228162514264337593543950336
def P56 : Nat := 72057594037927936

/-- Chia làm tròn xuống. -/
def fl (d : Nat) : Int → Int
  | .ofNat a => .ofNat (Nat.div a d)
  | .negSucc a => .negSucc (Nat.div a d)

/-- Phần thực, phần ảo của tích. -/
def re (x y : Z2) : Int := Int.sub (Int.mul x.1 y.1) (Int.mul x.2 y.2)
def im (x y : Z2) : Int := Int.add (Int.mul x.1 y.2) (Int.mul x.2 y.1)
/-- Nhân rồi làm tròn xuống ở thang `2^96`. -/
def mulr (x y : Z2) : Z2 := (fl P96 (re x y), fl P96 (im x y))
/-- Hạ từ thang `2^96` xuống `2^40`. -/
def low (x : Z2) : Z2 := (fl P56 x.1, fl P56 x.2)

/-- `e^{iΔ}` ở thang `2^96`: `cos ≈ 1 - Δ²/2`, `sin ≈ Δ - Δ³/6`. -/
def u : Z2 := (79228162514264196856055595008, 4722366482869642417494)

/-- `u^e` (`e ≥ 1`), bình phương liên tiếp; `f` là số bước tối đa. -/
noncomputable def cpow (f : Nat) : Nat → Z2 :=
  Nat.rec (motive := fun _ => Nat → Z2) (fun _ => u)
    (fun _ ih e => cond (Nat.ble e 1) u
      (cond (Nat.beq (Nat.mod e 2) 1) (mulr (mulr (ih (Nat.div e 2)) (ih (Nat.div e 2))) u)
        (mulr (ih (Nat.div e 2)) (ih (Nat.div e 2))))) f

/-- `Σ_{r<n} low(cur·w^r) b^r`. -/
noncomputable def vec (b : Int) (w : Z2) (n : Nat) : Z2 → Z2 :=
  Nat.rec (motive := fun _ => Z2 → Z2) (fun _ => (0, 0))
    (fun _ ih cur => (Int.add (low cur).1 (Int.mul b (ih (mulr cur w)).1),
      Int.add (low cur).2 (Int.mul b (ih (mulr cur w)).2))) n

/-- `1 + Σ_{1≤r≤n} w^r b^r`. -/
noncomputable def vec0 (b : Int) (w : Z2) (n : Nat) : Z2 :=
  (Int.add 1099511627776 (Int.mul b (vec b w n w).1), Int.mul b (vec b w n w).2)

/-- Nhân liên tiếp: `cur·w^n`. -/
noncomputable def it (w : Z2) (n : Nat) : Z2 → Z2 :=
  Nat.rec (motive := fun _ => Z2 → Z2) (fun cur => cur) (fun _ ih cur => ih (mulr cur w)) n

/-- Cơ số của làn. -/
def B : Int := 95780971304118053647396689196894323976171195136475136

/-- Cây nhị phân, dùng thay danh sách để nhân khỏi chép lại phần đuôi. -/
inductive Tr (α : Type) where
  | lf : α → Tr α
  | nd : Tr α → Tr α → Tr α

noncomputable def Tr.map {α β : Type} (f : α → β) (t : Tr α) : Tr β :=
  Tr.rec (motive := fun _ => Tr β) (fun a => .lf (f a)) (fun _ _ x y => .nd x y) t

/-- Trạng thái của một nút: hệ số, bước pha `e^{iKaΔ}`, véc-tơ gói `(e^{ikaΔ})_{k<K}`, pha. -/
structure St where
  y : Int
  step : Z2
  V : Z2
  ph : Z2

/-- Khởi tạo nút `(y,a)`, khối dài `K1 K2`, chỉ số đầu `k0 ≥ 1`; `w = e^{iaΔ}`, `w' = e^{iK1 aΔ}`. -/
noncomputable def init2 (K2 : Nat) (y : Int) (a0 : Z2) (w' ph : Z2) : St :=
  { y := y, step := it w' (K2 - 1) w', V := (re a0 (vec0 (B ^ 32) w' (K2 - 1)), im a0 (vec0 (B ^ 32) w' (K2 - 1))), ph := ph }

noncomputable def init (K2 k0 : Nat) (p : Int × Nat) : St :=
  init2 K2 p.1 (vec0 B (cpow 40 p.2) 31) (it (cpow 40 p.2) 31 (cpow 40 p.2))
    (cond (Nat.beq k0 1) (cpow 40 p.2) (cpow 40 (Nat.mul k0 p.2)))

def St.next (s : St) : St := ⟨s.y, s.step, s.V, mulr s.ph s.step⟩

/-- `y · low(ph)`. -/
def St.q (s : St) : Z2 := (Int.mul s.y (low s.ph).1, Int.mul s.y (low s.ph).2)

/-- Tổng gói `Σ_j y_j Re/Im (ph_j V_j)`. -/
noncomputable def tot (cs : Bool) (t : Tr St) : Int :=
  Tr.rec (motive := fun _ => Int) (fun s => cond cs (re s.q s.V) (im s.q s.V))
    (fun _ _ x y => Int.add x y) t

/-- `Σ_{k<L} B^k`. -/
def ones (L : Nat) : Int := (B ^ L - 1) / (B - 1)
/-- `Σ_{k<L} k B^k`. -/
def iota (L : Nat) : Int := (L * B ^ L - B * ones L) / (B - 1)

/-- Một đoạn thẳng của ngưỡng: `A + S k`, `0 ≤ k < L`. -/
structure Pc where
  L : Nat
  A : Int
  S : Int

/-- Ngưỡng gói. -/
def tp : List Pc → Int
  | [] => 0
  | p :: r => p.A * ones p.L + p.S * iota p.L + B ^ p.L * tp r

/-- `2^175` ở mọi làn. -/
def off (K : Nat) : Int := 47890485652059026823698344598447161988085597568237568 * ones K

/-- Mọi làn của `U` không âm. -/
def nn (K : Nat) (U : Int) : Bool :=
  Nat.beq (Nat.land (Int.add U (off K)).toNat (off K).toNat) (off K).toNat

/-- `|tot - (m0 + m1 k)| ≤ ngưỡng` trên từng khối. -/
noncomputable def run (cs : Bool) (K : Nat) (m1 : Int) : Int → List (List Pc) → Tr St → Bool
  | _, [], _ => true
  | m0, t :: ts, st =>
    and (and (nn K (Int.sub (2 ^ 120 * (tp t + (m0 * ones K + m1 * iota K))) (tot cs st)))
      (nn K (Int.add (2 ^ 120 * (tp t - (m0 * ones K + m1 * iota K))) (tot cs st))))
      (run cs K m1 (m0 + m1 * K) ts (st.map St.next))

end Goi
