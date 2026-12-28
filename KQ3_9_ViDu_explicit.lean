
/-!
# Nhóm S3b, phần 3: kiểm tra độc lập Ví dụ `explicit` bằng số nguyên (Lean lõi, không Mathlib)

`c = 2`, `ε = 1/20`, `A = 2400`, `θ = 27/10` (và `θ = 1/20`). Ta nhân mọi trọng với `20` để có
số nguyên: `W = 20 w`. Mọi kiểm tra là tính toán hữu hạn chính xác, được nhân Lean kiểm
(`decide +kernel`, không dùng `native_decide`). Đây là phép kiểm chứng chéo, độc lập với
chứng minh tổng quát trong `KQ3_8_DinhLy_threshold.lean`, trên các cấu hình hữu hạn liên quan:
* tính dưới nhân `20 W(m+n) ≤ W(m) W(n)` với mọi `m, n` trong tập hữu hạn `LAll`
  (gồm `0` và mọi chỉ số đặc biệt);
* `D(x,y) ≤ 2c d(x)d(y)` với mọi `x,y ∈ LAll \ {0}`, dấu bằng tại `(1,10)`;
* cận tam giác của tích ba nguyên tử `≤ ν₃ w(x)w(y)w(z)` với mọi bộ bậc một,
  dấu bằng tại `(1,10,100)` (`ν₃ = 57/20`), và với `θ = 1/20` thì `≤ 2`.
-/

namespace S3bX

def A : Int := 2400
def g1 : Int := 1
def g2 : Int := 10
def g3 : Int := 100
def GG : Int := g1 + g2 + g3

def LP1 : List Int := [g1, g2, g3]
def LN1 : List Int := [-g1, -g2, -g3]
def LS2 : List Int := [g1+g1, g1+g2, g1+g3, g2+g2, g2+g3, g3+g3,
  -(g1+g1), -(g1+g2), -(g1+g3), -(g2+g2), -(g2+g3), -(g3+g3)]
def LD2 : List Int := [g1-g2, g1-g3, g2-g1, g2-g3, g3-g1, g3-g2]
def LNG : List Int := [-GG]
def LPG : List Int := [GG - 2*g1, GG - 2*g2, GG - 2*g3]
def LT1 : List Int := LP1 ++ LN1
def LAll : List Int := 0 :: (LP1 ++ LN1 ++ LS2 ++ LD2 ++ LNG ++ LPG)
def LNZ : List Int := LP1 ++ LN1 ++ LS2 ++ LD2 ++ LNG ++ LPG

/-- `W = 20·w_θ`; tham số `nNG = 20 θ A³` -/
def W (nNG : Int) (n : Int) : Int :=
  if n = 0 then 20
  else if n ∈ LP1 then 20 * A
  else if n ∈ LN1 then 20 * 3 * A
  else if n ∈ LS2 then 20 * A ^ 2
  else if n ∈ LD2 then 20 * 1 * A ^ 2
  else if n ∈ LNG then nNG
  else if n ∈ LPG then 20 * 1 * A ^ 3
  else A ^ 3

/-- `θ = 27/10`: `20 θ A³ = 54 A³` -/
def Wa : Int → Int := W (54 * A ^ 3)
/-- `θ = 1/20`: `20 θ A³ = A³` -/
def Wb : Int → Int := W (A ^ 3)

def dW (f : Int → Int) (n : Int) : Int := min (f n) (f (-n))
def DW (f : Int → Int) (x y : Int) : Int := f (x+y) + f (x-y) + f (-x+y) + f (-x-y)
def TW (f : Int → Int) (x y z : Int) : Int := f (x+y-z) + f (-x-y-z) + f (x-y+z) + f (-x+y+z)

/-- [Ví dụ explicit] tính dưới nhân trên `LAll × LAll`, `θ = 27/10` -/
theorem sub_a : (LAll.all fun m => LAll.all fun n => decide (20 * Wa (m+n) ≤ Wa m * Wa n)) = true := by
  decide +kernel

/-- [Ví dụ explicit] tính dưới nhân trên `LAll × LAll`, `θ = 1/20` -/
theorem sub_b : (LAll.all fun m => LAll.all fun n => decide (20 * Wb (m+n) ≤ Wb m * Wb n)) = true := by
  decide +kernel

/-- [Ví dụ explicit] `D(x,y) ≤ 2·2·d(x)d(y)`, tức `20·ΣW ≤ 4 dW dW`, trên `LNZ × LNZ` -/
theorem D_a : (LNZ.all fun x => LNZ.all fun y =>
    decide (20 * DW Wa x y ≤ 4 * (dW Wa x * dW Wa y))) = true := by
  decide +kernel

theorem D_b : (LNZ.all fun x => LNZ.all fun y =>
    decide (20 * DW Wb x y ≤ 4 * (dW Wb x * dW Wb y))) = true := by
  decide +kernel

/-- [Ví dụ explicit] dấu bằng `C_w = 2` tại `(1,10)`, bốn chỉ số `11,-9,9,-11` phân biệt -/
theorem D_eq : 20 * DW Wa 1 10 = 4 * (dW Wa 1 * dW Wa 10) ∧
    [1+10, 1-10, -1+10, -1-10].Nodup := by
  decide +kernel

/-- [Ví dụ explicit] `θ = 27/10`: `ΣW/40 ≤ (57/20)·WWW/8000`, tức `4000 ΣW ≤ 57 WWW`,
với mọi bộ bậc một -/
theorem T_a : (LT1.all fun x => LT1.all fun y => LT1.all fun z =>
    decide (4000 * TW Wa x y z ≤ 57 * (Wa x * Wa y * Wa z))) = true := by
  decide +kernel

/-- [Ví dụ explicit] dấu bằng `ν₃ = 57/20` tại `(1,10,100)`, bốn chỉ số phân biệt -/
theorem T_eq : 4000 * TW Wa 1 10 100 = 57 * (Wa 1 * Wa 10 * Wa 100) ∧
    [1+10-100, -1-10-100, 1-10+100, -1+10+100].Nodup := by
  decide +kernel

/-- [Ví dụ explicit] `θ = 1/20`: `ΣW/40 ≤ 2·WWW/8000`, tức `100 ΣW ≤ WWW`, với mọi bộ bậc một
(nên `ν₃ = c = 2` và `K = √2`) -/
theorem T_b : (LT1.all fun x => LT1.all fun y => LT1.all fun z =>
    decide (100 * TW Wb x y z ≤ Wb x * Wb y * Wb z)) = true := by
  decide +kernel

/-- `(57/20)^2 = 3249/400 > 8 = (√2)^6`, tức `(57/20)^{1/3} > √2` -/
theorem cmp : 57 ^ 2 * 1 > 8 * 20 ^ 2 ∧ 2 ^ 2 < 8 := by decide

end S3bX

#print axioms S3bX.sub_a
#print axioms S3bX.sub_b
#print axioms S3bX.D_a
#print axioms S3bX.D_b
#print axioms S3bX.D_eq
#print axioms S3bX.T_a
#print axioms S3bX.T_eq
#print axioms S3bX.T_b
#print axioms S3bX.cmp

