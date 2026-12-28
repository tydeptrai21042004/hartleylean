import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# bước số học cuối của ba bao chứng nhận

* (beta:cert)  `0.917777 < β_{1/2,1} < 0.918230`   (n = 512, h = 1/1024, Δ = ς_D/4 = π/5130);
* `0.214848 < β_{1/2,2} < 0.217398`                 (n = 64, h = 1/128, r = 1);
* `0.215069 < β_{3/2,3} < 0.216383`                 (n = 256, h = 1/512, r = 2).

Các đại lượng trung gian (chi phí `‖c‖_1`, sai số `‖e‖_∞`, `|z·X|`, cận `sup_λ|z·A(λ)|`, `‖z‖_1`)
được tính bằng số học khoảng Arb trong cert_beta.py, cert_kappa2.py, cert_kappa3.py và được
đưa vào dưới dạng GIẢ THIẾT (giá trị lấy từ beta.log, kappa2.log, kappa3.log). Lean kiểm chứng
rằng các công thức cận của Định lý jet:hat / (jet:hatk), với các giả thiết đó và với `π`, `√·`
chặn chặt chẽ, cho đúng các số thập phân trong bài. Việc tính các đại lượng trung gian
(hàng triệu giá trị sin) KHÔNG được hình thức hóa.

Các định lý trong file này chỉ là số học, không nhắc tới `beta`; các bao đầy đủ cho `beta s κ`, không giả thiết,
nằm ở `KQ6_8_BoSung_bao_so_beta`.
-/

open Real

namespace S6Encl

lemma sqrt_pi_le : Real.sqrt π ≤ 1.7725 := by
  rw [show (1.7725:ℝ) = Real.sqrt (1.7725 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  apply Real.sqrt_le_sqrt
  have := Real.pi_lt_d6; norm_num at this ⊢; linarith

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3:ℝ) / 2) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3:ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num),
    Real.rpow_one]

/-- [beq:cert, cận trên] `(‖c‖_1 + √(2nπ/h)‖e‖_∞)/√(1-h) < 0.918230` với `n=512`, `h=1/1024`,
`‖c‖_1 ≤ 0.917781086166278`, `‖e‖_∞ ≤ 2.0880·10⁻¹²` (Arb, beta.log). -/
theorem beta121_upper (cost err : ℝ) (hc : cost ≤ 0.917781086166278) (he0 : 0 ≤ err)
    (he : err ≤ 2.0880e-12) :
    (cost + Real.sqrt (2 * 512 * π / (1 / 1024)) * err) / Real.sqrt (1 - 1 / 1024) < 0.918230 := by
  have h1 : Real.sqrt (2 * 512 * π / (1 / 1024)) = 1024 * Real.sqrt π := by
    rw [show 2 * 512 * π / (1 / 1024) = 1024 ^ 2 * π by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : (0.9995115:ℝ) ≤ Real.sqrt (1 - 1 / 1024) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsp := sqrt_pi_le
  have hs0 := Real.sqrt_nonneg π
  rw [h1, div_lt_iff₀ (lt_of_lt_of_le (by norm_num) h2)]
  have : 1024 * Real.sqrt π * err ≤ 1024 * 1.7725 * 2.0880e-12 := by
    have := mul_le_mul hsp he he0 (by norm_num)
    nlinarith
  nlinarith

/-- [beq:cert, cận dưới] `|z·X|/(𝒫_z + Δ²‖z‖_1/16) > 0.917777` với `Δ = π/5130`,
`𝒫_z ≤ 1.0000013909`, `‖z‖_1 ≤ 67.60891` (Arb, beta.log) và `|z·X| ≥ 0.91777986`
(giá trị dựng lại từ `L` và mẫu số in trong beta.log). -/
theorem beta121_lower (num P z1 : ℝ) (hnum : 0.91777986 ≤ num) (hP0 : 0 < P)
    (hP : P ≤ 1.0000013909) (hz0 : 0 ≤ z1) (hz : z1 ≤ 67.60891) :
    0.917777 < num / (P + (π / 5130) ^ 2 * z1 / 16) := by
  have hpi := Real.pi_lt_d6
  have hpi0 := Real.pi_pos
  have hΔ : (π / 5130) ^ 2 ≤ (3.141593 / 5130) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  have hD : (π / 5130) ^ 2 * z1 / 16 ≤ (3.141593 / 5130) ^ 2 * 67.60891 / 16 := by
    have := mul_le_mul hΔ hz hz0 (by positivity)
    linarith
  have hden : 0 < P + (π / 5130) ^ 2 * z1 / 16 := by positivity
  rw [lt_div_iff₀ hden]
  norm_num at hD ⊢
  nlinarith

/-- [β_{1/2,2}, cận dưới] `|z·p(X)|/sup ≥ 0.2148547968530273/1.0000310045618788 > 0.214848`
(Arb, kappa2.log). -/
theorem beta122_lower (num sup : ℝ) (hnum : 0.2148547968530273 ≤ num) (hs0 : 0 < sup)
    (hs : sup ≤ 1.0000310045618788) : 0.214848 < num / sup := by
  rw [lt_div_iff₀ hs0]; nlinarith

/-- [β_{1/2,2}, cận trên] `(‖c‖_1 + 2‖e‖_∞ Σ_{l=1}^{64} √(2πl))/(1-h)^{3/2} < 0.217398`,
`h = 1/128`, `‖c‖_1 ≤ 0.2148547968530284`, `‖e‖_∞ ≤ 1.3572·10⁻¹⁵` (Arb, kappa2.log). -/
theorem beta122_upper (cost E : ℝ) (hc : cost ≤ 0.2148547968530284) (hE0 : 0 ≤ E)
    (hE : E ≤ 1.3572e-15) :
    (cost + 2 * E * ∑ l ∈ Finset.range 64, Real.sqrt (2 * π * ((l:ℝ) + 1))) /
      (1 - (1:ℝ) / 128) ^ ((3:ℝ) / 2) < 0.217398 := by
  have hpi := Real.pi_lt_d6
  have hterm : ∀ l ∈ Finset.range 64, Real.sqrt (2 * π * ((l:ℝ) + 1)) ≤ 20.06 := by
    intro l hl
    have hl' : (l:ℝ) + 1 ≤ 64 := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hl)
    rw [show (20.06:ℝ) = Real.sqrt (20.06 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_le_sqrt
    have : 2 * π * ((l:ℝ) + 1) ≤ 2 * 3.141593 * 64 := by
      have := Real.pi_pos
      have : (0:ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith
    refine this.trans ?_; norm_num
  have hsum : ∑ l ∈ Finset.range 64, Real.sqrt (2 * π * ((l:ℝ) + 1)) ≤ 64 * 20.06 := by
    calc _ ≤ ∑ _l ∈ Finset.range 64, (20.06:ℝ) := Finset.sum_le_sum hterm
      _ = 64 * 20.06 := by simp
  have hsum0 : 0 ≤ ∑ l ∈ Finset.range 64, Real.sqrt (2 * π * ((l:ℝ) + 1)) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hden : (0.9921875 * 0.996086 : ℝ) ≤ (1 - (1:ℝ) / 128) ^ ((3:ℝ) / 2) := by
    rw [rpow_three_halves (by norm_num)]
    have : (0.996086:ℝ) ≤ Real.sqrt (1 - 1 / 128) := Real.le_sqrt_of_sq_le (by norm_num)
    norm_num at this ⊢; nlinarith
  rw [div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
  have : 2 * E * ∑ l ∈ Finset.range 64, Real.sqrt (2 * π * ((l:ℝ) + 1)) ≤
      2 * 1.3572e-15 * (64 * 20.06) := by
    have := mul_le_mul hE hsum hsum0 (by norm_num); nlinarith
  nlinarith

/-- [β_{3/2,3}, cận dưới] `z·p(X)/sup ≥ 0.21509541628751/1.0001218696833657 > 0.215069`
(Arb, kappa3.log; `Σ_j j z_j = 0` kiểm chứng chính xác trong `S6Core.moment_zero`). -/
theorem beta323_lower (num sup : ℝ) (hnum : 0.21509541628751 ≤ num) (hs0 : 0 < sup)
    (hs : sup ≤ 1.0001218696833657) : 0.215069 < num / sup := by
  rw [lt_div_iff₀ hs0]; nlinarith

/-- [β_{3/2,3}, cận trên] `‖c‖_1/(1-2h)^{3/2} < 0.216383`, `h = 1/512`,
`‖c‖_1 ≤ 0.2151162278029378` (hệ tuyến tính cấp 256 giải bằng Arb, kappa3.log). -/
theorem beta323_upper (cost : ℝ) (hc : cost ≤ 0.2151162278029378) :
    cost / (1 - (2:ℝ) / 512) ^ ((3:ℝ) / 2) < 0.216383 := by
  have hden : (0.99609375 * 0.99804496 : ℝ) ≤ (1 - (2:ℝ) / 512) ^ ((3:ℝ) / 2) := by
    rw [rpow_three_halves (by norm_num)]
    have : (0.99804496:ℝ) ≤ Real.sqrt (1 - 2 / 512) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    norm_num at this ⊢; nlinarith
  rw [div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
  nlinarith

end S6Encl

#print axioms S6Encl.beta121_upper
#print axioms S6Encl.beta121_lower
#print axioms S6Encl.beta122_lower
#print axioms S6Encl.beta122_upper
#print axioms S6Encl.beta323_lower
#print axioms S6Encl.beta323_upper


/-!
# các sự kiện hữu hạn (số nguyên, không Mathlib) của Mục 6
Mọi chứng minh là `decide` / `rfl` / `grind` trong core Lean, không `native_decide`.
-/
namespace S6Core

/-- [beq:cert, n = 512] k = ⌈512^{1/4}⌉ = 5, nên bước lưới ς_D = 2π/((n+1)k). -/
theorem k512 : 4^4 < 512 ∧ 512 ≤ 5^4 := by decide
/-- [beq:cert] M = n(n+1)k = 1313280 nút tần số, 4M = 5253120 nút bước Δ = ς_D/4. -/
theorem M512 : 512*513*5 = 1313280 ∧ 4*1313280 = 5253120 := by decide
/-- [jet:hat] ζ_l/ς_D = l·n·k là số nguyên và ζ_n/ς_D = n²k ≤ M = n(n+1)k (n=512, k=5). -/
theorem zeta512 : 512*512*5 ≤ 1313280 := by decide
/-- [beq:cert] Không tràn số khi tính tổng nguyên 64 bit: n·2^26·2^22 ≤ 2^57 < 2^63. -/
theorem nooverflow512 : 512 * 2^26 * 2^22 ≤ 2^57 ∧ 2^57 < 2^63 := by decide
/-- [beq:cert] Cận dưới 917777·10⁻⁶ nhỏ hơn cận trên 918230·10⁻⁶. -/
theorem order512 : (917777:Nat) < 918230 := by decide
/-- [beq:cert] "khoảng 99% độ rộng đến từ (1-h)^{-1/2}": với cost ≥ 0.917781 và h = 1/1024,
cost·h/2 ≥ 0.98·(0.918230-0.917777), tức 917781/(2048·10⁶) > 98·453/10⁸. -/
theorem share512 : 98*453*2048 < 917781*100 := by decide

/-- [jet:hatk, κ=2] sai số nội suy tuyến tính của x² trên [j,j+1]. -/
theorem interp_sq (j t : Int) :
    (1 - t) * j ^ 2 + t * (j + 1) ^ 2 - (j + t) ^ 2 = t * (1 - t) := by grind
/-- [jet:hatk, κ=2] trung bình hộp của x² trên [x-H,x+H]. -/
theorem box_sq (x H : Int) :
    (x + H) ^ 3 - (x - H) ^ 3 = 6 * H * (x ^ 2) + 2 * H ^ 3 := by grind
/-- [jet:hatk] B-spline bậc hai: Σ j² N(u-j) với U = 2u. -/
theorem spline2 (U : Int) : (1 + U) ^ 2 + (1 - U) ^ 2 = 2 * (U ^ 2 + 1) := by grind
/-- [jet:hatk] hằng số 19/8 = 1 + 1 + 3/8 (nhân 8). -/
theorem cs_val : (8:Nat) + 8 + 3 = 19 := by decide
/-- [jet:hatk, κ=4] đồng nhất đa thức xác định q (nhân 24). -/
theorem q4 (x h s2 m4 : Int) :
  ((x^4 + 6*x^2*h^2*s2 + h^4*m4) + (-6*h^2*s2)*(x^2 + h^2*s2)) - x^4
    = h^4*m4 - 6*h^4*s2^2 := by grind

set_option maxRecDepth 100000
/-- Chứng chỉ đối ngẫu z (n = 256, κ = 3), Z_j = 2^34 z_j (dữ liệu từ cert_kappa3.py). -/
def Zs : List Int := [469877526155, -1034514728048, 1636829235535, -2065499905945, 2105433437685, -1712771931047, 1066417106509, -439974292438, 0, 295425383006, -623545763688, 1117301627785, -1733082811088, 2295070095728, -2666081206150, 2873866746816, -3092854921268, 3481904374466, -4014895921820, 4469896805731, -4573735680025, 4202765427039, -3460799671711, 2576963968915, -1719267939428, 891730120614, 0, -980433102939, 1899469872961, -2490810332478, 2559342449591, -2132804899152, 1453784963509, -808629631789, 341657863404, 0, -346843467957, 738077310514, -1051866023614, 1107082721570, -837250568511, 382329578153, 0, -126091237251, 28477408107, 83334697268, 0, -316940288601, 722799194091, -1029494900535, 1176881758776, -1268958625939, 1455722607150, -1757767630629, 2008965854620, -1966795534572, 1513047333298, -763057001127, 0, 522451225280, -730207586257, 723898956125, -623748674768, 427166213318, 0, -773773565896, 1833815040579, -2910135382534, 3673324516136, -3934754626134, 3749749108482, -3327774936890, 2849301169358, -2335384939825, 1694241101115, -875531271753, 0, 681659003705, -955615296810, 813821234260, -458534090554, 152939959545, -23518680563, 0, 84055522947, -304656811464, 565619930104, -674846167153, 529647714315, -221336133509, -16842302525, 0, 267952474579, -603157516739, 815206445456, -868991494200, 917326458440, -1149437971775, 1616407757141, -2158785251674, 2529504515752, -2571975043004, 2325130197534, -1938083950492, 1499296774713, -917030560290, -9834651134, 1415747748657, -3202813664539, 5071551379147, -6683243820592, 7853038176935, -8585868904429, 8975148247142, -9033582503906, 8655814794186, -7706595110841, 6202919590881, -4389828480780, 2662992974356, -1337625210043, 496420893542, 0, -317609705385, 506819321440, -490827965720, 211020890160, 261510658411, -686200263508, 799609639251, -512096725276, 0, 456871280924, -648450487333, 562997255164, -357871796611, 175368282435, 0, -280399886399, 762845156626, -1351768886511, 1802125040428, -1868372822057, 1507233845421, -901250904800, 340582385825, 0, -137535072345, 227064737416, -365238318426, 509256657523, -508557838188, 299659598278, 0, -113518656226, -177943857344, 889797146345, -1789199245400, 2581738065168, -3074475054066, 3279707903568, -3286346033487, 3130235263034, -2688207318339, 1809143327535, -457866459774, -1147059754069, 2650580593832, -3728522965562, 4295990283709, -4462410266501, 4417065664345, -4216022045990, 3797721463633, -3062034118594, 2077348817393, -1067797976729, 332783948199, 0, -11126109305, -45765410683, 0, 160788051836, -266109683646, 196899760921, 35484061321, -230857301353, 229526776927, 0, -264997275523, 372851029477, -232335856167, 0, 124452428486, 1616793168, -265719620231, 477362023769, -449898041438, 240569714629, 0, -79705776306, 36213763780, 0, 171906763954, -514728900993, 876904809481, -981676079231, 780841537970, -357472276022, 0, 179525764591, -157120217956, 146453515347, -202726776466, 333680011867, -289464279587, 0, 557106918855, -1065278687448, 1358131592647, -1262846036273, 1013491074511, -730199514145, 651064390981, -594701875560, 536221741019, -253113473449, 0, 189242673454, 0, -285278873898, 649118399449, -620180261273, 447420545462, 0, -137652828340, 251881312380, 20340539294, 0, 197379582161, 0, 353940353695, -312191013435, 844542991216, -214571335607, 0, 1978126154198, -2296844750176, 4312433713068, -1236125095349, 0, 18415416898544, -39939818893961, 197656849729145, -424113795635633, 243478014485984]
def wsum : List Int → Nat → Int
  | [], _ => 0
  | a :: l, j => (j : Int) * a + wsum l (j+1)
/-- [jet:hatk, β_{3/2,3}] điều kiện mômen Σ_j j z_j = 0 của chứng chỉ z (chính xác, số nguyên). -/
theorem moment_zero : wsum Zs 1 = 0 := by rfl
/-- [jet:hatk] chứng chỉ có đúng n = 256 thành phần. -/
theorem len_ok : Zs.length = 256 := by rfl

end S6Core
#print axioms S6Core.k512
#print axioms S6Core.M512
#print axioms S6Core.share512
#print axioms S6Core.interp_sq
#print axioms S6Core.spline2
#print axioms S6Core.q4
#print axioms S6Core.moment_zero
#print axioms S6Core.len_ok

