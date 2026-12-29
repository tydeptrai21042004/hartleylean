# HartleyLean

Lean 4 formalization of the results of the paper *Ứng dụng đồng cấu phức* (Hartley convolution on weighted `ℓ¹`: norm constants, spectrum, jets, regularization). Checked with Lean 4.35.0 and Mathlib v4.35.0.

Mỗi kết quả của bài có một file `KQ<số>_….lean`; số trong tên file là số của kết quả. File có chữ cái sau số (`4_1b`, `6_3c`, `7_0a`…) hoặc số `_0` là phần bổ sung hoặc bổ trợ. Tổng cộng 75 file cho 34 kết quả.

## Chạy

**Google Colab:** mở `run_all_colab.ipynb`, điền `REPO_URL`, chạy ô duy nhất.

**Máy cá nhân** (Linux, macOS, WSL, Git Bash):

    bash run_all.sh                          # tất cả
    bash run_all.sh KQ7_4_DinhLy_app_lip     # một số file và những gì chúng import

Việc biên dịch, kiểm tiên đề và lập bảng kết quả chỉ dùng Lean và shell, không dùng Python. (Ô Colab dùng vài dòng Python để clone và gọi `run_all.sh`.)

Script cài Lean qua `elan`, tải Mathlib dựng sẵn, biên dịch và kiểm tiên đề. Kết quả nằm trong `results/`: `summary.md`, `summary.csv`, `audit.txt`, `build.log`. Mã thoát là 0 khi mọi thứ đạt.

`lean-toolchain` và `lake-manifest.json` ghim đúng phiên bản Lean, Mathlib và các gói phụ thuộc; không chạy `lake update` nếu không muốn đổi phiên bản.

## Thay đổi so với bản trước

- Là một dự án Lake, có ghim phiên bản; thay `chay_tat_ca.sh` (chỉ chạy trên Windows) bằng `run_all.sh`.
- Mới, `KQ3_7b`: chứng minh `C_w` và `K_w` tồn tại. Trước đây 3.4–3.7 nhận điều này làm giả thiết.
- Mới, `KQ6_8…`: các bao số của `β_{1/2,1}`, `β_{1/2,2}`, `β_{3/2,3}` chứng minh hoàn toàn trong Lean, không giả thiết số, không Arb hay Python.
- Mới, `KQ6_8d`: `β_{3/2,3} = β_{1/2,2}`.
- Mới, `KQ6_9…`: kết quả chưa có trong bài về `β_{s,κ}` (luật dịch bậc, tính liên tục, giới hạn khi `s ↓ m`). Bản LaTeX để chèn vào bài: `MUC_MOI_cau_truc_beta.tex`.
- Mới, `KQ5_3b`: hai cận (vis) của 5.3 được chứng minh, không còn trích dẫn Nikolski; `V(1) = 1`.
- Mới, `KQ5_5c`: `0,5814 < f_c(𝕋) ≤ 0,585 < 2 − √2`, không dùng các kết quả của [ohr]. Bài chỉ nêu `f_c < 2 − √2`.
- Mới, `KQ6_7f`, `KQ6_7g`: (jet:hatk) với mọi `κ > s`.
- Mới, `KQ4_5`: `C_w`, `K_w`, `ν_k`, `‖R‖`, `‖J^{±1}‖` trên dãy giá hữu hạn trùng với trên toàn `ℓ¹_w`.
- `scripts/Report.lean` thay `scripts/report.py`; bỏ `tools/make_lean_certificates.py`.
- Mới, `KQ5_5b`: bất đẳng thức ngặt `|f(t)| < 2 − √2` của nhận xét 5.5.
- Sửa chú thích lỗi thời; thay `push_neg` và các import đã lỗi thời.

## Log sạch chứng tỏ điều gì

Mỗi file kết thúc bằng `#print axioms`; `scripts/Audit.lean` kiểm thêm mọi khai báo. Log sạch nghĩa là các định lý ghi trong file đó đúng. Cột "Mức độ" nói các định lý đó khớp với phát biểu trong bài đến đâu:

- **Đầy đủ**: phát biểu Lean khớp với phát biểu trong bài, trong khuôn khổ ghi ở cột phạm vi.
- **Có điều kiện**, **trừ …**: phần thiếu ghi ở cột phạm vi.

Nhiều file mở đầu bằng các bước riêng lẻ hoặc mô hình thu gọn; định lý đầy đủ nằm ở cuối file, dưới tiêu đề "đầy đủ".

Ở mục 2–4, tích `⋆`, chuẩn, `C_w`, `K_w`, `ν_k` được định nghĩa trên các dãy có giá hữu hạn. File `KQ4_5` chứng minh các hằng số này trùng với các hằng số trên toàn `ℓ¹_w` khi `ρ_w < ∞`, với `K_w` theo đúng định nghĩa (norm), nên các kết quả về hằng số ở mục 2–4 đúng cho `ℓ¹_w`. Mục 5–7 làm việc trên `ℓ¹_w`, `A_s`, `ℓ²(ℤ)` và `ℓ²(ℤ/N)` thật.

| KQ | Tên trong bài | Mức độ | Phạm vi |
|---|---|---|---|
| 2.1 | JL | Đầy đủ | Dãy giá hữu hạn |
| 2.2 | bilin | Đầy đủ | Dãy giá hữu hạn |
| 3.1 | normlem | Đầy đủ | Đại số giao hoán có chuẩn, tổng quát |
| 3.2 | sign | Đầy đủ | Dãy giá hữu hạn |
| 3.3 | odd:sharp | Đầy đủ | Dãy giá hữu hạn |
| 3.4 | odd:univ | Đầy đủ | Dãy giá hữu hạn |
| 3.5 | truncate | Đầy đủ | Dãy giá hữu hạn |
| 3.6 | strict | Đầy đủ | Dãy giá hữu hạn |
| 3.7 | hệ quả về `C_η` | Đầy đủ | Dãy giá hữu hạn |
| 3.7b | `C_w`, `K_w` tồn tại | Đầy đủ | `exists_Cw`, `exists_Kw`; `odd_univ_full`, `strict_full` là 3.4 và 3.6 không còn giả thiết tồn tại |
| 3.8 | threshold | Đầy đủ | Tập `𝒦(c)` cho mọi `c ≥ 1`, kể cả câu về trọng bị chặn |
| 3.9 | explicit | Đầy đủ | `9b`: `C_w`, `ν₃`, `K_w`. File `9` là phép kiểm chéo bằng số nguyên |
| 4.1 | mix | Đầy đủ | `4_1b`: `2^{1-s}` không đạt trên cặp dãy khác không nào của `ℓ¹_w` |
| 4.2 | expnu | Đầy đủ | `ν_k` với mọi `k`, dãy giá hữu hạn |
| 4.3 | poly:thm | Đầy đủ | Bổ trợ `4_2b`. Dãy giá hữu hạn |
| 4.4 | ngưỡng `s_0` | Đầy đủ | Dãy giá hữu hạn |
| 5.1 | spec | Đầy đủ | Trên `ℓ¹_w(ℤ)`. Bổ trợ `5_0` |
| 5.2 | resol | Đầy đủ | |
| 4.5 | mục 2–4 trên `ℓ¹_w` | Đầy đủ | `bil_l1w`, `nu_l1w`, `K_l1w`, `op_l1w`; `odd_univ_l1w` là 3.4 và 3.6 trên `ℓ¹_w` |
| 5.3 | nik | Đầy đủ | `5_3b`, `nik_full`: cả hai cận (vis) và `V(δ) = ∞` khi `δ ≤ 1/2`. File `5_3` là lập luận suy ra ban đầu |
| 5.4 | vis:threshold | Đầy đủ | Không dùng 5.3 |
| 5.5 | nhận xét | Đầy đủ (phần `f_c`) | `5_5c`, `fc_threshold`. File `5_5`: hàm thử và các đồng nhất thức số. Các câu so sánh với [ow], [ohr] và câu về `ℓ¹_w` với `w` không bị chặn không được hình thức hóa |
| 5.5b | nhận xét, `f_c` | Đầy đủ | `fc_lt`: mọi `f` có đúng bốn hệ số môđun `1/2, b, b, c` đạt `\|f(t)\| < 2 − √2` tại một điểm `t`. Được `5_5c` bao trùm |
| 6.1 | jet:cut | Đầy đủ | Trên `A_s`. Bổ trợ `6_0` |
| 6.2 | jet:ideals | Đầy đủ | Không dùng trích dẫn Agrafeuil |
| 6.3 | jet:order | Đầy đủ | Bổ trợ `6_3b`–`6_3e` cho 6.4–6.7 |
| 6.4 | jet:sharp | Đầy đủ | |
| 6.5 | jet:fracthm | Đầy đủ | Bổ trợ `6_5b`, `6_5c` cho 6.6 và 6.7 |
| 6.6 | jet:rate | Đầy đủ | Bổ trợ `6_6b` cho 6.7 |
| 6.7 | jet:hat | Đầy đủ | Cả (jet:bracket) và độ rộng. `6_7d`: hằng số 19/8 |
| 6.7g | (jet:hatk) | Đầy đủ | `jet_hatk`: mọi `κ > s`, `m < s < m+1`; `jet_hatk_eq`: `q = p` khi `κ ≤ m + 2`. Bổ trợ `6_7f` (B-spline). Tính duy nhất của `q` không nêu |
| 6.7c | các bao số của `β`, phần số học | Có điều kiện | Chỉ là số học, không nhắc tới `beta` |
| 6.7e | cầu nối tới `beta s κ` | Có điều kiện | Chứng chỉ số là giả thiết; đã được 6.8 thay thế |
| 6.8 | các bao số của `β` | Đầy đủ | `beta_half_one_bounds`: `0.917777 < β_{1/2,1} < 0.918230`. `beta_half_two_bounds`, `beta_three_halves_three_bounds`: `0.215069 < β < 0.216383` cho cả `β_{1/2,2}` và `β_{3/2,3}`. Không giả thiết |
| 6.9a | luật dịch bậc (mới) | Đầy đủ | `beta_shift`: `β_{s+1,κ+1} = β_{s,κ}` với mọi `0 < s < κ`; `beta_reduce`: `β_{s,κ} = β_{s−m,κ−m}` |
| 6.9b | `s ↓ m` (mới) | Đầy đủ | `q = κ − m`. `beta_odd`: `q` lẻ thì `β → 2^{-q}/q!`, hằng số của 6.4. `beta_even`, `beta_jump`: `q` chẵn thì `limsup ≤ (q/(q+1))·2^{-q}/q!`, có bước nhảy. `beta_low_odd`, `beta_low_even`: cận dưới tường minh |
| 6.9c | tính liên tục (mới) | Đầy đủ | `beta_continuousAt`: `s ↦ β_{s,κ}` liên tục trên `(m, m+1)` |
| 6.9 | hệ quả (mới) | Đầy đủ | `jet_fracthm_reduced`; `beta_half_all_one`, `beta_half_all_two`: hai bao số của 6.8 đúng cho `β_{m+1/2,m+1}`, `β_{m+1/2,m+2}` với mọi `m` |
| 6.8d | `β_{3/2,3} = β_{1/2,2}` | Đầy đủ | `beta_eq` |
| 7.0 | (app:mult) | Đầy đủ | `7_0a`: sai số minimax và mô hình phổ. `7_0b`: `H`, `T_f` trên `ℓ²(ℤ)`. `7_0c`: `H_N`, `T_f` trên `ℓ²(ℤ/N)` |
| 7.1 | app:cheb | Đầy đủ | Trên `ℓ²(ℤ)`, đa thức hệ số phức. Công thức các bước `τ_j` nêu sau mệnh đề không có |
| 7.2 | app:optimal | Đầy đủ | `app_optimal_Z`, `app_optimal_N`; `R` là ánh xạ tùy ý |
| 7.3 | app:tik | Đầy đủ | `app_tik_Z`, `app_tik_N`, `tik_sharp` |
| 7.4 | app:lip | Đầy đủ | `app_lip_N`. Giả thiết `a < √r < b` chỉ xảy ra trên `ℤ/N` |
| 7.5 | app:liprest | Đầy đủ | `app_liprest_Z`, `app_liprest_N` |
| 8.1 | med:dice | Đầy đủ, trừ độ phức tạp | `med_dice`. Số phép toán và bộ nhớ của thuật toán không được hình thức hóa |
| 8.2 | net | Đầy đủ theo từng quy tắc | Cận (netbound), từng quy tắc lớp, hằng số GELU. Quy tắc chưa được ghép thành `L` của mạng U-Net hay DW cụ thể; chuẩn hóa theo lô dùng `diag_lip` |

Ở mục 7, bài đổi `ℓ²(𝕋_h)` về `ℓ²(ℤ)` bằng phép co giãn `√h`; bước này không được hình thức hóa.

## Các bao số của `β` được chứng minh thế nào

1. Chứng chỉ (hệ số, nút, tần số) là các số nguyên ghi trong `KQ6_8f1`–`KQ6_8h`.
2. `KQ6_8a` tính `Σ_j y_j sin(k a_j Δ)` cho cả nghìn `k` cùng lúc bằng số nguyên gói; `KQ6_8b` chứng minh phép tính đó đúng, kể cả sai số làm tròn.
3. `KQ6_8c` chuyển từ lưới tần số sang mọi tần số thực; `KQ6_8e` nối với `beta`.
4. Nhân Lean chạy các phép kiểm bằng `decide +kernel`; không dùng `native_decide`.

Cận trên của `β_{1/2,2}` dùng nội suy tuyến tính và tổng Poisson (`AS.upper_half_two`), không cần (jet:hatk).

Các chứng chỉ được tìm bằng quy hoạch tuyến tính bên ngoài; chứng minh không dựa vào bước đó, vì Lean kiểm lại mọi con số.
