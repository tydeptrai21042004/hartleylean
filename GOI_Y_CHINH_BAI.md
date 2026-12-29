# Gợi ý chỉnh bài theo các kết quả đã chứng minh trong Lean

File bài gốc không bị sửa. Các đoạn dưới đây có thể chép vào bài.

1. **Nhận xét 5.5.** Bài viết "Chứng minh không cho khoảng cách tường minh tới $2-\sqrt2$". Lean có cận tường minh (`S5Vis.fc_threshold`):

       $0{,}5814<f_c(\mathbb T)\le0{,}585<2-\sqrt2$.

   Ý chính: gọi $x_1\ge x_2\ge\dots$ là môđun các hệ số, $T=\sum_{k\ge5}x_k$, $b=(1-\delta)/2$, $m$ là hiệu lớn nhất giữa bốn tần số đầu. Nếu mọi $x_k\le1/2$ thì $x_2\le b$ và

       $x_3x_4-T\left(\tfrac12+b\right)\le\Bigl|\widehat{|f|^2}(m)\Bigr|\le\sum x_k^2-\delta^2,\qquad
        \sum x_k^2\le x_1^2+x_2^2+x_3^2+x_4^2+x_4T .$

   Với $\delta=0{,}585$ hai bất đẳng thức này mâu thuẫn. Lập luận không cần trích Định lý 2.4 và Bổ đề 2.3 của [ohr], cũng không cần trích dãy con.

2. **Hằng số $\beta$.** Mục mới `MUC_MOI_cau_truc_beta.tex` có luật dịch bậc $\beta_{s+1,\kappa+1}=\beta_{s,\kappa}$; trường hợp riêng là $\beta_{3/2,3}=\beta_{1/2,2}$. Do đó cận $0{,}214848<\beta_{1/2,2}<0{,}217398$ thay được bằng

       $0{,}215069<\beta_{1/2,2}=\beta_{3/2,3}<0{,}216383$.

3. **Câu về mã kiểm chứng số.** Các bao số của $\beta_{1/2,1}$, $\beta_{1/2,2}$, $\beta_{3/2,3}$ nay được nhân Lean kiểm chứng, nên có thể dẫn `KQ6_8_BoSung_bao_so_beta` thay cho các script dùng Arb.

4. **Mệnh đề 5.3.** Hai cận (vis) có chứng minh Lean đầy đủ (`S5Vis.nik_full`), theo đúng chứng minh trực tiếp trong bài.
