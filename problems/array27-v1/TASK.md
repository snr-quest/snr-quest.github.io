# 27-element sparse array · 27 阵元连续差分阵列

Maximize the aperture L of 27 distinct integer positions with minimum 0 and maximum L. The 351 unordered pairs must realize every positive distance from 1 through L. Repetition is fine. A full aperture implies L ≤ 351. No gaps or isolated extensions count. The fixed reference spans 251. Aim for L ≥ 252. A negative result at 252 alone does not rule out larger apertures.

在整数栅格上选择 27 个不同阵元位置，最小值为 0，最大值为 L。351 对阵元必须覆盖从 1 到 L 的每个整数间距。求尽可能大的 L。参考值为 251，目标是无缺口跨度至少为 252。只排除 252 仍不能排除更长的阵列。几何覆盖不能直接推断真实噪声下的测角性能。

- JSON fields / 字段。 `task` = `array27-v1`, `marks` = 27 nonnegative integers up to 351, including 0.
- Equivalent / 等价。 Reordering, reflection x → L − x. 重排或左右镜像。
- Local experiment / 本地实验。 `practice.json` has span 252 with distances 45 and 203 missing. Try changing several positions while keeping the endpoints. This example must fail verification. 练习布局缺失 45 和 203。可以固定两端，尝试同时移动多个阵元。评测器应拒绝这份练习数据。
- Verification / 复核。 Enumerate pairs and independently intersect shifted bitmaps. 枚举阵元对并用位图平移交叉检查。

Reference generated from [Wichmann W(4,8)](https://mathworld.wolfram.com/WichmannRuler.html). The ordered intervals consist of four 1s, a 5, four 9s, eight 19s, five 10s and four 1s. Background in [Schwartau et al., Table 2](https://doi.org/10.1109/OJAP.2020.3043541).

## Offline kit · 离线求解包

Python 3.10+, standard library. Run from the extracted directory.

```sh
python -I research.py reference.json best.json
python -I research.py answer.json
```

Read board.json and search locally. Write your own answer.json in the same two-field format as reference.json, at most 4096 bytes of UTF-8. The verifier checks feasibility. Only distinct constructions matching or beating the reference can be proposed to the community board. Check for equivalents in board.json. Describe your method, search budget, credit and limitations. Never modify the verifier or post automatically. References frozen on 2026-12-18. An improvement alone establishes neither novelty nor optimality.

解压后先复算参考解和当前最优公开解。在本地搜索并用与 reference.json 相同的两个字段生成 answer.json，UTF-8 编码不超过 4096 字节。验证通过说明构造可行。申请上榜还需达到或超过参考值，并与 board.json 中的构造不等价。说明方法、搜索规模、来源和局限。不要修改验证器或自动提交。参考值固定于 2026 年 12 月 18 日。超越参考值仍需查新，最优性另需证明。
