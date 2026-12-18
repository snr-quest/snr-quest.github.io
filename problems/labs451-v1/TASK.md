# 451-bit low-autocorrelation sequence · 451 位低自相关序列

Encode 0 as −1 and 1 as +1. For each shift k = 1,…,450 compute C(k) = sum of s[i] × s[i+k] for i = 0,…,450−k. Minimize E = sum of C(k)² over those shifts. Count one side only, without wraparound. Merit factor F = 451²/(2E). Peak absolute sidelobe is diagnostic only. All 451-bit strings are eligible for evaluation. The reference has E = 12625 and peak 21. Exactly 225 overlaps have odd length, so E ≡ 1 mod 4. Aim for E ≤ 12621.

0 映射为 −1，1 映射为 +1。每个正时延只累加重叠区内的乘积，平方后对 1 至 450 的时延求和。无循环移位，不含零时延，不限制对称性。参考能量为 12625，峰值旁瓣为 21。225 个重叠长度为奇数，因此能量模 4 余 1。目标为 12621 或更低。只有能量参与排名。

- JSON fields / 字段。 `task` = `labs451-v1`, `sequence` = a string of exactly 451 ASCII bits, with leading zeroes preserved.
- Equivalent / 等价。 Reversal, complement, sign alternation and compositions. 反转、取反、交替取反及其组合。
- Local experiment / 本地实验。 Compare single flips to multi-bit moves and restarts. 可以比较单点翻转、多位联合改变及不同初值的表现。
- Verification / 复核。 Bit disagreement counts and direct products for every lag. 按位异或与逐项乘加交叉核对。

Reference sequence converted from hexadecimal to 451 binary digits from Table 3 of [Prioritizing Search Space Regions in the Low Autocorrelation Binary Sequences Problem](https://arxiv.org/pdf/2607.09688#page=11) by Blaž Pšeničnik, Borko Bošković, Jan Popić and Janez Brest (2026), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Offline kit · 离线求解包

Python 3.10+, standard library. Run from the extracted directory.

```sh
python -I research.py reference.json best.json
python -I research.py answer.json
```

Read board.json and search locally. Write your own answer.json in the same two-field format as reference.json, at most 4096 bytes of UTF-8. The verifier checks feasibility. Only distinct constructions matching or beating the reference can be proposed to the community board. Check for equivalents in board.json. Describe your method, search budget, credit and limitations. Never modify the verifier or post automatically. References frozen on 2026-12-18. An improvement alone establishes neither novelty nor optimality.

解压后先复算参考解和当前最优公开解。在本地搜索并用与 reference.json 相同的两个字段生成 answer.json，UTF-8 编码不超过 4096 字节。验证通过说明构造可行。申请上榜还需达到或超过参考值，并与 board.json 中的构造不等价。说明方法、搜索规模、来源和局限。不要修改验证器或自动提交。参考值固定于 2026 年 12 月 18 日。超越参考值仍需查新，最优性另需证明。
