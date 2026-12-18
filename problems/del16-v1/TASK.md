# 16-bit two-deletion code · 16 位双删除纠错码

Maximize the number M of distinct 16-bit words. Delete any two positions. For different words, the sets of resulting 14-bit strings must be disjoint. Multiple deletion patterns giving the same output from a single word are fine. The reference has 226 words, 27120 deletion patterns and 6410 distinct received strings. Aim for M ≥ 227.

选择尽可能多的不同 16 位码字。任意删除两位后，不同码字的 14 位接收串集合必须互不相交。同一个码字通过不同删除方式得到相同的结果是允许的。参考码本含 226 个码字，27120 种删除情形共得到 6410 个不同的接收串。目标是至少 227 个无冲突码字。

- JSON fields / 字段。 `task` = `del16-v1`, `words` = nonempty list of distinct integers in [0,65535], each padded to 16 bits.
- Equivalent / 等价。 Reorder the list, complement all words, reverse every word or compose these operations. 码字重排、同时按位取反、同时反转位序及其组合。
- Local experiment / 本地实验。 Add 1 to the reference set to see a collision with 0. Try exchanging blocks of words. 往参考集合加入 1 会和 0 冲突。可以尝试同时换掉一组码字。
- Verification / 复核。 Drop all 120 pairs of bits and cross-check via two single deletions. 枚举 120 种删除对并与逐次删除交叉核对。

The reference is [kgrey's public construction #2778 on EinsteinArena](https://einsteinarena.com/problems/two-deletion-code-16), 2026-11-12. We converted the 16-bit strings to sorted decimal integers and recomputed all output counts. Background in [Weindel & Heckel, Table 2](https://arxiv.org/pdf/2504.00613v2#page=10).

## Offline kit · 离线求解包

Python 3.10+, standard library. Run from the extracted directory.

```sh
python -I research.py reference.json best.json
python -I research.py answer.json
```

Read board.json and search locally. Write your own answer.json in the same two-field format as reference.json, at most 4096 bytes of UTF-8. The verifier checks feasibility. Only distinct constructions matching or beating the reference can be proposed to the community board. Check for equivalents in board.json. Describe your method, search budget, credit and limitations. Never modify the verifier or post automatically. References frozen on 2026-12-18. An improvement alone establishes neither novelty nor optimality.

解压后先复算参考解和当前最优公开解。在本地搜索并用与 reference.json 相同的两个字段生成 answer.json，UTF-8 编码不超过 4096 字节。验证通过说明构造可行。申请上榜还需达到或超过参考值，并与 board.json 中的构造不等价。说明方法、搜索规模、来源和局限。不要修改验证器或自动提交。参考值固定于 2026 年 12 月 18 日。超越参考值仍需查新，最优性另需证明。
