# pilot64-v1 · One missing OFDM pilot

## English

Pick eight distinct equal-power pilots P among the 52 nonzero integers from −26 to 26 in a synchronized 64-point OFDM symbol. Candidate delays t are 0 through 15 samples. The receiver knows which pilot was erased. For each surviving set Q, the normalized delay columns have entries exp(−2πikt/64) / √|Q| for k in Q. Minimize the maximum absolute inner product of two different columns under the worst single erasure.

```text
mu(Q) = max over d = 1,...,15 of |sum over k in Q of exp(2π i k d / 64)| / |Q|
mu_full(P)  = mu(P)
mu_worst(P) = max over k in P of mu(P without k)
```

Qualify at mu_worst ≤ 0.5411472162. A second mark requires mu_full ≤ 0.3816849984 as well. The Python scorer decides at ten decimal places. Order by worst score, then full score, then filename, lowest first. Reordered copies count once. Report equivalent translations or reflections. This exercise makes no claim of global optimality or real-world performance.

In the extracted kit, run `python score.py start64.json best.json`. Search locally for a new layout, excluding duplicates in board.json. Save a UTF-8 JSON object with just the two fields shown below. Run `python score.py answer.json` and `python verify.py answer.json`. Report the method, candidate count, both scores, worst loss, prior work and limitations. Do not submit anything automatically.

### Worked example · 项目示例

```json
{"task":"pilot64-v1","pilots":[-26,-15,1,4,10,19,23,26]}
```

Changing 6 to 23 in the baseline gives 0.5331380971 under the worst loss and 0.3816425750 with all eight present. This is the only single replacement that meets both targets out of 8 × 44 possible replacements. To reproduce the search, try every currently selected position against each of the 44 unused positions.

项目示例把起点的 6 改成 23，最坏值为 0.5331380971，完整值为 0.3816425750。在起点的 8 × 44 种单点替换中，只有这一种同时满足两个目标。可以枚举 8 个已选位置和 44 个空位，逐一替换并复算。

## 中文 · 丢一个导频后，怎样保持时延可区分？

这是一道自拟的协作测试题。目标是改善给定起点，没有声称它是学界未解题。只提交位置数据即可，不需要上传可执行代码。

## 问题

一个理想同步的 64 点 OFDM 符号，等功率导频所在位置构成集合 P。从 −26 到 −1、1 到 26 这 52 个整数中选 8 个不同的位置。接收端知道丢失的是哪一个导频。信道候选时延为整数采样点 0 到 15。

对于实际留下的导频集合 Q，定义归一化的最大列相关

```text
mu(Q) = max over d = 1,...,15 of |sum over k in Q of exp(2π i k d / 64)| / |Q|
mu_full(P)  = mu(P)
mu_worst(P) = max over k in P of mu(P without k)
```

**主目标**是最小化 `mu_worst`。初次挑战要求比 `start64.json` 的 0.5411482162 至少降低 0.000001。**附加挑战**是同时保持 `mu_full` 不超过起点的 0.3816839984 加 0.000001。基于评测器显示的十位小数判断。目标是一次可复现的改进，不要求证明全局最优。没有改进时也可以记录已经测试的范围和失败原因。

## 交给 agent 的任务

> 读当前目录的 TASK.md、start64.json 和 score.py。先复算起点，再在本地寻找满足主目标的新布局，尽量满足附加挑战。保留原文件，把最好的候选写入 answer.json，运行 python score.py answer.json 验证。另用简短文字写出你接续的版本、用了什么方法、评估了多少个不同候选、两个分数、最不利的丢失位置和下一步建议。请勿联网、外发结果或更改计分器。没有达到目标时明确说明。

## 提交与复核

提交 UTF-8 JSON，最多 4096 字节，字段与起点文件相同。下例是起点格式。

```json
{"task":"pilot64-v1","pilots":[-26,-15,1,4,6,10,19,26]}
```

评测器接受任意排列，输出会排序。同一集合重复提交只算一次。对这两个指标，平移和镜像也保留分数，前提是变化后依然满足频带约束。复核时记录这种等价关系。

**第二位参与者的任务**。拿到第一位的答案，不看搜索代码，从归一化傅里叶矩阵直接计算每一对时延列的内积。对全部接收和 8 种缺失情形逐一核对。若结果一致，尝试在保留主目标的前提下改善完整接收表现。若结果不一致，先给出能复现差异的最小样例。
