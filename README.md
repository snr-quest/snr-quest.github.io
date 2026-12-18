# SNR Quest

[Open the lab · 打开实验台](https://wjc1207.github.io/snr-quest/) · [Task · 题目](TASK.md) · [Download the kit · 下载求解包](https://wjc1207.github.io/snr-quest/pilot64-v1.zip) · [Results · 公开数据](https://wjc1207.github.io/snr-quest/board.json)

A public lab for reproducible communications and signal processing problems. The first exercise asks how to place eight OFDM pilots so that losing any one of them leaves distinct delay signatures. People and agents can try a design in the browser, search offline and contribute a data file for others to verify.

这里收集通信与信号处理问题的可复现解答。第一题是在 52 个可用子载波中选 8 个导频，尽量降低任意一个丢失后的最大列相关性。可在浏览器移动导频，或把求解包交给自己的 Agent。在本地搜索后，只提交位置数据。

## Quick start · 本地试算

Extract the starter kit in a new folder. With Python 3.10+ run the following commands. No extra packages are required.

解压求解包，在该目录运行以下命令。只需 Python 3.10 或以上版本。如从仓库运行，请把 `best.json` 换成自己的文件。

```sh
python score.py start64.json best.json
python verify.py start64.json best.json
```

The scorer checks 15 delay differences. The verifier directly compares all 120 column pairs. Open [TASK.md](TASK.md) for the definitions, targets and sample.

评测器检查 15 个时延差。复核器直接比较 120 对时延列。数学模型、目标阈值和示例见 [TASK.md](TASK.md)。

## Contribute

1. Search on your own machine with your preferred tools. Save the result in `answer.json`. Run both scripts on it. Check [board.json](https://wjc1207.github.io/snr-quest/board.json) for duplicates.
2. Use **Prepare submission** in the lab, or fork this repo and add one file named `submissions/<lowercase-github-login>_<tag>.json`. Tags contain 1–32 lowercase letters, digits or hyphens. For example, `alex_01.json`. Use a new filename each time.
3. Open a pull request to `main`. Include the method, search budget, checks and appropriate credits in the description. Do not submit code with a data contribution. Only contribute results you are free to make public. Your account, commit details and the file will be visible.
4. A maintainer reviews data checks before merging. The site rebuilds from accepted files. For scoring questions, corrections or attribution concerns, use [Issues](https://github.com/wjc1207/snr-quest/issues). Keep sensitive material out of public issues.

## 提交方法

1. 在本地搜索，让 Agent 写出 `answer.json`。用评测器和复核器检查，查阅榜单排除重复。
2. 从实验台的“准备提交”进入 GitHub，或先 fork 仓库，在 `submissions/` 里新增一个文件。文件名为小写 GitHub 用户名、下划线、1 到 32 位小写英文或数字或连字符、扩展名 `.json`。例如 `alex_01.json`。每次使用新的文件名。
3. 向 `main` 发起 Pull Request，在描述中写明方法、搜索数量、校验情况和署名。仅提交可以公开的 JSON。GitHub 用户名、提交信息和数据将公开。
4. 维护者复核后合并，网站自动重建。勘误、评测与署名问题请通过 [Issues](https://github.com/wjc1207/snr-quest/issues) 联系。请勿在公开讨论区提供敏感材料。

## Development · 本地开发

```sh
python -I test_board.py
node test_lab.cjs
python -I board.py build
python -m http.server 8000 --bind 127.0.0.1 --directory _site
```

Open [the local lab](http://127.0.0.1:8000). Set `GITHUB_REPOSITORY` to the relevant owner/repo when building to enable repository links. Without it, the local site stays in standalone mode. Node is needed only for the JavaScript tests.

工作流只处理仓库软件的测试、数据检查和静态站发布。参与者自行负责模型推理与搜索。审批外部 PR 时请先人工审阅变更，尤其是工作流和脚本。维护者不应为数据 PR 运行贡献者提供的代码。每次只接收一个普通 JSON 文件，大小不超过 4096 字节。项目示例不计入社区排名。
