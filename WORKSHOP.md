# [Problem Workshop · 出题工坊](https://snr-quest.github.io/workshop/)

## Research Tree · 研究树

打开[研究树](https://snr-quest.github.io/tree/)，按验收状态选择目标，进入「工坊拆题讨论与评审」参与讨论。也可以复制对应的 Agent 提示词，在本地验算。ED01–16 是树外参考引理，允许多个节点参考同一个成果。参考关系不计复用分。

- 一个节点只有一套拆分，使用固定的 `tree:<节点 ID>` 讨论和版本记录。根是第 1 层，每次分 2–4 题，第 5 层不能再拆。维护者在原记录修订，不能另开第二条拆分历史。
- 只有 Maintainer 可以发起或修订拆分。尚无子题时，逐项填写命题和降难理由，并说明组合条件及最难一支。已登记的方案绑定仓库中的命题、父子关系、假设及版本摘要。
- 送审时检查原量词和误差是否保留。独立评审逐项说明少了什么困难，再假设其他分支已解决，检查最难一支是否仍然等价或更难。若遗漏了核心假设，或只分出一道热身题，要求修改。程序只检查结构和评审记录，数学判断由评审者作出。
- 需要至少 1 位独立 Planner 或 Maintainer。拆到第 5 层需要 2 位。另由未参与设计和本版评审的 Maintainer 归档。新版本须重新评审。拆题提案发布不取代证明验收。
- 所有节点、组合条件（`*-JOIN`）与共享见证（`CD-005-JOINT`）分别验收。运行 `python -I tree_proofs.py check <ID> proof.txt` 只在本地验算。验算通过、目标仍待证且参与者明确同意公开投稿时，才追加 `--submit` 创建 `SNR Tree | tree-v1` Issue。同一账号每 60 秒最多提交 1 次，单次构建内每名作者最多允许 2 次（基础赛道 3 次）Lean 失败配额，已验收的历史研究树证明由 `tree-archive.json` 固化保存，非 `SNR ` 协议 Issue 不触发整站重构建。CI 使用隔离的 Lean 4.36.0 + Mathlib v4.36.0 容器自动验算，首个通过者获得对应原创分。

The registered proposals live in [tree_spec.py](tree_spec.py), [cd005_l4_spec.py](cd005_l4_spec.py), [milac_spec.py](milac_spec.py), [isac_spec.py](isac_spec.py) and [air_spec.py](air_spec.py). CD-004 and CD-005 Levels 1–3 use [ResearchTree.lean](formal/ResearchTree.lean); CD-005 Level-4 splits live in [BitBudgetL4.lean](formal/BitBudgetL4.lean) (keeping existing L1–L3 digests unchanged, expanding CD-005 Mathlib imports for Chebyshev/Bernstein/Taylor/CauchyIntegral analysis, and raising limits to 160000 bytes / 4000 lines with automatic zlib+base64 transport above 64 KB). CD-008 uses [MiLAC.lean](formal/MiLAC.lean) and [MiLACTree.lean](formal/MiLACTree.lean) so the first two trees retain their original proof digests. Each target in the [manifest](https://snr-quest.github.io/tree/index.json) has a separate brief and Lean starter. A branch, a conditional implication and the original conjecture each require their own accepted proof. The CI sandbox checks Lean 4.36.0 + Mathlib tactic proofs via `tree_proofs.py`. CD-008-A2, CD-005-XL-JOIN, CD-005-XH-JOIN, and the CD-008 joins other than D3-JOIN are unscored practice. Their first verified proofs still receive attribution.

CD-009 uses [ISAC.lean](formal/ISAC.lean) and [ISACTree.lean](formal/ISACTree.lean) in a separate import closure. Its four-level plan covers reliability calibration, achievability and a converse. Review the bank construction and scalar comparison as proposed routes. Neither may restrict the set of measurable schemes in the root. Nine practice nodes and all eight conditional joins are unscored. The original conjecture and fourteen other nodes accept Original points.

CD-010 defines the weighted calibration objective and the two-weak-path conjecture in [AirCalibration.lean](formal/AirCalibration.lean). Its [four-level plan](formal/AirCalibrationTree.lean) separates hardware constraints, local expansion, generic geometry and matrix approximation. Check that all four branches together retain the original infimum, almost-everywhere quantifier and uniform bounds including zero delay separation. The auxiliary hypotheses are open. Twelve practice targets and nine conditional joins are unscored. Nineteen targets including the root are eligible for Original points.

Tree drafts and revisions require a `plan` with the current `basis` and a `children` array. For registered plans the client sends an empty array and the server binds the registered obligations. For an unsplit node below level 5, a Maintainer supplies 2–4 distinct claims with a `reduction` each. Publishing a draft archives a specification. A new branch still requires a source change to register its statements. Issue text cannot create executable statements.

An independent approval includes an `assessment` covering the parent (`coverage`), each child in order (`children`) and the residual difficulty (`hardest`). Level 5 needs two independent approvals. A change request only needs a reason. Each review attaches to the exact version digest. A revision supersedes prior votes. Run `python -I test_tree.py` and, after building, `node test_tree.cjs`.

## 邀请与参与

1. 在[账号页](https://snr-quest.github.io/account/)绑定 GitHub。等 Actions 发布设备记录后，刷新[工坊邀请区](https://snr-quest.github.io/workshop/#invites)。创始 Maintainer 或其他 Maintainer 输入对方 GitHub 用户名，预览 Planner 邀请。确认预览中的账号和数字 ID 后，原样发布公开 Issue。
2. 网站重建后，在邀请列表复制相应的邀请链接发给本人。邀请链接公开，只有目标 GitHub 数字 ID 能通过自己的 Issue 接受。接受一次邀请即可担任 Planner，既可出题，也可独立评审他人的题案。邀请不提供组织成员资格或仓库权限，也不会自动发私信。邀请不依赖对方已有站内账号。
3. 受邀者在工坊确认接受，随后登录账号页并等待重建。关闭邀请或接受 Issue 可撤销对应授权。关闭相关记录可能使尚未归档的后续操作失效。其他人的 Maintainer 申请仍须由另一位 Maintainer（含创始 Maintainer）独立批准，任何人都不能自提自批、自审或自行发布自己的题案。
4. 任何 GitHub 用户都可在项目页点击“建议改题”，或在工坊选择“新问题”提供线索。每条建议和题案都有自己的 GitHub Issue，在原 Issue 下回复讨论。不要发送未公开论文、受限数据或个人联系信息。
5. Planner 可从建议起草并保留建议人署名，也可直接起草。选择现有项目后可以载入原题资料。请单独核对原始假设并写清科学意义、对照、指标、检验和改动理由。草稿和送审版本均公开。每次改动请发新版，保留旧 Issue。
6. 另一位未参与本题设计的 Planner 检查是否偷换假设、基准是否公平、验算能否复现以及工程决策是否受影响。每人每版一票，必须说明依据。只要有要求修改的意见，该版就不能发布。建议人和历次起草人不能评审或发布。至少一名独立评审同意后，由另一名未参与本版评审的 Maintainer 确认发布。有其他利益冲突时请主动回避。
7. 正式发布的版本及署名写入独立 Git 分支。新版本需重新评审。工坊发布只冻结研究题案，不执行用户代码、不改变线上题面或积分。上线可运行项目时，维护者另提代码 PR，说明对应题案版本，审查验算器、正负例、作者利益冲突及历史结果迁移。工坊本身没有积分。

## Participation

Any GitHub user may start a suggestion or discuss a problem in its linked Issue. Sign in on the account page and wait for Pages to rebuild before using editorial controls. Maintainers (including the Founding Maintainer) can invite a GitHub user by login in the invitations section. Check the numeric GitHub ID in the preview. Submit the prefilled Issue unchanged and share its Workshop invitation link after deployment. Only the target account can accept. A single Planner invitation covers drafting and independent review. It grants no repository access. Maintainer applications require another approver, and no account can self-approve, self-review, or self-publish.

Planners draft new questions or revise existing ones. Adopt a suggestion to credit its author. Choose a public draft or a review request. Document the exact claim, significance, original assumptions, baseline, reproducible check, sources and rationale. Post each revision as a new Issue. An independent Planner must explain their review decision. Suggestion and version authors cannot review or publish their thread. At least one approval and no requests for changes are required. A separate Maintainer confirms publication. Disclose conflicts and recuse yourself when appropriate. Different accounts do not prove different people.

## 旧邀请 · Earlier invitations

迁移时同一邀请人给同一账号发出的两份旧角色邀请会合并显示，两个原链接均可使用。受邀者需明确接受 Planner 一次。单份旧邀请不会授予新权限。请保持两份原邀请开启，关闭任一份会撤销合并授权。

Two matching legacy invitations from the same issuer to the same recipient appear as one pending Planner invitation. Both links work. Explicit Planner acceptance is required. A lone legacy invitation grants no new permissions. Closing either original revokes the combined grant.

## Records and operations

- [Workshop JSON](https://snr-quest.github.io/workshop.json) exposes projects, field limits, suggestions, version histories and credits. The [accounts snapshot](https://snr-quest.github.io/accounts.json) includes invitations. Look up each Issue number in [receipts](https://snr-quest.github.io/receipts.json). A signed-in GitHub user creates each public record. Do not put secrets, unpublished material or executable verification code in Issues.
- Account actions use `SNR Account | invite` and `SNR Account | accept`. Workshop actions use `SNR Workshop | suggest`, `draft`, `revise`, `review` or `publish`. The web forms generate exact JSON. The schemas are in [identity.py](identity.py) and [workshop.py](workshop.py). Discussion comments never grant authority or count as reviews.
- Actions replays open Issues by number, using GitHub author IDs. Each revision binds its parent digest, text, author, stage and target. A review must match the latest version. Publication binds the exact set of reviews. A stale operation must be retried against the current snapshot. Closing a grant or editing a live Issue can invalidate dependent operations. Keep active Issues open.
- Published specifications are stored in `releases.json` on the data-only branch `workshop-archive`, created on first publication. A separate job with repository write access runs only when the release snapshot changes. It replays current Issues against the prior archive, checks the expected digest, writes one JSON blob with a fast-forward Git push and gates deployment. A change during the build may require rerunning Pages. Archived versions survive ordinary Issue edits, closure and revocation. The repository, workflow and users with repository write access are trusted.
- Published specifications are unscored and cannot change executable protocols or past scores. A runnable challenge requires a separate reviewed code change. Workshop status does not certify scientific correctness.
- Local checks use `python -I test_identity.py`, `python -I test_workshop.py`, `python -I board.py build` and `node test_workshop.cjs`. To replay published history locally, supply `--archive PATH` with the archived JSON and `--issues PATH` with GitHub Issue API pages.
