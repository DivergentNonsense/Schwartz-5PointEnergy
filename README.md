# Schwartz 五点球面能量相变

本项目用 Lean 形式化 Richard Evan Schwartz 对 Melnyk–Knop–Smith 五点能量相变猜想的证明。

设 <i>P</i> 为单位球面上五个互异点的构型，<i>d</i><sub>ij</sub> 为第 <i>i</i> 点和第 <i>j</i> 点之间的欧氏弦长。对正指数 <i>s</i>，Riesz 能量为

**<i>E</i><sub>s</sub>(<i>P</i>) = ∑<sub>0 ≤ i &lt; j ≤ 4</sub> <i>d</i><sub>ij</sub><sup>−s</sup>**

## 论文主定理

设 <i>s</i><sub>+</sub> = 15 + 25/512。Schwartz 在 2026 v4 的定理 1.1 中证明存在临界指数 <i>s</i><sub>∗</sub>，满足 15 &lt; <i>s</i><sub>∗</sub> &lt; <i>s</i><sub>+</sub>。下列极小构型按球面等距和重标号计。

- **0 &lt; <i>s</i> &lt; <i>s</i><sub>∗</sub>**　唯一极小构型是三角双锥，由两极和赤道上的等边三角形组成。
- **<i>s</i> = <i>s</i><sub>∗</sub>**　三角双锥与一个正方形底棱锥恰为两类极小构型。
- **<i>s</i><sub>∗</sub> &lt; <i>s</i> &lt; <i>s</i><sub>+</sub>**　每个指数对应一个唯一的正方形底棱锥极小构型。

对 −2 &lt; <i>s</i> &lt; 0，定理 1.2 采用势函数 <i>R</i><sub>s</sub>(<i>d</i>) = −<i>d</i><sup>−s</sup>，证明三角双锥是唯一极小构型。 [Schwartz 2026 v4 §1.2](https://arxiv.org/html/2301.05090v4#S1.SS2)

## 论文沿革

- **1977 年｜数值观察。** T. W. Melnyk、O. Knop 和 W. R. Smith 研究球面点能量的数值极小构型，在五点情形观察到极小构型从三角双锥转为正方形底棱锥。 [原论文书目](https://doi.org/10.1139/v77-246) · [Schwartz 对问题的回顾](https://arxiv.org/html/2301.05090v4#S1.SS1)
- **2010 年预印本、2013 年发表｜五电子问题。** Schwartz 先证明库仑势下五点的唯一极小构型是三角双锥。这对应正指数 <i>s</i> = 1。 [五电子论文](https://arxiv.org/abs/1001.3702v5) · [作者的发表记录](https://www.math.brown.edu/reschwar/energy_suite.html)
- **2016 年｜相变的原始完整证明。** Schwartz 发布 *The Phase Transition in 5 Point Energy Minimization*，以计算机辅助证明给出三角双锥唯一极小的指数范围，并确定临界相变。首版于 10 月 11 日上传，11 月 21 日发布 v3。 [2016 年原稿及版本记录](https://arxiv.org/abs/1610.03303v3)
- **2019–2020 年｜概要稿及期刊论文。** Schwartz 写成 *Five Point Energy Minimization: A Summary*，讲解长稿的主要思路并证明若干关键引理。期刊版题为 *Five Point Energy Minimization: A Synopsis*，2020 年发表于 *Constructive Approximation*。 [2019 年作者稿](https://www.math.brown.edu/reschwar/Papers/TBPsummary.pdf) · [2020 年期刊版](https://link.springer.com/article/10.1007/s00365-020-09500-7)
- **2023 年｜面向分工核对的重写。** Schwartz 以 *Divide and Conquer: A Distributed Approach to Five Point Energy Minimization* 为题重写长稿。2023 年 1 月的 arXiv 初版篇幅约为原稿的一半，并将证明组织为十个可分别核对的部分。 [2023 年初版](https://arxiv.org/abs/2301.05090v1)
- **2024 年｜按审阅任务编成七篇。** Schwartz 在作者网页回顾，完整稿曾多次尝试发表而未果。虽然重写稿已经给出证明的依赖图，各部分共用的背景材料和每位审阅者应阅读的范围仍需明确。他把相关背景补入对应分册，使审阅者能够逐篇核对。Paper 0 负责汇合其余六篇的结果。 [作者对审阅困难和拆分缘由的说明](https://www.math.brown.edu/reschwar/energy_suite.html)
- **2025 年 v3、2026 年 v4｜合订稿的后续修订。** v3 于 2025 年 1 月 15 日发布，将完整证明整理为七个可分别核对的部分。2026 年 9 月 28 日发布的 v4 根据审稿意见修订，并补充局部估计的细节、统一记号、复核计算程序。 [2025 年 v3](https://arxiv.org/abs/2301.05090v3) · [2026 年 v4 版本记录](https://arxiv.org/abs/2301.05090v4) · [作者的修订说明](https://arxiv.org/html/2301.05090v4#S1.SS4)

## 七篇分册与 Lean 工程

本项目以 **2026 v4** 的陈述、常数和适用范围为准，用七篇分册定位证明步骤和核对勘误。分册标题链接到 Schwartz 在 Brown University 发布的 PDF。

| 作者分册 | 内容 | 工程分组 |
| --- | --- | --- |
| [Paper 0 · Main](https://www.math.brown.edu/reschwar/Papers/five_point0.pdf) | 主定理与证明组装 | G0 |
| [Paper 1 · Energy Lemma](https://www.math.brown.edu/reschwar/Papers/five_point1.pdf) | 闭盒几何能量下界 | G5 |
| [Paper 2 · Big Calculation](https://www.math.brown.edu/reschwar/Papers/five_point2.pdf) | 分治计算与区域排除 | G6 |
| [Paper 3 · Local Analysis](https://www.math.brown.edu/reschwar/Papers/five_point3.pdf) | 三角双锥附近的局部凸性 | G2 |
| [Paper 4 · Interpolation](https://www.math.brown.edu/reschwar/Papers/five_point4.pdf) | 用辅助势建立 Riesz 比较 | G1 |
| [Paper 5 · Symmetrization](https://www.math.brown.edu/reschwar/Papers/five_point5.pdf) | 竞争构型的对称化 | G3 |
| [Paper 6 · Endgame](https://www.math.brown.edu/reschwar/Papers/five_point6.pdf) | 临界指数与极小构型比较 | G4 |

项目使用 Lean 4.36.0 和 Mathlib 4.36.0。仓库随附 Schwartz 2016 年完整相变论文（v3）的 PDF 与 TeX、2024 年七篇分册 PDF、2026 v4 主稿的 PDF 与 TeX，以及含 Java 源码的作者配套计算归档。v4 归档的大规模计算入口为 `TBP/6BigCalculation/Main`。 [文献与程序索引](参考文献/文献索引.md) · [勘误](ERRATA.md)

## 任务入口

可从任意一组选题。任务目录收录 G0 至 G6 的 56 项工作和 C-1 至 C-3 的 3 份共享成果。任务清单登记编号、直接依赖、Lean 类型与交付声明。 [任务卡目录](任务发布/README.md) · [登记清单](TASKS.md) · [入门任务](入门任务.md)

## 参与方式

| 方式 | 交付内容 | 入口 |
| --- | --- | --- |
| 数学审阅 | 原文核对、反例、证明推导或勘误 | 按任务编号提交数学证据 |
| 网页大模型 | 候选 Lean 证明、封闭计算或数学推导 | 提交候选成果，由维护者协助 Lean 核验 |
| 编程代理 | Lean 实现和本地验收记录 | 使用下方的编程代理指令 |

### 认领任务

**先查 Issue 和 PR，当场登记，随即开工。** GitHub 上的登记是认领记录。本地任务表用于选题和查题面。

1. **按任务编号查占用。** 在本仓库的 Issues 和 Pull requests 分别搜索编号，看看同一交付范围是否已有有效认领、进行中的 PR 或已合并的实现。已有认领或投稿时，在原 Issue 协作，或改选空闲范围。 [任务 Issues](https://github.com/Phat-137/Schwartz-5PointEnergy/issues) · [投稿 PR](https://github.com/Phat-137/Schwartz-5PointEnergy/pulls)
2. **在原 Issue 立即登记。** 留言写明任务编号和范围，例如 `claim G0-3 · 整项`，模型与档位可附在后面。范围空闲且留言发布成功，即可开始。还没有对应 Issue 时，用任务模板新建，标题写上编号，正文同时登记认领。 [任务 Issue 模板](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/new?template=task.yml)
3. **以交付范围判重。** 同一范围以最早且仍有效的登记为准。任务 Issue 重复时在先开的 Issue 汇合。整项认领覆盖各部分，原认领者可在原 Issue 释放具名范围。大型数值任务按下节选择独立模块。 [大型数值任务认领](#大型数值任务认领)
4. **关联投稿或释放。** 提交前再对照原 Issue 和已开的 PR。同一投稿的修订沿用原 PR 分支。完成整项时在提交到默认分支的 PR 描述写 `Closes #编号`，部分交付在正文写 `Refs #编号` 并列出所交范围。会自动关闭 Issue 的关键词和 Development 栏关联留给整项汇总 PR。退出时在原 Issue 留言 `disclaim 任务编号 · 范围`，该范围即重新开放。

按上述步骤先查重并登记，再开始证明、改文件或生成正式证书。先给出任务编号、拟交付范围和对应 Issue。已有认领时，核对登记链接和交付范围；范围空闲且用户授权在 GitHub 留言时，当场登记并返回链接。只有读取权限时，给出可复制的留言和对应 Issue 链接，收到用户发出的登记链接后继续。读不到在线状态时，请用户核对 Issue 和 PR。发现范围重叠时，给出已有认领或 PR 链接，再协作或改选。

### 大型数值任务认领

从[大型数值任务认领表](TASKS.md#大型数值任务认领)选一份完整的定理、闭域或固定叶盒。18 个具名范围随仓库提供 Lean 题面、交付文件和单片验收命令。G6 叶盒按固定清单独立认领，使用叶盒 ID 运行同一个单片验收脚本。首次可只选一份。

1. **确定范围。** 领取 G4-4 的中间指数段，登记 `claim G4-4 · s=[57/4,59/4]`，打开表中链接的 `MiddleExponent.lean`，运行 `python scripts/verify_task.py G4-4 --slice MiddleExponent --show` 查看完整题面和依赖。领取 G6 叶盒，先运行 `python -B scripts/g6/shard_manifest.py show g10Sharp root0 1000000`，将势、母根和路径换成所选项。
2. **登记开工。** 在原任务 Issue 查重后留言，写明这次认领的范围、独立 Lean 文件和声明。G6 使用查询给出的 `shard_id`、母树版本和精确端点，例如 `claim G6-9 · g10Sharp-root0-1000000`。运行 `python scripts/verify_task.py G6-9 --slice g10Sharp-root0-1000000 --show` 查看登记的交付文件和定理类型。登记成功即可开始。
3. **只验收这一份。** 按登记的定理类型实现交付声明。G4-4 中段运行 `python scripts/verify_task.py G4-4 --slice MiddleExponent`，上例 G6 叶盒运行 `python scripts/verify_task.py G6-9 --slice g10Sharp-root0-1000000`。提交本片证书、Lean 定理和复现命令。开销较重时在该范围内分批重放。部分 PR 写 `Refs #编号`，由整项汇总 PR 拼接全部已验收结果。 [分片验收](CONTRIBUTING.md#数值证书) · [PR 重放预算](Schwartz五点能量相变_Lean数值验证实现指南.md#pr-与发布的重放范围)

### 提交者自行核验 Lean

1. **本地。** 整项运行 `python scripts/verify_task.py G0-3`，用本次编号替换示例。具名分片附 `--slice 模块尾名`，G6 叶盒附 `--slice 叶盒ID`。分片命令只核验本次交付。 [分片验收](CONTRIBUTING.md#数值证书)
2. **自己的 GitHub fork。** 可在 fork 的 **Actions** 页面启用工作流，然后把任务分支向自己 fork 的默认分支开一个 Draft PR。确认 **base repository** 是自己的 fork，随后在 PR 的 **Checks** 查看 **Lean build / build**。普通 PR 构建公共数学、题面、检查器和小样本。改动具名分片或 G6 叶盒的 Lean 交付文件及其子模块时，Actions 自动选择对应 `--slice` 验收。改动整项交付文件时，执行整项验收。G6 整势覆盖随汇总模块的 PR 验收。 [Lean 工作流](.github/workflows/lean.yml)
3. **提交到本仓库。** PR 打开或任务分支更新后，打开 PR 的 **Checks → Lean build / build** 查看结果。失败时查看日志，修复后推送到同一分支。若显示 **Awaiting approval**，由本仓库有写权限的维护者批准运行。绿色检查表示当前提交通过该工作流，最终合并由维护者审阅决定。 [GitHub 的 fork 工作流批准规则](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/approve-runs-from-forks)

### 网页大模型

按上面的步骤登记后，将认领留言链接、任务卡、对应的执行说明小节和 Lean 题面交给模型。复制下方提示并填写编号，保存模型提供的 Lean 代码或数学推导，标记待 Lean 核验。

~~~text
任务编号 = 〈已选编号〉
认领范围 = 〈整项或具体范围〉
认领链接 = 〈GitHub Issue 正文或留言链接〉

先按 README 的认领规则核对范围。已有有效登记时，按附上的 Lean 题面和论文对应段落完成候选成果。给出证明代码或完整推导，注明实际用到的上游命题、适用范围和仍待验证的步骤。引用源码中已经存在的声明。
~~~

### 编程代理

开始实现前，按贡献指南核对 Lean 题面、模块拆分和数值证书的重放方式。 [Lean 证明写作](CONTRIBUTING.md#lean-证明写作)

1. 用能读写文件和运行终端的编程助手打开含 `lean-toolchain` 的项目目录。用分享包时先解压。
2. 在助手客户端选择模型和思考档位，复制下方提示并填写任务编号。

```text
任务编号 = 〈已选编号〉
认领范围 = 〈整项或具体范围〉
认领链接 = 〈已有登记时填写〉
模型 = 〈选填，客户端显示的模型名称〉
思考档位 = 〈选填，客户端显示的档位〉

请在当前工程中实际完成并核验这个任务，将工作成果和实际验证记录留在本地。

0. 从本仓库的 GitHub Issues 和 Pull requests 核对任务的实时占用。已有本人登记时，核对链接和范围后开始；范围空闲时，按 README 登记并返回链接，或者请用户发布准备好的认领留言。范围已被占用时，先给出原 Issue 或 PR 链接，再协作或改选。
1. 打开任务发布/ 中同编号的卡片，读取 TASKS.md 和 CONTRIBUTING.md，按「Lean 证明写作」组织证明。用 python scripts/verify_task.py 任务编号 --show 查找交付文件、声明名和类型。按编号打开 Lean 题面和执行说明的对应小节，只取证明涉及的上游接口。整项交付文件缺少时，用 python scripts/verify_task.py 任务编号 --init 生成个人草稿。具名分片使用原 Issue 登记的 Lean 文件，在 --show 命令附加 --slice 模块尾名，按其中的 Statement 开始。按题面的真实声明实现，使用执行说明中的论文位置、直接依赖和验收条件。核对当前工程的已有证明与依赖，记录本次交付范围。
2. 配置项目需要的工具与依赖。以 lean-toolchain、lakefile.toml 和 lake-manifest.json 为准，确认 Lean 4.36.0，按需运行 lake exe cache get。工具缺失时按官方安装方式配置。遇到工具链或系统权限问题时，记录具体阻碍并继续推进适合本地完成的工作。
3. 按任务说明复用现有定义、引理与证明，只修改本任务相关文件，并保留我已有的改动。上游证明尚在进行时，使用任务表登记的条件签名或先提交候选推导。若发现原文与现行命题有实质冲突，记录准确位置、反例或推导及影响，查 ERRATA.md 的现有记录，按登记流程处理受影响的结论。
4. 对大型数值任务，从 TASKS.md 的「大型数值任务认领」表选一份有明确模块和输出的定理、闭域或固定母树叶盒，只生成和重放本次认领范围的证书。较重闭项可在该范围内分批，复用已有的顶点界、递推或检查器正确性。G6 另外记录势、域版本、母根、母树哈希、叶路径，并用 Partition.leafBlock 重建精确端点。提交时附检查器版本和证书哈希。
5. 整项运行 python scripts/verify_task.py 任务编号。具名分片运行 python scripts/verify_task.py 任务编号 --slice 模块尾名，记录类型和公理检查结果。G6 另外按执行说明核验路径解码和根盒定理。分别记录题面审定、实现验收和依赖闭合。
6. 交付本地源文件、复现命令和结果。记录任务编号、Lean 声明、已验证范围及实际前提；候选推导和未闭合的部分分别注明。
```

本地构建、单任务核验和正式验收的命令见贡献指南。 [贡献指南](CONTRIBUTING.md#本地构建与交付) · [Lean 官方安装说明](https://lean-lang.org/install/manual/)

## 数学资料

- [分组执行说明](执行说明/README.md)提供原文位置、数学推导及实现步骤。
- 众包蓝图记录七组证明路线和新旧稿的对应关系。文献索引提供随附原文、作者程序和补充下载入口。 [众包蓝图](docs/Schwartz五点能量相变_众包蓝图.md) · [数学文献索引](参考文献/文献索引.md)
- [勘误登记](ERRATA.md)保存复现证据及修复记录。
- G6 的固定母树和初始叶路径见分片登记，已核验样本和性能数据见相应报告。 [分片登记](TASKS.md#初始分片清单) · [样本核验](G6样本核验.md) · [分级基准](G6分级基准.md)

[Schwartz v4](https://arxiv.org/html/2301.05090v4) · [Tumanov v2](https://arxiv.org/pdf/1208.5044v2)

## 项目归属

本项目是[超理论坛](https://chaoli.club/) **Lean Learning Meow 大语言模型众包形式化企划**的一部分。

<p>
  <img src="docs/assets/lean-learning-meow.png" alt="Lean Learning Meow" width="165">
  <a href="https://chaoli.club/"><img src="docs/assets/chaoli.png" alt="超理论坛" width="235"></a>
</p>
