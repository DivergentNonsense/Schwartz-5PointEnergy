# 参与和验收

## 认领与提交

按 README 的规则自行在任务 Issue 登记范围，登记后即可开始实现。任务清单给出交付物、直接依赖和 Lean 类型，执行说明提供论文位置和证明步骤。维护者按实际验收结果更新进度。 [认领任务](README.md#认领任务) · [提交者自行核验 Lean](README.md#提交者自行核验-lean) · [任务清单](TASKS.md) · [执行说明](执行说明/README.md)

实现文件采用任务表预定的模块和声明。交付记录使用原任务编号，写明范围、运行命令和结果。条件定理列明实际前提。涉及同一工作包的多片计算分别记录闭盒范围。模型和思考档位可随贡献记录。

对原文提出修订时，按[勘误流程](ERRATA.md)提交证据、拟议陈述和受影响的调用。正式公共规格由负责组与使用组共同审阅。

## 任务进度记录

| 字段 | 记录 |
| --- | --- |
| 题面 | 草拟、已审定。维护者确认实际量词、假设、边界和交付类型。 |
| 实现 | 未交付、待核验、已验证。保存运行命令、结果和实际 Lean 声明。 |
| 依赖 | 条件成立、已闭合。条件成立时写出仍需实证的上游声明。 |

工作包的初始状态和直接依赖见任务清单。交付记录沿用原编号，写明实际验证范围与仍需接入的依赖。依赖接入后按验收结果更新状态。 [任务清单](TASKS.md)

复杂工作包由负责人在同一任务记录中登记可独立验收的自然定理或封闭计算。适合分别交付的推导按实际工作量划分，同一个连续代数证明的短恒等式放在同一工作范围。

## 本地构建与交付

在含 `lean-toolchain` 的项目根目录运行命令。首次构建可用 `lake exe cache get` 下载锁定的 Mathlib 缓存。以下命令以 G3-2 为例，执行时填写自己的任务编号。

~~~sh
python scripts/verify_task.py G3-2 --show
python scripts/verify_task.py G3-2 --init
~~~

第一条列出交付文件、声明与可接受的 Lean 类型。第二条在 `.task-drafts/` 生成草稿。可将第一条显示的签名编号传给 `--init` 选择类型。完成证明后，把实现移到登记的交付路径，再执行单任务验收。

## 三级验收

| 阶段 | 命令 | 范围 |
| --- | --- | --- |
| 单任务 | `python scripts/verify_task.py G3-2` | 替换为本次任务编号。构建指定交付的模块，用 Lean 比较交付声明的完整类型，并检查传递公理。共享证明沿用原声明的公理审计。 |
| 模块合并 | `lake build` | 默认构建覆盖七组题面、所有项目证明、20 份球面模块、实幂与对数回归、G6 两棵小样本及自动公理审计。 |
| 正式发布 | `lake comparator` | 在支持 bubblewrap 的 Linux 环境用维护者基线的可信题面核对目标，并按需用 `lake check` 独立重放默认成果的证明。 |

任务实现可采用任务表登记的条件签名。验收脚本检查全部显式前提，并分别报告条件类型和闭合类型。可运行 `python scripts/verify_task.py G5-3` 核验已有的条件定理。允许的传递公理为 `propext`、`Classical.choice`、`Quot.sound`。维护者使用已审阅版本的任务表、数学规格和审计工具验收提交。

当前 [Comparator 配置](comparator.json)独立核验四条已有结果。各编号日常使用任务验收脚本。主定理、正指数闭右端点、负指数极小化与辅助势结论在各自闭合后接入正式验收。维护者将实际导出这些声明的模块设为 `solution_module`。可信基线应包括题面及传递导入、依赖锁文件、工具链与构建配置。维护者可在该基线导出独立题面，再向提交版传入 `--challenge-from-export`。含证明占位的题面通过 `lake build ComparatorChallenge` 独立构建。独立验收使用无提交者凭据的隔离环境。 [项目公理审计](Verification/ExistingTargets.lean) · [Lean 4.36 Lake 手册](https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/) · [Lean 验收手册](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

## 数值证书

提交中记录任务编号、定理和论文位置、精确数据及目标域、证书生成方式、Lean 检查结果。外部程序生成候选数据，Lean 通过正确性定理连接有理计算、舍入和真实结论。闭域验证核对边界、严格余量与分片覆盖。[Lean 数值验证实现指南](Schwartz五点能量相变_Lean数值验证实现指南.md)

G6 的分片按[任务清单](TASKS.md#g6-闭子树登记与核验)登记势、域版本、母根、固定母树哈希、叶路径、精确端点、检查器版本和证书哈希。G6-3、G6-4 的交付包括固定检查器、正确性证明、真实样本通过及非法数据拒绝。分片提交同时证明路径解码等式和根盒的 `StrictOnBlock`，重放本次交付范围。按编号运行的验收脚本核对整势交付。完整汇总按目标域覆盖执行。[G6 执行说明](执行说明/G6.md) · [分级基准](G6分级基准.md)

## 公共接口审阅

公共定义与数学签名由负责组和直接使用组共同审阅。检查证书格式、数值正确性和算术性能由 G6 负责，使用能量下界时由 G5 一并确认。专用于单个不等式或封闭数值证书的证明可采用简洁的局部组织。

| 文件 | 审阅责任 |
| --- | --- |
| `FivePointEnergy/Geometry/`、`FivePointEnergy/Contracts/`、`FivePointEnergy/TaskStatements/` | 数学规格提供组和直接使用组 |
| `FivePointEnergy/G6/` 及生产证书协议 | G6 与相关数学使用组 |
| `Verification/`、`scripts/verify_task.py`、`comparator.json`、构建与 CI 配置 | 仓库维护者 |

[基础 CI](.github/workflows/lean.yml)在 GitHub 托管环境以只读仓库权限运行，执行默认构建、随包源码校验和本次新增或改动的任务交付验收。正式验收使用维护者控制的基线。仓库确定后将实际审阅账号登记到 `CODEOWNERS`，并在主分支启用所需审阅与检查。[代码所有者说明](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-code-owners)

生产证书成批加入时，按势放入独立的 Lake 构建目标，默认构建保留公共数学、检查器及小型回归。单分片保留从定理到母树覆盖的调用，以便分机验证和汇合。

项目代码的发布许可和球面几何源码来源见许可登记。 [发布许可登记](Vendor/SOURCE.md#发布许可)
