# [G0-P] 高阶辅助势的显式竞争构型

<!-- task-id: G0-P -->

## 数学交付

对每个自然数 $k\ge7$ 构造 $G_k$ 能量低于三角双锥的显式竞争构型。固定题面中的纬度见证，核对有效性、棱锥谓词和严格能量差。

**直接依赖**　G0-1。

**当前状态**　闭合定理与传递公理已通过核验，证明经 [PR #8](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/8) 合并至 `main`。

**实现策略**　直接复用显式竞争构型的闭合证明。 [数学归约和实现步骤](../执行说明/G0.md)

## Lean 题面与验收

从 `FivePointEnergy.TaskStatements.G0` 导入题面。登记声明为 `FivePointEnergy.Tasks.G0.Task_G0_P.proof`，位于 `FivePointEnergy/Tasks/G0/Task_G0_P.lean`。

- 完整类型　`FivePointEnergy.TaskStatements.G0.G0_P`

数学估计与有限算术。取北极与纬度 $z=-1/k$ 上的四个正方形顶点。验收构型有效性、$`k=7,8,9`$ 三项有理比较和 $k\ge10$ 的统一指数函数估计。

`python scripts/verify_task.py G0-P --show` 查看登记。`python scripts/verify_task.py G0-P` 核验交付与传递公理。

[v4 Theorem 1.3](https://arxiv.org/html/2301.05090v4#S1.SS2) · [v4 §3.7](https://arxiv.org/html/2301.05090v4#S3.SS7) · [分组执行说明](../执行说明/G0.md#g0-p-高阶辅助势的显式竞争构型) · [G0_P](../FivePointEnergy/TaskStatements/G0.lean) · [提交与验收](../CONTRIBUTING.md#三级验收)
