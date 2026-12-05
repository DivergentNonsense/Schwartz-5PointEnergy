# [G0-N-A] 负指数全局最优与辅助势汇总

<!-- task-id: G0-N-A -->

## 数学交付

v4 Theorem 1.2 及 Theorem 1.3 中全局极小的辅助势汇总。验收 $-2<s<0$ 和整数 $2\le k\le6$ 的等距唯一性，保持实际构型量词。

**直接依赖**　G0-N、G2-N、G6-N、G1-N、G0-4 的辅助势比较、G1-10。

**当前状态**　已验收覆盖 v4 定理 1.2 与定理 1.3 中全局极小结论的条件组装。Lean 明列六项输入，待接入 G0-N、G2-N、G6-N、G1-N、TumanovMinimum 和 AuxiliaryComparisons 的闭合证明。 · [条件组装](../FivePointEnergy/Tasks/G0/Task_G0_N_A/Assembly.lean) · [#87](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/87) · [Issue #85](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/85)

## Lean 题面与验收

从 `FivePointEnergy.TaskStatements.G0` 导入题面。登记声明为 `FivePointEnergy.Tasks.G0.Task_G0_N_A.proof`，位于 `FivePointEnergy/Tasks/G0/Task_G0_N_A.lean`。

- 完整类型　`FivePointEnergy.TaskStatements.G0.G0_N_A`

定理组装。先合成 $G_3$ 的全局唯一极小，再把 $G_2,G_3,G_5$ 的严格比较代入负指数插值。核对互异、等距唯一性和 $s=-1$ 回归点。汇总 $G_2,\ldots,G_6$ 的结论。

`python scripts/verify_task.py G0-N-A --show` 查看登记。`python scripts/verify_task.py G0-N-A` 核验交付与传递公理。

[v4 Theorems 1.2–1.3、§3.7](https://arxiv.org/html/2301.05090v4#S1.SS2) · [分组执行说明](../执行说明/G0.md#g0-n-a-负指数全局最优与辅助势汇总) · [G0_N_A](../FivePointEnergy/TaskStatements/G0.lean) · [提交与验收](../CONTRIBUTING.md#三级验收)
