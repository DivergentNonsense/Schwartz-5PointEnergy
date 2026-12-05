# [G2-N] 三次势的局部严格极小

<!-- task-id: G2-N -->

## 数学交付

$`\Omega_0\setminus\{\xi_0\}`$ 上的严格 $G_3$ 局部比较。Lean 证明在原势 $G_3$ 上直接应用 Taylor 展开。

**直接依赖**　G2-1 的点对公式、G2-4 的导数工具、G2-5 的闭立方体到局部区域传递。

**当前状态**　已验收并合并，闭合的三次势局部严格比较可供 G0-N-A 调用。 · [#142](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/142)

**实现策略**　用 $\mathbb Z[\sqrt3]$ 核证中心驻点、Hessian 和三、四阶偏导界，复用三次基势的点对估计控制五阶余项。 [数学归约和实现步骤](../执行说明/G2.md#g2-n-numerics)

## Lean 题面与验收

从 `FivePointEnergy.TaskStatements.G2` 导入题面。登记声明为 `FivePointEnergy.Tasks.G2.Task_G2_N.proof`，位于 `FivePointEnergy/Tasks/G2/Task_G2_N.lean`。

- 完整类型　`FivePointEnergy.TaskStatements.G2.G2_N`

G0-N-A 将本定理与 G6-N 的外域比较接合。 [已合并证明](../FivePointEnergy/Tasks/G2/Task_G2_N.lean)

`python scripts/verify_task.py G2-N --show` 查看登记。`python scripts/verify_task.py G2-N` 核验交付与传递公理。

[v4 §3.7、§5](https://arxiv.org/html/2301.05090v4#S3.SS7) · [分组执行说明](../执行说明/G2.md#g2-n-三次势的局部严格极小) · [G2_N](../FivePointEnergy/TaskStatements/G2.lean) · [提交与验收](../CONTRIBUTING.md#三级验收)
