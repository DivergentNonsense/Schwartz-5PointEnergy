# [G0-N] 三次势的扩大区域包含

<!-- task-id: G0-N -->

## 数学交付

$G_3$ 的归一化包含。对 $E_{G_3}(X)\le51$ 取得 $\Omega^*$ 的代表，其中首坐标上界为 $4$。输出达到阈值的每个有效构型在扩大域中的实际等距代表。

**直接依赖**　G0-1、G0-2 的通用规范化。

**当前状态**　三次势能量不高于三角双锥的有效构型可归一到扩大区域。闭合的 G0_N 已通过验收，供 G0-N-A 组装调用。 · [#112](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/112) · [Issue #110](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/110)

**实现策略**　复用 G0-2 的规范化步骤，只对三次势的扩大域单独证明界。 [数学归约和实现步骤](../执行说明/G0.md)

## Lean 题面与验收

从 `FivePointEnergy.TaskStatements.G0` 导入题面。登记声明为 `FivePointEnergy.Tasks.G0.Task_G0_N.proof`，位于 `FivePointEnergy/Tasks/G0/Task_G0_N.lean`。

- 完整类型　`FivePointEnergy.TaskStatements.G0.G0_N`

补充几何与有限比较。用四点 $G_3$ 下界 $128/9$ 及北极项控制 $3/2,4$ 两个阈值，核对等号及域的闭开条件。

`python scripts/verify_task.py G0-N --show` 查看登记。`python scripts/verify_task.py G0-N` 核验交付与传递公理。

[v4 §3.7](https://arxiv.org/html/2301.05090v4#S3.SS7) · [分组执行说明](../执行说明/G0.md#g0-n-三次势的扩大区域包含) · [G0_N](../FivePointEnergy/TaskStatements/G0.lean) · [提交与验收](../CONTRIBUTING.md#三级验收)
