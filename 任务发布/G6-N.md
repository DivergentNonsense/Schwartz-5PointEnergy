# [G6-N] 三次势在扩展域的全域严格比较

<!-- task-id: G6-N -->

## 数学交付

$G_3$ 在 $\Omega^*\setminus\Omega_0$ 上的严格比较，基准为 $51$。两棵母根的公共面由闭覆盖承接，三次势使用同一套叶验证接口。

**直接依赖**　现有的 $\Omega^*$ 定义（G0-N 共用）、G6-4 的参数化检查。

**当前状态**　已合并 501 个区域排除证书。归约后的目标域保留 1936 个叶盒，已交付 0 个。按[闭域计算表](../TASKS.md#g6-的闭域计算)选取保留叶盒。 · [#99](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/99) · [#141](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/141) · [Issue #116](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/116)

**实现策略**　按两个母根分别选叶盒并复用三次势运算，最终核对公共边界。 [数学归约和实现步骤](../执行说明/G6.md#g6-各势的执行策略)

## Lean 题面与验收

从 `FivePointEnergy.TaskStatements.G6` 导入题面。登记声明为 `FivePointEnergy.Tasks.G6.Task_G6_N.proof`，位于 `FivePointEnergy/Tasks/G6/Task_G6_N.lean`。

- 完整类型　`FivePointEnergy.TaskStatements.G6.FullDomainComparison .g3`

两个母根为 $[0,2]\times([-2,2]^2)^3$ 和 $[2,4]\times([-2,2]^2)^3$。两根均按 $\Omega^*\setminus\Omega_0$ 与根盒之交验收，公共面 $p_{01}=2$ 由闭覆盖承接。登记精确根盒、母树叶路径和核验结果。[作者两次运行的记录](../G6分级基准.md#作者分区与现有样本)

单片按[母树清单](../TASKS.md#初始分片清单)查询并在原 Issue 登记，将查询得到的 `shard_id` 代入 `python scripts/verify_task.py G6-N --slice <shard_id>`。PR 按改动自动复验。整势汇总使用 `python scripts/verify_task.py G6-N` 验收全域定理。

[v4 Theorem 3.15](https://arxiv.org/html/2301.05090v4#S3.SS7) · [v4 §§10.3、10.5](https://arxiv.org/html/2301.05090v4#S10.SS5) · [分组执行说明](../执行说明/G6.md#g6-n-扩展域两母根上的三次势严格比较) · [FullDomainComparison .g3](../FivePointEnergy/TaskStatements/G6.lean) · [提交与验收](../CONTRIBUTING.md#三级验收)
