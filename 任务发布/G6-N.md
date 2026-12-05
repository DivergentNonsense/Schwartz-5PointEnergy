# [G6-N] 三次势在扩展域的全域严格比较

<!-- task-id: G6-N -->

## 数学交付

$G_3$ 在 $\Omega^*\setminus\Omega_0$ 上的严格比较，基准为 $51$。两棵母根的公共面由闭覆盖承接，三次势使用同一套叶验证接口。

**直接依赖**　现有的 $\Omega^*$ 定义（G0-N 共用）、G6-4 的参数化检查。

**当前状态**　保留根盒已验收 64/1936，全域比较待汇总。 [#155](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/155) · [#160](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/160) · [#161](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/161) · [#162](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/162) · 按[闭域计算表](../TASKS.md#g6-的闭域计算)领取 1936 个保留根盒中的完整范围。旧初筛曾验收 501 盒，记录见 [#141](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/141)。 · [Issue #116](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/116)

**实现策略**　按两个母根分别选叶盒并复用三次势运算，最终核对公共边界。 [数学归约和实现步骤](../执行说明/G6.md#g6-各势的执行策略)

## Lean 题面与验收

从 `FivePointEnergy.TaskStatements.G6` 导入题面。登记声明为 `FivePointEnergy.Tasks.G6.Task_G6_N.proof`，位于 `FivePointEnergy/Tasks/G6/Task_G6_N.lean`。

- 完整类型　`FivePointEnergy.TaskStatements.G6.FullDomainComparison .g3`

两个母根为 $[0,2]\times([-2,2]^2)^3$ 和 $[2,4]\times([-2,2]^2)^3$。两根均按 $\Omega^*\setminus\Omega_0$ 与根盒之交验收，公共面 $p_{01}=2$ 由闭覆盖承接。登记精确根盒、母树叶路径和核验结果。[作者两次运行的记录](../G6分级基准.md#作者分区与现有样本)

按[保留清单](../TASKS.md#保留分片清单)查询并在原 Issue 登记，批量证书使用批次 ID，独立重计算使用 `shard_id`。统一运行 `python scripts/verify_task.py G6-N --slice <shard_id>`。PR 按改动自动复验。整势汇总使用 `python scripts/verify_task.py G6-N` 验收全域定理。

[v4 Theorem 3.15](https://arxiv.org/html/2301.05090v4#S3.SS7) · [v4 §§10.3、10.5](https://arxiv.org/html/2301.05090v4#S10.SS5) · [分组执行说明](../执行说明/G6.md#g6-n-扩展域两母根上的三次势严格比较) · [FullDomainComparison .g3](../FivePointEnergy/TaskStatements/G6.lean) · [提交与验收](../CONTRIBUTING.md#三级验收)
