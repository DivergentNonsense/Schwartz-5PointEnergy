# [G6-N] 三次势在扩展域的全域严格比较

<!-- task-id: G6-N -->

## 数学交付

$G_3$ 在 $\Omega^*\setminus\Omega_0$ 上的严格比较，基准为 $51$。两棵母根的公共面由闭覆盖承接，三次势使用同一套叶验证接口。

**直接依赖**　现有的 $\Omega^*$ 定义（G0-N 共用）、G6-4 的参数化检查。

**当前状态**　扩展母根 1280 盒由整根解析定理覆盖，普通母根解析覆盖 593/656（含已交付的 32 盒），全域比较待汇总。 [#155](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/155) · [#160](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/160) · [#161](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/161) · [#162](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/162) · 按[闭域计算表](../TASKS.md#g6-的闭域计算)在普通母根 A、B− 的 63 个待交付盒中查询空闲范围。旧初筛曾验收 501 盒，记录见 [#141](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/141)。 · [Issue #116](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/116)

**实现策略**　先用 `shard_manifest.py retained` 选择尚需数值证明的路径。A 区剩 7 盒，B− 区剩 56 盒。B+ 整块调用 `Regional.ordinaryUpper`，含两区共有的零高度面。原 Issue 既有登记与新清单的交集由原认领人继续交付。根盒的子树沿用相同的解析判据。 [整盒解析证明](../执行说明/G6.md#普通母根的整盒解析证明) 将 A、B− 的根盒比较与 B+ 的整块定理汇总。扩展母根直接调用 CubicTail 的整根定理。 [数学归约和实现步骤](../执行说明/G6.md#各势的执行策略)

在 A 区根 `0022020` 上，四次势原树的 308 个点对叶已有 245 个满足三次势的区间下界。运行 `python -B scripts/g6/probe_g3_pair_intervals.py --list-unresolved` 获取另 63 个子路径，在原认领范围内优先加强这些叶。[精确下界与见证](../执行说明/G6.md#普通根-0022020-的三次势点对下界)

## Lean 题面与验收

从 `FivePointEnergy.TaskStatements.G6` 导入题面。登记声明为 `FivePointEnergy.Tasks.G6.Task_G6_N.proof`，位于 `FivePointEnergy/Tasks/G6/Task_G6_N.lean`。

- 完整类型　`FivePointEnergy.TaskStatements.G6.FullDomainComparison .g3`

两个母根为 $[0,2]\times([-2,2]^2)^3$ 和 $[2,4]\times([-2,2]^2)^3$。两根均按 $\Omega^*\setminus\Omega_0$ 与根盒之交验收，公共面 $p_{01}=2$ 由闭覆盖承接。普通根登记精确叶路径，扩展根及公共面直接引用 [CubicTail](../FivePointEnergy/Tasks/G6/CubicTail.lean)。[作者两次运行的记录](../G6分级基准.md#作者分区与现有样本)

按[保留清单](../TASKS.md#保留分片清单)查询并在原 Issue 登记，批量证书使用批次 ID，独立重计算使用 `shard_id`。统一运行 `python scripts/verify_task.py G6-N --slice <shard_id>`。PR 按改动自动复验。整势汇总使用 `python scripts/verify_task.py G6-N` 验收全域定理。

[v4 Theorem 3.15](https://arxiv.org/html/2301.05090v4#S3.SS7) · [v4 §§10.3、10.5](https://arxiv.org/html/2301.05090v4#S10.SS5) · [分组执行说明](../执行说明/G6.md#g6-n-扩展域两母根上的三次势严格比较) · [FullDomainComparison .g3](../FivePointEnergy/TaskStatements/G6.lean) · [提交与验收](../CONTRIBUTING.md#三级验收)
