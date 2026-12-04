# [G6-N] 三次势在扩展域的全域严格比较

<!-- task-id: G6-N -->

## 数学交付

$G_3$ 在 $\Omega^*\setminus\Omega_0$ 上的严格比较，基准为 $51$。两棵母根的公共面由闭覆盖承接，三次势使用同一套叶验证接口。

**直接依赖**　G0-N 的 $\Omega^*$、G6-4 的参数化检查。

**当前状态**　Lean 题面已登记，完整证明待交付。

## Lean 题面与验收

从 `FivePointEnergy.TaskStatements.G6` 导入题面。登记声明为 `FivePointEnergy.Tasks.G6.Task_G6_N.proof`，位于 `FivePointEnergy/Tasks/G6/Task_G6_N.lean`。

- 完整类型　`FivePointEnergy.TaskStatements.G6.FullDomainComparison .g3`

两个母根 $[0,2]\times([-2,2]^2)^3$ 和 $[2,4]\times([-2,2]^2)^3$，作者记录分别为 $16\,646\,301$ 和 $1\,132\,513$ 块。核证公共面、放宽的首坐标范围和两根联合覆盖。按 G6 的闭子树格式登记。· 登记精确根盒、母树叶路径和核验结果。

`python scripts/verify_task.py G6-N --show` 查看登记。`python scripts/verify_task.py G6-N` 核验交付与传递公理。

[v4 Theorem 3.15](https://arxiv.org/html/2301.05090v4#S3.SS7) · [v4 §§10.3、10.5](https://arxiv.org/html/2301.05090v4#S10.SS5) · [分组执行说明](../执行说明/G6.md#g6-n-扩展域两母根上的三次势严格比较) · [FullDomainComparison .g3](../FivePointEnergy/TaskStatements/G6.lean) · [提交与验收](../CONTRIBUTING.md#三级验收)
