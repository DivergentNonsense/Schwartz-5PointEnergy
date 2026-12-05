# [G2-N] 三倍三次势的局部严格极小

<!-- task-id: G2-N -->

## 数学交付

$`\Omega_0\setminus\{\xi_0\}`$ 上的严格 $G_3$ 局部比较。先证明 $3G_3$ 的闭盒去中心严格比较，再用正系数缩放到原势。

**直接依赖**　G2-1 的点对公式、G2-4 的导数工具、G2-5 的通用扰动引理。

**当前状态**　Lean 题面已登记，完整证明待交付。

**实现策略**　复用三次基势的点对七阶界，单独建立三倍三次势的中心与整能量界。 [数学归约和实现步骤](../执行说明/G2.md#g2-n-numerics)

## Lean 题面与验收

从 `FivePointEnergy.TaskStatements.G2` 导入题面。登记声明为 `FivePointEnergy.Tasks.G2.Task_G2_N.proof`，位于 `FivePointEnergy/Tasks/G2/Task_G2_N.lean`。

- 完整类型　`FivePointEnergy.TaskStatements.G2.G2_N`

复用分析后核证 $3G_3$ 的中心驻点、谱界、中心高阶导数和余项。用正系数缩放回复 $G_3$。

七阶余项复用 G2-6 的 $k=3$ 基势证书。驻点、谱界和中心高阶导数随本任务一起核验。 [数值任务分工](../TASKS.md#大型数值任务认领)

`python scripts/verify_task.py G2-N --show` 查看登记。`python scripts/verify_task.py G2-N` 核验交付与传递公理。

[v4 §3.7、§5](https://arxiv.org/html/2301.05090v4#S3.SS7) · [分组执行说明](../执行说明/G2.md#g2-n-三倍三次势的局部严格极小) · [G2_N](../FivePointEnergy/TaskStatements/G2.lean) · [提交与验收](../CONTRIBUTING.md#三级验收)
