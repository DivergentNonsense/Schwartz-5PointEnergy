# [G1-N] 负指数逐弦插值

<!-- task-id: G1-N -->

## 数学交付

负指数 $(-2,0)$ 的逐弦下逼近和条件性能量插值，用于 Theorem 3.14。给定 $G_3,G_5$ 的严格比较，推出带负号的 Riesz 势严格比较。

**直接依赖**　G1-1 的插值代数、C-2、G1-10 的严格取等。$`G_3,G_5`$ 严格比较可作为显式参数。

**当前状态**　负指数插值已通过验收。正式交付为 `Task_G1_N.closedProof`，调用 G1-10 的二次势极小定理。 [#134](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/134) · [#184](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/184)

**实现策略**　直接导入两个已验收的数值分片，继续证明逐弦下逼近和条件插值。 [数学归约和实现步骤](../执行说明/G1.md#g1-n-numerics)

## Lean 题面与验收

从 `FivePointEnergy.TaskStatements.G1` 导入题面。登记声明为 `FivePointEnergy.Tasks.G1.Task_G1_N.proof`，位于 `FivePointEnergy/Tasks/G1/Task_G1_N.lean`。

- 完整类型　`FivePointEnergy.TaskStatements.G1.G1_N`
- 已验收条件类型　`TumanovMinimum → G1_N`

主要分析证明。按 2016 v3 Case 4 从五列插值重建 $\Gamma_s(0)$，验证 $H=\Gamma_s/R_s-1$ 的近零行为、$`H'(2)<0`$ 与四个零点。验收负指数的反号、正距离和开区间两端。

两个已合并的证书均覆盖 $-2<s<0$。`DeltaPositive` 用两个半区间上的 Taylor–Bernstein 检查证明 $\delta(s)>0$。`CoefficientsAndOrigin` 用五组各两个半区间的检查证明 $a_1(s),\ldots,a_4(s)>0$ 与 $-\Gamma_s(0)>0$。 [证书数据](../FivePointEnergy/Tasks/G1/Task_G1_N/CertificateData.lean) · [数值任务分工](../TASKS.md#大型数值任务认领)

`python scripts/verify_task.py G1-N --show` 查看登记。`python scripts/verify_task.py G1-N` 核验交付与传递公理。

[2016 v3 Lemma 2.1.1(4)、§§6.1、6.5](https://arxiv.org/pdf/1610.03303v3) · [v4 Theorem 3.14](https://arxiv.org/html/2301.05090v4#S3.SS7) · [分组执行说明](../执行说明/G1.md#g1-n-负指数逐弦插值) · [G1_N](../FivePointEnergy/TaskStatements/G1.lean) · [提交与验收](../CONTRIBUTING.md#三级验收)
