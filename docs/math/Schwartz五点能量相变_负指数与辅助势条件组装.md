# G0-N-A 负指数与辅助势的条件证明组装

本次交付以六项上游结论为前提，证明单位球面五点能量的极小构型判据：当 −2 < s < 0 时，负指数势的极小构型恰为三角双锥的等距像；当整数 k 满足 2 ≤ k ≤ 6 时，辅助势也满足这一判据。Lean 声明 `assemble` 的结果类型为公共题面 `G0_N_A`。

证明先把三次势的区域包含、局部比较和域外比较接成全局严格比较，再调用负指数插值和辅助势结果。双向取等判据同时使用三角双锥的互异性，以及能量在正交变换和重标号下保持相等的性质。实现及八条公开声明的独立验收文件随同提交。

认领记录为 [Issue #85 的条件证明组装](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/85)，工程基线为 `afdd079e2ba58e9ce6e552066b46651be9885816`。

## 数学变量与六项上游证明接口

以 T 表示三角双锥，X 表示单位球面上的五点构型。工程采用平方弦长变量 $u=d^2$，辅助势定义为 $G_k(u)=(4-u)^k$。负指数范围内，`riesz s` 对应 $-u^{-s/2}$。能量 $E_F(X)$ 对十个无序点对求和。变量约定沿用工程公共定义，原论文使用弦长变量 d。[公共构型与势函数定义](../../FivePointEnergy/Geometry/Basic.lean)

定理的六项输入按以下数学作用登记，各项均采用现行公共题面的完整类型。

- `G0_N` 提供三次势的区域包含：能量至多为三角双锥能量的有效构型具有 Ω* 中的等距代表。
- `G2_N` 提供 Ω₀ 内偏离三角双锥中心的严格三次势比较，输出直接采用势函数 G₃。
- `FullDomainComparison .g3` 提供 Ω*∖Ω₀ 上的严格三次势比较，承接 G6-N 的全域结论。
- `G1_N` 提供负指数插值，组装调用其 `compare` 字段，将 G₃ 和 G₅ 的严格比较传到负指数势。
- `TumanovMinimum` 提供 G₂ 的全局弱比较及等距取等条件，量词沿用全部有标号构型。
- `AuxiliaryComparisons` 提供正指数辅助势的全局比较，组装采用其中 G₄、G₅、G₆ 的三个字段。

## 三次势全局严格比较的组装

对与 T 非等距的有效构型 X，先考虑能量满足 $E_{G_3}(X)\le E_{G_3}(T)$ 的情形。`G0_N` 给出代表 p ∈ Ω*，并给出 X 与 `avatar p` 等距。由 X 与 T 非等距及中心恒等式 `avatar_tbpCenter`，得到 p 偏离三角双锥中心。

代表满足 p ∈ Ω₀ 时，`G2_N` 给出三角双锥的能量严格小于代表构型的能量。代表满足 p ∈ Ω*∖Ω₀ 时，`FullDomainComparison .g3` 给出相同的严格比较。`energy_congruent` 将该比较传回 X，与 $E_{G_3}(X)\le E_{G_3}(T)$ 矛盾。因此 `cubic_globalStrict` 得到全局严格比较 $E_{G_3}(T)<E_{G_3}(X)$。这一组装对应 Schwartz 2026 v4 §3.7 中 Theorem 3.15 后的论证。[原论文中的三次势组装](https://arxiv.org/html/2301.05090v4#S3.SS7)

## 极小构型取等与负指数势的组装

通用引理 `minimizes_iff_of_globalStrict` 将任意势的全局严格比较转成极小构型判据。正向证明将极小构型与有效构型 T 比较。反向证明从 X 与 T 等距得到 X 的有效性，再将任意有效竞争构型按等距关系分成相等能量和严格较高能量两类。

引理 `energy_eq_iff_of_globalStrict` 同时给出有效构型上的能量取等判据。其结论为 $E_F(X)=E_F(T)$ 当且仅当 X 与 T 等距。

对于 −2 < s < 0，`negative_globalStrict` 把 G₃ 和 G₅ 的严格比较交给 `G1_N.compare`，再由通用引理得到负指数势的极小构型判据。对应论文依据是 Schwartz 2026 v4 Theorem 3.14。[原论文中的特殊插值定理](https://arxiv.org/html/2301.05090v4#S3.SS7)

对于整数 2 ≤ k ≤ 6，`auxiliary_minimizes_iff` 按五个次数逐项组装。G₂ 的严格比较来自 `TumanovMinimum` 的弱比较和等号判据；G₃ 采用本次的全局严格比较；G₄、G₅、G₆ 采用 `AuxiliaryComparisons` 的对应字段。`assemble` 将负指数和整数辅助势两个结论写入公共结构 `G0_N_A`。

## 构建结果与完整类型独立核验

实现文件为 [Assembly.lean 的条件组装](../../FivePointEnergy/Tasks/G0/Task_G0_N_A/Assembly.lean)，独立验收文件为 [Verification.lean 的完整类型和公理检查](../../FivePointEnergy/Tasks/G0/Task_G0_N_A/Verification.lean)。固定环境采用 Lean 4.36.0 和 Mathlib 4.36.0，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

构建命令为 `lake build +FivePointEnergy.Tasks.G0.Task_G0_N_A.Assembly +FivePointEnergy.Tasks.G0.Task_G0_N_A.Verification`。独立验收还可直接运行 `lake env lean FivePointEnergy/Tasks/G0/Task_G0_N_A/Verification.lean`。

验收文件对八条公开声明逐一给出完整类型检查，并逐一运行 `#audit_axioms`。主要声明的完整类型为 `G0_N → G2_N → FullDomainComparison .g3 → G1_N → TumanovMinimum → AuxiliaryComparisons → G0_N_A`，传递公理为 `propext`、`Classical.choice`、`Quot.sound`。

负一指数验收核对 `riesz (-1) u = -(u ^ (1 / 2 : ℝ))`，并将负指数极小构型定理专门化到 s = −1。整数辅助势验收分别将题面专门化到 k = 2、3、4、5、6，保持对全部实际构型 X 的量词。

模块构建、独立 Lean 调用、默认 `lake build` 和改动文件验收入口均以退出码 0 完成。八条公开声明的类型和传递公理检查通过，默认构建中的既有 54 条声明公理检查通过。随附球面几何源码的 SHA-256 字节校验通过。

## 论文依据与工程接口来源

Richard Evan Schwartz，2026，Divide and Conquer: A Distributed Approach to Five Point Energy Minimization，arXiv:2301.05090v4。版本记录为 2026 年 9 月 28 日，数学依据为 §3.7 的 Theorems 3.14–3.15 和三次势的全局组装。[作者与版本记录](https://arxiv.org/abs/2301.05090v4)

工程的 [G0 公共题面](../../FivePointEnergy/TaskStatements/G0.lean)登记 `G0_N`、`GlobalStrict`、`AuxiliaryComparisons` 和 `G0_N_A`；[G1 公共题面](../../FivePointEnergy/TaskStatements/G1.lean)登记负指数插值；[G2 公共题面](../../FivePointEnergy/TaskStatements/G2.lean)登记三次势局部比较；[G6 公共题面](../../FivePointEnergy/TaskStatements/G6.lean)登记三次势域外比较。

工程的 [G0 组装执行说明](../../执行说明/G0.md#g0-n-a-负指数全局最优与辅助势汇总)给出对应的数学步骤。[贡献指南中的部分交付验收](../../CONTRIBUTING.md#数值证书)规定支撑模块的构建、完整类型核对和传递公理检查。
