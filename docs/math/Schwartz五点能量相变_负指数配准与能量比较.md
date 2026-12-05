# G1-N 负指数配准与条件能量比较

本次交付证明负指数插值多项式的五条配准方程，并将逐弦下界传到五点总能量。在 −2 < s < 0 时，给定逐弦下界、二次势的弱比较，以及三次势和五次势的严格比较，得到负指数势的严格能量比较。条件组装定理 `assemble` 进一步以四个简单根和逐弦下界为前提，输出公共题面 `G1_N`。

证明使用已合并的两份正性证书。配准保证插值势与真实势在三角双锥上具有相同总能量。正系数使辅助势的能量差传到插值势，逐弦下界再将比较传到真实势。源码分别保存配准、能量比较和独立验收，认领记录见 [Issue #29 的本次登记](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/29#issuecomment-7435119058)。

## 负指数插值多项式与配准方程

以 d 表示弦长，工程采用平方弦长变量 $u=d^2$。对于 −2 < s < 0，工程势函数 `riesz s` 的值为 $-u^{-s/2}$。插值多项式采用 $P_s(t)=a_0+a_1t+a_2t^2+a_3t^3+a_4t^5$，其中 $a_i$ 为 `negativeCoeff s i`，工程中的插值势为 $P_s(4-u)$。[公共势函数定义](../../FivePointEnergy/Geometry/Basic.lean)与[负指数插值题面](../../FivePointEnergy/TaskStatements/G1.lean)给出实际定义。

`Matching.matching` 对全部实数 s 核对五条负号配准方程。三条函数值为 $P_s(2)=-2^{-s/2}$、$P_s(1)=-3^{-s/2}$、$P_s(0)=-4^{-s/2}$。两条导数条件为 $4P_s'(2)=-s2^{-s/2}$ 和 $6P_s'(1)=-s3^{-s/2}$。证明展开题面登记的整数矩阵，有限求和与多项式运算由 Lean 核对。

矩阵对应 Schwartz 2016 v3 §3.7 的 Case 4，基依次为常数势、G₁、G₂、G₃、G₅。导数条件采用工程题面的缩放方式。[原论文中的负指数矩阵](https://arxiv.org/html/1610.03303v3#S3.SS7)

## 十个点对的求和与三角双锥取等

以 T 表示三角双锥，X 表示五点构型，$E_F(X)$ 表示势 F 的总能量。`energy_expansion` 将插值能量展开为 $10a_0+a_1E_{G_1}(X)+a_2E_{G_2}(X)+a_3E_{G_3}(X)+a_4E_{G_5}(X)$。常数项的系数 10 来自五个标号的十个无序点对。

三角双锥的平方弦长为 2、3、4，对应重数为 6、3、1。三条函数值配准方程逐项给出插值势与真实势的相等值。`tbp_energy` 因而证明两种势在 T 上的总能量相等。[三角双锥弦长表与能量公式](../../FivePointEnergy/Geometry/TBP.lean)

`energy_le_riesz` 将 `PointwiseLower` 的逐弦下界对全部点对求和。构型有效性保证每条被计入的弦长满足 d > 0；球面几何保证 d ≤ 2。因此每条弦都落在题面要求的区间 (0,2]，对径点对对应的端点 d = 2 也在验证域内。

## 正系数与辅助势的严格能量差

`CoefficientsAndOrigin.proof` 提供四个非常数系数的严格正性。`interpolant_strict` 使用 G₁ 和 G₂ 的弱比较、G₃ 的严格比较以及 G₅ 的弱比较，得到插值势的严格能量差。G₁ 的弱比较采用已有的 `energy_G1_tbp_le`；G₂ 的弱比较取自显式输入 `TumanovMinimum` 的对应字段。

将三角双锥取等、插值势的严格比较和竞争构型上的逐弦求和连接，得到 `compare`。其输入保留公共题面要求的 G₃、G₅ 两项严格比较，结论为 $E_{R_s}(T)<E_{R_s}(X)$。负号直接包含在工程的 `riesz` 定义中。此结论对应 Schwartz 2026 v4 Theorem 3.14 的特殊插值。[原论文中的特殊插值定理](https://arxiv.org/html/2301.05090v4#S3.SS7)

## 公共题面的条件组装与前提

`assemble` 采用三个显式输入：`TumanovMinimum`、对每个 −2 < s < 0 成立的 `FourSimpleRoots (psi s (negativeInterpolant s))`，以及同一区间上的 `PointwiseLower s (negativeInterpolant s)`。结果类型为完整公共题面 `G1_N`。

证书字段由五条配准、四个系数正性、`DeltaPositive.proof` 的端点正性、原点函数值的负性，以及两个解析输入共同组成。比较字段采用本次的 `compare`。已有正性结果沿用 [PR #31 的两份已合并证明](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/31)，两个解析输入通过显式参数接入。

## 独立验收的声明与边界条件

配准文件为 [Matching.lean 的五条方程](../../FivePointEnergy/Tasks/G1/Task_G1_N/Matching.lean)，能量比较与组装文件为 [EnergyComparison.lean 的数学声明](../../FivePointEnergy/Tasks/G1/Task_G1_N/EnergyComparison.lean)，独立验收文件为 [Verification.lean 的完整类型与公理核对](../../FivePointEnergy/Tasks/G1/Task_G1_N/Verification.lean)。

验收对七条公开定理逐一核对完整类型，并逐一运行 `#audit_axioms`。附加核对包括对径弦长 d = 2 的配准、端点多项式恒等式 $P_0=-1$ 和 $P_{-2}=t-4$，以及 s = −1 时负平方根势的符号和条件比较。端点恒等式核验采用代数配准题面，能量比较的指数范围为开区间 (−2,0)。

模块构建命令为 `lake build +FivePointEnergy.Tasks.G1.Task_G1_N.Matching +FivePointEnergy.Tasks.G1.Task_G1_N.EnergyComparison +FivePointEnergy.Tasks.G1.Task_G1_N.Verification`。直接验收命令为 `lake env lean FivePointEnergy/Tasks/G1/Task_G1_N/Verification.lean`。环境固定为 Lean/Mathlib 4.36.0，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

模块构建、改动模块验收入口、直接 Lean 调用、默认 `lake build` 和随附源码 SHA-256 字节校验均以退出码 0 完成。七条公开定理的完整类型和传递公理检查通过；默认构建中的既有 54 条声明公理检查通过。`assemble` 的传递公理为 `propext`、`Classical.choice`、`Quot.sound`。工程基线为 `afdd079e2ba58e9ce6e552066b46651be9885816`。

## 原始文献与工程接口的来源

Richard Evan Schwartz，2016，The Phase Transition in 5 Point Energy Minimization，arXiv:1610.03303v3。§3.3 给出正系数插值的能量比较方法，§3.7 给出 Case 4 的负指数矩阵，§6.5 讨论逐弦下界。对应来源为[能量比较与负指数矩阵](https://arxiv.org/html/1610.03303v3#S3.SS3)及[负指数逐弦下界](https://arxiv.org/html/1610.03303v3#S6.SS5)。

Richard Evan Schwartz，2026，Divide and Conquer: A Distributed Approach to Five Point Energy Minimization，arXiv:2301.05090v4。§3.7 的 Theorem 3.14 给出 G₃、G₅ 两项严格比较到负指数势严格比较的结论。[论文的作者与版本记录](https://arxiv.org/abs/2301.05090v4)

工程的 [G1-N 任务卡](../../任务发布/G1-N.md)登记交付目标，[G1 执行说明](../../执行说明/G1.md#g1-n-负指数逐弦插值)给出负指数符号、正性证书和能量求和的接口。[贡献指南中的部分交付验收](../../CONTRIBUTING.md#数值证书)规定支撑模块的完整类型和传递公理核对。
