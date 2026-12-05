# G1-4 三个势对的 Riesz 能量插值组装

本次交付以 G1-2 的系数正性和 G1-10 的二次势比较为显式输入，证明三个完整指数区间上的 Riesz 严格能量比较。主要声明为 `FivePointEnergy.Tasks.G1.Task_G1_4.proof : G1_2 → G1_10 → G1_4`，结果采用公共题面 `Contracts.Interpolation`。

证明实际导入已合并的 G1-1、G1-3 和 G1-7。三案的逐弦下界先由配准和简单根结论建立，再通过十个点对的求和、三角双锥取等及正系数比较，得到任务要求的严格能量结论。认领记录见 [Issue #111 的条件签名与交付范围](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/111)，工程基线为 `b90bee9c110d8a1c0364236db6c8d24513ff753f`。

## 三个完整区间与辅助势的对应

以 r 表示弦长，工程采用平方弦长变量 $u=r^2$。辅助势定义为 $G_k(u)=(4-u)^k$，正指数范围内的 `riesz s` 对应 $u^{-s/2}$。令 $s_+=15+25/512$，公共题面给出以下三组势对和区间。

- 低案采用 G₄ 和 G₆，指数满足 0 < s ≤ 6，区间为 (0,6]。
- 中案采用 G₅ 和 G₁₀♯♯，指数满足 6 ≤ s ≤ 13，区间为 [6,13]。
- 高案采用 G₅♭ 和 G₁₀♯，指数满足 13 ≤ s ≤ s₊，区间为 [13,s₊]。

每条结论保留对有效五点构型 X 的量词，并以同一个三角双锥 T 为基准。假定两个输入势在 X 上的能量均严格高于 T，即可推出 Riesz 能量也严格高于 T。三组势对与区间对应 Schwartz 2026 v4 §4.1 的式 (24)–(25) 和 Lemma 4.1。[原论文中的三个插值结论](https://arxiv.org/html/2301.05090v4#S4.SS1)

## 逐弦下界与已合并证明的接入

`pointwise_lower` 对三案各自的完整指数区间证明 `PointwiseLower s (interpolant c s)`。其弦长域为 (0,2]，与项目采用的勘误 S26-005 一致。[现行勘误与数学规格](../../errata/S26-005.md)

低案直接调用 `Task_G1_3.proof.caseOne` 的逐弦下界。中案调用 `Task_G1_7.proof` 在 [6,16] 上给出的四个简单根，再由 `Task_G1_3.proof.lowerOfRoots` 和 G1-1 的配准得到下界。高案利用 G1-1 已证明的中、高两案插值多项式恒等式，复用同一结论。右端点满足 s₊ < 16。

因此三案的逐弦下界都由实际导入的已合并证明提供。能量组装采用的两项参数为 G1-2 和 G1-10，其中 G1-2 取 `positive` 字段，G1-10 取二次势弱比较字段。

## 十个点对的能量展开与取等

对固定插值案，以 $a_i$ 表示该案的系数，以 A、B 表示相应的两个辅助势。`Energy.energy_expansion` 将插值能量展开为 $10a_0+a_1E_{G_1}(X)+a_2E_{G_2}(X)+a_3E_A(X)+a_4E_B(X)$。常数项的重数 10 来自五个标号的十个无序点对，并在 X 与 T 的能量差中相消。

三角双锥具有平方弦长 2、3、4，对应重数为 6、3、1。G1-1 的函数值配准使插值势在这三种弦长上等于真实 Riesz 势。`Energy.tbp_energy` 由已有的 `energy_tbp` 证明两种势在 T 上的总能量相等。[三角双锥弦长表与能量公式](../../FivePointEnergy/Geometry/TBP.lean)

`Energy.energy_le_riesz` 对实际定义中的 i < j 逐项求和。构型有效性给出 r > 0，球面弦长上界给出 r ≤ 2，故全部计入的弦均处于逐弦下界的验证域。对径点对 r = 2 采用同一个闭端点。

## 正系数与严格能量比较的组装

G1-2 提供四个非常数系数的严格正性。G₁ 的弱比较由已有定理 `energy_G1_tbp_le` 提供，G₂ 的弱比较取自 G1-10。两个输入势 A、B 的严格能量差分别乘以正系数 $a_3,a_4$，共同给出插值能量的严格差值。

`Energy.compare` 将三角双锥取等、插值能量的严格比较及 X 上的逐弦求和连接，得到 Riesz 严格比较。`case_interpolates` 在各案的完整指数区间调用该定理，`proof` 将三个结论写入公共结构 `Contracts.Interpolation`。这一步对应 Schwartz 2026 v4 Lemma 4.2 的能量比较论证。[原论文中的插值能量比较](https://arxiv.org/html/2301.05090v4#S4.SS2)

## 条件签名与独立验收的登记

`TASKS.md` 为 G1-4 附加条件签名 `G1_2 → G1_10 → G1_4`，并保留原闭合目标 `G1_4`。公共题面继续使用原来的三组势对、三个区间、构型有效性和两项严格比较假设。条件签名的登记随 PR 交由维护者审阅。

主要实现文件为 [Task_G1_4.lean 的三案组装](../../FivePointEnergy/Tasks/G1/Task_G1_4.lean)，能量比较文件为 [Energy.lean 的通用求和证明](../../FivePointEnergy/Tasks/G1/Task_G1_4/Energy.lean)，独立验收文件为 [Verification.lean 的完整类型与端点核验](../../FivePointEnergy/Tasks/G1/Task_G1_4/Verification.lean)。

单任务命令为 `python3 -B scripts/verify_task.py G1-4`。独立验收命令为 `lake env lean FivePointEnergy/Tasks/G1/Task_G1_4/Verification.lean`，后者对十条公开定理逐一核对完整类型和传递公理。

端点核验分别检查 s = 6 时的低、中两案，s = 13 时的中、高两案，以及 s = s₊ 的高案。附加核对覆盖正指数势的符号、低案开端点 s = 0、上界 s₊ < 16 和对径弦长的配准。环境固定为 Lean/Mathlib 4.36.0，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

单任务验收通过一条完整条件类型检查和一条传递公理检查，改动文件入口 `scripts/verify_task.py --changed` 同样通过主交付与支撑模块验收。独立验收对十条公开定理的类型和公理核对通过，全部端点例子通过。默认 `lake build` 及随附源码的 SHA-256 字节校验通过，既有 54 条声明的默认公理检查通过。`proof` 的传递公理为 `propext`、`Classical.choice`、`Quot.sound`。

## 原始文献与工程接口的来源

Richard Evan Schwartz，2026，Divide and Conquer: A Distributed Approach to Five Point Energy Minimization，arXiv:2301.05090v4。§4.1 的 Lemma 4.1 给出三个势对及其区间，§4.2 的 Lemma 4.2 给出从逐弦插值到总能量的推导。§4.4–4.8 给出配准、正系数与简单根所用的结论。[作者与版本记录](https://arxiv.org/abs/2301.05090v4)

工程的 [G1 公共题面](../../FivePointEnergy/TaskStatements/G1.lean)定义插值基、系数与条件接口，[SevenGroups.lean 的插值契约](../../FivePointEnergy/Contracts/SevenGroups.lean)定义三组完整的比较结论。[G1-4 执行说明](../../执行说明/G1.md#g1-4-三个势对的-riesz-能量插值)给出组装步骤，[贡献指南](../../CONTRIBUTING.md#三级验收)规定条件类型与公理检查。
