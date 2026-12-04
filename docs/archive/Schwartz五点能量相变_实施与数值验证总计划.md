# Schwartz 五点能量相变实施与数值验证总计划

> 历史资料。记录 2026 年 12 月 3 日数值验证路线、计算规模和各组的交接设想。现行任务以[任务清单](../../TASKS.md)与[题面及验收](../../任务题面与验收.md)为准。

项目采用 Schwartz arXiv:2301.05090v4 作为数学规格，采用作者 2024 年七份稿件作为各组的逐篇阅读入口。Lean 和 Mathlib 固定为 4.36.0。59 项任务按同一张任务表开放，其中 C-1 至 C-3 已完成，56 项列为可认领。普通证明按完整定理交付。有限计算按封闭的验证命题交付。分片沿现有任务编号登记，由负责全域结论的贡献者合并。[Schwartz v4 §1.3](https://arxiv.org/html/2301.05090v4#S1.SS3) · [作者七稿索引](https://www.math.brown.edu/reschwar/energy_suite.html)

## 1. 计算规模与方法

| 环节 | 原文中的计算 | 实施方法 |
| --- | --- | --- |
| G0，Paper 0 | 归一化阈值、有限点对计数、辅助势的常数，以及 G0-P 的 $k=7,8,9$ 特例。 | 使用整数和有理数精确比较，算术随所在定理交付。[v4 §§2–3](https://arxiv.org/html/2301.05090v4#S3) |
| G1，Paper 4 与 Tumanov | 三套插值矩阵、随指数变化的系数正性、近零 Taylor 界。§4.8 在 $16$ 个 $t$ 子段上归约成 $130$ 条指数参数正性。Tumanov §6 另有清分母与多项式消元。 | 精确有理线性代数、C-1 多项式证书、C-2 实幂区间与解析余项。Tumanov 用代数恒等式及实数符号。[v4 §§4.4–4.8](https://arxiv.org/html/2301.05090v4#S4.SS4) · [Tumanov v2 §6](https://arxiv.org/html/1208.5044v2#S6) |
| G2，Paper 3 | 中心 Hessian、三至六阶中心导数、七阶导数的系数界。四变量点对函数每个基势有 $\binom{10}{3}=120$ 个七阶多重指标。 | 精确矩阵、$\mathbb Q(\sqrt3)$ 中心值、共享导数递推，随后用 Taylor 余项一次覆盖整个局部立方体。[v4 §§5.4–5.5](https://arxiv.org/html/2301.05090v4#S5.SS4) |
| G3，Paper 5 | B32、B42、B43 为多元多项式符号验证。B43 的原分子有 $102\,218$ 项。经定向系数舍入及单项式下界归约后，供导数解法使用的下界多项式有 $5\,743$ 项。 | 稀疏有理或整数系数、弱正支配、边界限制与方向导数；对称化的严格取等由几何组证明。[v4 §§6.5–6.6](https://arxiv.org/html/2301.05090v4#S6.SS5) |
| G4，Paper 6 | Critical II 有单独的三维闭盒分治。作者 Java 运行 $21\,655$ 步，报告 $14\,502$ 个分区块。Critical I 的基本指数符号、混合偏导数界及 Critical III 的二维导数符号和右端点另行核证。 | 三维分支使用八个顶点和二阶余项，顶点用 C-2。多项式端点使用 C-1。变号使用 C-3。导数符号及右端点使用实幂和对数界。[v4 §§7.1–7.3](https://arxiv.org/html/2301.05090v4#S7) |
| G5，Paper 1 | 通用球面片、凸组合与能量下界的数学证明。 | 证明实数上的闭盒能量引理，将可执行误差计算交给 G6-3。[v4 §§8–9](https://arxiv.org/html/2301.05090v4#S8) |
| G6，Paper 2 | 正指数五势的七维分治合计 $318\,520\,365$ 个作者分区块，其中 $G_{10}^{\sharp}$ 为 $193\,528\,137$。负指数所用 $G_3$ 的两个根合计 $17\,778\,814$ 块。 | 整数定点、有向舍入、紧凑子树数据、并行内核重放与闭覆盖汇合。作者统计用于安排计算量，Lean 的实际耗时见两个已完成样本记录。[v4 §10.5](https://arxiv.org/html/2301.05090v4#S10.SS5) |

## 2. 各组的输入、输出与合并

| 组 | 领用的输入和主要步骤 | 输出及验收 |
| --- | --- | --- |
| G0 | 公共构型、两条球极弦长平方公式、四点比较与区域定义已进入工程。G0-2 证明归一化包含，G0-3 证明有效极小点存在。G0-4 可用 `PhaseInputs` 先完成条件组装。 | `Containment`、`PositiveMinimizerExists`、`PhaseTransition`、`UpperEndpoint`。G0-4 消去上游引理参数，核对临界点两类构型、参数端点和唯一性，并给主声明及闭右端点接入独立题面。 |
| G1 | G1-1 的插值恒等式为 G1-2、G1-3、G1-7 提供表达式。Tumanov 路线使用四点下界、平衡方程、三类对称归约及实数消元。G1-9 可按清分母的驻点方程先验证有限证书。 | G1-10 交付 `TumanovMinimum`。G1-4 将三段逐弦比较及取等条件合成 `Interpolation`，交 G0-4。每张数值表以确切系数表达式及闭区间为输入。 |
| G2 | 从 G2-1 的点对公式重建真实导数。G2-2 证明 Hessian 减 $39I$ 正定。G2-3 交中心导数，G2-4 证明递推，G2-6 按七阶指标交接系数表。 | G2-5 用驻点与扰动界得到 `LocalAnalysis`。验收点对重数、势的缩放、闭立方体边界与中心外的严格性。G2-N 在同一分析链上补交 $3G_3$ 数据，并移回原势。 |
| G3 | 以 $\Upsilon$ 内的标号构型及 G3-1 的坐标式为输入。G3-2 处理两组三弦的几何严格性。G3-3、G3-4、G3-6 分别核证三套能量比较。 | `Symmetrization` 输出对称后的有效构型、宽矩形坐标与精确取等条件。G4 接收 `axisParameters` 下的坐标，G0-4 接收全局能量非增及取等。 |
| G4 | 以 G4-1 的轴对称能量为统一实函数。G4-7 的基本指数证书与 C-3 供 G4-2。G4-3、G4-8 给三维叶的空间与参数导数界。G4-4、G4-9 给两段覆盖，G4-5、G4-10 给对角线导数与右端点证书。 | G4-2、G4-9、G4-6 分别交付 `CriticalI`、`CriticalII`、`CriticalIII`。闭覆盖验收含 $s=13,15,s_+$ 和空间边界。G4-6 用对角线严格凸性和最小值随参数严格递减，证明临界指数唯一。 |
| G5 | 以 G0 的投影公式和 `Contracts.Block` 的可接受闭盒为输入。G5-1 与 G5-4 给几何距离界和点对内积界，G5-2 证明单向替换，G5-3 两次替换并求和。 | `EnergyBlockLowerBound`。G6-3 用同一误差公式、有向点对、非负系数和量词连接定点判定与实能量。 |
| G6 | G6-1 定义二进有理根盒和分裂，G6-2 证明区域叶，G6-3 接能量叶，G6-4 证明检查器及子树覆盖。各势负责人用根路径登记分工及证书。 | G6-5 从 G6-6 至 G6-10 的分片定理推出 `Calculation`，供 G0-4 使用。G6-N 复用检查器从两个 $G_3$ 根盒推出扩大区域的严格比较，交 G0-N-A。 |
| 扩展 | G0-N 的 $\Omega^*$ 代表、G2-N 的 $G_3$ 局部比较、G6-N 的全域分片、G1-N 的负指数逐弦插值并行推进。G0-P 单独用显式棱锥做收益比较。 | G0-N-A 组装 Theorems 1.2–1.3 的极小性部分，G0-P 交付 $k\ge7$ 的反面比较。负指数的省略证明按 2016 v3 Case 4 补足。[Schwartz 2016 v3 §§6.1、6.5](https://arxiv.org/pdf/1610.03303v3) |

G0–G6 的组级交付类型已写入 `Contracts.SevenGroups` 与 `Contracts.Block`。组内部分自然引理仍以任务表中的数学陈述为题面。认领者根据固定域、严格或非严格关系和调用方写出 Lean 类型；跨组使用的类型由提供方和使用方核对。上表给出合并顺序。依赖证明在工作分支可作为显式参数，最终公开结论用实际证明消去相应参数。

## 3. 众包数值验证统一策略

1. **固定数学输入。** 以 v4 定理及工程定义给出势、坐标、精确目标域、常数和比较方向。外部候选由作者程序、Mathematica 或其他求解器生成。贡献者提交生成指令或脚本、精确证书和 Lean 结论，注明源文件或公式。数据转换后由 Lean 把算术对象绑定到预先给定的数学命题，例如重建多项式分子、匹配多重指标，或验证精确根盒和势的标识。[Lean-PEP §§3–5](https://arxiv.org/html/2611.17618v1#S3) · [数域不变量认证 §§9–10](https://arxiv.org/html/2607.26230v1#S9)
2. **共用正确性定理。** 有限反射检查返回 `true`，由 Lean 定理推出有理比较、实数区间或闭盒上的结论。分片定理必须明确标明势、根盒、目标域和输出。小型恒等式、矩阵与单点常数用普通 Lean 证明或现成算术战术。反射重放用 `decide +kernel` 或生成含小型内核计算的证明。最终公开声明按工程三公理清单验收，生成脚本和外部搜索均在证明之外运行。[Tomar，四体问题的计算证明](https://zenodo.org/records/24645849) · [PlasmaLean 数值核验](https://siddhartha-gadgil.github.io/PlasmaLean/verified-numerics.html)
3. **数学归约先于重复求值。** 用单调性、对称性、显式导数、已证的高阶余项与边界归约缩小需要验证的区域或代数对象。精确算术先保证正余量；区间过宽时先收紧表达式、利用同值或单调性，随后提高该域的精度或细分。外围代码选择候选，受证接口验收最终界。[Solovyev–Hales §§2、4](https://arxiv.org/html/1301.1702#S4)
4. **闭覆盖与叶语义分别证明。** G4 与 G6 共享二进有理分割与闭子域并集的证明思路。G4 使用三维参数盒与二阶余项，G6 使用七维投影盒与 G5 的几何误差。只有当结论在被认领闭子树上成立时，才把分片定理交给汇总者。汇总者以浅层分割引用各片定理，并核对根域完整覆盖。外部索引与节点数服务于复现和调度，覆盖定理绑定到各片实际区间和集合条件。[Lean4body 证书模块划分](https://github.com/tejasvi/lean4body-uniqueness#regenerating-the-certificates) · [LRAT-Catcher §§5–6](https://arxiv.org/html/2607.00815v1#S5)
5. **按实际运行成本调度。** G6 以完整子树作为并行单位，主要成本随能量叶数量、精度和有理或整数运算变化。对负载重的子树沿真实子节点继续划分，对轻量片按预算装入同一模块。构建进程按单进程峰值内存安排，最终组装引用已核验模块。若实际生成、导出或合并成为瓶颈，再采用相应优化。四体项目的独立重放将总证明与计算声明的闭包分开，复核声明类型和共享声明的一致性，供本项目汇总时参考。[Lean4body 独立检查](https://github.com/tejasvi/lean4body/blob/main/C4/README.md#independent-check) · [PlasmaLean 内核内存记录](https://siddhartha-gadgil.github.io/PlasmaLean/verified-numerics.html)

一次数值交付应包含**任务编号和原文位置、被证明的 Lean 声明、精确输入及适用域、可复现生成方式、证书和核验结果**。以分片交付时再填写母根、根路径、精确子盒和证明声明名。认领登记覆盖原任务，恒等式、数组行和单个叶子随相应工作包提交。

## 4. 各类检查的实现与优化

数据结构、模块编排、可运行代码和性能诊断命令见[Lean 数值验证实现指南](../../Schwartz五点能量相变_Lean数值验证实现指南.md)。

### 有限矩阵、导数和消元

G2 将中心 Hessian、中心高阶导数与七阶全域系数分开。G2-2 从真实 Hessian 导出对称有理矩阵的正定证书，可用有理合同变换和 Sylvester 判据。G2-3 在 $\mathbb Q(\sqrt3)$ 中重算中心值，由精确比较核证绝对值界。每势三至六阶共有 $1\,680$ 个七坐标多重指标。每个点对函数至多依赖两个标号的坐标，先证明涉及三个或更多标号的混合偏导为零，将每势需直接枚举的指标压至至多 $667$ 个。G2-6 先按四变量点对递推生成七阶系数，再以索引映射和点对重数还原整能量。表格只保存实际出现的项，核证分母正性、阶乘、半边长及 $G_5^\flat$ 自身的系数组合。Tumanov G1-9 保存伪余式和因式分解等式，核对非零因子及等式成立的参数范围。G1-10 把这些结果带回实际临界构型。

### 稀疏多项式

G3 先证明正确的分母为正以及导出分子与真实能量差相等，再提交部分和证书。对 G3-6，逐系数核对正文的 $\lfloor 10^{10}C/M\rfloor$ 下界，核对系数 $-1$ 的单项式可被 $c^2,d^2,cd$ 中某项控制，再证明压缩后的下界。各边界与方向导数作为同一证明包内的有限证书。现有 C-1 按实际出现的指数截断点计算部分和。若 B43 实际重放由重复前缀求和主导，在压缩后的网格上按轴累计整数部分和，证明结果等于现有定义后接回 C-1。同一正公分母的系数可在求和前整数化。[v4 §2.6](https://arxiv.org/html/2301.05090v4#S2.SS6) · [v4 Lemma 6.12](https://arxiv.org/html/2301.05090v4#S6.SS6)

### 低维实幂与对数

G1-2、G1-7、G4-4、G4-5、G4-8、G4-9、G4-10 复用 C-2 已证明的实幂四角包围和对数级数余项。G4-4、G4-9 对每个三维闭盒使用 $J$ 的指数区间和空间正方形 $Q$ 的八个顶点。每个顶点用精确弦长平方求 $d^{-s}$，将竞争构型能量向下取界、三角双锥能量向上取界，分别核对差值超过 $\lvert J\rvert^2/512+\ell(Q)^2$。重复顶点可按约分后的有理坐标和指数共享已检查的界，三角双锥能量只按 $s$ 缓存。按 v4 以 $16\ell(Q)>\lvert J\rvert$ 选择先四分空间，否则平分指数区间。C-2 的逐点检查把界提升到有理指数的分母次幂。若大分母成为实测瓶颈，可改用由 Lean 证明的 $\exp((s/2)\log q)$ 包围。FloatLib 的 `containsReal_rpowBounds?` 实现这一组合。采用 LeanCert 时固定其 4.36.0 版本，使用对应具体函数、区间和精度的正确性定理及内核模式。G4-5 认证整个临界矩形上的严格负号，并遵循蓝图中 Lemma 7.9 的修订。[v4 §7.2](https://arxiv.org/html/2301.05090v4#S7.SS2) · [LeanCert 核验模式与支持范围](https://docs.leancert.io/architecture/verification-status/) · [FloatLib 实幂区间](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/FloatLib/Numerics/Enclosure/Interval/PowersProof.lean#L25-L48)

### 七维定点检查

G6 的两棵完整样本已核验闭盒覆盖、区域叶以及有理数到 $2^{-64}$ 网格的定向舍入。样本在 `Rat` 上求值，覆盖 $G_4$ 与 $G_{10}^{\sharp}$，每个实能量叶以 G5 几何估计为输入。G6-3 的正式实现把定点区间移到重复算术内部。每盒一次生成分量顶点和 $(d_\bullet^2,\delta)$，为十组无序分量对构造共享的端点底数表。至多 $86$ 个不同端点对同时供 $128$ 个顶点组合和误差上界使用。用二进有理点的平方和公式直接计算 $4-d^2$；用整数乘除的上下取整与共享幂链避免重复约分；把含负系数的 $G_5^\flat$ 分解成 $G_5$ 的下界与 $25G_1$ 的上界。每盒接受时，向下的顶点总能量严格大于由 G5 所给的误差及基准的向上界。检查器说明保持 $2^{-50}$ 余量及有向有限点对北极的误差。G6-4 实现前序指令重放、各区域叶和能量叶的统一语义，分片结果由定理传给总装配。G6-3 优先核对能否复用 FloatLib `BinaryGrid` 的 `enclose`、`mul`、`div?`、`pow` 和对应 `containsReal` 定理。该提交使用相同 Lean 与 Mathlib 版本，除法前须证分母区间严格为正。直接从投影坐标取得整数分子与正分母时，使用已证明的 divBounds_shiftLeft_bounds 核对移位除法，避免构造有理数再约分。盒的几何公式、误差聚合与严格性由 G6-3 证明。除法实际主导成本时再考虑论文的商与余数证书方法。[v4 §§8、10](https://arxiv.org/html/2301.05090v4#S10) · [FloatLib 二进网格实现](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/FloatLib/Numerics/Enclosure/Interval/BinaryGrid.lean#L111-L184) · [移位除法的上下界](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/FloatLib/Numerics/Enclosure/Interval/BinaryGridProof.lean#L200-L227) · [商证书 §3.4](https://arxiv.org/html/2609.19352v1#S3.SS4)

## 5. 文献依据与采用范围

| 来源 | 采用方式 |
| --- | --- |
| Schwartz v4、2024 七稿、随文 Java 与 Mathematica | v4 决定定理、域、常数和勘误基准。七稿分配阅读责任。使用 v4 指定的归档重建候选证书。[v4 正文](https://arxiv.org/html/2301.05090v4) · [2024 七稿](https://www.math.brown.edu/reschwar/energy_suite.html) · [v4 配套代码](https://www.math.brown.edu/reschwar/Papers/TBP.tar) |
| Tumanov v2、Cohn–Kumar、Schwartz 2016 v3 | Tumanov §§2–6 给 $G_2$ 最优性与取等。正四面体四点下界在工程内用短证实现，Cohn–Kumar Theorem 1.2 是数学背景。2016 v3 给负指数插值的补证路线。[Tumanov v2](https://arxiv.org/pdf/1208.5044v2) · [Cohn–Kumar](https://arxiv.org/pdf/math/0607446v2) · [Schwartz 2016 v3](https://arxiv.org/pdf/1610.03303v3) |
| Schwartz 正支配笔记、Flyspeck 和 Solovyev–Hales | 正支配对应 G3 及 G1、G4 的多项式子结论；二阶余项、单调性及适当精度用于 G4，和 v4 的数学界共同使用。[正支配笔记](https://www.math.brown.edu/reschwar/MathNotes/posdom.pdf) · [Flyspeck](https://doi.org/10.1017/fmp.2017.1) · [Taylor 区间论文](https://arxiv.org/html/1301.1702#S4) |
| Tomar，Lean4body | 2026 年四体问题形式化使用 `Nat` 定点区间、紧凑分割提示和 `decide +kernel`。论文报告 3,418 条证书定理、合计 7.6 小时 CPU 时间。G6 采用这条计算结构，按本项目实际分支成本调度。[论文固定版](https://zenodo.org/records/24645849) · [公开复核仓库](https://github.com/tejasvi/lean4body-uniqueness#independent-checks) |
| PlasmaLean | 作者公开了 QA2RGenerated 的 55,818 个生成模块及三公理审计记录。区间求积和有理真空场的证书采用小型内核计算及共用语义证明。作者的 KAM 检查以内核中间值优化将单进程峰值从 8.8 GB 降为 4.3 GB。G4 和 G6 采用按模块保存定理和核验记录的做法。[作者核验手册](https://siddhartha-gadgil.github.io/PlasmaLean/verified-numerics.html) · [已编译成果](https://siddhartha-gadgil.github.io/PlasmaLean/progress.html) |
| Guo–Ang，Lean-PEP；Chavarri Villarello–Dahmen，数域不变量认证 | Lean-PEP 验证数值候选与规范有限模型及目标之间的对应，再调用共用解析定理。数域项目由 SageMath 产生证书，使用 Lean 验证数百条数据库记录。G1、G2、G3 采用可计算的规范数据和按实例重放，按其真实公式验证数据。[Lean-PEP §§3–5](https://arxiv.org/html/2611.17618v1#S3) · [数域认证 §§9–10](https://arxiv.org/html/2607.26230v1#S9) |
| Szeider，LRAT-Catcher | 大型组合实例把分支证书、覆盖完备性和汇总拆开。论文最大实例用原生求值；本项目采用其并行合成结构，计算重放沿用 Lean4body 的内核路线。[LRAT-Catcher §§3、5–6](https://arxiv.org/html/2607.00815v1#S5) |
| Tau Ceti、Carleson、Equational Theories | Tau Ceti 的路线图和声明审阅用于组间交接。Carleson 的蓝图用于公共陈述与证明分工。Equational Theories 的贡献流程用于登记认领及重复工作的协调。[Tau Ceti 指南](https://taucetiproject.org/contribute/write-roadmap.html) · [Carleson §§3–4](https://arxiv.org/html/2609.31334v1#S3) · [Equational Theories §4](https://arxiv.org/html/2512.07087v1#S4) |

## 6. 开放认领与正式成果的进度

本地工程已有公共构型和弦长公式、七组交付类型、C-1 至 C-3、条件组装及两棵 G6 样本。56 项任务按同一清单同步开放，统一的定点检查器、G5 下界、G4 三维覆盖、各势数据和各组证明属于这批认领。贡献者使用现有样本和本计划推进行为明确的检查及分片。公开认领的实际操作是确定公开仓库与认领入口，发布源码使用许可、项目文档和完整任务表。文献引用以固定版本及作者公开链接提供。

完成正式成果时，以已核查的数学陈述和实际证明替换条件组装的参数。G0-4 负责将主定理与闭右端点列入独立题面并运行 Comparator。当前的独立题面涵盖两个已实现的 Tumanov 辅助结果。大型计算成果归档按势汇总的闭覆盖定理、参与核验的证书版本和实际运行结果。
