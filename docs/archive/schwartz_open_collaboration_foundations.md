# 五点球面能量相变定理：开放协作、数学基础与库复用规划

> 历史资料。记录 2026 年 12 月 3 日的数学依赖、库复用调查和协作规划。现行任务以[任务清单](../../TASKS.md)与[题面及验收](../../任务题面与验收.md)为准。

2026年12月3日 · 七组方案的扩展文件

## 摘要与提纲

项目采用 Schwartz 的2026年修订稿作为数学规范，以2024年七篇拆分稿确定七个责任模块，每组按一台普通电脑配置。模块维护者审定数学陈述、管理公共接口、整合局部证明。开放贡献者领取独立引理、证书或审阅任务，在有限 AI 调用额度下完成可合并的工作。数学库采用固定版本的 Mathlib，数值计算优先复用现有经过验证的库，以统一规格隔离具体后端。Tumanov 的五点二次势极小化定理是独立前置依赖；正四面体能量界、有限构型紧致性、球极投影坐标公式、部分和正性判据、参数化简单根稳定性及多变量能量误差是优先建立的基础。

提纲：

1. 模块维护、开放贡献与单机资源约束。
2. Tau Ceti、Carleson、Equational Theories Project 和 Flyspeck 的可迁移经验。
3. 任务规范、版本锁定、依赖解耦、审阅及分级验收。
4. Schwartz 的数学前置依赖及对应文献。
5. Mathlib、Tau Ceti、LeanCert、FloatLib 的复用范围与核验流程。
6. 统一任务领取、学习资料和数学依赖。

数学规范采用 [S26]。工作包的目标与依赖以最新版蓝图为准，编号、领取和交接统一登记在工程的 `TASKS.md`。第 4 节的基础引理编号用于定位数学内容。[众包蓝图](../Schwartz五点能量相变_众包蓝图.md)

## 1. 协作组织

七组是固定责任单元，参与者是可变化的贡献单元，七台电脑是正式计算资源。三者分别调度。每组由一名维护者负责本组定理与接口；成员可兼任审阅。普通贡献者通过网页阅读文献、核对数学陈述、提交证明或证书，也可使用本地 Lean 检查单文件。重型计算集中在七台正式计算设备，通过有限分片顺序运行。CI 服务如有可用额度，仅作为便利条件；最终验证计划以七台电脑为资源上限。

| 角色 | 职责 | 资源要求 |
|---|---|---|
| 模块维护者 | 审定陈述、分解依赖、审阅 PR、决定局部重构 | 熟悉数学和 Lean；可兼任 |
| 普通贡献者 | 完成单条定理、核对公式、生成小证书 | 自有可用的少量模型额度或传统证明能力 |
| 独立审阅者 | 比对原文、检查端点/等号/量词/假设、公理及依赖 | 文献与短任务上下文 |
| 计算操作者 | 执行已封装的验证分片、保存日志 | 七台电脑中的一台；执行时无需模型推理 |
| 集成维护者 | 公共规范、锁定版本、任务图、发布验收 | 第0组承担 |

第6组仍负责主分治验证器，第1、2、4组维护多项式、精确代数、超越函数组件，第5组维护几何规格。第0组协调发布。增设数值计算小组的判断依据是现有维护者的专业能力与接口等待时间；参与者增加时首先增加可独立完成的数学工作包和交叉审阅人员。

### 1.1 参考实践

- Tau Ceti [TC]：人类审定路线图；实现、审阅与 CI 分开。借用其 README + 目标 Lean 签名、公开审阅规范、声明审阅与合并队列。项目采用人类对关键数学陈述最终负责的制度。Tau Ceti Worker 使用认证的 Claude Code 或 Codex，实际额度与环境取决于参与者；本项目保留手动领取和提交途径。
- Carleson [CAR] §2.4–2.5、3–5：179个引理的蓝图、预先统一大部分陈述、共同假设的 ProofData 模式、修改常数时的依赖管理。固定数学术语，允许局部证明改写。
- Equational Theories Project [ETP] §4、13：公开任务表、唯一领取、贡献者完成后提交 PR、维护者管理自动化数据。项目沿用统一登记和成果复核的做法。依赖关系用于安排并行证明、运行和合并次序。
- Flyspeck [FLY]、Solovyev–Hales [SH]：将计算不等式与几何归约分别验证，分模块记录数值证书，独立重放计算。其性能记录属于 HOL Light 时代的特定工作负载。
- lean4body [4B]：小型定点区间运算、内核证书重放和分片；项目为2026年预印本，适合作为实现和性能试验参考。

## 2. 细粒度任务的设计

任务以一个可审定的数学结论和一套有限输入为单位。独立引理、较长证明和计算证书使用同一登记流程。由证明结构和可复现交付决定工作包粒度。低额度参与者可以从现成的数学接口、文献核对和独立引理入手。需要上游结果的工作包可先领取并登记交接计划。

### 2.1 每项任务的交付契约

| 字段 | 内容 |
|---|---|
| ID 与责任 | 稳定编号、负责组、主要审阅者 |
| 数学来源 | 稿本版本、定理/式编号、必要的局部证明或作者链接 |
| 陈述 | 已核对的 Lean signature；量词、严格不等式及定义域 |
| 输入 | 依赖声明、固定 import、相关常数、最少上下文 |
| 输出 | 单个或少数 Lean 声明，或有规格的候选证书；必要时数学推导 |
| 运行 | 精确工具链、命令、快速验证数据、资源预算 |
| 审阅 | 语义检查、计算正确性、证明依赖、边界检查 |
| 领取与验收状态 | `available`、`claimed`、`submitted`、`review`、`merged`、`superseded` |

任务资料控制为一份短说明、一段原文定位、一份 Lean 文件及必要的相关声明。共同数学知识由接口文档统一维护。示意任务：

```yaml
id: EXAMPLE
owner: G1
reviewer: G3
source: arXiv:2301.05090v4 §2.6.1
statement: 一元多项式部分和分解恒等式
imports: [FivePoint.Foundation.Polynomial]
requires: [Core-Poly-Eval]
output: FivePoint/Foundation/PD/OneVariable.lean
check: lake env lean FivePoint/Foundation/PD/OneVariable.lean
budget: 小任务
status: available
```

示例展示任务记录字段。工程中使用当前工作包的相对文件名和固定工具链。维护者提供目标陈述和相关接口。贡献者可提交已完成的子引理、具体报错和未完成目标，方便交接。数学陈述变更由维护者审阅并同步到清单。

### 2.2 小任务实例：Positive Dominance

令 $P(x)=\sum_{i=0}^n a_i x^i$，$A_j=\sum_{i=0}^j a_i$。恒等式为

$$P(x)=(1-x)\sum_{j=0}^{n-1}A_jx^j+A_nx^n.$$

可拆成四项：有限求和恒等式；当 $A_j\ge0$ 时 $P\ge0$ 的推论；当 $A_n>0$ 时 $(0,1]$ 上严格正性的推论；推广到多元多项式和闭/半开区域。验证函数则独立实现整数系数部分和及其正确性。严格正性证书和非负性证书具有不同逻辑接口。WPD 在坐标为零的边界上只保证非负，严格等号条件需要由相应应用模块证明。

### 2.3 未完成的上游定理

将上游结果写成明确的命题，例如 `EnergyBoundSpec`，下游证明接收该命题的证明作为参数。完成的条件定理是真正的 Lean 定理；上游证明完成后在 Assembly 中消除参数。Blueprint 中的 `sorry` 签名只存于独立规格文件，正式证明的导入闭包由 CI 检查 `sorryAx` 等额外公理。

## 3. 稳定的模块和数值接口

### 3.1 目录与依赖方向

```
FivePoint/
  Core/                  # 有标号构型、有效性、能量、坐标、等距
  Foundation/            # 可复用数学引理、外部定理适配
  Numerics/Spec/         # 区间包含、证书及求值的数学规格
  Numerics/Backend/      # 定点、已有库适配、候选后端
  Interpolation/         # G1
  Local/                 # G2
  Symmetry/              # G3
  Endgame/               # G4
  EnergyBound/           # G5
  BigCalc/               # G6
  Assembly/              # G0
blueprint/  tasks/  sources/  certificates/  benchmarks/
```

数学规格与可计算表示分开。公开入口使用实数、集合、矩阵和 Mathlib 的标准定义；算法使用整数、数组及有限证书，证明其与规格之间的联系。下游依赖公共接口，避免依赖后端内部定义、实现步骤或具体错误常数。数学归约和误差定理提供有效性条件；每一种叶节点分别证明排除、局部区域包含或相关性排除等结论。最终覆盖树证明这些性质足以推出目标定理。

### 3.2 版本策略

- 锁定 `lean-toolchain`、`lake-manifest.json`、数值库版本、原文版本及代码/证书格式。Tau Ceti 的主分支随 Mathlib 频繁更新，项目采用经过核验的 tag/commit；只从所需小模块导入。
- 建立 `Interfaces.lean` 及接口文档；公共陈述的修改须由所有实际使用组审阅。保留旧接口的适配引理，减少下游改动。将导数上界、几何常数等作为共享定义或独立引理，避免复制散布。
- 固定版本建立小测试；升级在独立分支上统一进行，涉及证书后端和语义变更时重新验证受影响的分片。贡献者不必跟踪每天的上游变化。
- 每个任务记录基础提交；自动检查声明名、文件依赖及允许的修改范围。生成的证书与普通证明分离存储，避免每次 PR 加载全部计算数据。

### 3.3 审阅与验收

每次普通 PR 进行轻量构建、公理审计、Linter、对应模块测试。跨组的陈述或公共接口由维护者与至少一名实际使用者共同审阅。陈述审阅的测试包括：是否将五点互异替换成多重集、是否遗漏球面约束、是否使用弦长或弦长平方、是否明确同构/等距唯一性、是否遗漏 $s=0$ 和区间端点、严格不等式与等号条件、清分母的正性、是否把已归约区域错误标成能量排除。数值审阅包括：候选证书的目标表达式是否与实数公式一致；端点覆盖是否完整；外舍入方向；整数溢出或分母零；证书中的外部数据是否通过检查器。

单文件目标为数十秒到数分钟，重型证书分片目标仍为5–20分钟。具体阈值由七台电脑的实测性能设定。普通贡献者使用小样例；正式验证操作员运行重型分片。最终验收包括从锁定源码构建、内核检查、分片覆盖、最终定理 `#print axioms`、独立核对最终陈述。CI 缓存只加速日常工作，发布阶段重新建立可信产物。运行日志或外部 JSON 的布尔结果本身不构成 Lean 定理。

## 4. 数学背景与真正的前置依赖

### 4.1 数学内容分层

| 数学背景 | 对应模块 | 必要内容 |
|---|---|---|
| 初等线性代数 | 全组，特别0/1/2 | 内积、正交变换、Gram矩阵、对称矩阵谱定理、正定二次型 |
| 欧氏及球面几何 | 0/3/5/6 | 球极投影、弦长、圆弧、反射、凸包、投影、归一化 |
| 实分析 | 0/1/2/3/4/5 | 紧致性、极值、介值、导数、Taylor余项、连续参数 |
| 凸分析 | 1/2/3/4/5 | Jensen不等式、严格凸性、方差界、Hessian正定、切线估计 |
| 多项式代数 | 1/2/3 | 稀疏多项式、插值、根、符号变化、精确恒等式 |
| 计算数学 | 1/2/4/5/6 | 有理及定点算术、区间包含、递归细分、证书、证明反射 |
| 离散能量与极值几何 | 0/1/3/4/5 | 两体势、TBP/FP、辅助势、等距唯一性及相变 |

项目的主证明直接使用初等几何、有限维分析与严格数值计算。球面设计、Gegenbauer 多项式和调和分析解释研究背景；完整的普适最优性理论属于可独立开展的扩展工作。五点问题的必要前置定理应以实际证明依赖确定。

### 4.2 G1 势与正四面体：优先开展的短证明

设 $p_i\in S^2$，$G_k(r)=(4-r^2)^k$。利用内积恒等式，

$$ E_{G_1}(X)=N(N-2)+\left\|\sum_i p_i\right\|^2. $$

TBP的重心为球心，故极小化 $G_1$。该式为 [S26] §4.2 的直接输入。对四个点，令 $u_{ij}=4-\|p_i-p_j\|^2\ge0$。由上式 $\sum_{i<j}u_{ij}\ge8$。Jensen 不等式给出 $k\ge1$ 时

$$\sum_{i<j}u_{ij}^k\ge6\left(\frac{1}{6}\sum_{i<j}u_{ij}\right)^k\ge6(4/3)^k.$$

正四面体达到此下界。取 $k=2,3$ 分别得 $32/3,128/9$。其中前者供 Tumanov Proposition 2.3 的碰撞排除使用，后者供 [S26] §3.7 的 $G_3$ 构型包含使用。若需正四面体唯一性，由严格凸性和 Gram 矩阵相等推出。此处只需下界，因而可将 Cohn–Kumar 定理的相关特例直接证明，无需先建立尖锐构型理论。

### 4.3 Tumanov 定理：独立前置子项目

[T] arXiv:1208.5044v2，14页，2013年期刊版。Schwartz §4.2 在系数 $a_2(s)>0$ 的步骤直接调用 $G_2$ 极小化性质。该结论是整个 Riesz 插值链条的重要输入。§3 的一些辅助势组合也依赖它。

Tumanov §2 将问题写成 $h(t)=(t+1)^2$，其中 $t=p_i\cdot p_j$，恰与 $G_2=4h$ 对应。项目实现这个端点势的最优性。原文 Corollary 2.2 用重心恒等式把端点的极小化结论推广到一般双二次势。以下是对应的证明环节。

| 原文章节 | 前置子任务 |
|---|---|
| §2 | 将势改写为内积函数；重心恒等式；四点能量下界；碰撞排除（Prop. 2.3）；全局极小值存在 |
| §3 | 逐点球面切向变分导出平衡方程；构型矩阵的正交列归一化；谱定理、秩、坐标方程 |
| §4 | 特殊 Cauchy 型矩阵非退化（Theorem 4.1）及 Cor. 4.2；消除 Case 0 |
| §5 | 按重心坐标的零值模式分情况；处理重复点和降维情形；归约到特殊构型 |
| §6 | 单位圆上的复变量与对称多项式；代数消元、特殊构型分类与能量比较 |

切向平衡方程为

$$\sum_j h'(p_i\cdot p_j)\bigl(p_j-(p_i\cdot p_j)p_i\bigr)=0.$$

可直接以保持单位长度的显式路径 $(p_i+tv)/\|p_i+tv\|$（$v\perp p_i$）证明，节省完整拉格朗日乘子定理的形式化负担。§4 的 Cauchy 型矩阵列含 $(\alpha_i-\lambda_k)^{-2}$ 和幂函数项，证明依赖原文方程(8)及有理函数分解。它和普通 Cauchy 行列式公式是不同的定理，必须保留其精确假设。建议第1组设 Tumanov 子任务，由第0组负责几何基础、第2组负责线性代数和精确代数协助。可同时探索 Gram 矩阵方法或专用计算证明；替代路线须独立验证所有构型、碰撞及等号条件。主项目先将 $G_2$ 结论作为明确假设开展插值，下游无需等待其完整证明；最终组装必须消除此假设。

### 4.4 其他前置数学引理

| ID | 引理或接口 | 来源及建议 |
|---|---|---|
| F01 | 构型等距不变性、有限点对求和、TBP/FP 距离分布 | S26 §1–2；全组复用 |
| F02 | 正 Riesz 势的极小值存在；辅助势允许碰撞时的连续延拓 | 紧致乘积、子水平集；避免 Lean `Real.rpow` 在零点的总函数约定引入错误 |
| F03 | 球极投影及逆的有理坐标恒等式 | S26 §2.1；与 Mathlib 球极投影约定建立缩放关系 |
| F04 | 单位向量线性等距变换、归一化存在性 | S26 §2–3；保持编号/反射条件 |
| F05 | 有限加权方差界及幂函数凸性差的二阶估计 | S26 §9、S20 Lemma 5.2；见下 |
| F06 | PD/WPD 及多元细分、并行正性 | S26 §2.6、S20 §3.3 |
| F07 | 参数化多项式简单根数稳定 | S26 §4.8；局部单调性+紧致性，或隐函数定理 |
| F08 | 指数和的符号变化界 | S26 Lemma 2.5；Mathlib Descartes + 有理指数逼近 |
| F09 | Hessian扰动与线段方向的严格凸性 | S26 §5；有限维 Fréchet 导数与正定矩阵 |
| F10 | 紧致参数区间上最小值的连续性与严格单调性传递 | S26 §7.3；最大值定理的简单特例 |
| F11 | 有理数幂比较、定点区间包含、证书覆盖 | S26 §4.4、7、10；严格运算 |
| F12 | 分母正性与稀疏多项式求值/求导的正确性 | S26 §2.6.3、6；每个分母独立验证 |

F05 的直接证明：对 $x_i\in[a,b]$ 和权重 $\lambda_i\ge0,\sum\lambda_i=1$，记 $\mu=\sum\lambda_i x_i$，则

$$\sum_i\lambda_i(x_i-\mu)^2\le(\mu-a)(b-\mu)\le (b-a)^2/4.$$

对 $f(x)=x^k$ 在 $\mu$ 处 Taylor 展开，一阶项求和为零。如果 $0\le a\le b$，$k\ge2$，则

$$0\le\sum_i\lambda_i x_i^k-\mu^k\le\frac{k(k-1)}8b^{k-2}(b-a)^2.$$

二阶误差定理由此建立。第5组负责与球面凸包误差及公共加权系统结合；$G_5^\flat$ 中的负系数按新版混合势定义处理。

F07 可先证明一个与多项式无关的实分析引理：函数族 $f(s,r)$ 及 $\partial_r f$ 连续，端点非零，区间内所有零点均为简单根，则有界闭区间内的不同零点数对参数局部恒定。证明先隔离给定参数的有限个零点，保证各小邻域内导数符号不变、端点异号，再用紧致性保持其余区域无零点。结合参数区间连通性得到根数恒定。该路线避免将整个实代数几何库纳入关键路径，并适用于含实指数系数的多项式。

F10 的直接形式：$D(s,t)$ 在紧致矩形连续，且对每个 $t$ 随 $s$ 严格递减，则 $d(s)=\min_t D(s,t)$ 连续且严格递减。连续性来自一致连续性；严格递减用较小参数的最小点作比较。再结合两端符号和一维极小点唯一性得到临界指数。该引理可由低额度贡献者分两部分完成。

### 4.5 文献的依赖优先级

| 文献 | 使用范围 |
|---|---|
| S26（2026），S24（2024） | 主规范及模块拆分，优先 |
| Tumanov 2013 | G2 基础定理，必须完成或有独立替代证明 |
| Schwartz 2016 §3–6、16–19 | 负指数插值、大指数排除、可计算常数的扩展 |
| Schwartz 2020 §3–6 | 辅助势、能量误差与对称化的阅读教材 |
| Cohn–Kumar 2007 | 能量下界方法的背景；正四面体特例直接建立 |
| Bondarenko–Hardin–Saff 2014 Theorem 7 | 大指数极小构型极限的背景；若将该极限加入交付范围才形式化 |
| Melnyk–Knop–Smith 1977 | 相变猜想历史与数值研究 |
| Dragnev–Legg–Townsend 2002 | 对数势；若加入 $s=0$ 的对数能量版本，可单列定理 |
| Hou–Shao 2011；Schwartz 2013 | 已知负指数/库仑情形，作为回归和数学背景 |
| Solovyev–Hales、CoqInterval、lean4body | 数值方法和证明工程，借用算法规格及复现策略 |

## 5. 现有 Lean 数学库的复用调查

下列分类基于本次查阅的公开 API 文档和项目资料，尚未在同一版本实际编译。对每条候选声明记录文件路径、名称、定理签名、固定 commit、允许公理、适配引理和编译结果。状态分为“已查看文档”“候选适配”“已在锁定版本编译”“已进入主证明”。

### 5.1 Mathlib：主要数学基础

| 需求 | 可查的模块/声明 | 项目工作 |
|---|---|---|
| 球极投影 | `Mathlib.Geometry.Manifold.Instances.Sphere`，`stereographic` | Mathlib 采用带2倍缩放的约定；建立本论文坐标适配，核对逆映射 |
| 欧氏凸包 | `Mathlib.Analysis.Convex.Combination`，`mem_convexHull_iff_exists_fintype` | 构造平面片及共同权重，证明圆弧误差 |
| 紧致极小值 | `Mathlib.Topology.Order.Compact`，`IsCompact.exists_isMinOn` | 建立构型有效域及连续性 |
| 一维严格凸性 | `Mathlib.Analysis.Convex.Deriv`，`strictConvexOn_of_deriv2_pos` | 在多维区域限制到线段 |
| Taylor余项 | `Mathlib.Analysis.Calculus.Taylor`，`taylor_mean_remainder_lagrange` | 多元估计用线段或逐坐标迭代 |
| 多元微积分 | `Mathlib.Analysis.Calculus.ContDiff.Basic`，`iteratedFDeriv` | Hessian与坐标求导桥接 |
| 正定矩阵 | `Mathlib.LinearAlgebra.Matrix.PosDef`，`Matrix.PosDef` | 证书化二次型/扰动估计 |
| 谱定理 | `Mathlib.Analysis.Matrix.Spectrum` | Tumanov 及局部分析；精确矩阵证书仍需实现 |
| 实幂导数 | `Mathlib.Analysis.SpecialFunctions.Pow.Deriv` | 两变量实幂的具体公式、正底数条件 |
| 三角函数界 | `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds` | 旋转角的数值估计 |
| 多项式 | `Mathlib.Algebra.MvPolynomial.Basic`；`Polynomial` | 有效稀疏表示及证书桥接 |
| 插值 | `Mathlib.LinearAlgebra.Lagrange`，`Lagrange.interpolate` | 本文是五个值/导数条件的特殊线性系统，直接验证矩阵即可 |
| 符号变化 | `Mathlib.Algebra.Polynomial.RuleOfSigns`，`Polynomial.roots_countP_pos_le_signVariations` | 导出指数和符号变化界，处理重根和相同底数 |

Mathlib 的抽象实数和矩阵用于数学规格；高频计算优先采用经过验证的有效数据结构。Tactic `ring`、`field_simp`、`norm_num`、`linarith`、`nlinarith` 用于小规模局部代数；大规模运算采用反射式检查器。

### 5.2 Tau Ceti：按需复用与上游贡献

官方项目 [TC] 提供路线图、API、声明审阅和版本发布。现已查到 `Completed/RealAlgebraicGeometry` 归档路线图，涉及实闭域、Sturm–Tarski 查询、结果式与判别式、根的分层与解析参数依赖。其说明明确列出 `TauCeti.RingTheory.Polynomial.Resultant.Discriminant` 及 `TauCeti.Analysis.Analytic.Inverse` 等相关模块。路线图中的 `Suggested.lean` 含规格占位 `sorry`；因此只从实际库文件导入已完成定理，以锁定版本的编译及公理检查为验收依据。归档完成状态与具体可执行算法性能分别核对。

| 候选用途 | 采用策略 |
|---|---|
| 多项式根与判别式、Sturm–Tarski | G1 调查确切声明；与直接简单根稳定证明比较 |
| 解析隐函数与简单零点 | G1 评估是否能简化参数化根的证明；实指数系数并非一般半代数族 |
| 正交几何、矩阵、凸性 | 先查 Mathlib；发现具体缺口再查 Tau Ceti |
| 专用球面能量最优性、Tumanov、PD | 本次未找到可直接导入的完成声明；分别列为任务，进一步源码审计后调整 |
| 复用型新定理 | 独立到 `Foundation`，提交 Tau Ceti roadmap 或 Mathlib PR；Schwartz 专用常数及证书保留在下游项目 |

避免将上游贡献的合并进度设为主项目的必需依赖：本地固定实现通过审阅后即可使用，若上游收录则再通过适配层切换。项目的通用定理可单独提出题为“Finite spherical energies and certified polynomial inequalities”的路线图；实际名称与范围由维护者和 Tau Ceti 审阅者确认。优先包含有限点集能量、正四面体、二阶凸性误差、参数化根数稳定及正性证书。完整球面设计与普适最优性可作为后续独立路线图。

### 5.3 数值计算的现成方案

- [LeanCert]：公开文档表明支持点不等式、盒域上的量化界、实值函数根、全局界、区间算术和下游表达式的 enclosure rules。G4 先用此前临界矩形候选证书验证导数负性；G1 复用实幂和对数界。G6 用已完成的两棵真实子树作为同输入对照，并在安排批量运行时按需测量后端容量。
- [FloatLib]：支持经过证明的浮点及 dyadic/rational kernel 计算、区间/仿射算术以及 `float_decide`、`interval`。G6 重点测试有理数内积、固定精度舍入及点对函数；G1/G2/G3 可评估 packed-row 等多项式/向量运算机制。编译执行与内核重放具有不同可信基础，正式证明记录所用路径并检查公理。
- [4B]：专用定点区间运算和分片验证架构；作为性能对照与实现模板。保持统一规格，即使需要专门后端，也无需更改各组数学定理。
- [CoqInterval]、[SH]：区间和 Taylor 估计的成熟理论参考。采用数学方法或移植算法时，需重新建立 Lean 中的执行正确性。

上述库的版本兼容性尚未实测。选择 LeanCert 与 FloatLib 中的必要组件即可；避免将多个大库全量导入同一基础模块。共同基准记录端到端检查耗时、峰值内存、证书尺寸和允许的公理。当前七台电脑的配置尚未明确；每个分片的预算由实际最慢设备决定。

## 6. 全量任务登记与领取

工程的 `TASKS.md` 登记 G0 至 G6、公共组件、Tumanov 等独立前置工作、负指数证明和蓝图列明的后续扩展。各工作包使用同一登记方式。贡献者可领取任一尚未分配的工作包，登记负责人和预计交接时间。维护者根据接口、依赖和进展协调审阅。工作包编号沿最新版蓝图，细分证明和计算分片在原条目下登记。[众包蓝图](../Schwartz五点能量相变_众包蓝图.md)

依赖记录用于决定证明或计算的先后次序。上游结论仍在实现时，贡献者可以先整理推导、复核规格、准备证书或提交带显式前提的条件定理。需要上游的已证明结果时，在执行或合并对应步骤时核对该依赖。

## 7. 并行实施与验收

公共构型、球极投影和七组验收接口已经进入固定为 4.36.0 的 Lean 工程。G0 维护主陈述和公共定义。Tumanov 的前置证明、插值、局部分析、对称化、终局和误差证明按蓝图依赖并行。对组合定理所用的显式前提，验收时接上已核验的上游结果。

G6 的开放前样本已经完成。作者 Java 路线经复跑核对，$G_4$ 和 $G_{10}^{\sharp}$ 两棵真实子树已经通过 Lean 的有理判定重放、闭盒覆盖以及样本算式到公共能量的对应。现有样本记录已满足开放前的核验，贡献者可按统一清单领取任务。G6 的全量证书验收需要 G5-3 证明的实值误差下界、检查器从接受证书推出目标结论的 Lean 定理，以及实际分片的覆盖证明。整数定点算术是计划用于提高运行效率的实现方案。七台电脑的批量调度依实际容量决定。[G6 大型数值计算认证专项方案](../../执行说明/G6.md)

组装时优先检验 $G_4$ 的全局严格性，随后把需要的辅助势和插值、对称化及终局结论连成主定理。负指数和其他扩展分别使用相应的数学验收目标。审阅排期关注待处理的公共接口、已登记的贡献者交接时间和实际重放负载。

## 8. 参与者学习路径

| 方向 | 建议基础 | 首读材料 |
|---|---|---|
| 所有贡献者 | Lean 基本操作、有限求和、实数不等式、Git | Mathematics in Lean；Theorem Proving in Lean 4；S20 §1–2 |
| 插值/正性 | 多项式、初等微积分 | S20 §3，S26 §2.6、4 |
| Tumanov | 线性代数、极值分析、复数/有理函数 | T §2–6，先掌握内积改写和谱定理 |
| 局部凸性 | 多元微积分、正定矩阵 | S26 §5，Mathlib Matrix.PosDef |
| 对称化/几何 | 球面几何、凸性、实幂 | S20 §6，S26 §6、8–9 |
| 严格计算 | 整数/有理数算法、递归、区间运算 | SH、LeanCert/FloatLib、4B |
| 项目维护 | Lean库设计、依赖图、审阅 | CAR §3–5、ETP §4、TC 文档 |

低额度参与者从有限求和、几何恒等式、单个导数、单一边界条件或陈述审阅开始。学习成果直接对应任务表中的可提交定理。涉及新定义、通用数值算法、Tumanov 消元或完整区域验证的工作由熟悉相关领域的维护者组织。

## 参考文献与访问入口

### 数学文献

- [S26] R. E. Schwartz, *Divide and Conquer: A Distributed Approach to Five Point Energy Minimization*, arXiv:2301.05090v4, 2026-09-28. https://arxiv.org/html/2301.05090v4
- [S24] R. E. Schwartz, *5 Point Energy Minimization Suite*, Papers 0–6, 2024. https://www.math.brown.edu/reschwar/energy_suite.html
- [S16] R. E. Schwartz, *The Phase Transition in Five Point Energy Minimization*, arXiv:1610.03303. https://arxiv.org/abs/1610.03303
- [S20] R. E. Schwartz, *Five Point Energy Minimization: A Synopsis*, Constructive Approximation 51 (2020), 537–564. https://doi.org/10.1007/s00365-020-09500-7
- [T] A. Tumanov, *Minimal Biquadratic Energy of 5 Particles on 2-Sphere*, Indiana Univ. Math. J. 62 (2013), 1717–1731. https://arxiv.org/html/1208.5044
- H. Cohn and A. Kumar, *Universally Optimal Distribution of Points on Spheres*, JAMS 20 (2007), 99–148. https://arxiv.org/abs/math/0607446
- A. V. Bondarenko, D. P. Hardin and E. B. Saff, *Mesh Ratios for Best Packings and Limits of Minimal Energy Configurations*, Acta Math. Hungar. 142 (2014), 118–131. S26参考文献[BHS]。
- T. W. Melnyk, O. Knop and W. R. Smith, *Extremal arrangements of points and unit charges on a sphere: equilibrium configurations revisited*, Can. J. Chem. 55 (1977), 1745–1761. S20参考文献[9]。
- P. D. Dragnev, D. A. Legg and D. W. Townsend, *Discrete logarithmic energy on the sphere*, Pacific J. Math. 207 (2002), 345–357. S20参考文献[7]。
- X. Hou and J. Shao, *Spherical Distribution of 5 Points with Maximal Distance Sum*, Discrete Comput. Geom. 46 (2011), 156–174. S20参考文献[8]。
- R. E. Schwartz, *The 5-Electron Case of Thomson's Problem*, Experimental Mathematics 22 (2013), 157–186. S26参考文献[S1]。

### 形式化与协作

- [TC] Tau Ceti 官方说明 https://taucetiproject.org/faq.html ；路线图编写 https://taucetiproject.org/contribute/write-roadmap.html ；路线图仓库 https://github.com/TauCetiProject/TauCetiRoadmap ；实代数几何归档 https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/Completed/RealAlgebraicGeometry/README.md ；对应 Suggested.lean https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/Completed/RealAlgebraicGeometry/Suggested.lean
- [CAR] L. Becker et al., *Formalizing Carleson's Theorem in Lean*, 2026. https://arxiv.org/html/2609.31334v1
- [ETP] M. Bolan et al., *The Equational Theories Project: Advancing Collaborative Mathematical Research at Scale*. https://arxiv.org/html/2512.07087v1
- [FLY] T. Hales et al., *A Formal Proof of the Kepler Conjecture*, Forum of Mathematics, Pi 5 (2017), e2. https://doi.org/10.1017/fmp.2017.1
- [SH] A. Solovyev, T. C. Hales, *Formal Verification of Nonlinear Inequalities with Taylor Interval Approximations*, 2013. https://arxiv.org/abs/1301.1702
- [4B] T. S. Tomar, *Formal Verification of a Computer-Assisted Proof in Celestial Mechanics*, 2026. https://www.mefyi.com/papers/lean4body-formal-verification/ （预印本，性能需另行复现）
- [LeanCert] https://docs.leancert.io/ ；https://github.com/alerad/LeanCert
- [FloatLib] R. J. George, W. Adkisson, A. Anandkumar, *FloatLib: Verified Floating-Point Arithmetic in Lean*, 2026. https://arxiv.org/abs/2609.19352 ；https://github.com/lean-dojo/FloatLib
- [CoqInterval] https://coqinterval.gitlabpages.inria.fr/
- Mathlib API https://leanprover-community.github.io/mathlib4_docs/ （将 §5.1 的点分模块名转换为文档路径即可定位。）
- Lean Blueprint https://github.com/PatrickMassot/leanblueprint
- Mathematics in Lean https://leanprover-community.github.io/mathematics_in_lean/
- Theorem Proving in Lean 4 https://lean-lang.org/theorem_proving_in_lean4/

## 工程状态与待交付证明

工程已经锁定 Lean 和 Mathlib 4.36.0。公共几何接口与七组交付类型已经建立，G6 两棵真实子树的样本核验已经完成。Tumanov 的完整前置证明、G4-5 临界导数的 Lean 验收、G5-3 实值下界、G6 全量证书和主定理组装按最新版任务清单记录。外部库声明随首次实际接入核验。
