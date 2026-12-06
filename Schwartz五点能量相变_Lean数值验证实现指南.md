# Schwartz 五点能量相变的 Lean 数值验证实现指南

本工程固定 Lean 与 Mathlib 4.36.0。数值计算经有证的代数归约、区间包含或闭覆盖接回登记的 Lean 命题。

## 按任务选择实现策略

先在 [TASKS.md](TASKS.md#大型数值任务认领) 核对交付编号、范围和登记方式，再打开下表对应的执行说明。由任务卡和 Lean 题面确定实际领域、上游输入、结论强度及边界。使用 [原文策略调整表](docs/Schwartz五点能量相变_数值证明策略调整.md) 对照原论文的计算位置和当前方法。

| 任务 | 起始策略 | 认领与验收粒度 |
| --- | --- | --- |
| G0-2、G0-N、G0-P、G1 的 Tumanov 前置 | 分解几何、正分母和精确有限恒等式。高阶显式竞争构型、双二次势矩阵与非对角消元直接复用已证结果。 | 原任务的自然定理。 [G0](执行说明/G0.md) · [G1](执行说明/G1.md#g1-assembly-numerics) |
| G1-2 | 复用已合并的 Case 1 两个正性结论。近零段处理首项和 Taylor 余项，余段按指数和共用归一化因子与 C-2 的有理区间。 | 原任务的整项验收，内部按区间和需证符号分批。 [G1-2](执行说明/G1.md#g1-2-numerics) |
| G1-7 | 先用共同配准和根数推理归约。对 130 个符号表达式共享有理指数界和同一符号检查器。 | 原任务的整项验收，内部按表达式或闭区段累计。 [G1-7](执行说明/G1.md#g1-7-numerics) |
| G1-N、G1-3、G1-4 | G1-N 复用已验收的两个负指数子证书，完成逐弦与能量插值。G1-3 已闭合，G1-4 调用已证根数及辅助势比较。 | 按原任务登记与组装。 [负指数](执行说明/G1.md#g1-n-numerics) · [插值组装](执行说明/G1.md#g1-assembly-numerics) |
| G2-2 | [#86](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/86) 已整项认领，内部按四个势组织。 | 对实际中心二阶微分作同一对角合同变换，精确核对有理 LDLᵀ 分解及七个正枢轴，再还原到原坐标。 [公式与 Lean 接口](执行说明/G2.md#g2-2-numerics) |
| G2-3 | 逐点对证明结构零，稀疏枚举三至六阶非零候选，分离中心代入与缩放。 | 原任务整项，按势、导数阶和前缀内部批处理。 [G2-3](执行说明/G2.md#g2-3-numerics) |
| G2-4、G2-6、G2-5、G2-N | G2-4 和 G2-6 的七阶包已验收。G2-5 的整项条件证明用证书和驻点控制扰动。G2-N 已核证 $G_3$ 的中心矩阵、三至四阶系数与五阶余项。 | 直接调用 `Task_G2_N.proof`。G2-5 的剩余输入为 G2-2 和 `TumanovMinimum`。 [递推](执行说明/G2.md#g2-4-6-numerics) · [局部比较](执行说明/G2.md#g2-5-numerics) · [三次势](执行说明/G2.md#g2-n-numerics) |
| G3-3、G3-4、G3-6 | 复用已经验收的解析证明。清分母、低阶配方、真实域约束和凸性推广都已有源码。 | 七份旧证书范围已结束认领。 [已完成的解析证明](#6-g3-解析证明及其适用条件) |
| G4-3 | 复用 C31 三项正性，用指数单调性归约到 $s=12$，对三个底数逐项估计。 | 原任务整项，两个纯空间偏导的有理上界合为同一自然定理。 [G4-3](执行说明/G4.md#g4-3-有理上界) |
| G4-7、G4-2 | 先利用均值与平方偏差解析完成低阶和距序。高阶 $s=14,16$ 对中点作低维有理余量认证。G4-2 用所得符号和 C-3 接回严格比较。 | G4-7 按原任务登记，两组高阶证书可各用内部模块。 [G4-7](执行说明/G4.md#g4-7-单变量有理证书) |
| G4-4、G4-9 | G4-4 三段与 G4-9 两侧用端点和中点的割线界消去指数细分，以二维闭叶、共享顶点和坐标交换覆盖空间域。 | 三个指数段及两侧均已合入整项。 [中段推导](执行说明/G4.md#g4-4-中段的双割线估计) · [高指数两侧](执行说明/G4.md#g4-9-外侧覆盖与验收) |
| G4-5、G4-8、G4-10、G4-6 | 复用已验收的导数及右端证书。G4-6 接入对角严格凸性和 $s=15$ 左端严格比较。 | 已验收源直接调用，G4-6 的交付按原任务。 [G4 执行说明](执行说明/G4.md#数值优化与交付) |
| G5-1 至 G5-4 | 在共有的几何证明中完成球面片到凸包的距离、方向误差和顶点聚合。G5-1 的缺口优先接入 G5-2、G5-3。 | 自然定理，逐盒的数值工作由 G6 调用。 [G5](执行说明/G5.md#g5-数值优化与交付) |
| G6-1 至 G6-5、G6-6 至 G6-10、G6-N | 先试现有区域判定，再试有证的能量叶。重复的点对和幂在一个盒内复用，同母树在不同势间复用几何结果。 | 每个势用固定叶盒 ID 登记。按真实子树分批重放，整势汇总证明闭覆盖。 [分片流程](执行说明/G6.md#g6-分片优化与交付) · [分势策略](执行说明/G6.md#g6-各势的执行策略) |

### 生成证书前的检查

1. 读 Lean 类型和论文对应段，找出需要覆盖的闭域、开端点、严格余量和下游调用。优先使用现有定理缩小待计算的表达式，例如确定正分母、抽取平方因子、使用坐标间约束、在适用范围内选取指数端点。
2. 检查代数化简后所用的充分条件。用凸性推广指数时，应证明基准幂的比较、目标项的共同底数或适用的权重条件。用单调性减少维数时，应在该闭域验证导数方向。用对称性减少计算时，应证明表达式、相应集合与覆盖在变换下保持。
3. 从上表链接的执行说明选择已有公共检查器、数据表示与验收入口。先核验一个有代表性的闭项。只为解析法留下的余量生成证书，记录余量、验证域与耗时。需要大表时，按相同数据键或树分支复用证明，保留精确端点、每次舍入方向和覆盖。
4. 用原有 Lean 类型汇总。每个正式交付记录实际校验过的声明、直接依赖、重放命令与结果。候选策略、条件结论及闭合结论各按实际核验结果记录。

### 证书写作与跨任务复用

任务负责人先交付代表域的数学结论，再选证书数据格式。用下列顺序确定真正需要生成的数据。

1. **解析归约。** 能由已有几何定理、严格凸性、单调性、稀疏支撑或正支配证明的区域，直接调用 Lean 定理。比较要在闭盒上成立时，显式核对共享面和严格余量。新增解析归约以有证明的闭域结论为交付，目标域覆盖由原任务汇总。
2. **对称传递。** 只在已证变换保持当前目标域、能量和边界条件的范围内共用代表域。G4-4、G4-9 调用 `axisEnergy_symm`。G6 的纵带排序与母根裁剪已经包含在保留清单中。其他候选变换先交付覆盖与能量不变的 Lean 定理，再从计算范围删除对应盒。
3. **共用解析判定。** 祖先盒上一个区域定理能覆盖多个已登记根盒时，批量传递给这些根盒。G6 先调用 `Regional.sound` 处理闭半球、同侧两点的四个点对、右侧短弦和极点点对。五势共用 A、B− 两区解析归约后 7、56 条路径的几何端点。A 区根盒 `0022020` 的四次、平坦五次、六次和十次锐势共用 626 叶指令流。对同一闭盒先求十个几何区间，再分别证明各势的能量下界。三次势先在原树上定位仍须加强的叶。[点对区间与验收方法](执行说明/G6.md#四次势的点对区间证书)G6 的 C2-B 是范数顺序判定，按固定根盒的精确端点比较，A、B−、B+、C−、C+ 中均没有根盒以 C2-B 直接闭合。只有细分后满足严格范数不等式的后代才使用该规则。判定条件与正确性统一引用 `Batch.lean`，各势共用由归一化区域推出的排除结论。
4. **证书表。** 同一算法只写一个 Lean 检查函数和一条正确性定理。记录随行变化的路径、节点数、字码、系数或有理界。根盒由母树解码；操作码相同的行共用一个参数；幂界按规范化后的底数和指数查表。数值批次的 Lean 定理一次给出整批根盒结论。需要控峰值内存时将数据分块，以统一的正确性证明汇总。普通 PR 只重放改动的批次，完整覆盖留给汇总 PR。 [批次格式和命令](TASKS.md#保留分片清单)
5. **用实测划分重放。** 分开记录已由解析或对称证明覆盖的范围、实际重放的后代节点、证书字节数、时间和峰值内存。交付范围按数学边界登记；内部模块大小按重放数据选择。完整闭域优先一次提交。同类轻量结果确需分开投稿时以 256 个终端叶为组批标准。收尾一次交齐余额，重计算按实测资源划分。

| 剩余范围 | 一次认领的单位 | 共用实现 |
| --- | --- | --- |
| G2-2 | 四个势的中心 Hessian 与正定余量均已合并。 | 共用点对 Hessian 推导、上三角表和 `ℚ(√3)` 运算；线性组合与缩放在 Lean 证明中处理。各势只填写必要的正定数据。 |
| G4-4 | 三个指数段均已验收。 | 中段在空间顶点用双割线认证整个闭指数区间，下段与上段复用已有证明。[中段推导与命令](执行说明/G4.md#g4-4-中段的双割线估计) · [任务记录](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/28) |
| G4-9 | 两个外侧分片及整项均已验收。 | 将两侧的证书、坐标交换和公共指数端面接入 G4-4，得到闭合的 [Critical II](FivePointEnergy/Tasks/G4/Task_G4_9.lean)。 |
| G6-6 至 G6-9 | 每势 A、B− 两块。 | 先按[整盒判据](执行说明/G6.md#普通母根的整盒解析证明)覆盖每势 593/656 盒，B+ 整块直接引用 `Regional.ordinaryUpper`，再按[五势阈值](执行说明/G6.md#五个势的首坐标截断)先截去已证的首坐标高侧，共享同一母树的几何和区域排除。G6-7 单独保留负线性项及定向误差；G6-9 专用 C3 只用于该势排除的竞争区。不同势的严格能量比较各自核验。 |
| G6-N | 普通根 A、B− 两块。B+ 整块由半球定理覆盖。 | 扩展根已由三次函数切线下界覆盖。普通根中达到同一阈值的闭子盒直接用解析定理，其余按原检查器重放。 [推导与汇总](执行说明/G6.md#g6-n-扩展域两母根上的三次势严格比较) |
| G6-10 | 整势已完成。 | 两个高度和控制四类符号区域，原双负根的 58 个二维闭矩形共用一次。直接引用 `Task_G6_10.proof`。[数学推导和证书](执行说明/G6.md#竞争区的计算盒) |

G1-N 仅余依赖接入。G2-N 已交付整盒严格比较，G2-2 的中心 Hessian 和四份正定证书已合并。G3 原数值任务已由解析证明承接。已合并的闭域和通用算术定理作为依赖办理。 [认领大块及 Lean 交付](TASKS.md#剩余大型数值任务的认领大块)

## 1. Lean 模块、定义与闭项计算

1. **将检查函数写成纯数据上的 `Bool`。** 运算模块用 `Nat`、`Int`、必要的 `Rat`、列表以及小型定长表表示数据。实数目标、逼近误差和覆盖证明放入调用这些函数的正确性模块。单个数值块只导入运算与本块数据，在独立声明中证明 `check … = true`。证明模块将此声明代入正确性定理。汇总只调用已经证明的数学定理。现有 G6 的 `Checker`、`LeafSound`、`Coverage` 和 `Samples` 演示四者的接口；新增的生产分片可把数值判定放在几何导入之前。
2. **让反复运行的内核路径保持可归约。** 在启用 `module` 的文件中，对下游必须展开的定义使用 `@[expose] public def`，并让其算术依赖的必要定义同样可访问。只需提供已证结果的数据和辅助定义可留在原模块。闭项检查用普通的列表结构递归，或以剩余指令数作结构递归。以 `by decide +kernel` 核验具体的上述布尔等式。递归经过等式传输或良基递归而无法靠定义等式归约时，可用 Lean 4.36 的 `decide_cbv` 在有限子项上按定义方程生成证明，或把热循环改成结构递归。每种求值路径都用实际闭项观察开销。原生计算用于生成候选和诊断，最终证书使用内核核验。[Lean 4.36 模块](https://lean-lang.org/doc/reference/4.36.0/Source-Files-and-Modules/) · [Lean 4.36 的求值策略](https://lean-lang.org/doc/reference/4.36.0/Tactic-Proofs/Tactic-Reference/#decide)
3. **在证明中引用中间结果。** 公式相等、盒分裂覆盖和有向舍入的正确性分别证明一次。实例证明引用命名定理，避免让 `simp [check, …]` 把整个证书或生成的多项式展开到证明状态。对多行数值结果，复用检查器，按导数阶数、实际多项式或子树打包闭合判定。小算式直接 `norm_num` 或 `ring`；数万项恒等式用稀疏系数的反射或有证的分步乘加。
4. **保持逻辑表示简单。** 盒坐标、四位指令与整数区间的算术使用内核能求值的自然数和整数运算。数组适合叶内固定规模的小表。若跨众多节点的大表需要反复更新，按原有数学循环分片，检查真实内核耗时后再选择列表、稠密索引或连续数组。编译器的原地更新与机器字性能属于运行时，证书的性能以 Lean 内核重放为准。[Lean4body 定点表示](https://www.mefyi.com/papers/lean4body-formal-verification/lean4body-formal-verification.pdf)

下面的例子演示 G6-3 的 $G_4$ 整数余量比较，以及 G6-4 从前序数据字取出一个四位指令。`g4Margin_sound` 交付整数命题。外部调用者用下端约束、误差上端约束和 G5 的引理推出实数能量结论。

```lean
import Lean

def gridCeil (scale n d : Nat) : Nat :=
  (scale * n + d - 1) / d

def g4Margin (p lower errorUpper : Nat) : Bool :=
  let scale := 2 ^ p
  decide (99 * scale + errorUpper + gridCeil scale 1 (2 ^ 50) ≤ lower)

theorem g4Margin_sound {p lower errorUpper : Nat}
    (h : g4Margin p lower errorUpper = true) :
    99 * 2 ^ p + errorUpper + gridCeil (2 ^ p) 1 (2 ^ 50) ≤ lower :=
  of_decide_eq_true h

theorem g4MarginExample : g4Margin 64 (100 * 2 ^ 64) (2 ^ 63) = true := by
  decide +kernel

def popCode (word : Nat) : Nat × Nat := (word % 16, word / 16)

example : popCode 0xBA = (10, 11) := by decide +kernel

#print axioms g4MarginExample
```

在开放参数的正确性证明里，把点对表和阈值作为参数交给比较函数。先证明比较函数的蕴含式，再调用生成表的正确性定理。这让证明分析比较结果时保留运算函数的抽象边界，实际数值只在封闭判定时展开。Lean4body 的分支检查采用这一结构。 [Lean4body 论文](https://www.mefyi.com/papers/lean4body-formal-verification/lean4body-formal-verification.pdf)

## 2. G6-3 定点能量叶

### 坐标和区间

- 每个分量的坐标写成 $a/2^d$，其中 $a$ 允许为负。若线段端点为 $a/2^d,b/2^d$，分裂后在深度 $d+1$ 用分子 $2a,a+b,2b$ 表示两个闭子段。正方形的两个坐标按同一规则处理。区域叶直接用精确整数比较。分量间统一尺度时计算一次并复用整数分子。分裂深度决定坐标尺度，作者程序的 $2^{-30}$ 网格用于核对其导出数据。
- 设 $B=2^p$。区间只存两个端点整数 $\ell,u$，实数解释为 $[\ell/B,u/B]$。在 $0\le x$、$`0\le y`$ 下，乘法端点为 $\lfloor \ell_x\ell_y/B\rfloor,\ \lceil u_xu_y/B\rceil$。当 $\ell_y>0$ 时，商的端点为 $\lfloor B\ell_x/u_y\rfloor,\ \lceil Bu_x/\ell_y\rceil$。对精确比值 $n/d$，$`n\ge0,d>0`$ 时，向上取整可用整数除法计算 $\lfloor (Bn+d-1)/d\rfloor$。有符号输入用 `Int` 的有向舍入定理。点积和行列式先用 `Int` 求值，平方后再进入非负算术。`Nat.sub` 用在已知被减数至少等于减数的位置。
- 为现有定点检查器评估新算术实现时，对照 FloatLib `BinaryGrid` 的 `divBounds_shiftLeft_bounds`、`containsReal_mul`、`containsReal_div?`、`containsReal_pow`。前一个定理接原始整数分子与正分母，适合逆投影底数及弦长平方直接进入网格。若实现项目内的简化定点函数，证明同样的实数包含结论。精确有理样本继续用于定位候选与舍入的差异。[FloatLib 移位除法和区间运算](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/FloatLib/Numerics/Enclosure/Interval/BinaryGridProof.lean#L200-L227)

### 叶内循环

1. 从 `Block` 一次生成四个有限分量的顶点、直径平方及 $\delta$。设两个平面点为 $(a,b)/S$ 与 $(c,d)/S$，令 $D=(S^2+a^2+b^2)(S^2+c^2+d^2)$。能量底数直接用 $4((S^2+ac+bd)^2+(ad-bc)^2)/D$，弦长平方用 $4S^2((a-c)^2+(b-d)^2)/D$。北极的弦长平方用 $4S^2/(S^2+a^2+b^2)$，底数用 $4(a^2+b^2)/(S^2+a^2+b^2)$。先证明有理式对应工程弦长公式，再向外舍入。
2. 用固定点对顺序填至多 $86$ 个端点对项。每个分量对在生成表项时收集其底数上界的最大值。能量部分查表。误差部分复用最大值、$`d_\bullet^2`$ 和 $\delta$，按 G6-3 的 $T_{ij}$ 公式计算两个方向。北极作为第一个分量时的误差为零，有限点到北极的项保留。混合势的各项共享同一底数的中间幂，例如 $u^2,u^4,u^5,u^{10}$。误差底数与顶点底数分别计算。[G6-3 误差公式](执行说明/G6.md#g6-3-定点能量叶与实数下界)
3. 对该盒先计算一次误差及基准的上界整数。随后遍历 $2\cdot4^3=128$ 个顶点组合，检查十项查表和。用累加器与短路检查，遇到一个未通过的组合即可返回失败。表的下标来自固定的顶点组合顺序，正确性证明核对查表项与实际能量项的对应。 现行 G6-3 已实现点对表。改进顶点求和时先用六项部分和的等价重组，保持逐组合的整数比较。逐行最小值留作候选。只有实测定位到顶点循环时，才用少量已有能量叶评估这一快捷判定。日常分片采用登记的检查器，每份证书按普通验收重放。 [计算开销定位](执行说明/G6.md#g6-各势的执行策略)
4. 对含负系数的 $G_5^\flat$ 同时保存所需的上下端。比较写成

   ```math
     L_5+180B\ge 25U_1+U_{\mathrm{err}}+\left\lceil B/2^{50}\right\rceil.
   ```

   两侧都用非负整数。$`L_5`$ 是 $G_5$ 的下界，$`U_1`$ 是 $G_1$ 的上界。误差使用相应的有向式，$`k=1`$ 有独立的仿射项。G5-3 的实数下界和舍入定理只在最后接入一次。[Schwartz v4 §§8、10](https://arxiv.org/html/2301.05090v4#S8)

生产的 `referenceLeafCheck` 使用 $2^{-64}$ 比较网格。若精确比较通过而固定网格的比较失败，先核对误差包围和对应的严格余量，再由生成器细分。提高工作精度或按叶选择精度属于共用检查器的优化，先证明所选实现仍满足 `EnergyLeafArithmetic`，再用同一批真实闭盒测量。认领者按当前登记的检查器交付分片。实际重放开销由整数位数、能量叶数量和各叶余量决定。

## 3. G6-4 重放与分片

- **一次遍历。** 现有 `checkPackedWith` 在同一循环内推进盒栈并解码，依剩余指令数作结构递归。证明 `PackedReplaySound` 时，对待处理栈与已通过叶的覆盖关系作归纳。指令语义与输入格式见 G6-4。 [前序解码实现](FivePointEnergy/G6/PackedReplay.lean) · [G6-4](执行说明/G6.md#g6-4-前序证书重放与闭子树汇合) · [Lean4body 的搜索重放](https://github.com/tejasvi/lean4body/blob/58ac0fbf4d664fb80abaedf66d0c68c2cf6644cc/C4/C4Check/Search.lean)
- **分片模块。** 数值模块导出形如 `public theorem checked : checkPacked leaf.check p b n words = true` 的核验结果，证明模块将它接到 `StrictOnBlock p b`，并提供母树路径的解码等式。跨模块出现在类型里的数据定义按需公开。同一分片模块直接应用正确性定理时，`data` 和 `checked` 可为私有。各势的覆盖模块引用已证明的根盒比较。修改一片时复用其他已编译声明。若单个闭项峰值过高，沿内部真实子节点分开核验，再在原认领根盒汇合。同一认领叶盒内的相邻小子树可以共用一个核验模块，各认领叶盒分别导出登记声明。并行调度按单进程峰值内存估算，分别记录区域叶和能量叶的成本。[Lean4body 的证书装配](https://github.com/tejasvi/lean4body-uniqueness#regenerating-the-certificates)
- **处理重算与内核缓存。** 若载入开销高，先缩小重放模块的导入范围。若峰值集中在内核判定，先缩小闭项规模、整数位宽和重复展开。同一文件内的重声明同时展开时，可用 `set_option Elab.async false`，独立文件继续分批并行。对仍然昂贵的单个检查，将共享子算式证明成命名等式，再在各调用处引用。PlasmaLean 通过减少特定大整数中间项和用平衡分解重新安排计算降低内存。本工程按实际声明的开销选择实现。[Lean4body 分片重放](https://www.mefyi.com/papers/lean4body-formal-verification/lean4body-formal-verification.pdf) · [PlasmaLean 内核检查](https://siddhartha-gadgil.github.io/PlasmaLean/verified-numerics.html)

### G6 固定分区上的圆盘裁剪、矩估计与加权 Gram 判定

认领时先运行任务表的 `retained` 命令，在原 Issue 登记目标势、母根和路径。在 `FivePointEnergy/Tasks/G6/Batches/` 查找同一路径已经交付的其他势。源证书提供分裂坐标和子盒顺序。目标势使用自己的轴坐标截断定理、目标区域及三角双锥能量，沿源树从根向下检查。祖先闭盒一旦满足目标势的严格比较，就以这一项取代其全部后代。其余分支沿原分区继续。认领单位仍是目标势的完整根盒。 [认领清单](TASKS.md#大型数值任务认领) · [固定分区读取器](scripts/g6/source_tree.py)

**圆盘裁剪。** 对目标域中的三个非轴点，令 $R$ 为轴坐标上界与 $3/2$ 的较小值。归一化条件给出 $x^2+y^2\le R^2$。已知纵坐标区间上 $y^2$ 的下界，就用它缩小横坐标范围，再以横坐标平方下界缩小纵坐标范围。每个点的半径下界也能提高轴坐标的下界。实现先按坐标顺序裁剪矩形，再将平方根向外舍入到分母为 256 的网格。用 `DiskClip.strictOnBlock` 把裁剪后通过的点对比较或矩估计传回原闭盒，包含公共面。平坦五次的生成器使用 `--disk-clip`，矩证书生成器使用 `--clip-disk`。 [几何证明](FivePointEnergy/Tasks/G6/DiskClip.lean) · [有理端点计算](scripts/g6/disk_clip.py) · [点对重放](FivePointEnergy/Tasks/G6/PairBatches/DiskReplay.lean) · [矩估计重放](FivePointEnergy/Tasks/G6/PairBatches/DiskMomentReplay.lean)

下表采用五棵已提交的平坦五次树，固定母根 `root0`、轴坐标上界 $3/2$、原分裂方向和原叶。两列裁剪均从内部节点开始，用同一组点对区间和一阶矩严格比较，遇到原叶即沿用原证书。叶数衡量该样本需要保留的终端比较数。圆盘条件在矩形裁剪之上共省去 830 叶，约 39.5%。 [第一批源树](FivePointEnergy/Tasks/G6/Batches/g5Flat_root0_1012023.json) · [第二批](FivePointEnergy/Tasks/G6/Batches/g5Flat_root0_1012032.json) · [第三批](FivePointEnergy/Tasks/G6/Batches/g5Flat_root0_1102030.json) · [第四批](FivePointEnergy/Tasks/G6/Batches/g5Flat_root0_1032032.json)

| 平坦五次根路径 | 源树叶数 | 矩形裁剪后 | 圆盘裁剪后 |
| --- | ---: | ---: | ---: |
| `1012023` | 135 | 135 | 84 |
| `1032020` | 462 | 342 | 272 |
| `1013130` | 615 | 510 | 207 |
| `1102030` | 502 | 382 | 256 |
| `1033132` | 762 | 731 | 451 |
| 合计 | 2476 | 2100 | 1270 |

平坦五次势 `1013130` 做了整根 Lean 重放对照。原 615 叶用时 157.79 秒，圆盘裁剪后的 207 叶用时 69.93 秒。对应的进程树 CPU 时间为 149.16 秒和 67.33 秒，单进程峰值工作集为 1557.4 MiB 和 1520.4 MiB。两次均使用 Lean 4.36、同一根盒、已构建的依赖和单线程设置，计时含模块加载。以下命令读取原证书，核对登记的 615 叶，只沿原分裂检查祖先闭盒，输出 207 叶。生成完整 Lean 根盒证明时，在命令末尾加上 `--lean-out` 和输出文件名。

```text
python scripts/g6/disk_clip.py g5Flat 1013130 FivePointEnergy/Tasks/G6/Batches/g5Flat_root0_1012032/Root1013130.lean --leaves 615
```

**四次、六次势的困难分支。** 圆盘裁剪和一、二阶矩比较之后，优先在仍有多层分裂的四次势祖先盒试用 `WeightedGram.sound`，其次是六次势。给五个球面单位向量分别赋有理权重。其加权和的模平方非负，由此得到十个点对之间的共同约束。对每一对的能量多项式取支撑切线，用点对区间包住剩余线性项，再将十项相加。Python 用 NumPy 和 SciPy 搜索五个候选权数，舍入到分母 16 的网格后做精确有理比较。Lean 从权数计算各对的切点并核验严格余量，证书只需五个权数。 [加权不等式和检查器](FivePointEnergy/Tasks/G6/WeightedGram.lean) · [候选搜索](scripts/g6/weighted_gram.py)

四棵既有树在圆盘裁剪和一、二阶矩估计后留下 405 叶，此时加权判定又省去 25 叶。四次势 `1103123` 从 203 降至 185，六次势同路径从 135 降至 128。六次势 `1102030`、`1103130` 分别保持 30、37 叶。三次势 `1032032`、`1033123`、`1033132` 另行试算，分别保持 91、76、133 叶。这三条路径直接采用圆盘及矩估计即可。 [四次源树](FivePointEnergy/Tasks/G6/Batches/g4_root0_1102030) · [六次源树](FivePointEnergy/Tasks/G6/Batches/g6_root0_1102030) · [三次源树](FivePointEnergy/Tasks/G6/Batches/g3_root0_1032032)

以下两条命令使用 #187 的同一棵四次树。第一条只在原分区试用加权判定，原有的 924 叶降至 354 叶。第二条直接定位其中的一个 28 叶子树，打印能覆盖该闭盒的五权 Lean 调用。这里的轴上界取自源证书。复用其他源树时，须按其实际截断值填写。最后两行构建所用模块，随后核验同一闭子树的 Lean 证明和传递公理。两轮交替顺序的独立进程重放中，原 28 叶分别耗时 67.36 秒和 31.94 秒，单次加权判定分别耗时 33.22 秒和 25.01 秒，均含模块加载时间。整批性能按认领范围的实际重放记录。 [原 PR](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/187) · [单盒验收](scripts/g6/CheckWeightedGram.lean)

```text
python scripts/g6/weighted_gram.py g4 1103123 --axis-cap 13/8 --tree FivePointEnergy/Tasks/G6/Batches/g4_root0_1102030/Root1103123.lean
python scripts/g6/weighted_gram.py g4 1103123 --axis-cap 13/8 --child 1:3 3:0 1:3 3:0 3:0 3:1 2:0 3:3 2:1 0:0 1:3
lake build +FivePointEnergy.Tasks.G6.WeightedGram +FivePointEnergy.Tasks.G6.PairBatches.QuarticBelow +Verification.AxiomAudit
lake env lean scripts/g6/CheckWeightedGram.lean
```

**跨势复用。** 以下四条 B− 路径均以三次势为目标。四次树 `1012030` 的 1686 叶经矩形裁剪和目标势矩估计缩为 729 叶，沿用全部分裂方向。其余三棵树先裁到圆盘再作矩估计，各只在一个旧终端沿轴坐标二分一次，原有 1874 叶合计缩为 671 叶。每个输出批次重放三次势本身，路径解码、根盒的严格比较和公理检查均按现行单批验收。 [单根三次证明](FivePointEnergy/Tasks/G6/Batches/g3_root0_1012030.lean) · [另三根的清单](FivePointEnergy/Tasks/G6/Batches/g3_root0_1013130.json)

| 三次势目标路径 | 分区来源 | 源叶数 | 三次势交付叶数 |
| --- | --- | ---: | ---: |
| `1012030` | 四次势 | 1686 | 729 |
| `1013130` | 平坦五次势 | 615 | 132 |
| `1022023` | 平坦五次势 | 593 | 247 |
| `1133032` | 四次势 | 666 | 292 |

下列复现命令从仓库根目录运行，源树格式按首坐标二分、其余分量四分解码。逐坐标二分的证书使用下文的对应生成器。`--scout` 只打印目标比较的终端数和新增二分数。对新认领的闭域，先保留此选项核对结果。确认通过后去掉该选项，生成该批 Lean 文件及带 `leaf_counts` 的清单。批量调用按路径升序逐一给出对应的 `--source-tree`。筛选停在未闭合的原叶时，保留该叶的位置，集中处理这一分支。 [生成器](scripts/g6/certificate_frame_moment_below.py)

```text
python scripts/g6/certificate_frame_moment_below.py --scout --clip-omega --source-tree FivePointEnergy/Tasks/G6/Batches/g4_root0_1012030/Data.lean g3 1012030
python scripts/g6/certificate_frame_moment_below.py --scout --clip-disk --bisect-one-leaf --source-tree FivePointEnergy/Tasks/G6/Batches/g5Flat_root0_1012032/Root1013130.lean --source-tree FivePointEnergy/Tasks/G6/Batches/g5Flat_root0_1012023/Root1022023.lean --source-tree FivePointEnergy/Tasks/G6/Batches/g4_root0_1133023/Root1133032.lean g3 1013130 1022023 1133032
```

B− 根盒 `1133023` 复用 #217 的平五次势分区，源树 835 叶，三次势用圆盘裁剪和一、二阶矩估计完成 **118 叶**的整根比较。所有分裂均来自源树。 [源证书 #217](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/217) · [三次势整根结果](FivePointEnergy/Tasks/G6/Batches/g3_root0_1133023.lean)

**逐坐标二分的源树。** 从同一根路径选择由 `BinaryMomentReplay` 或 `FlatBinaryReplay` 重放的完整根文件。用下列命令以三次势为目标，沿原树向下调用解析排除、一次矩和二次矩检查。源树原有 376 叶，目标势以 92 叶闭合，其中仅一个原叶需要新增一次二分。目标势使用自己的轴截断和能量比较，生成后的结论仍按对应任务的 `BatchComparison` 验收。 [源证书 #224](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/224) · [逐坐标生成器](scripts/g6/certificate_binary_moment_below.py)

```sh
python -B scripts/g6/certificate_binary_moment_below.py --scout --bisect-one-leaf --source-tree FivePointEnergy/Tasks/G6/Batches/g5Flat_root0_1103031/Root1103031.lean g3 1103031
```

生成器仅在所有原分支均已闭合时写出 Lean 文件和 `leaf_counts`。交付时重放目标势的证书，并按登记的叶数核对批次。查重时以势和根路径的组合为准，已认领的目标路径交由原认领者复用。

同一批三个三次势根盒的生成记录中，#231 的坐标二分用 739 叶，常规裁剪四分用 1113 叶，圆盘裁剪四分用 1115 叶。提交人采用坐标二分，包含 `1103020` 的 81 叶和 `1103031` 的 68 叶。复用分区适合快速拿到可验收的候选，已有较短的完整证书时沿用较短版本。 [同域比较和实际交付 #231](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/231)

**原叶的少量补算。** 同路径候选先沿源树尝试闭合整个祖先盒。四分树可用 `--clip-disk --patch-local --source-tree` 把余量评估限制在至多 15 个原叶，每叶最多新增三层分裂。参数 `--scout` 只报告精确筛选结果。下例对应两份已验收的三次势交付。 [64 份逐根记录](docs/G6跨势证书逐根筛查.md)

```sh
python -B scripts/g6/certificate_frame_moment_below.py --clip-disk --patch-local --source-tree FivePointEnergy/Tasks/G6/Batches/g4_root0_1022020/Root1023023.lean --source-tree FivePointEnergy/Tasks/G6/Batches/g4_root0_1022020/Root1023032.lean --scout g3 1023023 1023032
```

**四次势的四棱锥分组下界。** 将四个有限点按两对对顶点分组。四条相邻边共用一条能量切线，两组北极边各用一条切线。分别包围两组对顶点的投影和及高度和，保留两组高度和的乘积，再取双线性式在有理矩形四角的最小值。 `SquarePyramidBound.sound` 将严格有理余量传回原闭盒，适合在已有点对与矩估计仍无法结束的四次势子树尝试。 [分组定理](FivePointEnergy/Tasks/G6/SquarePyramidBound.lean) · [首个交付 #230](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/230)

同分区精确筛选显示，#223 的 `1013131` 在圆盘裁剪与矩估计后保留 1096 叶，再尝试分组判据为 1028 叶，把分组判据也施加到圆盘裁剪盒后保留 995 叶。#215 的旧树则只从 4141 叶降至 4138 叶。上述数值记录的是固定分区的候选比较，正式证书仍按闭域重放。 #230 的实际交付为 1139 叶，其中 177 叶使用四棱锥分组。四次势的待交根盒在整根直接筛选中均未通过这一判据。 [#223 源树](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/223) · [#215 源树](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/215)

## 4. G4 与 G1 实幂、对数和顶点复用

- G4-4 与 G4-9 在二维空间树上复用三个固定指数处的顶点值。固定实际指数后，空间余项把四个顶点的严格下界提升至整个闭叶。各片引用四分树的覆盖定理。G4-5 在二维导数界中用符号与单调性包围各类底数，G4-10 单独提交临界右端点的精确比较。
- 在候选生成器中给约分后的有理底数 $q$ 和指数 $n/d$ 分配稳定索引。Lean 对所用键核证对应的区间，顶点处按精确坐标及索引调用。三角双锥能量只随 $s$ 变，轴对称构型中只随一个空间坐标变的项分别使用 $(s,x)$ 与 $(s,y)$。G1-2 和 G1-7 对底数 $2,3,4$ 的公用因子同样一次核证。需要跨分片重复使用的端点界可单独导出；其余按块核证，避免汇总文件载入全域的顶点表。[Schwartz v4 §§4、7](https://arxiv.org/html/2301.05090v4#S7)
- C-2 的 `rpowPointCheck` 把有理界提升到指数分母次幂。分母 $d$ 大时，中间整数位数随 $d$ 放大，即使乘法链用平方折半。先约分 $n/d$，复用重复键。若位数成为瓶颈，使用 FloatLib `rpowBounds?`、`containsReal_rpowBounds?` 的正底数区间路线，或把 $q^s$ 接成 $\exp(s\log q)$ 再以受证的对数与指数区间核证。引入外部区间实现需要核对其工具链兼容性、正确性定理及交付声明的公理。最终比较用有理或二进网格界，与解析的 Taylor 余项或导数公式相接。[FloatLib 实幂区间定理](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/FloatLib/Numerics/Enclosure/Interval/PowersProof.lean#L25-L48) · [LeanCert 核验模式](https://docs.leancert.io/architecture/verification-status/)

可用下面这个已有 C-2 检查作为调用模板。G4-5 用相同的正确性定理把所需的有理上界传入导数式。

```lean
import FivePointEnergy.Shared.PowerLogBounds

open FivePointEnergy

example : logCheck 2 6 (69314 / 100000) (69315 / 100000) = true := by
  decide +kernel
```

### G4-4 上段证书的对称覆盖与共享幂表

本节记录早期上段证书及历史测量。当前证书在各片使用整段指数的双割线估计。 [现行证明](执行说明/G4.md#g4-4-中段的双割线估计)

用坐标交换复用整个闭子域。上段的右下盒已有严格比较，`axisEnergy_symm` 将它传给左上盒。Lean 核对交换前后的闭盒成员关系，再由四分覆盖合回原根盒。对称区域共用这条数学证明，公共分割面照常由闭盒覆盖。G4-9 先核对交换作用下目标域的像，再选能作同样传递的区域。 [上段汇总证明](https://github.com/Phat-137/Schwartz-5PointEnergy/blob/7161c77f6ae378bcd45a1de6a940758c4505f920/FivePointEnergy/Tasks/G4/Task_G4_4/UpperExponent.lean)

在全部直接认证的批次中，按约分后的有理底数和指数登记每条包围。`PowerRow.check` 对每条包围执行一次 C-2，`SharedPowers.checked` 将核验结果传给各个闭盒批次。批次用下标取已核验的包围，并核对下标有效、所取底数和指数与顶点公式完全一致，再检查顶点下界和各叶余项。G1 的共享实幂表也适用这一做法。上段用 64 行一块的两级数组查表，按三个模块重放幂表，顶点与树按闭子域组织。每块先把 `Array.all` 改写成 `List.all`，再用 `decide +kernel` 核验闭项。 [共享幂表](https://github.com/Phat-137/Schwartz-5PointEnergy/blob/7161c77f6ae378bcd45a1de6a940758c4505f920/FivePointEnergy/Tasks/G4/Task_G4_4/UpperExponent/PowerTable.lean) · [批次检查器](https://github.com/Phat-137/Schwartz-5PointEnergy/blob/7161c77f6ae378bcd45a1de6a940758c4505f920/FivePointEnergy/Tasks/G4/Task_G4_4/UpperExponent/Checker.lean) · [生成器](https://github.com/Phat-137/Schwartz-5PointEnergy/blob/7161c77f6ae378bcd45a1de6a940758c4505f920/scripts/g4/certificate_g4_4_upper.py)

以下是原版 #89 和精简版在同一台 Windows 主机、Lean 4.36.0、`LEAN_NUM_THREADS=2` 下各一次的对照。两份检出共用已下载的依赖和相同的公共构建缓存，从未构建的上段证书开始执行 `python -B scripts/verify_task.py G4-4 --slice UpperExponent`。墙钟时间含源码构建、证书重放和类型及公理验收。每 0.3 秒采样内存，分别记录最大单个 Lean 进程的工作集和核验进程树同期工作集之和。源码统计包含上段入口和其目录中的 Lean 模块，按 UTF-8 和 LF 的实际字节计。

| 项目 | 原版 | 精简版 |
| --- | ---: | ---: |
| 直接重放的闭叶 | 3249 | 2376 |
| 实幂包围条目 | 14418 | 3493 |
| Lean 源码行数 | 28394 | 14159 |
| Lean 源码字节数 | 1978964 | 985843 |
| 单片验收墙钟时间 | 701.74 秒 | 335.38 秒 |
| 单个 Lean 进程峰值工作集 | 7358.9 MiB | 4242.7 MiB |
| 核验进程树峰值工作集之和 | 12887.0 MiB | 8029.2 MiB |

两版均通过同一 `UpperExponent` 类型和传递公理验收，覆盖完整的 [59/4, 15] 与宽方形的乘积区域，上段结论以 `BoxResults` 为前提。精简版由右下盒的结论覆盖左上盒原有的 873 个闭叶，保留其余 2376 个闭叶的分割树和顶点下界。 [原版 #89](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/89)

## 5. G2 稀疏导数与矩阵证书

**G2-2、G2-3。** 中心值用 $(u,v)\in\mathbb Q^2$ 表示 $u+v\sqrt3$，只在中间数值计算中做两分量加乘与有理比较。通过点对公式固定求导顺序，七坐标三至六阶导数中，涉及三个或更多标号的混合偏导逐点对为零。将每势 $`1\,680`$ 个指标筛至至多 $667$ 个，再按点对和势复用。正定性检查优先用对称的 $7\times7$ 数据和小矩阵证书。用合同变换时，检查 $S^{\mathsf T}(H-39I)S$ 正定，并核证 $S$ 可逆；坐标缩放也作用于 $39I$ 项。

**G2-4、G2-6。** 用键 $(u,v,\alpha_1,\alpha_2,\alpha_3,\alpha_4)$ 记录分母幂和单项式指数，系数用 `Int`。设 $D=1+a^2+b^2$、$`E=1+c^2+d^2`$。对 $a$ 求导时，一个键最多生成两项：

| 生成条件 | 新指数或分母幂 | 系数 |
| --- | --- | --- |
| $\alpha_1>0$ | $\alpha_1\mapsto\alpha_1-1$ | $C\alpha_1$ |
| $u>0$ | $\alpha_1\mapsto\alpha_1+1,\ u\mapsto u+1$ | $-2uC$ |

对 $b,c,d$ 用对应的坐标与分母组。每阶先按完整键合并并删除零系数，再求绝对值。把输入键按字典序排序后，每条生成分支过滤零项并对剩余键做同一常量平移，两个输出序列仍有序。用两个游标读取同一输入，线性归并相等的新键，可以省去每阶重排和逐项树映射。正确性证明用归并保持求值之和。保留各自的分母幂，使式 (59) 仍逐项应用。证明一步递推等于对实际有理函数求偏导，再用规范的多重指标顺序组合到七阶。按总阶数直接枚举 $120$ 个终点，深度优先共享导数前缀；完成一枝便释放该枝的表。取

```math
m(\alpha)=\min(\alpha_1,\alpha_2)+\min(\alpha_3,\alpha_4),\qquad
L\ge \max_\alpha m(\alpha).
```

求界时用整数累加 $\sum_\alpha |C_\alpha|2^{L-m(\alpha)}$，最后才乘入 Taylor 缩放并交叉相乘。北极项优先对 $[4(a^2+b^2)]^k/D^k$ 直接做二维递推，每个基势另核证 $8$ 个七阶指标。一次求导后总能量至多保留四个点对项，用两类点对界的最大值以及混合势的绝对系数接回 $M_7$。[Schwartz v4 §5.5，式 (58)–(66)](https://arxiv.org/html/2301.05090v4#S5.SS5)

## 6. G3 解析证明及其适用条件

- **G3-3 与 G3-4。** 用两条逆平方弦长的公共比较，将 $s=2$ 的差乘以已证为正的分母。G3-3 用二次型系数界与判别式，G3-4 按偏移符号归约边界与混合项。对称化后两条目标弦等长，故用中点凸性推广到 $s\ge2$。 [水平证明](FivePointEnergy/Tasks/G3/Task_G3_3.lean) · [竖直非负偏移证明](FivePointEnergy/Tasks/G3/Task_G3_4.lean)
- **G3-6。** 用真实水平像区域给出的偏移与半长约束，把原来辅助四维盒中的高次比较改为二阶界与六次方展开。闭区间划分仅用于辅助二次型估计，最后由实幂凸性推广到 $s\ge12$。原文 B43 的 102,218 项分子、系数压缩和高阶导数保留为文献路线。现行交付验证几何域上的交叉弦比较，G3-5 已使用两组交叉弦结论。 [竖直非正偏移证明](FivePointEnergy/Tasks/G3/Task_G3_6.lean) · [论文 §§6.5–6.6](https://arxiv.org/html/2301.05090v4#S6.SS6) · [G3-5](FivePointEnergy/Tasks/G3/Task_G3_5.lean)
- **C-1 的使用。** G1-7 和 G4-7 等仍有多项式证书时，先保留因式和正分母，按有序稀疏整数系数合并指数，使用现有 `checkNonneg` 或 `checkPos`。先核对比较需要的弱或严格符号。若重复扫描截断点确实主导耗时，再对实际出现的指数轴做前缀累积，证明累积与 C-1 的前缀和一致。证书保存实际用到的小支撑或闭子区间。 [C-1 任务卡](任务发布/C-1.md) · [论文 §2.6](https://arxiv.org/html/2301.05090v4#S2.SS6)

### 已实施的数值实践

项目采用候选生成与内核重放分离。Lean4body 的四体证明使用自然数定点区间和紧凑搜索证书，可对照其分支检查与分块思路。FloatLib 的带证明包含关系适合比较大分母实幂与定点区间的表示，LeanCert 的精确有理与 Bernstein 证书适合评估低维多项式。采用新的计算后端前，先在锁定的 Lean 4.36 工具链下测量同一闭项，核对实数命题、端点及传递公理。项目的现有 C-1、C-2 和 G6 检查器就是认领者的起点。 [Lean4body 论文](https://www.mefyi.com/papers/lean4body-formal-verification/lean4body-formal-verification.pdf) · [FloatLib 区间定理](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/FloatLib/Numerics/Enclosure/Interval/PowersProof.lean) · [LeanCert Bernstein 证书](https://docs.leancert.io/direct/bounds/) · [Lean 验收说明](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

## 7. 开销定位与构建

### 分片的内存与重放

按任务表选择可独立验收的范围。先按已有数学归约确定剩余工作，再用证书节点、能量叶或系数数目以及实际重放时间和内存安排批次。使用同一判定规则的轻量闭盒须按任务表合并交付。较重闭项在原认领范围内按真实子树、连续区段或导数前缀分批，最后用覆盖拼接各批结论。 [大型数值任务认领](TASKS.md#大型数值任务认领)

证书数据、闭项核验与数学汇总按实际导入需要组织。重放时单独构建当前分片，汇总引用已构建的分片定理。跨片复用相同的有理实幂键、稀疏中间式或通用检查器正确性定理。峰值内存吃紧时优先降低同时运行的重任务数，复用已通过的构建成果，再定位耗时声明。 [分片验收](CONTRIBUTING.md#数值证书)

在认领者正在开发的模块上运行 Lean。依赖已构建时直接使用 `lake env lean`，提交时以实际模块名构建。下面的 `File.lean` 和 `Module.Name` 替换为当前目标。

```sh
lake env lean --profile File.lean
lake env lean -D 'trace.profiler=true' -D 'trace.profiler.output=lean-profile.json' File.lean
lake build +Module.Name:olean
```

已有 `.olean` 时，用 `lake env leanchecker -v Module.Name` 单独核查该模块的内核重放，可以与重新 elaboration 的开销分开观察。

Linux 可用 `/usr/bin/time -v` 记录单进程峰值 RSS，Windows 可记录 Lean 进程峰值工作集。`lean -j 1` 指单个 Lean 进程的线程设置；并行构建的总内存还取决于同时运行的 Lean 进程数。使用 `--profile` 查看加载、展开、证明检查分别用时，再按下表修改相应部分。只有闭项确实触发递归或心跳上限时，才将资源选项局部放在该声明前。性能记录跟随适用的实现任务。多台电脑重复构建时，按相同工具链、依赖锁文件和源文件版本复用各模块的构建产物。`lake --no-build build` 可检查给定模块是否已就绪；正式定理的核验仍由项目验收流程完成。[Lean 的性能分析工具](https://lean-lang.org/talks/lmu2024.pdf#page=6) · [PlasmaLean 构建产物复用](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/workstation/oleans.py#L113-L172)

| 观测到的开销 | 优先修改 |
| --- | --- |
| 大量时间在导入与 elaboration | 数值模块仅导入必要的算术与数据；把全局实数接口移到证明模块；用整数编码代替深层构造项 |
| 内核重复求值或出现大位数中间量 | 共享盒内点对、约分后的指数或稀疏递推前缀；避免在热路径反复约分；将重闭项拆成能复用的有名检查 |
| 单个分片峰值过高 | 沿真实闭子节点重分片，交付新的根路径与分片定理；汇总引用这些定理 |
| 数值判定失败 | 用精确有理参考值判明舍入、区域或候选哪一环节失败，分别调整精度、修正集合条件或继续细分 |
| 小多项式快，大多项式在 C-1 上过慢 | 先提取已证的正因子、消去实际为零的项并保留小支撑。确认为前缀和扫描瓶颈时，再使用有等价性证明的按轴累积 |

### PR 与发布的重放范围

GitHub PR 先构建默认目标，再按改动选择交付和证书模块。每个作业的总时限为 30 分钟。 [当前 PR 工作流](.github/workflows/lean.yml) · [Lake 配置](lakefile.toml)

| 阶段 | 重放范围 |
| --- | --- |
| 普通 PR | 默认构建覆盖公共数学、题面、检查器和小型回归。任务证明和生产证书放在非默认库 `FivePointEnergyTasks`，使用 `lake build +模块名` 按需构建。 |
| 数值分片 PR | 一并提交证书数据和 Lean 定理。登记的具名范围及 G6 固定叶盒按交付文件及其子目录中 Lean 模块的改动自动选择 `--slice` 验收，在同一次构建中核对所选声明的完整类型和传递公理。G6 的重复性结果使用 `Batches/` 下的清单与共用 Lean 定理；独立重计算使用 `Leaves/` 下的单片接口。同一叶盒内部可沿真实二分或四分子盒分批证明重放，再汇合为根盒结论。 |
| 整势汇总与发布 | 整势汇总 PR 修改该势登记的整项交付文件，CI 核对全域定理的类型和公理。Lake 只在本次汇总所导入的范围内构建依赖，并复用有效构建结果。独立发布验收仍沿用可信题面的正式验收入口。 |

**提交范围与运行预算。** 用同一输入和配置的已有记录估算整批开销。缺少记录时，核验有代表性的分片，记录实际耗时和峰值内存。对照现行作业的 30 分钟总时限，为依赖准备、模块加载和其他检查留出时间。完整闭域按登记的 Lean 定理验收。常规的同类轻量部分交付以 256 个终端核验单元为组批标准。G6 候选路径从任务表的 `retained` 命令取得。若已有同类重放记录显示资源开销接近作业上限，按实际覆盖范围划小批次，并在原 Issue 和 PR 中附运行记录。 用从证书源码构建的墙钟耗时和峰值内存估算新分片的开销，用缓存命中的结果估算增量构建。内存受限时减少重放并发。`G6 batch size` 从本次改动的清单识别完整闭域，仅对较小的轻量部分交付提示合批。证书重放由 `Lean build` 执行。 [G6 批次规则和例外格式](TASKS.md#g6-计算批次的认领与提交) · [分片验收](CONTRIBUTING.md#数值证书) · [已有测量与基准命令](G6分级基准.md#测量入口与报告)

