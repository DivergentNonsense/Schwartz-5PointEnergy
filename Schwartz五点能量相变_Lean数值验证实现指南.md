# Schwartz 五点能量相变的 Lean 数值验证实现指南

本工程固定 Lean 与 Mathlib 4.36.0。认领者按任务中的数学陈述实现计算。下表给出各任务的起始写法。优化后的计算通过现有正确性定理或一个等价性定理接回原命题。

| 任务 | 起始实现 | 主要开销 |
| --- | --- | --- |
| G6-3、G6-4 及各势分片 | `Nat`/`Int` 二进定点、盒内点对表、按完整闭子树重放 | 区间除法、重复投影和幂、内核缓存与分片导入 |
| G4-4、G4-9 | 三维闭盒遍历，实幂顶点证书与二阶余项分开 | 多个闭盒共享顶点，有理指数分母大 |
| G1-2、G1-7、G4-5、G4-8、G4-10 | C-2 实幂或对数，按精确底数与指数共用已证端点 | 相同底数反复乘方、窄区间重算 |
| G2-2、G2-3、G2-6 | 有理矩阵、成对表示的中心值及按分母幂分组的稀疏整数递推 | 大量零导数、重复求导、系数膨胀 |
| G3-3、G3-4、G3-6、G4-3、G4-7 及 G1 的多项式子证书 | C-1 小规模直接判定；B43 用稀疏系数、原文下界与分层前缀和 | 展开式构造、全支撑扫描、密集系数表 |
| G0、G5、Tumanov 的闭合特例 | 几何与分析证明使用原接口，有限恒等式按公分母核对 | 少量固定矩阵、系数、符号和边界常数 |

## 1. Lean 模块、定义与闭项计算

1. **将检查函数写成纯数据上的 `Bool`。** 运算模块用 `Nat`、`Int`、必要的 `Rat`、列表以及小型定长表表示数据。实数目标、逼近误差和覆盖证明放入调用这些函数的正确性模块。单个数值块只导入运算与本块数据，在独立声明中证明 `check … = true`。证明模块将此声明代入正确性定理。汇总只调用已经证明的数学定理。现有 G6 的 `Checker`、`LeafSound`、`Coverage` 和 `Samples` 演示四者的接口；新增的生产分片可把数值判定放在几何导入之前。
2. **让反复运行的内核路径保持可归约。** 在启用 `module` 的文件中，对下游必须展开的定义使用 `@[expose] public def`，并让其算术依赖的必要定义同样可访问。只需提供已证结果的数据和辅助定义可留在原模块。闭项检查用普通的列表结构递归，或以剩余指令数作结构递归。以 `by decide +kernel` 核验具体的上述布尔等式。递归经过等式传输或良基递归而无法靠定义等式归约时，可用 Lean 4.36 的 `decide_cbv` 在有限子项上按定义方程生成证明，或把热循环改成结构递归。每种求值路径都用实际闭项观察开销。原生计算用于生成候选和诊断，最终证书使用内核核验。[Lean 4.36 模块](https://lean-lang.org/doc/reference/4.36.0/Source-Files-and-Modules/) · [Lean 4.36 的求值策略](https://lean-lang.org/doc/reference/4.36.0/Tactic-Proofs/Tactic-Reference/#decide)
3. **在证明中引用中间结果。** 公式相等、盒分裂覆盖和有向舍入的正确性分别证明一次。实例证明引用命名定理，避免让 `simp [check, …]` 把整个证书或生成的多项式展开到证明状态。对多行数值结果，复用检查器，按导数阶数、实际多项式或子树打包闭合判定。小算式直接 `norm_num` 或 `ring`；数万项恒等式用稀疏系数的反射或有证的分步乘加。
4. **保持逻辑表示简单。** 盒坐标、四位指令与整数区间的算术使用内核能求值的自然数和整数运算。数组适合叶内固定规模的小表。若跨众多节点的大表需要反复更新，按原有数学循环分片，检查真实内核耗时后再选择列表、稠密索引或连续数组。编译器的原地更新与机器字性能属于运行时，证书的性能以 Lean 内核重放为准。[Lean4body 的定点表示](https://github.com/tejasvi/lean4body/blob/58ac0fbf4d664fb80abaedf66d0c68c2cf6644cc/C4/C4Check/Num.lean#L1-L55)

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

在开放参数的正确性证明里，把点对表和阈值作为参数交给比较函数。先证明比较函数的蕴含式，再调用生成表的正确性定理。这让证明分析比较结果时保留运算函数的抽象边界，实际数值只在封闭判定时展开。Lean4body 的 `negH`、`ifExcl` 与 `trOK` 采用这一结构。[Lean4body 分支检查源码](https://github.com/tejasvi/lean4body-uniqueness/blob/main/C4Check/Search.lean#L14-L29)

## 2. G6-3 定点能量叶

### 坐标和区间

- 每个分量的坐标写成 $a/2^d$，其中 $a$ 允许为负。若线段端点为 $a/2^d,b/2^d$，分裂后在深度 $d+1$ 用分子 $2a,a+b,2b$ 表示两个闭子段。正方形的两个坐标按同一规则处理。区域叶直接用精确整数比较。分量间统一尺度时计算一次并复用整数分子。分裂深度决定坐标尺度，作者程序的 $2^{-30}$ 网格用于核对其导出数据。
- 设 $B=2^p$。区间只存两个端点整数 $\ell,u$，实数解释为 $[\ell/B,u/B]$。在 $0\le x$、$0\le y$ 下，乘法端点为 $\lfloor \ell_x\ell_y/B\rfloor,\ \lceil u_xu_y/B\rceil$。当 $\ell_y>0$ 时，商的端点为 $\lfloor B\ell_x/u_y\rfloor,\ \lceil Bu_x/\ell_y\rceil$。对精确比值 $n/d$，$n\ge0,d>0$ 时，向上取整可用整数除法计算 $\lfloor (Bn+d-1)/d\rfloor$。有符号输入用 `Int` 的有向舍入定理。点积和行列式先用 `Int` 求值，平方后再进入非负算术。`Nat.sub` 用在已知被减数至少等于减数的位置。
- 先核对 FloatLib `BinaryGrid` 的 `divBounds_shiftLeft_bounds`、`containsReal_mul`、`containsReal_div?`、`containsReal_pow`。前一个定理接原始整数分子与正分母，适合逆投影底数及弦长平方直接进入网格。若实现项目内的简化定点函数，证明同样的实数包含结论。精确有理样本继续用于定位候选与舍入的差异。[FloatLib 移位除法和区间运算](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/FloatLib/Numerics/Enclosure/Interval/BinaryGridProof.lean#L200-L227)

### 叶内循环

1. 从 `Block` 一次生成四个有限分量的顶点、直径平方及 $\delta$。设两个平面点为 $(a,b)/S$ 与 $(c,d)/S$，令 $D=(S^2+a^2+b^2)(S^2+c^2+d^2)$。能量底数直接用 $4((S^2+ac+bd)^2+(ad-bc)^2)/D$，弦长平方用 $4S^2((a-c)^2+(b-d)^2)/D$。北极的弦长平方用 $4S^2/(S^2+a^2+b^2)$，底数用 $4(a^2+b^2)/(S^2+a^2+b^2)$。先证明有理式对应工程弦长公式，再向外舍入。
2. 用固定点对顺序填至多 $86$ 个端点对项。每个分量对在生成表项时收集其底数上界的最大值。能量部分查表。误差部分复用最大值、$d_\bullet^2$ 和 $\delta$，按 G6-3 的 $T_{ij}$ 公式计算两个方向。北极作为第一个分量时的误差为零，有限点到北极的项保留。混合势的各项共享同一底数的中间幂，例如 $u^2,u^4,u^5,u^{10}$。误差底数与顶点底数分别计算。[G6-3 误差公式](执行说明/G6.md#g6-3-定点能量叶与实数下界)
3. 对该盒先计算一次误差及基准的上界整数。随后遍历 $2\cdot4^3=128$ 个顶点组合，检查十项查表和。用累加器与短路检查，遇到一个未通过的组合即可返回失败。表的下标来自固定的顶点组合顺序，正确性证明核对查表项与实际能量项的对应。
4. 对含负系数的 $G_5^\flat$ 同时保存所需的上下端。比较写成
   $$
     L_5+180B\ge 25U_1+U_{\mathrm{err}}+\left\lceil B/2^{50}\right\rceil.
   $$
   两侧都用非负整数。$L_5$ 是 $G_5$ 的下界，$U_1$ 是 $G_1$ 的上界。误差使用相应的有向式，$k=1$ 有独立的仿射项。G5-3 的实数下界和舍入定理只在最后接入一次。[Schwartz v4 §§8、10](https://arxiv.org/html/2301.05090v4#S8)

在能量叶算术中将定点位数作为参数，通过提交的 `EnergyLeafImplementation.check` 选择精度。若精确比较通过而舍入后的比较失败，提高该片精度。少数叶需要更细的网格时，可按叶选择精度。若精确比较也失败，由生成器细分该叶。参考检查器在有理数求值后用 $2^{-64}$ 网格比较。全量重放的速度取决于整数位数、能量叶数量和各叶余量。

## 3. G6-4 重放与分片

- **一次遍历。** 现有 `checkPackedWith` 在同一循环内推进盒栈并解码，依剩余指令数作结构递归。证明 `PackedReplaySound` 时，对待处理栈与已通过叶的覆盖关系作归纳。指令语义与输入格式见 G6-4。 [前序解码实现](FivePointEnergy/G6/PackedReplay.lean) · [G6-4](执行说明/G6.md#g6-4-前序证书重放与闭子树汇合) · [Lean4body 的搜索重放](https://github.com/tejasvi/lean4body/blob/58ac0fbf4d664fb80abaedf66d0c68c2cf6644cc/C4/C4Check/Search.lean)
- **分片模块。** 数值模块导出形如 `public theorem checked : checkPacked leaf.check p b n words = true` 的核验结果，证明模块将它接到 `StrictOnBlock p b`，并提供母树路径的解码等式。跨模块出现在类型里的数据定义按需公开。同一分片模块直接应用正确性定理时，`data` 和 `checked` 可为私有。各势的覆盖模块引用已证明的根盒比较。修改一片时复用其他已编译声明。若单个闭项峰值过高，沿内部真实子节点分开核验，再在原认领根盒汇合。小型相邻闭子树可共用一个模块，并保留各自的定理。并行调度按单进程峰值内存估算，分别记录区域叶和能量叶的成本。[Lean4body 的证书装配](https://github.com/tejasvi/lean4body-uniqueness#regenerating-the-certificates)
- **处理重算与内核缓存。** 若载入开销高，先缩小重放模块的导入范围。若峰值集中在内核判定，先缩小闭项规模、整数位宽和重复展开。同一文件内的重声明同时展开时，可用 `set_option Elab.async false`，独立文件继续分批并行。对仍然昂贵的单个检查，将共享子算式证明成命名等式，再在各调用处引用。PlasmaLean 通过减少特定大整数中间项和用平衡分解重新安排计算降低内存。本工程按实际声明的开销选择实现。[Lean4body 分片声明](https://github.com/tejasvi/lean4body-uniqueness/blob/main/C4Cert/Dir000.lean#L1-L12) · [PlasmaLean 内核检查](https://siddhartha-gadgil.github.io/PlasmaLean/verified-numerics.html)

## 4. G4 与 G1 实幂、对数和顶点复用

- G4-4、G4-9 先在三维闭盒树上分类。解析区域叶用集合关系结束，剩余的能量叶查八个顶点的证书，并只进行一次余项比较。母域合并引用覆盖定理。G4-5 在二维导数界中用符号与单调性包围各类底数，G4-10 单独提交临界右端点的精确比较。
- 在候选生成器中给约分后的有理底数 $q$ 和指数 $n/d$ 分配稳定索引。Lean 对所用键核证对应的区间，顶点处按精确坐标及索引调用。三角双锥能量只随 $s$ 变，轴对称构型中只随一个空间坐标变的项分别使用 $(s,x)$ 与 $(s,y)$。G1-2 和 G1-7 对底数 $2,3,4$ 的公用因子同样一次核证。需要跨分片重复使用的端点界可单独导出；其余按块核证，避免汇总文件载入全域的顶点表。[Schwartz v4 §§4、7](https://arxiv.org/html/2301.05090v4#S7)
- C-2 的 `rpowPointCheck` 把有理界提升到指数分母次幂。分母 $d$ 大时，中间整数位数随 $d$ 放大，即使乘法链用平方折半。先约分 $n/d$，复用重复键。若位数成为瓶颈，使用 FloatLib `rpowBounds?`、`containsReal_rpowBounds?` 的正底数区间路线，或把 $q^s$ 接成 $\exp(s\log q)$ 再以受证的对数与指数区间核证。LeanCert 4.36.0 选用 `trust := kernel`。最终比较用有理或二进网格界，与解析的 Taylor 余项或导数公式相接。[FloatLib 实幂区间定理](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/FloatLib/Numerics/Enclosure/Interval/PowersProof.lean#L25-L48) · [LeanCert 核验模式](https://docs.leancert.io/architecture/verification-status/)

可用下面这个已有 C-2 检查作为调用模板。G4-5 用相同的正确性定理把所需的有理上界传入导数式。

```lean
import FivePointEnergy.Shared.PowerLogBounds

open FivePointEnergy

example : logCheck 2 6 (69314 / 100000) (69315 / 100000) = true := by
  decide +kernel
```

## 5. G2 稀疏导数与矩阵证书

**G2-2、G2-3。** 中心值用 $(u,v)\in\mathbb Q^2$ 表示 $u+v\sqrt3$，只在中间数值计算中做两分量加乘与有理比较。通过点对公式固定求导顺序，七坐标三至六阶导数中，涉及三个或更多标号的混合偏导逐点对为零。将每势 $1\,680$ 个指标筛至至多 $667$ 个，再按点对和势复用。正定性检查优先用对称的 $7\times7$ 数据和小矩阵证书。用合同变换时，检查 $S^{\mathsf T}(H-39I)S$ 正定，并核证 $S$ 可逆；坐标缩放也作用于 $39I$ 项。

**G2-4、G2-6。** 用键 $(u,v,\alpha_1,\alpha_2,\alpha_3,\alpha_4)$ 记录分母幂和单项式指数，系数用 `Int`。设 $D=1+a^2+b^2$、$E=1+c^2+d^2$。对 $a$ 求导时，一个键最多生成两项：

| 生成条件 | 新指数或分母幂 | 系数 |
| --- | --- | --- |
| $\alpha_1>0$ | $\alpha_1\mapsto\alpha_1-1$ | $C\alpha_1$ |
| $u>0$ | $\alpha_1\mapsto\alpha_1+1,\ u\mapsto u+1$ | $-2uC$ |

对 $b,c,d$ 用对应的坐标与分母组。每阶先按完整键合并并删除零系数，再求绝对值。把输入键按字典序排序后，每条生成分支过滤零项并对剩余键做同一常量平移，两个输出序列仍有序。用两个游标读取同一输入，线性归并相等的新键，可以省去每阶重排和逐项树映射。正确性证明用归并保持求值之和。保留各自的分母幂，使式 (59) 仍逐项应用。证明一步递推等于对实际有理函数求偏导，再用规范的多重指标顺序组合到七阶。按总阶数直接枚举 $120$ 个终点，深度优先共享导数前缀；完成一枝便释放该枝的表。取
$$
m(\alpha)=\min(\alpha_1,\alpha_2)+\min(\alpha_3,\alpha_4),\qquad
L\ge \max_\alpha m(\alpha).
$$
求界时用整数累加 $\sum_\alpha |C_\alpha|2^{L-m(\alpha)}$，最后才乘入 Taylor 缩放并交叉相乘。北极项优先对 $[4(a^2+b^2)]^k/D^k$ 直接做二维递推，每个基势另核证 $8$ 个七阶指标。一次求导后总能量至多保留四个点对项，用两类点对界的最大值以及混合势的绝对系数接回 $M_7$。[Schwartz v4 §5.5，式 (58)–(66)](https://arxiv.org/html/2301.05090v4#S5.SS5)

## 6. G3 大型多项式与 C-1

- **先认出同一个多项式。** 把真实能量差写成分子与正分母的商。以有序稀疏整数系数保存分子，按规范指数合并重复项。优先对原式的各个因子和中间乘积做有证的有限卷积，再重建分子，避免将十万项的展开文本交给一次 `ring`。对 B43 的六次幂，尽量沿因式表达逐次乘低次因子，把生成的原分子与已经核证的下界分开提交。进入弱正支配检查时只读取下界和所需导数。先用公用正分母整数化，再做正性判定。系数恒等式、闭盒仿射代换和分母正性仍由 Lean 证明。
- **先使用原文的降阶下界。** 对 B43 的每个原系数 $C$ 和 $M>0$，核证整数 $k$ 满足 $kM\le 10^{10}C<(k+1)M$。核证系数为 $-1$ 的项在 $[0,1]^4$ 上由 $c^2,d^2$ 或 $cd$ 控制，按原文构造系数下界。只对实际边界、多项式下界和所需方向导数证明弱正支配。B42、小边界式与 G4 中的少量系数优先使用现有 C-1 的 `checkNonneg` 或 `checkPos`。[Schwartz v4 Lemmas 6.11–6.12](https://arxiv.org/html/2301.05090v4#S6.SS6)
- **把全支撑扫描改成整数前缀累积。** 现有 C-1 在每个有效截断点扫描全部非零系数。若此处主导 B43 的内核耗时，按每轴实际出现的指数加 $0$ 压缩。设四轴的截断点数为 $r_1,\ldots,r_4$，选最长轴顺序扫过。每到该轴的下一位置，将系数更新到三维累积表。在其余三个轴逐层累加，依次使用三维、二维、一维的工作表和滚动标量。标量等于该截断点的全偏序部分和。将排序后的输入作为数据时，算术比较次数与 $\prod_i r_i$ 同阶，额外表的主项是 $\prod_{i\ne j}r_i$，其中 $j$ 是扫过的轴。证明每层的和等于 C-1 的 `prefixSumRat` 后，应用现有截断代表性和正支配定理。边界多项式各自用压缩后的实际维数。按原文下界构造复算，主导的三阶导数有 $4\,377$ 个非零项，四轴截断网格为 $20\times21\times12\times9$。直接扫描约访问 $1.99$ 亿次系数；依 $21$ 这一轴分层累积时，三张工作表共有 $2\,277$ 个整数单元，另计输入及内核中间值。前述数字来自系数与索引计数，提供实现规模。[Schwartz v4 §2.6](https://arxiv.org/html/2301.05090v4#S2.SS6)

## 7. 开销定位与构建

### 分片的内存与重放

认领先按任务表选一个可独立验收的范围。对已有生成记录的分片，参考证书节点、能量叶或系数数目及实际峰值内存安排工作量。相邻小块可合并，较重闭项在同一认领范围内按真实子树、连续区段或导数前缀分批。闭盒的各批结论在原定理中用覆盖拼接。 [非 G6 数值任务](TASKS.md#非-g6-数值任务的分工) · [G6 分片登记](TASKS.md#g6-闭子树登记与核验)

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
| 小多项式快，大多项式在 C-1 上过慢 | 先使用 B43 的下界与边界归约；若瓶颈为求部分和，替换为已证等价的按轴累积 |

性能说明用于实现与排障。各任务按原清单同步开放，认领者按对应组的输入和验收接口推进。

