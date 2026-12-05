# G1-10 实对角消元与全局极小条件组装

本次具名模块交付证明实对角驻点方程的两类参数解，并给出归一化复数三次多项式的根分类。三次根分支的候选能量式具有严格下界 27/4。全局组装实际导入 G1-5、G1-6，以 G1-8 和主特例的极小构型等距分类为显式输入，输出公共结论 `G1_10`。

代数证明覆盖 r = −1/2 的分支、三次根分支和中间消元系数取零的情形。复数模块实际调用已合并的 G1-9。组装通过紧致极小点存在性，将极小构型分类传到全部有标号球面构型上的弱比较和等距取等。认领范围见 [Issue #119 的具名模块登记](https://github.com/Phat-137/Schwartz-5PointEnergy/issues/119)，工程基线为 `0b1ffe730e9642994ae97694930186e2ae63b11b`。

## 实对角方程与乘法消元恒等式

实参数为 r、x。两个对角方程采用 $f(r,x)=3x^2+2r^2-x^3-2r^2x-4x-4r$ 和 $g(r,x)=rx^2+(2-2r)x+8r^3+3r$，对应 Tumanov 2012 v2 §6 的式 (29)–(30)。`Diagonal.classify` 的前提为 r ≠ 0、x ∈ [−3,3] 及 f(r,x) = g(r,x) = 0。[原文中的实对角方程](https://arxiv.org/html/1208.5044v2#S6)

令 $a(r)=6r^4+r^2+2r-4$、$b(r)=-6r^4-20r^3-3r^2-6r$。第一条恒等式为 $r^2f=(-rx+r+2)g+ax+b$，故驻点方程给出 $b=-ax$。第二条恒等式将 $rb^2-(2-2r)ab+(8r^3+3r)a^2$ 写为 $2r^3(2r+1)(2r^2+2r+1)(6r^2-9r+8)(6r^3+3r+1)$。

代入 b = −ax 后，第二条恒等式的左边等于 $a^2g=0$。两个二次因子 $2r^2+2r+1$ 和 $6r^2-9r+8$ 对全部实数 r 严格为正，r³ 由 r ≠ 0 保证取值非零。因此剩余参数满足 $(2r+1)(6r^3+3r+1)=0$。全部步骤采用乘法恒等式，a(r) = 0 的情形保留在同一证明中。

## 两类实参数解与候选能量界

第一类参数满足 r = −1/2。方程 f = 0 给出 $(x-1)(2x^2-4x+5)=0$，其中二次因子严格为正，故 x = 1。

第二类参数满足 $6r^3+3r+1=0$。严格单调性及有理端点求值给出 −287/1000 < r < −285/1000。径向恒等式为 $g=(x-2r-1)(rx+2-r+2r^2)+2(6r^3+3r+1)$。在 x ∈ [−3,3] 下，第二个因子严格为正，故 x = 2r + 1。

`Diagonal.cubic_energy_gt` 复用已有的 `tumanovPyramidEnergy_gt`，证明候选能量式 $4(r+1)^2+4(r^2+1)^2+2(2r^2)^2$ 严格大于 27/4。该严格界使用三次方程和精确有理比较。[已有的候选能量严格界](../../FivePointEnergy/Prerequisites/TumanovChecks.lean)

`Diagonal.zero_branch` 另行核对 r = 0 时的对角径向方程，并由 g(0,x) = 0 推出 x = 0。零参数与非零参数的代数前提分别保存。

## 非对角消元与复数根的分类

`Roots.real_diagonal` 实际导入 `Task_G1_9.proof`。在 r ≠ 0、y 为 x 的共轭，以及 G1-9 登记的三个清分母方程成立时，证明存在实数 ξ，使 x = y = ξ。调用保留原题面的全部非零条件和方程。

归一化后的复数三次多项式为 $q_x(z)=z^3-xz^2+xz-1$。`Roots.factor` 证明 $q_x(z)=(z-1)(z^2+(1-x)z+1)$。当 x = 1 时，全部复数根恰为 1、i、−i。这个结论对复平面上的全部根成立。

当 x = 2r + 1 时，对满足范数等于 1 的根 z，`Roots.cubic_roots_re` 证明 z = 1 或 z 的实部为 r。证明使用单位复数的共轭乘积等于 1，将二次方程转为实部等式。这些根条件供主特例构型的几何恢复接入。

## 全局极小条件组装的实际前提

`Assembly.minimizer_congruent` 实际调用 G1-5，将任意极小点转换为满足对角平衡方程的等距构型。G1-6 给出至少一个重心坐标为零。显式输入 G1-8 随后给出 `EquatorRepresentation`，主特例的等距分类再将该构型接到三角双锥。

主特例分类输入的完整类型为 `∀ X : Config 5, TumanovMinimizer X → EquatorRepresentation X → Congruent X tbp`。`Assembly.assemble` 以这个输入和 `G1_8` 为前提，结论为原公共题面 `G1_10`。驻点方程到复数消元关系的推导、根条件到等距构型的恢复，继续通过主特例分类接入。

`Assembly.of_minimizer_classification` 使用已有的 `exists_tumanov_minimizer` 取得一个紧致极小点。其等距分类先使三角双锥本身取得全局极小值。任意与三角双锥等能的构型也成为极小点，因而满足相同的等距分类。最后由 $E_{G_2}=4E_h$ 传到全部有标号构型上的 G₂ 弱比较和等距取等，其中 $h(t)=(1+t)^2$。

## 模块声明与独立类型公理验收

代数模块为 [Diagonal.lean 的实参数分类](../../FivePointEnergy/Tasks/G1/Task_G1_10/Diagonal.lean)，复数模块为 [Roots.lean 的根条件](../../FivePointEnergy/Tasks/G1/Task_G1_10/Roots.lean)，组装模块为 [Assembly.lean 的显式条件证明](../../FivePointEnergy/Tasks/G1/Task_G1_10/Assembly.lean)。[Verification.lean 的独立验收](../../FivePointEnergy/Tasks/G1/Task_G1_10/Verification.lean)逐一核对十九条公开定理的完整类型和传递公理。

独立构建命令为 `lake build +FivePointEnergy.Tasks.G1.Task_G1_10.Verification`，直接验收命令为 `lake env lean FivePointEnergy/Tasks/G1/Task_G1_10/Verification.lean`。附加精确核对覆盖 r = 0、r = −1/2 的驻点方程，复数根 ±i，能量的四倍缩放，以及对全部有标号构型的实际结论。

本次采用具名模块的部分交付入口，原 `G1_10` 闭合目标继续保留。固定环境为 Lean/Mathlib 4.36.0，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

十九条公开定理的完整类型和传递公理验收通过。模块构建、直接 Lean 调用、改动文件验收入口、默认 `lake build` 和随附源码字节校验均以退出码 0 完成。默认构建的既有 54 条声明公理检查通过，`assemble` 的传递公理为 `propext`、`Classical.choice`、`Quot.sound`。

## 原始文献与工程接口的来源

Alexander Tumanov，2012，Minimal biquadratic energy of 5 particles on 2-sphere，arXiv:1208.5044v2，版本日期为 2012 年 12 月 16 日。§6 的式 (29)–(31)给出实对角系统与两类参数，紧随其后的论证给出复数根和棱锥候选能量。Corollary 2.2 说明势函数 $h(t)=(1+t)^2$ 的作用。[作者与版本记录](https://arxiv.org/abs/1208.5044v2)，[原文对应的对角方程与根分类](https://arxiv.org/html/1208.5044v2#S6)

工程的 [G1 公共题面](../../FivePointEnergy/TaskStatements/G1.lean)给出 G1-5、G1-6、G1-8、G1-9 与 G1-10 的实际类型。[G1-10 执行说明](../../执行说明/G1.md#g1-10-tumanov-对角分支与唯一极小)列出乘法消元恒等式及几何接口，[勘误 T13-001](../../errata/T13-001.md)记录端点势、零分母与候选能量比较的处理。
