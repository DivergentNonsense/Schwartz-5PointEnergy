# 双二次势主特例的几何分类与全局极小值

五点双二次势的极小构型等距于三角双锥。主特例由三个大圆点和一对关于大圆平面反射的点组成。本次证明从这五个点的驻点方程出发，接入已有实对角消元，恢复全部极小构型的几何形状。根声明 `Task_G1_10.proof : G1_10` 给出全部带标号球面五元组的能量下界，以及等能构型与三角双锥等距的等价关系。

证明采用三项证据：驻点方程与单位圆恒等式确定代数分支；精确能量比较排除三次根分支；Gram 矩阵相等恢复正交等距和重编号。已有 G1-5、G1-6、G1-8 和 G1-9 均以实际证明接入。原公共题面的构型范围、量词和取等条件保持原定义。

## 反射代表的坐标与驻点关系

记三个大圆点为 $p_i=(a_i,b_i,0)$，其单位复数坐标为 $z_i=a_i+ib_i$。两个反射点为 $(r,0,\pm\sqrt{1-r^2})$，参数满足 $-1<r<1$。定义一阶矩 $S=\sum a_i$、$T=\sum b_i$，以及二阶矩 $U=\sum a_i^2$、$V=\sum a_ib_i$。

反射点的驻点方程给出 $rU+S+4r^3=0$ 和 $rV+T=0$。每个大圆点的切向方程为 $V(a_i^2-b_i^2)+(3-2U-2r^2)a_ib_i+Ta_i-(S+2r)b_i=0$。这些等式由公共向量驻点方程逐坐标推出。平方根的正性来自参数开区间，消去反射点的乘子时保留该正性证明。

采用复数记号 $x=\sum z_i$、$y=\overline{x}$、$t=z_1z_2z_3$ 和 $s_2=\sum z_i^2$。单位圆条件给出 $t\overline{t}=1$、$yt=\sum_{i<j}z_iz_j$ 和 $s_2=x^2-2yt$。径向关系与混合矩关系合成 $rs_2+2x=-8r^3-3r$。

## 三次多项式除法与消元关系

三个大圆点互异，且共同满足三次多项式 $q(Z)=Z^3-xZ^2+ytZ-t$。切向驻点方程又使它们成为 $P(Z)=AZ^4+BZ^3+CZ+D$ 的根，其中 $A=\overline{s_2}+2r^2$、$B=2y+4r$、$C=-2x-4r$、$D=-s_2-2r^2$。

用首一多项式 $q$ 除 $P$，商为 $AZ+B+Ax$。余式的三个系数为 $R_2=Ax^2+Bx-Ayt$、$R_1=C+At-(B+Ax)yt$、$R_0=D+(B+Ax)t$。余式在三个互异点处为零，故三个系数全部为零。Lean 中先证明三点上的二次多项式唯一性，再检查除法恒等式。

由 $R_0=R_2=0$ 和 Newton 恒等式，得到 $tD_x=B_x$、$tB_y=D_y$ 以及 $t^2y(y^2+2r^2)=x(x^2+2r^2)$。其中 $B_x=3x^2+2r^2$、$D_x=xy^2+2r^2x+4y+4r$，交换 $x,y$ 得到另两个表达式。首项系数 $A$ 可以取任意值，整个推导采用乘法恒等式。

上述两条乘积关系与复数径向关系推出公共题面中的三个等式 `eliminationF = 0`、`eliminationH = 0` 及其交换式。实际调用 G1-9 后得到 $x=y$。复共轭关系随即给出实数 $x$。当 $r\ne0$，径向关系和 Newton 恒等式给出 $x\ne0$，第三条乘积关系给出 $t^2=1$。

## 三个参数分支的能量与几何

当 $r=0$，反射点成为一对对跖点，它们与三个大圆点的六项能量合计为 $6$。极小性能量上界为 $27/4$。三个大圆点的向量和范数非负，配合剩余三项平方能量，迫使三个两两内积都等于 $-1/2$。这三个点组成正三角形。

当 $r\ne0$ 且 $t=1$，已验收的实对角分类给出两类参数。第一类为 $r=-1/2$、$x=1$。根多项式分解为 $(Z-1)(Z^2+1)$，三个大圆点分别对应 $1,i,-i$。其中两点互为对跖点，另三个点组成垂直平面内的正三角形。

第二类满足 $6r^3+3r+1=0$ 和 $x=2r+1$。完整十项能量由坐标展开得到 $E_h=4(r+1)^2+4(r^2+1)^2+8r^4$。已有精确定理 `Diagonal.cubic_energy_gt` 证明该值严格大于 $27/4$，与极小构型的能量上界矛盾。

当 $t=-1$，对全部球面点作中心反演，再交换两个反射点的标号。新的坐标为 $(-z_i,-r)$，其复数乘积为 $1$。中心反演是正交等距，能量和全局极小性随之传递，得到上一段的归一化分类。

## Gram 矩阵与完整题面的恢复

零参数和半参数分支均给出与参考三角双锥相同的 Gram 矩阵。`Gram.orthogonal_transport` 对有限向量族逐个构造反射，使已经配准的向量保持固定，并将下一个向量送到目标位置。各步的范数和内积条件均由 Gram 矩阵相等提供。

`Special.classify` 因而证明公共反射代表的极小构型等距分类。根声明实际调用 G1-8，并接入既有 `Assembly.assemble`。紧致性提供一个极小构型；保能等距使参考三角双锥本身达到极小值；任一等能构型同样达到极小值。最后通过 $E_{G_2}=4E_h$ 得到原题面的弱比较与取等条件。

## 源码接口与可复现的核验

[根声明的实现文件](../../FivePointEnergy/Tasks/G1/Task_G1_10.lean)实际接入[主特例分类模块](../../FivePointEnergy/Tasks/G1/Task_G1_10/Special.lean)。[坐标驻点关系](../../FivePointEnergy/Tasks/G1/Task_G1_10/Coordinates.lean)、[复数矩恒等式](../../FivePointEnergy/Tasks/G1/Task_G1_10/Moments.lean)、[多项式余式关系](../../FivePointEnergy/Tasks/G1/Task_G1_10/Symmetric.lean)及[消元接口](../../FivePointEnergy/Tasks/G1/Task_G1_10/Elimination.lean)给出从构型到实参数的完整链。

[几何与能量模块](../../FivePointEnergy/Tasks/G1/Task_G1_10/Geometry.lean)覆盖零参数、半参数和三次根分支。[有限向量族的等距恢复](../../FivePointEnergy/Tasks/G1/Task_G1_10/Gram.lean)与[重编号模块](../../FivePointEnergy/Tasks/G1/Task_G1_10/Labels.lean)提供公共 `Congruent` 所需的正交映射和标号置换。

整项验收已经通过，闭合类型为 `FivePointEnergy.TaskStatements.G1.G1_10`，传递公理为 `propext`、`Classical.choice` 和 `Quot.sound`。整项验收命令为 `python3 -B scripts/verify_task.py G1-10`。独立验收文件为 [Verification.lean](../../FivePointEnergy/Tasks/G1/Task_G1_10/Verification.lean)，包含 30 条完整类型检查和 60 条传递公理检查。工程固定 Lean 与 Mathlib 4.36.0，随附球面几何源码采用仓库登记的字节校验。

## 原始参考文献及对应论点

Alexander Tumanov，2012，*Minimal biquadratic energy of 5 particles on 2-sphere*，arXiv:1208.5044v2，版本日期为 2012 年 12 月 16 日。[论文版本记录](https://arxiv.org/abs/1208.5044v2)与[原文第六节](https://arxiv.org/html/1208.5044v2#S6)给出主特例坐标、驻点方程、复数消元和两个实参数分支。Corollary 2.2 给出端点势与一般双二次势之间的联系。

本次形式化采用首一多项式除法直接取得余式关系，并由实际十项能量展开计算三次根分支的能量。每一步的标量恒等式、严格比较和等距恢复均由上述 Lean 模块核验。
