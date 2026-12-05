# 任务发布

每张卡片沿用原任务编号。选定任务后，在本地记录编号、数学范围和预计交接时间。网页推导、Lean 代码和数值证书使用同一编号。数值任务在原 Issue 自行登记其中一份定理、闭域或叶盒，分片按登记的类型单独验收，汇总声明沿用原编号。交付时把推导、证明或证书及复现说明汇给项目维护者。

[任务登记](../TASKS.md) · [大型数值任务认领](../TASKS.md#大型数值任务认领) · [按任务选择数值策略](../Schwartz五点能量相变_Lean数值验证实现指南.md#按任务选择实现策略) · [原文策略调整](../docs/Schwartz五点能量相变_数值证明策略调整.md) · [参与和验收](../CONTRIBUTING.md) · [分组执行说明](../执行说明/README.md) · [入门任务](../入门任务.md)

## G0 公共构型与主定理

| 任务 | 数学状态 |
| --- | --- |
| [G0-1 构型、球极坐标与区域](G0-1.md) | 已验收并合并 |
| [G0-2 六势包含与归一化代表](G0-2.md) | 已验收并合并 · [#108](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/108) |
| [G0-3 正指数极小值的存在](G0-3.md) | 已验收并合并 |
| [G0-4 正指数相变与闭右端点](G0-4.md) | 整项条件证明已合并，交付相变定理与闭右端点的组装 · [#147](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/147) |
| [G0-N 三次势的扩大区域包含](G0-N.md) | 已验收并合并 · [#112](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/112) |
| [G0-N-A 负指数全局最优与辅助势汇总](G0-N-A.md) | 整项条件证明已合并 · [#87](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/87) |
| [G0-P 高阶辅助势的显式竞争构型](G0-P.md) | 已验收并合并 |

## G1 插值与双二次势

| 任务 | 数学状态 |
| --- | --- |
| [G1-1 三套配准矩阵与四个 Rolle 根](G1-1.md) | 已验收并合并 |
| [G1-2 插值系数与 Case 1 端点正性](G1-2.md) | 已验收并合并 · [#131](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/131) |
| [G1-3 Case 1 根数与逐弦下界](G1-3.md) | 已验收并合并 · [#71](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/71) |
| [G1-4 三个势对的 Riesz 能量插值](G1-4.md) | 整项条件证明已合并 · [#117](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/117) |
| [G1-5 Tumanov 极小点与平衡方程](G1-5.md) | 已验收并合并 · [#106](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/106) |
| [G1-6 Tumanov Case 0 的矩阵排除](G1-6.md) | 已验收并合并 · [#58](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/58) |
| [G1-7 Cases 2–3 根数与符号证书](G1-7.md) | 已验收并合并 · [#107](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/107) |
| [G1-8 Tumanov Cases 1–3 的大圆反射归约](G1-8.md) | 已验收并合并 · [#127](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/127) |
| [G1-9 Tumanov 非对角消元](G1-9.md) | 已验收并合并 |
| [G1-10 Tumanov 对角分支与唯一极小](G1-10.md) | 实对角分类与组装已合并，待闭合 · [#126](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/126) |
| [G1-N 负指数逐弦插值](G1-N.md) | 整项条件证明已合并 · [#134](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/134) |

## G2 局部凸性

| 任务 | 数学状态 |
| --- | --- |
| [G2-1 点对有理式、光滑性与中心驻点](G2-1.md) | 已验收并合并 · [#25](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/25) |
| [G2-2 中心 Hessian 与正定余量](G2-2.md) | 已验收并合并 · [#168](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/168) |
| [G2-3 中心三至六阶偏导界](G2-3.md) | 已验收并合并 · [#121](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/121) |
| [G2-4 有理偏导递推与通用绝对值界](G2-4.md) | 已验收并合并 · [#23](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/23) |
| [G2-5 Hessian 扰动与闭立方体严格比较](G2-5.md) | 整项条件证明已合并，已有 G2-2、G2-3 两项输入，余下 `TumanovMinimum` · [#136](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/136) |
| [G2-6 七阶偏导证书与整能量余项](G2-6.md) | 已验收并合并 · [#54](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/54) |
| [G2-N 三次势的局部严格极小](G2-N.md) | 已验收并合并，闭合的三次势局部严格比较可供 G0-N-A 调用 · [#142](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/142) |

## G3 对称化

| 任务 | 数学状态 |
| --- | --- |
| [G3-1 旋转、两次位移与闭域](G3-1.md) | 已验收并合并 · [#22](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/22) |
| [G3-2 三弦能量比较与联合取等](G3-2.md) | 已验收并合并 · [#63](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/63) |
| [G3-3 水平移动的交叉弦比较](G3-3.md) | 已验收并合并 · [#70](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/70) |
| [G3-4 B42 竖直移动正偏移](G3-4.md) | 已验收并合并 · [#68](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/68) |
| [G3-5 完整对称化与能量取等](G3-5.md) | 已验收并合并 · [#77](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/77) |
| [G3-6 B43 竖直移动负偏移](G3-6.md) | 已验收并合并 · [#76](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/76) |

## G4 临界比较

| 任务 | 数学状态 |
| --- | --- |
| [G4-1 对称坐标、弦长与能量](G4-1.md) | 已验收并合并 |
| [G4-2 Critical I 的严格对角比较](G4-2.md) | 待交付 |
| [G4-3 空间二阶导数的绝对值界与严格正性](G4-3.md) | 已验收并合并 · [#75](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/75) · [#80](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/80) |
| [G4-4 Critical II 第一段与顶点余项](G4-4.md) | 共用闭盒条件定理与上段证书已合并（1/3 指数段） · [#30](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/30) · [#89](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/89) |
| [G4-5 闭临界矩形的参数导数严格负性](G4-5.md) | 已验收并合并 · [#24](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/24) |
| [G4-6 唯一临界指数与对角线极小值](G4-6.md) | 已验收并合并，唯一临界指数与对角线极小值均已闭合 · [#145](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/145) |
| [G4-7 Critical I 有理符号证书](G4-7.md) | 已验收并合并 · [#124](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/124) |
| [G4-8 指数二阶导数的有理界](G4-8.md) | 已验收并合并 · [#27](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/27) |
| [G4-9 Critical II 第二段与两段合成](G4-9.md) | 上下侧证书已合并，整项汇总待接入 G4-4 · [#149](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/149) · [#150](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/150) |
| [G4-10 右端点的固定竞争见证](G4-10.md) | 已验收并合并 |

## G5 闭盒几何下界

| 任务 | 数学状态 |
| --- | --- |
| [G5-1 截圆短弧与顶点凸包距离](G5-1.md) | 已验收并合并 · [#82](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/82) |
| [G5-2 单向顶点替换的误差](G5-2.md) | 已验收并合并，闭合单向顶点替换界已供 G5-3 调用 · [#146](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/146) |
| [G5-3 闭盒能量下界的聚合接入](G5-3.md) | 已验收并合并 · [#123](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/123) |
| [G5-4 凸包直径与盒间内积](G5-4.md) | 已验收并合并 · [#44](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/44) |

## G6 区域排除与闭覆盖

整盒解析归约留下 A 区 7 盒和 B− 区 56 盒。G6-6 的 `0022020` 已交付，四次势待交 6 + 56 盒。G6-7、G6-8、G6-9 和 G6-N 各待交 7 + 56 盒。B+ 直接调用 `Regional.ordinaryUpper`。原任务 Issue 的既有登记与现行清单的交集归原认领人。

| 任务 | 数学状态 |
| --- | --- |
| [G6-1 母根、闭子盒和范数界](G6-1.md) | 已验收并合并 · [#40](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/40) |
| [G6-2 区域叶的精确判定](G6-2.md) | 已验收并合并 · [#36](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/36) |
| [G6-3 定点能量叶及正确性](G6-3.md) | 已验收并合并 · [#73](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/73) |
| [G6-4 前序证书重放与分片覆盖](G6-4.md) | 已验收并合并，前序重放和根盒严格比较已接入 G6-2 与 G5-3 · [#143](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/143) |
| [G6-5 五势全域比较的汇总接入](G6-5.md) | 条件组装 |
| [G6-6 四次势的全域严格比较](G6-6.md) | 解析覆盖 593/656，另有 A 区 `0022020` 已验收并已合并，合计 594/656 · [#179](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/179) · [#151](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/151) · [#156](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/156) · [#164](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/164) · [旧初筛 565 盒](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/109) |
| [G6-7 平移五次势的全域严格比较](G6-7.md) | 解析覆盖 593/656，另有 A 区 `0022020` 的共用证书，合计 594/656，部分已合并 · [#152](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/152) · [#157](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/157) · [旧初筛 1501 盒](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/130) |
| [G6-8 六次势的全域严格比较](G6-8.md) | 解析覆盖 593/656，另有 A 区 `0022020` 的共用证书，合计 594/656，部分已合并 · [#153](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/153) · [#158](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/158) · [旧初筛 1501 盒](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/137) |
| [G6-9 锐势在竞争区外的全域严格比较](G6-9.md) | 解析覆盖 593/656，另有 A 区 `0022020` 的共用证书，合计 594/656，部分已合并 · [#154](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/154) · [#159](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/159) · [旧初筛 1001 盒](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/140) |
| [G6-10 双锐势在竞争区的全域严格比较](G6-10.md) | 已验收并合并。txia36079-bot 的双高度证书覆盖全部四盒。 [原始双非正根 #174](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/174) · [全域定理](../FivePointEnergy/Tasks/G6/Task_G6_10.lean) |
| [G6-N 三次势在扩展域的全域严格比较](G6-N.md) | 扩展根 1280 盒由整根定理覆盖，普通根解析覆盖 593/656（含已交付的 32 盒），部分已合并 · [#155](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/155) · [#160](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/160) · [#161](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/161) · [#162](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/162) · [旧初筛 501 盒](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/141) |

## C 共用证明

| 任务 | 数学状态 |
| --- | --- |
| [C-1 有限稀疏多项式的正支配](C-1.md) | 完整共用 |
| [C-2 有理实幂与对数区间](C-2.md) | 完整共用 |
| [C-3 指数和的变号次数上界](C-3.md) | 完整共用 |
