# 定理 3、定理 4 两篇论文的条件形式化（Lean 4）

- 论文 12：*Robustness range of absolute concentration robustness under weak reverse reactions*（arXiv:2612.01996，文件夹 `12_ACR鲁棒范围论文_arXiv`）。
- 论文 10：*Commitment depth and the lifetime of committed states*（arXiv:2612.00935，文件夹 `10_定理3论文_arXiv`）。

按要求做的是**条件形式化**：公理和引用的外部结果不重新证明，只写成定理的显式假设；论文本身的论证全部在 Lean 里证明。

## 编译

Lean 4.24.0，Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。`.lake/packages` 是指向 `D:\数学问题\一维随机热方程\lean\.lake\packages` 的目录联接（复用已编译的 Mathlib）。

```
. /d/lean-tools/env.sh && lake build
```

当前状态：30 个模块，约 10200 行，`lake build` 全部通过，没有 `sorry`，没有自定义 `axiom`。

## 公理审计

`AxiomAudit.lean` 对全部 80 个主定理运行 `#print axioms`，结果在 `axiom_audit_output.txt`。每个定理只依赖 Lean/Mathlib 的三条标准公理 `propext`、`Classical.choice`、`Quot.sound`。

## 作为假设的引用结果

| 引用 | 在 Lean 中的形式 | 用在 |
|---|---|---|
| o-极小性 / Tarski–Seidenberg：一元可定义集是有限个点和区间的并 | `Definable.lean` 中的假设 `OMinimal` | 论文 12 定理 5.1 |
| Puiseux 展开 | `Rational.lean` 中的假设 `PuiseuxProp` | 论文 12 定理 5.1 |
| 亏数一 | 写成 `finrank (ker Y ⊓ I) = 1` | 论文 12 定理 4.1 |
| Norris 定理 3.3.3：平均到达时间是 Poisson 方程的最小非负解 | 平均寿命**定义**为该方程的解；无穷链取截断解的单调极限 | 论文 10 全部平均寿命结论 |
| Norris 定理 1.3.2：击中概率是首步方程的解 | `Hitting.lean` 中击中概率取为首步方程的（唯一）解 | 论文 10 引理 5.2、定理 5.3、5.5(iii)、5.6(c) |
| 有限生成锥是闭集 | `Balance.lean` 中的假设 `IsClosed (cone Dm)` | 论文 10 命题 6.2 |
| 迹链约化与单调耦合（物理时间 ≥ 反射迹链时间） | `DrivenCycle.lean` 中 `ustar_liminf` 的假设 `t₂ ≤ E ε` | 论文 10 定理 4.6 |

## 论文 12：全部完成

| 结果 | 文件 | 主定理 |
|---|---|---|
| 定理 3.1、表中 T₊ = 22 | `Minimal.lean` | `ACR.Minimal.*` |
| 定理 4.1、(4.2)、推论 4.2、Shinar–Feinberg | `Identity.lean` | `ACR.General.error_identity(_bound)`, `shinar_feinberg` |
| 定理 4.3、注 4.4 | `Extra.lean` | `ACR.Extra.three_limits`, `saddle` |
| 定理 4.5 | `Infinite.lean` | `ACR.Infinite.infinite_window` |
| 定理 5.1 | `Definable.lean`, `Rational.lean` | `ACR.rational_window` |
| 定理 5.2 | `Realize.lean` | `ACR.Realize.window`, `tendsto_window` |
| 定理 6.1（EnvZ–OmpR） | `EnvZ.lean` | `ACR.EnvZ.*` |
| 定理 7.1 | `Stochastic.lean`, `PoissonG.lean` | `ACR.Stoch.*` |

## 论文 10：已形式化的部分

| 结果 | 文件 | 主定理 |
|---|---|---|
| 有限链位势论（最大值原理、Poisson 方程解存在唯一、非负） | `Potential.lean` | `ACR.Lifetime.poisson_existsUnique` |
| 引理 2.1（层级） | `Levels.lean` | `levels`, `depth_needed` |
| 定理 2.3（有限情形 c ε^{-k} ≤ E T ≤ C ε^{-k}） | `Finite.lean` | `ACR.Lifetime.FinData.finite_case` |
| 命题 3.4（开关图：S_j 是纤维之并，d_C 等于开关图 0–1 距离；(R) 的图判据） | `SwitchGraph.lean` | `ACR.Switch.lev_iff`, `reach_iff` |
| 例 3.6（不存在指数 Lyapunov 函数） | `ExamplePair.lean` | `no_exp_lyapunov` |
| 例 3.7（(R) 不成立时 E_B T = 2 + 4/ε） | `ExampleR.lean` | `meanExit_B_value` |
| 命题 4.3 的解析部分（F ≤ C₀ + Σ g_i ⇒ 条件 (G)） | `Drift.lean` | `drift_neg`, `geometric_drift` |
| 定理 4.6（块概率 (4.3) 的存在唯一、界 (4.5)、反射迹链 t₂ ≥ (5ε)^{N-2}(N-1)!/4、liminf ε log E T ≥ log 5 − 1） | `DrivenCycle.lean` | `block_solves`, `block_unique`, `ratio_ge`, `ustar_product`, `ustar_liminf` |
| 引理 5.2：公式 (5.2) 击中概率、公式 (5.3) 平均代价 | `Hitting.lean`, `BirthDeath.lean` | `hitSys_eq`, `hitF_sys`, `meanCost_eq` |
| 定理 5.3 的解析部分（下穿概率 ≤ q^{H-a-1}、入口概率公式） | `Hitting.lean` | `down_cross_geom`, `entrance_eq` |
| 定理 5.4（迹链形式的上下界 (5.8)，条件 (5.7) ⇒ W_m ≤ W_{n₀}(m/n₀)^A） | `Criteria.lean` | `meanCost_one_ge`, `meanCost_one_le`, `W_log_bias` |
| 公式 (5.5)；定理 5.5(i) Θ(ε⁻²) | `TwoState.lean` | `meanLife_eq`, `case_i` |
| 定理 5.5(ii) 三种区间 | `SumAsymp.lean`, `TwoStateCrit.lean` | `case_ii_sub`, `case_ii_crit`, `case_ii_super` |
| 定理 5.5(iii) ε log E T → I；进入高拷贝区的概率 ≥ 1 − Cε | `RateFunction.lean`, `TwoStateExp.lean`, `TwoStateEntrance.lean` | `case_iii`, `entrance` |
| §5.4 界 (5.11)；定理 5.6(c) P(T < σ_N) ≤ 8/β；定理 5.6(f) 驱动环比值 100/(βε) | `DrivenCycle.lean`, `Hitting.lean` | `lam_bounds`, `muS_bounds`, `lockin_c`, `cycle_ratio` |
| 命题 6.2（可行性判据） | `Balance.lean` | `feasible_iff` |
| 例 6.3（含一般出生常数 β） | `TwoState.lean`, `Example63.lean` | `example_6_3`, `example_6_3_beta` |
| 命题 6.4（稳态逐对平衡、稳态有界） | `Balance.lean` | `steady_balanced`, `steady_bounded` |

## 论文 10：没有形式化的部分及原因

1. **样本路径层面的概率论证**：引理 2.2（标记计数，依赖稀释构造和强马氏性）、定理 3.1、命题 3.2（依赖 PDZ1 第 3–10 节的整套机制）、命题 3.3、定理 4.1、4.2、4.4，定理 6.1 的更新论证，以及各定理中关于 P(T ≤ t)、典型寿命、依概率收敛的陈述（定理 2.3 的概率形式、5.5 末句、5.5(iii) 的依概率部分、5.6(a)(d)(e)）。这些需要连续时间马氏链的路径空间、强马氏性、补偿子和 Dynkin 公式，Mathlib 目前没有。若把这些论证本身写成假设，结论就成了假设的复述，所以没有这样做。平均寿命一侧都已改用 Poisson 方程（解析）形式证明。
2. **命题 3.4 的可判定性部分**（前驱映射迭代与 Dickson 引理）：属于算法陈述，距离公式和 (R) 判据已证。
3. **命题 4.3 中"由反应表读出 F ≤ C₀ + Σ g_i"这一步**：需要一般质量作用网络的形式化框架；解析部分已证。
4. **定理 5.6(b)**：θ* 的数值界 0.0026 < θ* < 0.0027 依赖 1024 区间的有理数 Riemann 和与对数级数的认证计算，未做。
5. **数值表和拟合指数**（注 2.4、例 3.5、表 1 等）：属于数值计算，不是定理。
