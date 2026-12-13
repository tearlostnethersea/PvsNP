# 算术张量几何（Arithmetic Tensor Geometry，ATG）

**用途**　研究多个位置必须共享同一索引时，两两连线组成的张量网络至少需要多少容量。若还允许数值误差和整除误差，可检查下文的双误差下界。本笔记供探索[主稿](../paper/LightField.md)第 10 节问题一时查阅，主稿和现有 Lean 证明均不依赖此工具。

## 先看算法需要保留什么

固定输入 $x$ 和读入次序。在同一层，用前缀 $s$ 作行、后缀 $z$ 作列，写出验证矩阵 $M_{s,z}=V(x,sz)$。主稿第 4 节的 $h(s)$ 是这一行的均值。合并前先区分三个目标。

| 算法的输出要求 | 可以先做的检查 |
|---|---|
| 对每个前缀保留全部合法后缀 | 比较矩阵的行。若分块之间只传递线性状态，可用矩阵秩限制状态维数。 |
| 多个块必须保留同一索引的一致性 | 写出多方接受张量，检查它能否通过逐点线性映射给出下文的共享索引张量。 |
| 只求总接受质量、选一个接受分支或恢复一个证书 | 先检查行均值、后缀双射和代表选择成本。要用完整张量的下界，需另证从这些输出恢复完整张量的代价。 |

### 用第 3、5.1 节的相等性公式检验推理

令 $u,v\in\{0,1\}^r$，先读完 $u$ 再读 $v$，接受条件为 $u=v$。中间层有

$$
M_{u,v}=\mathbf 1[u=v]= (I_{2^r})_{u,v},\qquad
\operatorname{rank}_{\mathbb C}M=2^r,\qquad h(u)=2^{-r}.
$$

若要求精确分解 $M=AB$，中间线性空间维数至少为 $2^r$。若只求接受质量和一个证书，所有行的均值相同，保留任一 $u$，再取 $v=u$ 即可。一个活跃代表仍需存储 $r$ 个比特。这里的秩下界不能推出求解时间为指数级。

还有一个近似情形的检验。把矩阵的每一行都换成同一个代表行，得到 $R$。全部行均值保持不变，但除代表行外每行均有两个位置改变，故

$$
\frac{\|M-R\|_F}{\|M\|_F}=\sqrt{2(1-2^{-r})}.
$$

因此即使第 4 节的代表替换误差为零，也不能据此把 $M-R$ 当作下文趋于零的相对范数误差。

## 如何计算几何代价

在辅助欧氏平面上固定有限点集 $S$，每个点代表一组张量因子。点的位置需要在比较目标和资源时保持一致。主稿的光学距离、概率和时钟差没有自动给出这种放置。

对非空 $I\subseteq S$，共享索引张量和代价为

$$
D_I(d)=\sum_{j=1}^{d}\bigotimes_{a\in I}e_j,\qquad
w(D_I(d))=\Delta(I)\log_2 d.
$$

$e_j$ 是标准基向量，其他点补一维因子。$\Delta(I)$ 为凸包半周长，线段取长度，单点取零。独立索引的张量积 $Y=\bigotimes_\nu D_{I_\nu}(d_\nu)$ 的代价为各项之和。两点共享一个索引称为一条线，代价为距离乘以容量 $\log_2 d$。这里的 $w(Y)$ 与主稿第 3 节的变量序宽度含义不同。

原稿构造的对数谱泛函 $H$ 在上述 $Y$ 上取值 $w(Y)$，对张量积可加，且在每个点分别施加线性映射时不增加。同一点的因子可联合处理。任意张量的值不能直接套用共享索引公式。

## 何时可用双误差下界

以下按 OpenAI 预印本的 [Lower bound per copy 推论及证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L314) 记录。用 $N$ 表示固定目标 $Y$ 的副本数。应用前逐项核对。

1. **目标与网络**　写出 $Y^{\otimes N}=Z_N+G_N+L_N$。$Z_N$ 是 $2^{o(N)}$ 个张量之和，每项由 $S$ 上的两点连线张量积经逐点复线性映射得到。
2. **分母与整除**　逐项检查 $Z_N$ 的元素属于 $2^{-b_N}\mathbb Z$，$G_N$ 的元素属于 $2^{q_N}\mathbb Z$，其中 $b_N\ge 0$、$q_N\ge1$ 为整数且 $b_N/q_N\to0$。$G_N$ 在普通范数下可以很大。
3. **相对误差**　证明 $\|L_N\|_F/\|Y\|_F^N\to0$。这里要控制全部系数的平方和。精确表示时可取 $G_N=L_N=0$、$b_N=0$、$q_N=1$。

满足这些条件时，记第 $j$ 项所有连线的代价之和为 $C_{N,j}$，推论给出

$$
\max_j C_{N,j}\ge Nw(Y)-o(N).
$$

例如，三个 $N$ 位串必须完全相等时，其完整接受张量按位分组后为 $D_{\{a,b,c\}}(2)^{\otimes N}$。把三点放在单位等边三角形顶点，至少一项的连线容量之和达到 $3N/2-o(N)$。此处约束的是最昂贵的一项，不能把它解读成每项的成本、代表个数或算法运行时间。

## 如何把下界带回项目

记录一次尝试时，写出以下三步。缺少哪一步，就把它列为待证问题。

1. **目标**　从算法必须实现的输入输出关系得到目标张量。若要抽取共享索引，给出从算法输出到目标的逐点映射，并在映射后重新核对误差和分母。
2. **资源**　从任意符合模型的算法构造上述网络。把分支、求和项数、代表选择和数值精度计入分析，给出 $\max_j C_{N,j}$ 关于算法资源的上界。
3. **结论**　联立上下界，注明 $N$ 和实际输入长度的关系、变量次序及受限模型。若未覆盖一般布尔计算，不能据此推断 P、RP、NP 的关系。

## 原始资料与验证范围

2026-12-13 核对，以下链接固定到 OpenAI 数学仓库同一版本。

- [欧几里得张量几何](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md) 与[平面共享索引的定义](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L125-L205)给出精确情形的几何基础。
- [算术张量几何原稿](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)给出双误差下界。若涉及同一数域张量在不同位点的比较，再查[阿代尔比较原文](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L161-L205)，核对数域、局部范数和高度条件。
- 据[第 382 组 Lean 验证范围说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#scope)，公开的 Comparator 命题未覆盖一般张量下界和 Hodge 滤过的阿代尔比较。引用时注明外部预印本及所用命题。本项目未对这些命题做 Lean 形式化。
