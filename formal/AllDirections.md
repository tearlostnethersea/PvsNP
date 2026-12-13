# 任意有限维方向概率、光学距离与时钟差

**研究附稿 · 与论文附录 C.2 的关系**　原度量只使用平均漂移。这里给出另一种构造，使用整个方向分布。在固定坐标、空间均匀和观测参数已知的条件下，任意有限维的方向概率分布、有向光学距离、同一球面上的整组到达时差可以互相确定。加入明确的运动钟规则后，整组运动钟时差也具有相同的辨识能力。

核心定理已经用 Lean 4 形式化。第 5 节的随机平均界与第 6 节的精度分析为另附的纸笔推导。

## 1　为什么只用漂移会失败

在平面中令 $u(\theta)=(\cos\theta,\sin\theta)$。比较圆周上的两个概率分布

$$
d\mu_0=\frac{d\theta}{2\pi},\qquad
d\mu_2=(1+\rho\cos 2\theta)\frac{d\theta}{2\pi},\qquad 0<\rho<1.
$$

第一种均匀，第二种更常向左右两侧移动。二者都关于原点对称，平均漂移 $b=\int u\,d\mu$ 都是零。代入原度量 $-dt^2+\|dx-b\,dt\|^2$ 得到同一个矩阵。即使把时钟摆满整圈，也无法从该矩阵中找回已经丢失的信息。

还有一个独立的限制。若只记录每对相反方向的到达时差，任何中心对称且具有相同反向传播成本的模型都会在所有方向上给出零。下面选定同一只参考钟，保留每个方向与它的差。这样能保留左右与上下之间的差异。

## 2　从任意方向的分布构造距离

令 $d\ge1$ 是任意有限整数，$S^{d-1}=\{u\in\mathbb R^d:\|u\|=1\}$。每步都可以沿任意单位方向 $u$ 行进，方向服从球面上的 Borel 概率测度 $\mu$。允许点质量、连续分布、奇异分布和它们的混合。只假定 $\mu$ 不随位置、时间和历史改变。平面对应 $S^1$，三维空间对应 $S^2$。

选择固定的 $\varepsilon>0$，以及一条随方向相似程度递减的函数

$$
k(t)=\frac{3(1-t)}{4+t},\quad -1\le t\le1,\qquad
C_\mu(n)=\varepsilon+\int k(\langle n,u\rangle)\,d\mu(u).
$$

$C_\mu(n)$ 是沿 $n$ 行进单位距离的时间成本。与 $n$ 同向、正交、反向的样本分别贡献 $0,3/4,2$。在平面上，若观测方向角为 $\phi$，只需把内积换成 $\cos(\theta-\phi)$。同时旋转分布和观测方向不会改变读数。这个规则没有指定优先坐标轴。

选取该函数有两个数学原因。其一，沿任意方向拼接路程都满足三角不等式。其二，它的幂级数保留了分布的每一阶矩。这是一项明确的建模选择，概率公理本身没有规定唯一的时间成本。

令 $F_\mu(0)=0$。对 $v\ne0$ 定义

$$
F_\mu(v)=\|v\| C_\mu(v/\|v\|),\qquad
d_\mu(x,y)=F_\mu(y-x).
$$

**命题 1　有向距离。** $F_\mu$ 正齐次，并且

$$
\varepsilon\|v\|\le F_\mu(v)\le(\varepsilon+2)\|v\|,\qquad
F_\mu(v+z)\le F_\mu(v)+F_\mu(z).
$$

因此 $d_\mu$ 在不同点之间严格为正，满足三角不等式，允许 $d_\mu(x,y)\ne d_\mu(y,x)$。这是一种平移不变的有向光学距离。一般不能用一个固定的对称二次型表示它。

**证明。** 正齐次性直接来自定义。由 $0\le k\le2$ 得到两侧界。固定样本方向 $u$，记 $f_u(v)=\|v\|k(\langle u,v\rangle/\|v\|)$，并令 $f_u(0)=0$。对 $|w|\le1$ 写

$$
a(w)=\frac{3(4+2w-w^2)}{(4+w)^2}>0,\qquad
b(w)=\frac{15}{(4+w)^2}.
$$

直接通分得到

$$
k(t)-[a(w)-b(w)t]=\frac{15(t-w)^2}{(4+t)(4+w)^2}\ge0.
$$

所以 $f_u(v)\ge a(w)\|v\|-b(w)\langle u,v\rangle$。当 $v+z\ne0$ 时取 $w=\langle u,v+z\rangle/\|v+z\|$，对 $v+z$ 恰好取等号。再使用普通范数的三角不等式和 $a(w)>0$，即得 $f_u(v+z)\le f_u(v)+f_u(z)$。和为零时由非负性成立。对 $u$ 积分并加入 $\varepsilon\|\cdot\|$ 即得结论。因而直达时间不大于任何分段绕行时间。证毕。

## 3　球面上的到达时差能够唯一确定概率

在半径 $D>0$ 的球面上布置同步接收钟。设信号按上述光学距离传播，沿 $n$ 的速度为 $1/C_\mu(n)$。所有接收钟本身走速相同。选定一个参考方向 $n_0$，从原点同时发出信号。记录

$$
A_\mu(n)=d_\mu(0,Dn)=D C_\mu(n),\qquad
G_\mu(n)=A_\mu(n)-A_\mu(n_0).
$$

**定理 2　全方向等价性。** 对任何两个方向概率测度 $\mu,\nu$，固定相同的 $D,\varepsilon,n_0$，有

$$
\boxed{\mu=\nu\ \Longleftrightarrow\ d_\mu=d_\nu\
\Longleftrightarrow\ G_\mu=G_\nu.}
$$

函数相等指每个方向上的值相等。定理说明这些数据在所构造的模型族中可以互相确定，未主张任意给定的时差函数都能由概率产生。

**证明。** 正向由定义成立。反向假定 $G_\mu=G_\nu$，则 $C_\mu-C_\nu$ 为常数。令 $\sigma=\mu-\nu$，有 $\sigma(S^{d-1})=0$。利用

$$
k(-t)=\frac{15}{4}\frac1{1-t/4}-3
$$

并把观测方向改为 $-x$，可知 $H(x)=\int(1-\langle x,u\rangle/4)^{-1}d\sigma(u)$ 为常数。故 $\int H\,d\sigma=0$。因 $|\langle x,u\rangle|/4\le1/4$，几何级数一致绝对收敛，可以逐项积分。展开内积的幂得到

$$
0=\sum_{m=0}^\infty 4^{-m}
  \sum_{i_1,\ldots,i_m=1}^d
  \left(\int u_{i_1}\cdots u_{i_m}\,d\sigma(u)\right)^2.
$$

每一项都非负，故任意次数的混合矩都为零。坐标多项式包含常数并分离球面上的点，由 [Stone–Weierstrass 定理](https://web.math.utk.edu/~afreire/teaching/m562s26/Stone_Weierstrass_proof.pdf) 在连续函数空间中一致稠密。因此 $\mu,\nu$ 对全部连续函数的积分相同，从而是相同的 Borel 概率测度。证毕。

上述论证与[利用核嵌入区分概率测度的研究](https://jmlr.org/papers/v12/sriperumbudur11a.html)有关。这里另外要求同一个函数能产生满足三角不等式的方向成本。本文未作新颖性优先权主张。

**与原九倍关系的衔接。** 沿任意直线取 $\mu=p\delta_e+(1-p)\delta_{-e}$，$0<p<1$。因 $k(1)=0,k(-1)=2$，有

$$
C_\mu(e)=\varepsilon+2(1-p),\quad C_\mu(-e)=\varepsilon+2p.
$$

对这类非单点分布可以取 $\varepsilon=0$，此时两个方向的到达时间比 $A_\mu(-e)/A_\mu(e)=p/(1-p)$。当 $p=0.9$，比值为九。原文 C.2 的绝对读数需要再乘共同因子 $1/(2\sqrt{p(1-p)})$。当 $\varepsilon>0$ 时，比值改为 $(\varepsilon+2p)/(\varepsilon+2(1-p))$。基准项在时差中抵消。若允许单点分布且要保证距离严格为正，应保留 $\varepsilon>0$。

## 4　运动钟相对静止钟的累计时差

到达时间涉及信号传播。若希望直接比较钟自身的走速，还要指定钟的计时规则。以静止钟速率为一，对速度 $v$ 满足 $F_\mu(v)<1$ 的运动钟规定

$$
\frac{d\tau}{dt}=\sqrt{1-F_\mu(v)^2}.
$$

这给出一种方向相关的计时规则。此处不需要假定它来自光滑的洛伦兹二次型。取固定的 $T>0$ 和 $0<s<1/(\varepsilon+2)$，各运动钟沿任意方向 $n$ 保持速度 $sn$，与原点的静止钟同时归零。在同一坐标时刻 $T$ 比较读数，得到

$$
\Delta_\mu(n)=T\left[1-\sqrt{1-s^2 C_\mu(n)^2}\right].
$$

**定理 3　运动钟等价性。** 在上述额外规则下，

$$
\boxed{\mu=\nu\ \Longleftrightarrow\ d_\mu=d_\nu\
\Longleftrightarrow\ \Delta_\mu=\Delta_\nu.}
$$

**证明。** 同一方向的成本可以逐点恢复为

$$
C_\mu(n)=\frac{\sqrt{1-(1-\Delta_\mu(n)/T)^2}}{s}.
$$

由命题 1 的界，根号内非负，且取非负平方根可恢复原成本。再用定理 2 即可。证毕。

## 5　一个可验证的宏观平均机制

设 $U_1,\ldots,U_N$ 是依分布 $\mu$ 独立抽取的方向。每个样本向每个观测方向 $n$ 贡献一次成本 $k(\langle n,U_j\rangle)$。将这些贡献取平均，得到经验方向成本 $C_N$。它满足与维数无关的估计

$$
\mathbb E\sup_n |C_N(n)-C_\mu(n)|\le \frac{5}{4\sqrt N}.
$$

**证明。** 将 $k(t)=\tfrac{15}{4}\sum_{m\ge0}(-t/4)^m-3$ 展开，常数项在作差时消失。记 $M_m=\mathbb E U^{\otimes m}$，$\widehat M_m$ 为相应样本均值。张量的欧氏范数满足 $\|U^{\otimes m}\|=1$。独立性给出 $\mathbb E\|\widehat M_m-M_m\|^2=(1-\|M_m\|^2)/N\le 1/N$。把每一阶矩差与单位张量 $n^{\otimes m}$ 作内积，再取上确界和期望，得到上界 $\tfrac{15}{4}\sum_{m\ge1}4^{-m}/\sqrt N=5/(4\sqrt N)$。证毕。

该极限对应对方向成本取平均的程序。若仅把随机位移相加，样本平均只趋向平均方向。还需独立证明某个具体随机程序的实际传播时间服从这里的成本规则。

## 6　精确等价与有限精度

取平面圆周分布 $d\mu_m=(1+\rho\cos m\theta)d\theta/(2\pi)$，$m\ge1$，$0<\rho<1$。它与均匀分布的总变差距离始终为 $\rho/\pi$。但 $\cos^j(\theta-\phi)$ 只含不超过 $j$ 阶的频率，故在与均匀分布比较时，成本展开中所有 $j<m$ 项都消失。于是

$$
\|C_{\mu_m}-C_{\mu_0}\|_\infty \le 5\rho\,4^{-m},
\qquad
\|G_{\mu_m}-G_{\mu_0}\|_\infty \le 10D\rho\,4^{-m}.
$$

这说明即使概率分布有固定差异，时差曲线也能非常接近。区分这对候选分布可能需要指数小的绝对误差。表示该量级需要的二进制小数位数只按 $m$ 线性增长。实际取得这些位需要多少计算，仍取决于访问模型。

固定有限个观测方向也无法识别全部圆周分布。给定 $M$ 个成本读数，任取 $M+2$ 个不同的候选原子方向。每个方向对应一个由常数一和 $M$ 个核值构成的列向量。这些向量线性相关，关系系数之和为零。分别将正系数和负系数的绝对值归一化，就得到两种不同而观测完全相同的分布。到达时差由成本相减得到，不能解除这种歧义。

因此，此处解决的是任意有限维中全方向数据的唯一性问题。受限表示下能否以多项式成本读出求解所需的信息，以及位置或历史依赖的场能否从边界观测恢复，仍需分别研究。

## 7　形式化范围与复核

| 内容 | 对应 Lean 定理或引理 |
|---|---|
| 实际单位球面、任意 Borel 概率测度、核的显式公式 | `dot_small`、`kernel_formula`、`response_eval` |
| 全部方向的成本相差同一常数时，概率仍然唯一 | `kernel_unique`、`law_identified`、`probabilityCostGap` |
| 正齐次性、上下界、三角不等式、严格正性 | `homogeneous`、`cost_bounds`、`travel_triangle`、`directed_distance` |
| 概率、距离和球面到达时差等价 | `probabilityDistanceTime` |
| 运动钟时差反演及等价性 | `clock_recovers_cost`、`probabilityDistanceClock` |
| 给定双点分布的期望公式时，两方向的单位成本 | `antipodal_cost` |

[方向概率与唯一性证明](AllDirections.lean)和[距离与时钟证明](OpticalDistance.lean)使用 Lean 4.19.0 和 mathlib v4.19.0。共 42 个定理与引理，[公理审计](AuditDirections.lean)和[编译记录](directions-verification.txt)列出全部依赖。第 5、6 节的附加推导未计入此数。

在本目录使用已配置的 Lean 工具链复核，首次运行需要取得 mathlib 依赖。原论文的默认 Lake 构建目标仍为 LightField。下列命令单独检验本附稿。

```sh
lake update
lake exe cache get
lake env sh -ec '
  B=$(mktemp -d)
  export LEAN_PATH="$B:$LEAN_PATH"
  lean -DwarningAsError=true -o "$B/AllDirections.olean" AllDirections.lean
  lean -DwarningAsError=true -o "$B/OpticalDistance.olean" OpticalDistance.lean
  lean -DwarningAsError=true AuditDirections.lean
'
```
