# 从方向概率到度量，再到时钟差

本目录对应论文附录 C.2。主定理为 [LightField.lean](LightField.lean) 中的 `probabilityMetricTime`。它在给定坐标、度量规则和测量方案下证明了可逆性。这里的“等价”指三种数据可以相互区分同一族模型。度量的选择本身是一项建模假设。

## 1　两方向、恒定概率场的主定理

取单位速度参数 $c=1$。只允许向上或向下，概率分别为 $p$ 和 $1-p$，其中 $0<p<1$。定义 $b=2p-1$，取论文原有的度量

$$
g_p=-dt^2+dx^2+(dy-b\,dt)^2.
$$

两只钟从同一点同时归零，保持坐标速度 $(0,s)$ 和 $(0,-s)$。固定 $T>0$、$s>0$，在相同的坐标时刻 $T$ 读取各自累计的固有时间。定义带符号的差

$$
\Delta_p=T\left[\sqrt{1-(s-b)^2}-\sqrt{1-(s+b)^2}\right].
$$

两条轨迹都满足因果条件，当且仅当 $s\le 2\min(p,1-p)$，见 `admissibleIff`。对实际走动的两只钟取严格不等式即可。等号时允许一条零长度轨迹，其固有时间为零。若要求 $s=1$，只能取 $p=1/2$。因此比较钟的坐标速度与度量里的常数 $c$ 要分别指定。

**定理**　设 $p,q$ 都满足上述速度约束。同一坐标系中有

$$
p=q\quad\Longleftrightarrow\quad g_p=g_q
\quad\Longleftrightarrow\quad \Delta_p=\Delta_q .
$$

这里比较的是度量矩阵相等。对于常数 $b$，变换 $y'=y-bt$ 可消掉交叉项。如果容许各自改变坐标和测量装置，就不能根据这个定理主张两个空间具有不同的内在曲率。

**证明要点**　由 $g_{ty}=-b$ 可恢复 $p$。记两只钟的速率为 $r_+,r_-$，令 $d=r_+-r_-=\Delta_p/T$、$S=r_++r_-$。展开二次型得到

$$
dS=4sb,\qquad S^2+d^2=4(1-s^2-b^2).
$$

消去 $b$ 得到

$$
(4s^2+d^2)S^2=4s^2[4(1-s^2)-d^2].
$$

已知 $d$，因 $s>0$ 且 $S\ge 0$，上式唯一确定 $S$，进而确定 $b=dS/(4s)$ 和 $p=(1+b)/2$。反向代入即得。只保留时间差的绝对值会混淆 $p$ 和 $1-p$。

对应引理依次为 `verticalMetricIff`、`clockProduct`、`clockSquares`、`clockSumIdentity`、`probabilityMetricClock`、`accumulatedDiff` 和 `probabilityMetricTime`。对于随时间变化的共同概率场，`variableFaster` 在两条路径每一刻都看到相同概率、钟速连续且始终严格偏上的条件下证明了累计时间的顺序。

## 2　九比一出现在哪里

**运动钟**　令 $p=0.9$，$s=0.1$。两只钟的走速为 $\sqrt{0.51}$ 与 $\sqrt{0.19}$，向上运动的钟更快，速率比约为 $1.64$，见 `ninetyTen`。

**静止接收钟**　另取固定坐标位置 $y=\pm D$ 的两只钟，$D>0$，在 $t=0$ 同步归零。这两只钟自身走速相同。沿度量的两条竖直零长度射线发送信号，坐标速度为 $2p$ 和 $-2(1-p)$。以 $A,B$ 分别记上、下接收钟在收到信号时的读数，则

$$
A=D\sqrt{(1-p)/p},\qquad B=D\sqrt{p/(1-p)},\qquad
\frac BA=\frac p{1-p},\qquad AB=D^2.
$$

因此 $p=0.9$ 时，下方收到信号的读数是上方的九倍。给定 $G=B-A$ 也能恢复概率

$$
p=\frac12\left(1+\frac{G}{\sqrt{G^2+4D^2}}\right).
$$

见 `nullDirections`、`hitReceivers`、`stationaryTimelike`、`readingBalance`、`nineFoldArrival`、`readingProduct`、`probabilityMetricGap` 和 `recoverFromGap`。零长度射线自身的固有时间为零。这里额外假定信号沿该度量的零长度射线传播。没有把这些射线认定为随机游走的样本路径或其平均轨迹。

## 3　四方向为何有反例

按右、左、上、下排列的两个概率向量

$$
(0.45,0.45,0.05,0.05),\qquad(0.05,0.05,0.45,0.45)
$$

都给出漂移 $(0,0)$，从而产生完全相同的原度量。水平跃迁的总概率却分别为 $0.9$ 和 $0.1$。见 `baseEqIff`、`collision`、`noRecovery` 和 `noUniqueLaw`。此外，沿各自的平均漂移运动，两只钟在相同坐标时长内都累计 $T$，见 `driftClock` 和 `driftElapsed`。

可以另行选取正的水平概率和 $H=p_R+p_L$，以 $-H^2dt^2$ 代替第一项 $-dt^2$。在 $H>0$ 的子域中，新度量能够编码完整概率向量，随漂移运动的钟速为 $H$，见 `encodedInjective`、`encodedClock` 和 `encodedGap`。这项额外选择指定了一个优先轴。它没有证明单个时差能恢复一般四方向概率。

## 4　核验与边界

本次使用 Lean 4.19.0 与 mathlib v4.19.0，在临时依赖环境中直接编译主文件，再导入编译结果执行 [Audit.lean](Audit.lean)。[verification.txt](verification.txt) 记录了源文件摘要及各定理的公理依赖。50 个定理均只依赖 Lean 的标准公理 propext、Classical.choice 和 Quot.sound。

在已安装 elan 且可下载依赖的环境中，从本目录用 Lake 复核可运行

```sh
lake update
lake exe cache get
lake build LightField
lake env lean -DwarningAsError=true LightField.lean
lake env lean -DwarningAsError=true Audit.lean
```

本证明从给定的概率向量和附录 C.2 的度量公式开始。附录 C.1 的随机过程收敛、一般位置依赖场的逆问题、输出 token 的实际计算成本、NP 与 RP 的复杂性结论均不在本次形式化范围内。
