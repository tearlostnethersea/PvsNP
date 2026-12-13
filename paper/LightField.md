% 光域模型下的 NP 搜索与 RP 判定

**摘　要**　把逐符号生成的路径称为光迹，把所有光迹从空前缀出发形成的概率分布称为光域。本文研究如何用光域判定解的存在性、恢复证书和选取接受分支。对给定变量序下跨层变量数至多为 $w$ 的合取范式，逐层合并可在 $2^w\operatorname{poly}(n)$ 位操作内完成计数与证书恢复。进一步，允许合并具有不同合法后缀的前缀。本文给出按实际传播质量加权的误差界，并构造一个固定读入顺序下的例子，使保留一条证书所需的代表数远小于保留全部后缀结构所需的状态数。对一般 NP 问题和 RP 机器，本文分别讨论概率损失与去随机化所要求的误差尺度。一般实例上的高效构造仍是开放问题。

**关键词**　光域模型　布尔可满足性　前缀合并　随机搜索　去随机化

# 1　光域求解的三个问题

给定一个布尔公式，把所有赋值看作从原点分出的路径。每次生成一个二进制符号。路径一旦违反已确定的约束，其质量就进入拒绝状态。完成所有赋值后，是否还有质量留在接受状态？若有，怎样读出一条通过验证的路径？若已知接受路径占有相当大的比例，能否免去随机抽样？

NP 问题的肯定实例具有可在多项式时间内验证的短证书。RP 算法对否定实例绝不接受，对肯定实例以至少一半的概率接受。把接受的随机位串用作证书，可见 $\mathrm{RP}\subseteq\mathrm{NP}$。[^rp] RP 对接受区域大小的保证使我们可以研究如何确定性地选出一条接受路径。

本文从两个方向使用光域。正向传播把许多条历史压缩到少量代表上，向前生成可验证的证书。反向计算从叶端的验证结果出发，逐层刻画每个前缀的成功概率。把两者结合，可以量化合并历史造成的误差。

本文采用统一算法处理所有输入长度，以位操作数衡量成本。构造转移规则、合并状态、数值计算和验证输出均计入总成本。不能把展开所有分支计作一步，也不能免费查询任意精度的光量。附录 C 说明，在均匀的两方向模型中，可以从信号到达时差恢复方向概率，并讨论这一几何表示与计算成本的关系。

\newpage

# 2　从同一原点到接受区域

设输入为 $x$，编码长度 $n=|x|$，证书长度 $m=m(n)$ 受多项式限制。提前结束的证书可按约定填充。给定确定性多项式时间验证器 $V$，接受区域为 $A_x=\{y\in\{0,1\}^m:V(x,y)=1\}$。程序可使用输入、随机位和自身的计算结果。它不预先获得 $A_x$ 的枚举。

## 2.1　光迹、前缀与质量

从整数格原点出发，每步只走一条水平或竖直边，读出落点的一个符号。允许多个格点带有相同标记。记光迹为 $\gamma$，读出的前缀为 $f(\gamma)$。长度为 $k$ 的前缀 $s$ 获得的质量及其递推关系为

$$
\rho_k(s)=\sum_{\gamma:\,f(\gamma)=s}\Pr(\gamma),\qquad
\rho_{k+1}(sa)=\rho_k(s)\,p_x(a\,|\,s).
$$

这里 $\rho_0(\varnothing)=1$，$p_x(a\,|\,s)$ 是在正质量前缀下的条件概率。两式分别体现互斥路径相加和逐步条件概率相乘，与加权自动机的概率求和规则一致。[^paths] 多条光迹可在同一格点相遇而保有不同历史。仅按格点位置相加，可能丢掉验证所需的信息。

每个二进制生成过程都能用上述格点实现。给位置 $(i,j)$ 标记 $i\bmod 2$，原点标记为零。若下一位需翻转则横移，若需保持则纵移，各自在两个方向间等分质量。给定输出串，共有 $2^m$ 条对应光迹。空间维数为二并不限制程序所需的历史存储量。

## 2.2　同一个传播式对应两类判定

均匀分裂时，每个证书串的质量都是 $2^{-m}$。最终进入接受区域的总量精确等于

$$
\Phi_x=\sum_{y\in A_x}\rho_m(y)=2^{-m}|A_x|.
$$

对布尔可满足性问题（SAT），$\Phi_x>0$ 当且仅当存在满足赋值。对给定 RP 机器，把 $y$ 解释为完整随机带，未读取的随机位也计入串长。此时否定实例有 $\Phi_x=0$，肯定实例有 $\Phi_x\ge1/2$。RP 有固定间隔，SAT 的最小正质量可低至 $2^{-m}$。

用线性位数即可精确写出 $2^{-m}$。计算难点在于确定分子是否为零。

\newpage

# 3　正向传播与指数规模路径的合并

令 $F$ 为合取范式，固定变量次序 $x_1,\ldots,x_m$。每个子句在其最后一个变量被赋值时检查，失败的前缀立即被吸收。空子句可在开始时直接判拒。称一个子句跨过第 $k$ 层，是指它同时含有已赋值和未赋值的变量。用 $\operatorname{var}(C)$ 表示子句 $C$ 的变量集。令

$$
B_k=\{x_i:i\le k,\ \exists C,\exists j>k,\ x_i,x_j\in \operatorname{var}(C)\},\qquad
w=\max_{0\le k\le m}|B_k|.
$$

这个参数描述当前变量序下要保留的历史。以下递推是有序二元决策图与有界宽度动态规划思想在光域中的具体写法。[^width]

**命题 1（有界宽度下的精确求解）**　给定上述次序，可以在 $2^w\operatorname{poly}(n)$ 位操作内判定 $F$ 是否可满足，精确计算均匀接受质量，并在可满足时恢复一个满足赋值。

**证明**　将尚未被吸收的前缀按其在 $B_k$ 上的赋值 $u$ 分类，令 $N_k(u)$ 记录每类的前缀数，初值 $N_0(\varnothing)=1$。同类前缀对每个跨层子句中已读变量的取值完全相同，已读完的子句均通过，尚未开始的子句与历史无关。因此它们允许完全相同的后缀。

对每类尝试 $x_{k+1}=a$，其中 $a\in\{0,1\}$。若新读完的子句全部为真，就将 $N_k(u)$ 加入对应的新类。新类只需限制到 $B_{k+1}$，因为 $B_{k+1}\subseteq B_k\cup\{x_{k+1}\}$。归纳可得终层计数恰为满足赋值数。保留每个非空类的一条入边，便能从终层回溯一条合格路径。

每层至多 $2^w$ 类，每类只有两个分支，所有计数均不超过 $2^m$。检查新子句、更新键和整数加法的成本均为输入长度的多项式。终层计数除以 $2^m$ 即得接受质量。证毕。

**变量序的作用。** 对 $F=\bigwedge_{i=1}^{r}(u_i\leftrightarrow v_i)$，把每个等价式展开为两个子句。交替读取 $u_i,v_i$ 时 $w=1$。先读完所有 $u_i$ 再读所有 $v_i$ 时，中间层有 $2^r$ 种互不相同的唯一合法后缀，按后缀集合合并也不能减少这一层的类数。[^order] 两种次序的接受质量同为 $2^{-r}$。第 5 节将回到第二种次序，检验哪些信息可以安全舍弃。

\newpage

# 4　代表前缀传播与加权误差界

若只要求计算总量并交付一个证书，是否仍需保留每种合法后缀？以下采用有限层的代表状态聚合。既有动态规划研究讨论了聚合造成的值函数误差。[^agg] 这里用均匀补全的接受概率作为前缀的值，仅对实际转交的质量累计误差。

令 $h(s)$ 为均匀补全前缀 $s$ 后的接受概率。叶端 $h(y)=V(x,y)$，而

$$
h(s)=\tfrac12[h(s0)+h(s1)],\qquad h(\varnothing)=\Phi_x.
$$

第零层只保留空串，权重为一。每轮先给每个代表分别追加 0 和 1，两个子前缀各继承一半权重。记合并前第 $k$ 层前缀 $s$ 的权重为 $\nu_k(s)$。随后把这些前缀分组，每组保留组内一个真实前缀 $r_k(s)$，并将整组权重交给它。终层不再合并，直接验证所有叶端代表。记通过验证的权重之和为 $\widehat\Phi$。

**定理 1（代表替换的误差）**　对任意上述分组与代表选择，有

$$
\widehat\Phi-\Phi_x
=\sum_{k=1}^{m-1}\sum_s \nu_k(s)\,[h(r_k(s))-h(s)] .
$$

若已知每组 $G$ 内 $h$ 的最大值与最小值之差不超过 $\delta_k(G)$，令 $r_G$ 为该组代表，则

$$
|\widehat\Phi-\Phi_x|\le
\sum_{k=1}^{m-1}\sum_G\delta_k(G)\sum_{s\in G,\ s\ne r_G}\nu_k(s)=E .
$$

**证明**　把当前权重与 $h$ 的乘积求和，记作势函数。根处势为 $\Phi_x$。由父子平均关系，分裂不改变势。一次合并的势变化等于各前缀转交的质量乘以新旧接受率之差，再对该层求和。终层势为 $\widehat\Phi$。累加各层变化得到等式。代表自身的差为零，其余项逐一取绝对值即得上界。证毕。

若 $\Phi_x>E$，必有一个实际保留的完整串通过验证。即使误差界失效，核验通过的串仍是真证书。这个结论不要求程序在选择代表时知道 $h$。如何从输入证明组内误差足够小，是独立的算法问题。

\newpage

# 5　相同的接受率与不同的合法后缀

## 5.1　固定读入次序下的精确压缩

回到第 3 节的相等性公式，仍然先读 $r$ 个 $u$ 位，再读 $r$ 个 $v$ 位。对前 $k\le r$ 个 $u$ 位的任意赋值 $s$，还有 $2^{r-k}$ 种补全 $u$ 的方式。每一种完整的 $u$ 恰有一种合法的 $v$。因此

$$
h(s)=\frac{2^{r-k}}{2^{2r-k}}=2^{-r}.
$$

**推论 1**　按第 4 节的规则，每读入一个 $u$ 位就把两个子前缀合为一组，任取其一作为代表。所有替换均为零误差。读完 $u$ 后，逐位生成 $v$，立即吸收与代表不匹配的分支。被吸收的前缀满足 $h=0$，丢弃它们不改变势。只需保留一个活跃代表，即可找出证书并恢复精确接受质量 $2^{-r}$。

以 $r=2$ 为例。若前两层依次保留 0 和 01，代表 01 的权重为一。随后只保留 $v_1=0$ 和 $v_2=1$，权重依次降到 $1/2$ 和 $1/4$。终端串 0101 通过验证。已经舍弃的 10 需要后缀 10，与 01 所需的后缀没有交集，但两者的补全比例相同。

固定选择代表会改变解的分布，无法保证均匀抽取满足赋值。代表本身仍占用 $O(r)$ 位存储。这里比较的是保留全部后缀行为所需的类数与只保留一个证书时的活跃代表数，不能把单个代表理解为常数位空间。

## 5.2　从可检验的对称性得到零误差

设同层两个前缀为 $s,t$。如果能构造剩余位串上的双射 $\pi$，且对每个后缀 $z$ 都有

$$
V(x,sz)=V(x,t\pi(z)),
$$

那么两前缀的合格补全数相同，可以零误差替换。在相等性公式的前半段，只需把 $s$ 与 $t$ 取值不同的位置所对应的未来 $v$ 位翻转。更一般地，若上式只在至多 $\delta$ 比例的后缀上失效，按均匀后缀取平均就有 $|h(s)-h(t)|\le\delta$。将各前缀与代表直接比较，即可逐项应用定理 1。

这个条件把寻找答案转化为寻找可验证的局部对称性。若检查双射仍需枚举全部后缀，则不能据此得到一般的多项式时间算法。

\newpage

# 6　从传播误差到 NP 搜索与 RP 判定

**推论 2（确定性提取）**　设一个确定性程序在每轮保留至多 $B(n)$ 个代表。若 $B(n)$ 为多项式，分组和代表选择都能在多项式时间内完成，且每个肯定实例满足 $E<\Phi_x$，则该程序在多项式时间内判定语言，并能交付一个接受串。

**证明**　每轮至多生成 $2B(n)$ 个候选前缀。第 $k$ 层的每个权重都是 $2^{-k}$ 的整数倍，分子至多占 $k+1$ 位，所有合并可精确进行。由定理 1，肯定实例的终层接受质量为正。否定实例没有任何通过验证的叶端。只需检查保留的完整串，无须在运行时先计算 $\Phi_x$ 或 $E$。证毕。

对每台给定的 RP 机器，若均能确定性地构造这样的程序，且误差一致小于 $1/2$，便有 $\mathrm P=\mathrm{RP}$。对一般 SAT，根质量可低至 $2^{-m}$。同一常数误差保证不足以覆盖此情形。

**阈值处的反例。** 令 $m=2$，验证器只检查第一位是否为 1。若首层合并两个前缀并保留 0，转交的质量为 $1/2$，组内接受率之差为 1。此时 $E=\Phi_x=1/2$，却没有任何保留的叶端通过验证。由此不能将推论 2 的严格不等号放宽为非严格不等号。

## 6.1　相对误差能否保护微弱信号

在只求一条证书时，不必控制质量增加。设第 $k$ 层的每个替换都满足

$$
h(r_k(s))\ge(1-\eta_k)h(s),\qquad 0\le\eta_k<1 .
$$

用定理 1 的势函数逐层比较，直接得到

$$
\widehat\Phi\ \ge\ \Phi_x\prod_{k=1}^{m-1}(1-\eta_k).
$$

即使右端很小，只要它严格为正，至少有一条保留的叶端路径通过验证。确定性枚举少量代表时，存在性已经足够。若仅随机抽取代表，则还需分析抽中的概率。

**条件的实际难度。** 在某一层把全部候选合成一组，若其中只有一个前缀能补全，上式迫使程序选中它。只需区分零与非零，也可能等同于判断剩余公式的可满足性。因此，不能把相对误差保证当作免费提供的筛选规则。第 5 节的双射提供了一类能从公式结构证明该保证的例子。

\newpage

# 7　独立采样的成功阈值

对固定输入，记 $Q$ 为完整候选串的生成分布，$\Phi=Q(A_x)$，$D=-\ln\Phi$，约定 $-\ln0=+\infty$。独立运行 $R$ 次并逐次验证，至少一次通过的概率 $P_R$ 为 $1-(1-\Phi)^R$。这也是生成任务中多候选评测的单题概率。[^pass] 由并集界与 $1-u\le e^{-u}$ 得

$$
1-e^{-R\Phi}\ \le\ P_R\ \le\ \min\{1,R\Phi\}.
$$

若要求成功率至少为 $2/3$，必要条件是 $R\Phi\ge 2/3$，充分条件是 $R\Phi\ge\ln 3$。当单次成本为多项式时，多项式次独立重启对一族有解输入均足够，当且仅当该族一致满足 $D=O(\ln n)$。

**命题 2（从 NP 搜索到 RP 判定）**　下列两条陈述等价。

**（甲）** 存在统一的随机多项式时间程序及常数 $d>0$，使每个编码长度 $n\ge2$ 的可满足公式都以至少 $n^{-d}$ 的概率得到一个满足赋值。

**（乙）** $\mathrm{RP}=\mathrm{NP}$。

**证明**　由甲，独立重启 $\lceil n^d\ln 3\rceil$ 次并验证即可在有解时以至少 $2/3$ 的概率接受。无解时验证器永不通过。利用 SAT 的 NP 完全性和 $\mathrm{RP}\subseteq\mathrm{NP}$ 得乙。

反过来，乙给出 SAT 的 RP 判定器。使用 SAT 的自归约逐位赋值。[^self] 对 $m\ge1$ 个变量，每一位先尝试置零，对所得公式独立判定 $\lceil\log_2(3m)\rceil$ 次，任一次接受即保留零，否则置一。若当前前缀仍可补全，只有可行的零分支被全部拒绝时才可能走错。此条件概率至多为 $1/(3m)$。对至多 $m$ 个首次出错位置求和，成功率至少为 $2/3$。空赋值可直接检查。证毕。

**量词的限制。** 固定的无目标分布在 $2^m$ 个串中必对某个串分配至多 $2^{-m}$ 的质量。允许程序读取题目后，这个串未必是题目的解。要排除甲，需要对每个统一的随机多项式时间程序和每个常数 $d>0$，找到任意大的可满足实例使 $D>d\ln n$。单个分布的稀释现象不足以给出这个下界。

\newpage

# 8　用条件接受概率引导证书生成

第 4 节的 $h(s)$ 还可以用来构造理想采样分布。在 $h(s)>0$ 时，令

$$
p^*(a\,|\,s)=\frac{h(sa)}{2h(s)},\qquad a\in\{0,1\}.
$$

由父子平均关系，两项和为一。沿合格路径相乘，中间因子抵消，任一合格串获得 $1/|A_x|$ 的质量，其余串的质量为零。这是零方差重要抽样中的条件采样。[^ideal] 直接回传全部 $h$ 值仍可能访问指数多个节点。

## 8.1　近似转移规则的误差如何累计

设参考分布 $R$ 只支持合格串，实际分布 $Q$ 在其支持上为正。定义相对熵 $\mathrm{KL}(R\Vert Q)=\sum_y R(y)\ln(R(y)/Q(y))$，略去零项。

**命题 3（逐层近似的充分条件）**　记 $R_s,Q_s$ 为前缀 $s$ 后的下一位分布。以 $R$ 对各层的前缀取期望，有

$$
\sum_{k=0}^{m-1}\mathbb E_{s\sim R_{1:k}}\mathrm{KL}(R_s\Vert Q_s)
= -\ln Q(A_x)+\mathrm{KL}\bigl(R\Vert Q(\cdot\,|\,A_x)\bigr).
$$

**证明**　把 $R(y)/Q(y)$ 写成条件概率比的乘积，取对数后按前缀分组，即得相对熵的链式法则。[^kl] 在 $R$ 的支持上代入 $Q(y)=Q(A_x)Q(y\,|\,A_x)$，整理即得。由相对熵非负性，左端是成功概率代价的上界。

若 $R$ 在合格串上均匀，则 $R_s$ 即理想分配。若统一高效的采样器对每个有解实例都使左端为 $O(\ln n)$，即满足命题 2 的成功率条件。

**界的局限。** 若所有串都合格，令 $Q$ 把 $1-2^{-m}$ 的质量分给全零串，其余质量均分。此时成功率为一，但均匀参考分布相对于 $Q$ 的相对熵为 $\Theta(m)$。寻找一个解不要求均匀覆盖解集。

\newpage

# 9　从 RP 的接受质量提取随机带

现在给定一台多项式时间的 RP 机器。肯定实例在根节点满足 $h(\varnothing)\ge1/2$。能否利用这段余量，确定性地提取一条接受随机带？以下给出条件期望法的误差版本。[^cond]

**命题 4（逐位提取）**　设机器使用 $m\ge1$ 个独立公平随机位。对实际访问的每个长度 $k$ 前缀，若能确定性地估计两个子节点的接受比例，且

$$
|\widehat h(sa)-h(sa)|\le\varepsilon_k,\qquad
\sum_{k=0}^{m-1}\varepsilon_k<\tfrac14,
$$

则每次选择估计值较大的子节点，最终在每个肯定实例上得到一条接受随机带。

**证明**　设 $a$ 是被选位，$b$ 是使真实比例最大的位。由估计误差界和父节点的平均关系，

$$
h(sa)\ge\widehat h(sa)-\varepsilon_k
\ge\widehat h(sb)-\varepsilon_k
\ge h(sb)-2\varepsilon_k\ge h(s)-2\varepsilon_k .
$$

逐层相加，叶端值至少为 $1/2-2\sum_k\varepsilon_k>0$。叶端验证值只能取零或一，故必为一。否定实例的所有叶端均为零，直接验证不会误接受。证毕。

每层误差取 $1/(8m)$ 已足够。若对每台固定的 RP 机器都能以确定性多项式时间实现这些估计，就有 $\mathrm P=\mathrm{RP}$。直接随机抽样估计子节点仍然需要随机位，不能完成这项去随机化。

## 9.1　与代表合并的关系

第 4 节可以保留多个代表。若只保留一个，就要在两个子节点中做出选择。命题 4 利用比较结果保证真实接受比例不会下降太多，无须构造全树。这里的误差预算来自 RP 肯定实例的常数根质量。

若只知道 $h(\varnothing)>0$，其值可能为 $2^{-m}$。沿用上述证明，需要让总误差小于根质量的一半才能保证成功。这是该充分条件的局限。例如公式 $x_1\land\cdots\land x_m$ 只有全一串合格，根质量恰为 $2^{-m}$，按单位子句直接赋值即可恢复答案。

\newpage

# 10　尚未解决的三个问题

**问题一　怎样在传播过程中识别可合并的历史？** 第 5 节的例子用后缀双射证明两段历史可以互换。在一般公式中，逐个检查所有后缀代价很高。能否从约束结构中构造规模为多项式的代表集，并在每次合并后给出可累计的误差界？特别值得研究的是，哪些可高效识别的变量对称性允许采用这种方法。

**问题二　怎样在未知答案时控制概率损失？** 第 8 节的参考分布可以依赖合格集合，实际程序不能免费获得这个集合。能否根据输入中可检测的局部矛盾，构造可采样的转移规则，并证明对某个仅支持合格输出的参考分布，累积相对熵至多为对数级？附录 A 说明单步熵和平均漂移不足以给出这一保证。

**问题三　怎样稳定提取 RP 的接受分支？** 能否利用相邻前缀之间的结构，确定性地选择一个不会损失过多质量的子节点？命题 4 只需沿一条所选路径控制误差。如果能直接比较两个分支，便不必精确求出两端的质量。

这三个问题都需要区分“存在合适的分组”和“能够找到合适的分组”。若已知一条完整答案，每层只保留它的前缀就足够。只有在分组算法也受时间限制且不预知答案时，代表数和误差界才对求解复杂度有意义。

## 10.1　结论

光域模型把证书搜索写成从同一原点出发的概率传播。对给定次序且 $w=O(\log n)$ 的公式，可以精确合并光迹并恢复证书。只需一个证书时，保留每个合法后缀的要求可以放宽。一般实例仍缺少高效的代表选择规则或概率损失保证。本文未确定 P、RP 与 NP 是否相等。

## Light-Field Propagation for NP Search and RP Decision Problems

**Abstract**　We represent search by probability mass on a tree of output prefixes. We bound the change in acceptance probability when a group of prefixes transfers its mass to one representative. An equality constraint illustrates how to recover a witness without retaining every residual function under a fixed variable order. For randomized search, we relate the success probability to conditional relative entropy. For RP verifiers, we derive a sufficient error budget for deterministic seed selection. Efficient grouping and branch estimation for unrestricted inputs remain open.

\newpage

# 附录 A　相同的漂移与熵可以对应不同的成功率

令 $Z_0=(0,0)$，每步向右、左、上、下之一移动一格，读出落点标记 $f(i,j)=i\bmod 2$。横移翻转上一位，纵移保留上一位，初始标记为零。每个长度为 $m$ 的二进制串恰有 $2^m$ 条路径。所有终点都位于仅含 $2m^2+2m+1$ 个格点的曼哈顿球内。

**命题 A.1（局部统计量的局限）**　对每个 $m\ge 3$，存在两个各自独立同分布步进的格点程序，在每一格点具有相同的平均漂移、方向熵及最大方向概率。给定任意输出历史，它们的下一位熵和最大符号概率也相同。对同一目标串，二者的成功概率之比为 $(m-1)^m$。

**证明**　令 $q=1-1/m$。按右、左、上、下的次序，两个程序的转移概率取为

$$
P=\tfrac12(q,q,1-q,1-q),\qquad Q=\tfrac12(1-q,1-q,q,q).
$$

两者的方向概率互为排列，两个坐标的正负步长相消，因而平均漂移均为零。任一前缀下，翻转与保留的概率分别为 $(q,1-q)$ 和 $(1-q,q)$。选择从 1 开始的交替串作为唯一合格输出。每一步都必须翻转，故

$$
\Phi_P=(1-1/m)^m\longrightarrow e^{-1},\qquad
\Phi_Q=m^{-m},\qquad \Phi_P/\Phi_Q=(m-1)^m.
$$

交换目标为全零串，两个程序的成功率随之互换。证毕。

## A.1　概率集中能说明什么

设有 $K\ge 2$ 个选项，概率向量为 $p$，最大分量为 $C$。令 $H(p)$ 为以自然对数计的香农熵，$h_2(u)=-u\ln u-(1-u)\ln(1-u)$，约定 $0\ln0=0$。把最大项和其余项分组，即得 Fano 不等式在单个分布上的形式。[^entropy]

$$
H(p)\le h_2(C)+(1-C)\ln(K-1).
$$

当 $C<1$ 时，其余选项归一化后的熵至多为 $\ln(K-1)$，均分时取等号。固定 $K$ 时，$C$ 趋于 1 迫使熵趋于零，但命题 A.1 表明，这无法预测搜索成功率。

\newpage

# 附录 A（续）　可行前缀上的概率损失

固定一个有解输入，省略下标 $x$。记 $W_{1:k}$ 为前 $k$ 位。令 $S_k$ 为所有能补全为合格输出的长度 $k$ 前缀。这里的可行性仅由验证规则决定，与程序是否给补全分配正概率无关。定义

$$
E_k=\{W_{1:k}\in S_k\},\qquad \Phi_k=\Pr(E_k),\qquad r_k=\Pr(E_{k+1}\,|\,E_k).
$$

事件从必然事件 $E_0$ 逐层缩小到成功事件 $E_m$。只要各分母为正，条件概率乘法公式给出以下恒等式。这也是稀有事件分层方法的基本分解。[^split]

$$
\Phi_m=\prod_{k=0}^{m-1}r_k,\qquad D=-\ln\Phi_m=\sum_{k=0}^{m-1}(-\ln r_k).
$$

若某层质量降至零，则 $\Phi_m=0$，约定 $D=+\infty$，不再对后续零概率事件取条件概率。$D$ 衡量成功事件的概率代价，不要求对称性或三角不等式。

## A.2　首选符号不可行时的上界

对每个正概率可行前缀 $s$，用固定规则打破并列，记首选符号为 $a_*(s)$，其条件概率为 $C(s)$。在第 $k$ 层，按给定 $E_k$ 的实际前缀分布取平均，定义

$$
b_k=\mathbb E\!\left[C(s)\,\mathbf 1_{\{s a_*(s)\notin S_{k+1}\}}\,|\,E_k\right],
\qquad s=W_{1:k}.
$$

**命题 A.2（集中于不可行分支的代价）**　若 $\Phi_m>0$，则

$$
D\ \ge\ \sum_{k=0}^{m-1}-\ln(1-b_k)\ \ge\ \sum_{k=0}^{m-1}b_k .
$$

**证明**　在前缀 $s$ 后，离开可行集合的条件概率为所有不可行下一符号的概率之和。当首选符号不可行时，该和至少为 $C(s)$。对 $E_k$ 内的前缀加权平均得到 $1-r_k\ge b_k$。逐层取负对数，再用 $-\ln(1-u)\ge u$ 即证。

若有 $L$ 层各自至少有比例 $\eta$ 的条件质量落在首选不可行且 $C(s)\ge c$ 的前缀上，则 $\Phi_m\le(1-c\eta)^L$。命题 A.1 的程序 $Q$ 在每一层都有 $b_k=q$，第一道界恰好取等。相反，程序 $P$ 的首选始终可行，但次选仍会造成损失。由此可见，只统计首选错误会低估总损失。

\newpage

# 附录 B　已知目标与未知答案的区别

考虑一个可直接计算到目标距离的对照问题。取正整数 $r$，群系 A 和 B 分别为以 $(2r,4r)$ 与 $(2r,-4r)$ 为中心、半径为 $r$ 的曼哈顿球。程序从原点先向右一步，此后从 $(X_0,Y_0)=(1,0)$ 开始计时。每次只沿一条格边移动。

**命题 B.1**　若后续按右、左、上、下的顺序以 $(3,1,1,1)/6$ 独立移动，则曾经进入 A 的概率至多为 $2^{-r-1}$。若把所有缩短到 A 核心距离的方向权重乘以 15 后归一化，则在总计 $40r+1$ 步内到达 A 核心的概率至少为 $1-2^{-r-1}$。

**证明**　令 $M_t=2^{Y_t-X_t}$。无指令时，它以 $4/6$ 的概率减半，以 $2/6$ 的概率翻倍，故条件均值不变。在首次进入 A 的时刻 $\tau$ 冻结该量。对每个有限 $T$，冻结后的期望仍为初值。A 内有 $y-x\ge r$，因此

$$
\tfrac12=\mathbb E M_{\min(T,\tau)}\ge 2^r\Pr(\tau\le T).
$$

令 $T$ 趋于无穷即得第一条界。反射纵坐标可得 B 的对应结果。

加入指令后，设 $d_t$ 为当前位置到指定核心的曼哈顿距离，$\sigma$ 为首次到达核心的时刻。在任一非核心点，缩短距离的原始概率 $p$ 至少为 $1/6$。新概率为 $q=15p/(15p+1-p)\ge3/4$。每一步的距离恰好加一或减一。只计算尚未命中的路径，令 $U_t=2^{d_t}\mathbf 1_{\{\sigma>t\}}$，则

$$
\mathbb E[U_{t+1}\,|\,\mathcal F_t]\le\tfrac78 U_t,
\qquad q/2+2(1-q)\le 7/8 .
$$

这里 $\mathcal F_t$ 表示截至该步的历史。由于 $d_0=6r-1$，迭代得

$$
\Pr(\sigma>40r)\le 2^{6r-1}(7/8)^{40r}
=\tfrac12[64(7/8)^{40}]^r<2^{-r-1}.
$$

这两个界描述同一网格上的两套转移规则。二者的最少到达核心步数均为 $6r$。本例以 $r$ 衡量输出尺度，若仅以二进制给出 $r$，输出本身即可长于输入长度的任意多项式。更重要的是，权重更新已知目标坐标。把这一规则迁移到未知解问题，需要另外给出从输入计算进展方向的方法，并计入该方法的成本。

\newpage

# 附录 C　连续极限、度量与时钟

## C.1　宏观漂移能保留什么

先限制到位置和时间足以决定转移概率的情形。令格距与时间步长均为 $\varepsilon$，在时刻 $t_k=k\varepsilon$ 从 $X_k$ 沿四个单位方向 $e_i$ 之一走一步。假设转移概率 $p_i(x,t)$ 光滑，平均漂移 $b=\sum_i p_i e_i$ 对时空变量满足 Lipschitz 条件。设 $X^\varepsilon$ 为折线插值，$X$ 从同一初值出发并满足 $\dot X=b(X,t)$。

**命题 C.1**　对固定 $T$，存在与格距无关的常数 $C_T$，使得

$$
\mathbb E\sup_{0\le t\le T}\|X^\varepsilon(t)-X(t)\|^2\le C_T\varepsilon .
$$

**证明**　从每步位移中减去条件均值 $\varepsilon b(X_k,t_k)$，累加得到鞅 $M_j$。单步条件二阶矩至多为 $\varepsilon^2$。令 $N=\lceil T/\varepsilon\rceil$，由鞅差正交及 Doob 最大不等式，$\mathbb E\max_{j\le N}\|M_j\|^2\le4N\varepsilon^2$。[^doob] 连续解每步欧拉截断误差为 $O(\varepsilon^2)$。记格点时刻误差为 $d_j$，逐步相减并累加可得

$$
d_j\le \max_{i\le N}\|M_i\|+O_T(\varepsilon)+L\varepsilon\sum_{k<j}d_k .
$$

离散 Grönwall 不等式将前两项之和放大至多 $\exp(LN\varepsilon)$ 倍。平方取期望，并利用步间位移至多为 $\varepsilon$，即得结论。

## C.2　度量表示与时间成本

在 $(t,x,y)$ 上取 $d\sigma^2=-dt^2+\|dX-b\,dt\|^2$。该度量的行列式为 $-1$。任一以时间参数化的未来类时曲线在两时刻之间的长度为

$$
\int_0^T\sqrt{1-\|\dot X-b\|^2}\,dt\le T .
$$

漂移解达到等号，因而在自身端点之间是极大化类时测地线。这一表示不唯一。附录 A 的两个程序给出同一个零漂移度量，却有不同的命中概率。一般的历史依赖程序也未必允许仅用二维位置确定漂移。

\newpage

# 附录 C（续）　从到达时差恢复方向概率

限制到上下两个方向，令向上概率为常数 $p\in(0,1)$，向下概率为 $1-p$。此时竖直漂移 $b=2p-1$ 已能确定整个分布。取 $c=1$，将 C.2 的度量写成

$$
g_p=-dt^2+dx^2+(dy-b\,dt)^2.
$$

**定理 C.2　等距接收钟的到达时差。** 在 $(0,D)$ 和 $(0,-D)$ 各放一只相对坐标系静止的钟，其中 $D>0$。两钟在 $t=0$ 同步归零。此时从原点向上、向下各发出一个信号，规定信号沿度量 $g_p$ 的竖直零长度射线传播。记上、下两钟收到信号时的读数分别为 $A$ 和 $B$，令 $G_p=B-A$。则

$$
\frac{B}{A}=\frac{p}{1-p},\qquad AB=D^2,\qquad
p=\frac{1}{2}\left(1+\frac{G_p}{\sqrt{G_p^2+4D^2}}\right).
$$

因此，在固定坐标、距离与同步方式下，对任意 $p,q\in(0,1)$ 有

$$
p=q\quad\Longleftrightarrow\quad g_p=g_q\quad\Longleftrightarrow\quad G_p=G_q.
$$

**证明。** 令 $dx=0$，由零长度条件 $(dy/dt-b)^2=1$ 得上行和下行的坐标速度分别为 $2p$ 和 $-2(1-p)$。两信号所用的坐标时间分别为 $D/(2p)$ 和 $D/[2(1-p)]$。两只静止钟的速率相同，均为 $d\tau/dt=\sqrt{1-b^2}=2\sqrt{p(1-p)}$。将各自的传播时间乘以此速率得

$$
A=D\sqrt{\frac{1-p}{p}},\qquad B=D\sqrt{\frac{p}{1-p}}.
$$

两式相除、相乘得到读数比与乘积。由 $A+B=\sqrt{G_p^2+4D^2}$ 和 $p=B/(A+B)$ 得到反演公式。度量的交叉项系数 $-2b$ 唯一确定 $p$，故三者等价。

**例　九倍到达时间。** 取 $p=0.9$，则 $A=D/3$，$B=3D$。下方接收钟记录的到达时间是上方的九倍。两钟走速相同，九倍差异来自信号的传播时间。

**适用范围。** 这里另行规定了信号的传播路径。C.1 给出的平均轨迹为 $y=bt$，沿该轨迹的钟速恒为一。上述读数比不能直接解释为两个程序生成符号的速率比，也不能用来估计搜索证书所需的位操作数。

**形式化验证。** 随文材料 LightField.lean 中的 probabilityMetricGap、recoverFromGap 和 nineFoldArrival 分别验证了上述等价关系、反演公式和九倍特例。

\newpage

# 附录 C（续）　时钟与方向记忆的作用

**时钟假设。** 若每个程序以速率 $c$ 输出，某方向的选择概率恒为 $p$，那么单位程序分配给该方向的期望输出流量为 $cp$。这没有推出单个程序在该方向上以 $cp$ 的速度前进。若另行规定正时钟速率 $\alpha$，并取静态度量 $-c^2\alpha^2dt^2+d\ell^2$，则沿零长度曲线有 $dt=d\ell/(c\alpha)$。[^lapse] 在宽度为一、内部 $\alpha=e^{-n}$ 的匀质条带上，横穿时间至少为 $e^n/c$。内部度量系数恒定，曲率为零。该耗时来自预设的时钟规则，不能当作计算下界。

## C.3　带方向记忆的构造

设 $u_k$ 为单位方向记忆，$F$ 为有界光滑且 Lipschitz 连续的向量场，$0<\rho<1/2$，格距为 $h$，令 $\delta=\rho h$。取充分小的格距，每步更新

$$
u_{k+1}=\frac{u_k+\delta F(X_k)}{\|u_k+\delta F(X_k)\|},\qquad
p_k(e)=\tfrac14+\tfrac{\rho}{2}e\cdot u_{k+1}.
$$

每个方向概率为正，四项和为一。条件平均位移为 $\delta u_{k+1}$，中心化位移的条件二阶矩为 $h^2(1-\rho^2)$。单位化映射在 $u$ 处的导数为 $I-uu^\top$。展开至一阶，方向更新的余项为 $O(\delta^2)$。对联合状态 $(X,u)$ 重复命题 C.1 的估计，以 $s=k\delta$ 为参数，有限长度内的极限满足

$$
X'=u,\qquad u'=(I-uu^\top)F(X).
$$

若 $F=\nabla\ln a$，其中 $a>0$，则 $(au)'=\nabla a$。对长度泛函 $\int a(X)\|X'\|\,ds$ 取一阶变分，并用欧氏弧长参数化，即得同一方程。[^fermat] 这给出二维共形度量 $a^2(dx^2+dy^2)$ 下的无参数测地线。

例如取 $C=(0,1/2)$，$a(X)=1/(1+\|X-C\|^2)$。从原点沿横轴正向出发，令 $R=5/4$，直接代入可验证 $X(s)=(R\sin(s/R),R[1-\cos(s/R)])$。这个例子说明局部偏好可以使宏观路径弯曲。它只确定典型轨迹，不能从圆弧反推所有离散字符串的概率。

[^rp]: James Aspnes, [*Notes on Computational Complexity Theory*](https://cs.yale.edu/homes/aspnes/classes/468/notes.pdf), Yale University, chap. 11, §11.1.

[^paths]: Cyril Allauzen and Mehryar Mohri, [“N-Way Composition of Weighted Finite-State Transducers,”](https://cs.nyu.edu/~mohri/pub/nway.pdf) New York University, TR2007-902, §2.

[^width]: Antoine Amarilli, Mikaël Monet, and Pierre Senellart, [“Connecting Width and Structure in Knowledge Compilation,”](https://pierre.senellart.com/publications/amarilli2018connecting.pdf) *ICDT* (2018), §5.

[^order]: Somesh Jha, [*Symmetry and Induction in Model Checking*](https://csd.cs.cmu.edu/sites/default/files/phd-thesis/CMU-CS-96-202.pdf) (PhD diss., Carnegie Mellon University, 1996), §2.3, lemma 2.3.1.

[^agg]: Yuchao Li and Dimitri Bertsekas, [“An Error Bound for Aggregation in Approximate Dynamic Programming,”](https://arxiv.org/abs/2507.01324) arXiv:2507.01324 (2025), §1.

[^pass]: Mark Chen et al., [“Evaluating Large Language Models Trained on Code,”](https://arxiv.org/abs/2107.03374) arXiv:2107.03374 (2021), p. 2.

[^self]: Aspnes, [*Notes on Computational Complexity Theory*](https://cs.yale.edu/homes/aspnes/classes/468/notes.pdf), §14.1.2.

[^ideal]: Pierre L’Ecuyer et al., [“Approximate Zero-Variance Importance Sampling for Static Network Reliability Estimation,”](https://doi.org/10.1109/TR.2011.2135670) *IEEE Transactions on Reliability* 60, no. 3 (2011), 590–604.

[^kl]: John Duchi, [*Lecture Notes on Statistics and Information Theory*](https://web.stanford.edu/class/stats311/lecture-notes.pdf), Stanford University, 2023, “Chain rules for information and divergence.”

[^cond]: Anna Karlin, [“Derandomizing via the Method of Conditional Expectation,”](https://courses.cs.washington.edu/courses/cse525/13sp/scribe/lec2.pdf) CSE 525, University of Washington, April 4, 2013, §1.

[^entropy]: Meir Feder and Neri Merhav, [“Relations Between Entropy and Error Probability,”](https://webee.technion.ac.il/people/merhav/papers/entropyerrprob.pdf) *IEEE Transactions on Information Theory* 40, no. 1 (1994), 259–266.

[^split]: Frédéric Cérou et al., [“Limit Theorems for the Multilevel Splitting Algorithm in the Simulation of Rare Events,”](https://informs-sim.org/wsc05papers/077.pdf) *Proceedings of the 2005 Winter Simulation Conference* (2005), 684–685.

[^doob]: Jim Pitman, [“Martingale Inequalities and Convergence Theorems,”](https://www.stat.berkeley.edu/~pitman/s205f02/lecture19.pdf) STAT 205, University of California, Berkeley, lecture 19, theorem 19.2.

[^lapse]: Éric Gourgoulhon, [*3+1 Formalism and Bases of Numerical Relativity*](https://arxiv.org/abs/gr-qc/0703035), 2007, §3.3.

[^fermat]: D. D. Holm, [*Geometric Mechanics of Fermat Ray Optics*](https://www.fields.utoronto.ca/programs/scientific/12-13/Marsden/FieldsSS2-FinalSlidesJuly2012.pdf), Fields Institute, 2012, §2.
