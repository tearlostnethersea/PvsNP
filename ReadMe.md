# 光域模型下的 NP 搜索与 RP 判定

## 论文

[阅读匿名稿](paper/LightField.pdf) · [Word 版](paper/LightField.docx) · [Markdown 源稿](paper/LightField.md)

正文研究如何合并路径、恢复证书和选取接受分支。第 10 节列出开放问题，附录 C 的定理 C.2 讨论如何从信号到达时差恢复两方向模型的方向概率。

## 固定模型与方向选择

[研究附稿](research/FixedPolicy.md) · [每位一次前向的读出算法](research/policy_readout.py) · [37 项审计](formal/policy-verification.txt) · [附稿、实现与证明包](paper/FixedPolicy-Lean.zip)

若每步能读取二进制首选和固定的 $K$ 类标签，按已发生的偏离与接受次数更新读出概率，无需预知答案或增加单次生成的前向次数。对 $m$ 位历史，有限精度实现的命中率至少为最佳固定分组表的 $1/[2(m+1)^K]$。附稿还给出固定概率精度下的关键岔路判据，以及增加 token 后的多数读出界。

## Lean 形式化证明

[定理与复核步骤](formal/README.md) · [证明源文件](formal/LightField.lean) · [公理审计](formal/Audit.lean) · [验证记录](formal/verification.txt) · [随文附件](paper/LightField-Lean.zip)

附录 C 的到达时差对应 `probabilityMetricGap`，运动钟的累计时间差对应 `probabilityMetricTime`。形式化验证覆盖指定模型中的数学命题，P、RP 与 NP 的关系仍是开放问题。

## 全方向推广研究附稿

[任意有限维方向概率、光学距离与时钟差](formal/AllDirections.md) · [Lean 验证记录](formal/directions-verification.txt) · [附稿与证明包](paper/AllDirections-Lean.zip)

这份独立附稿讨论单位球面上的任意方向分布。附稿使用有向光学距离，区分信号到达时间与运动钟的累计时间，原匿名稿保留附录 C.2 的两方向模型。

## 逐步生成与首次命中研究附稿

[从黑箱条件概率到逐步光域传播](formal/TokenFlow.md) · [Lean 验证记录](formal/flow-verification.txt) · [附稿与证明包](paper/TokenFlow-Lean.zip)

给定每个上下文的 token 概率，按概率切分初始区间，比较输出路径的概率与光域的区间长度。附稿区分第几步到达、分支分配量和实际运行时间。

## 连续光域与概率时钟研究附稿

[连续时空的构造与命中质量](formal/ContinuousFlow.md) · [局部 Lean 验证记录](formal/continuous-verification.txt) · [附稿与证明包](paper/ContinuousFlow-Lean.zip)

在光滑的洛伦兹度量中，以同心球面读出离散符号，用全部正确区域的总光量衡量独立重启的成功率。附稿区分了全局纸笔证明与 15 项局部形式化结论。

## 连续光域续稿与群系形成

[连续光域续稿](formal/ContinuousFlowII.md) · [10 项审计](formal/continuous2-verification.txt) · [续稿与证明包](paper/ContinuousFlowII-Lean.zip)

两层按顺序分别累加概率，若父映射单调且每个父节点的质量等于其子节点的质量和，则同一初始读数必选中相容的父子节点。区间内部仍可改变密度和分群。

[光域何时必然分群？](paper/ClusterFormation.md) · [43 项审计](formal/clusters-verification.txt) · [工作稿、证明与算法包](paper/ClusterFormation-Lean.zip)

在固定圆周读出和目标质量下，工作稿给出任意正阈值的最小命中群系数。Lean 已验证有序布局上的圆周分量下界，光滑达到构造为纸笔证明。[仿射读出笔记](research/AffineGaps.md)给出一类无需枚举目标即可计算该数值的算法。

[逐格约束、计数归约与查询下界](research/FixedCells.md) · [有序布局证明](formal/ClusterBounds.lean) · [自适应查询证明](formal/QueryBound.lean)

固定目标和验证器后，一类成功率恒为 $1/2$ 的采样器仍能使最小命中群系数等于满足赋值数加一。若只能查询局部条件概率，区分一个和两个群系需要指数级查询。给出公式源码时，后一界不适用。

研究进展、验证步骤与待证事项见[交接文档](HANDOFF.md)。

## 研究工具

[算术张量几何（Arithmetic Tensor Geometry）](research/ArithmeticTensorGeometry.md) · 用第 5 节的相等性公式说明何时可以用张量下界分析路径合并，以及哪些结论仍需单独证明。

## 早期实验归档

[实验说明](archive/experiments/ReadMe.md) · [群系与路径概率](archive/experiments/Clusters.md) · [四向跃迁与光学度量](archive/experiments/Geometry.md)

网页、脚本和测试保存在 `archive/experiments/`。复现实验时先进入该目录，再按实验说明运行命令。阅读论文和复核 Lean 证明均无需运行这些实验。
