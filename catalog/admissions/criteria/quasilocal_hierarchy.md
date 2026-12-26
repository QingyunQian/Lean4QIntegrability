# 判据收录评估 · `quasilocal_hierarchy`

> 2026-12-26 · gpt-6.3-astra · xhigh · GPT 建议仅供参考，由审核人决定是否收录。

## 按原文收录

建议独立收录。投稿给出了量词完整、可形式化的有限链准局域判据。整个对易空间上的相对指数逼近界能排除局域成分相消造成的虚假独立性，适用于压缩空间和无统一有限作用程的链族。已有严格局域层级蕴含本判据，逆向一般不成立，且本判据可以与无高阶局域荷同时成立。文献提供了直接相关的指数加权排除定理，但投稿的完整定义属于项目原创。其可积标签限于所定义的守恒量意义，不保证热力学完备性。未发现阻碍收录的定义问题。

**收录前必须解决**

无

**待审核人裁决**

无须额外裁决

## 逐项评估

| 评估项目 | 结论 | 建议类别 | 建议 |
|---|---|---|---|
| 形式化 | 适合形式化。现有物理链族、压缩局域空间和归一化迹已经覆盖主要输入。可用存在逼近元的平方范数不等式精确替换距离下确界。 | 建议改进 | 保留投稿的数学定义。Lean 实现优先使用平方范数版本，并建立正交投影和指数加权分解两种等价表述。 |
| 适用范围 | 投稿的适用域明确且比来源文献更宽。保留了指数局域逼近和精确守恒的含义，改变了平移密度、广延性及热力学独立性的要求。 | 无 | 维持现有范围。将来扩展单点空间或几何时，分别说明局域空间的定义和物理解释。 |
| 文献应用 | 未找到以投稿完整量词直接命名并使用该判据的论文。已有严格局域层级可推出若干正例，一篇新预印本的有限环排除定理可推出一个实质性反例。 | 建议改进 | 可在来源说明中补充 Prosen 的边界区别及有限环指数加权排除定理，分别标明原文结论与项目推论。 |
| 判据关系 | 严格局域对易层级蕴含投稿，逆向即使在共同适用域也不成立。两类无高阶局域荷判据均不能普遍排斥投稿。 | 无 | 独立保留 ID。优先登记严格局域层级到投稿的蕴含及作用域包含，避免自动继承旧层级的互斥关系。 |
| 假设的必要性 | 统一指数界、中心化、物理空间上的精确对易及独立方向计数是核心。固定单点空间属于项目建模约定，平移不变性和热力学正方差无需补入。 | 无 | 保留核心量词。允许通过等价定理简化冗余条件，避免把特定转移矩阵方法的假设写进适用范围。 |
| 代表性案例 | 原有测试正确，尤其是候选空间失效与整条判据失效的区分。建议增加一个真正无统一有限作用程的正例、一个嵌入敏感例和一个压缩模型正例。 | 建议改进 | 优先将标量、相消、零维与一维、指数尾和压缩对角模型写成 Lean 测试。完整模型结论另行登记。 |
| 收录价值与必要性 | 具备独立收录价值，当前自然语言版本达到学术收录要求。现有严格局域及旧密度定义无法完整表达其内容。 | 无 | 建议按原文独立收录，由审核人决定。后续形式化与文献补强可独立开展。 |

<details><summary>详细论证与文献依据</summary>

### 形式化

一、直接实现。以 `Criterion (PhysicalChainFamily b)` 为主接口。`applicable` 要求固定维数至少为二、尺寸无上界、每个允许尺寸的物理基非空、哈密顿量自伴。正尺寸和等距性已经由系统类型提供。`property` 依次量化正整数 n、正实数常数、阈值、允许尺寸及其见证空间。采用 `Submodule ℝ (H.Phys L hL)`，额外要求成员全部满足 `Matrix.IsHermitian`，用 `Module.finrank ℝ` 计算维数。逼近空间仍使用复子模 `H.localSpace L hL k`。须保留实子空间与复逼近空间的区别。

二、建议的等价公式。保留条件 1、2，把条件 3 连同外层常数量化改为存在 K>0、0<ρ<1，使每个合格尺寸的同一个 V 满足

∀ A∈V，∀ k∈ℕ，∃ D∈Wₖ，hsSquared(A−D) ≤ Kρᵏ hsSquared(centered A)。

正向取 K=C²、ρ=exp(−2μ)。物理空间有限维且非零，Wₖ 是闭线性子空间，归一化 HS 内积正定，最近点存在。取最近点后平方即可。反向由下确界不超过任一见证距离并开方，取 C=√K、μ=−log(ρ)/2。这里不需要热力学极限。若希望 D 自伴，可替换成 (D+D†)/2，因 Wₖ 对取伴随封闭，误差不增。不能要求 D 同时守恒。

三、正交基版本。令 E=spanℝ{I,H}，m=n+dimℝE−1。可把 V 缩至维数恰为 n+dimℝE 的子空间。其无迹部分有 m 个 HS 正交归一的自伴基向量 Fᵢ，要求两两对易且包含中心化能量于其张成空间。原界立即给出每个 Fᵢ 的界。反向若这些正交基各自满足 δₖ(Fᵢ)≤C exp(−μk)，则由三角不等式和 Cauchy–Schwarz，任意组合的相对误差至多 √m C exp(−μk)。由于 m≤n+1，可统一使用 √(n+1)C。这是存在常数意义下的双向等价。一般线性独立生成元不能替代正交基。

四、指数加权版本。令 Pₖ 为到 Wₖ 的 HS 正交投影，Δᵣ=Pᵣ−Pᵣ₋₁。两种目录边界下 W₀=ℂI，W_L 为全物理算符空间，后一事实由 X=JAJ† 可得。于是 δₖ(A)²=Σ_{r>k}‖ΔᵣA‖²。投稿等价于存在 ν>0、K>0，对整个 V 一致成立 Σ_{r=1}^L exp(2νr)‖ΔᵣA‖²≤K‖Â‖²。加权界直接给出尾界。反向取 0<ν<μ，利用 ‖ΔᵣA‖≤δ_{r−1}(A) 后求几何级数即可。此版本直接连接文献中的指数权重，压缩情形应使用嵌套子空间投影，不能假设压缩后的 Pauli 字仍正交。

五、实现边界。`Core/Physical/Locality.lean` 中的 `LocalChargeScope` 多要求最终有限作用程，不能整体复用。`Core/Quasilocal/Density.lean` 和 `Charges.lean` 定义的是旧周期密度及方差条件，复用它们会改变谓词。现有模型与判据配对还要求同一系统类型，普通链可使用 `toPhysical` 拉回定义。以上是源码核对和数学推导，本次没有编译新谓词或运行 Lean 验收。

- 🟣 **GPT 独立推导** 有限维投影、平方范数、正交基和指数加权表述均与投稿双向等价，必要时允许调整统一常数和衰减率。 catalog/criteria/quasilocal_hierarchy.md 第 9–64 行，条件 1–3
- 🟣 **GPT 独立推导** 物理链族已经提供等距嵌入与压缩局域子模，并有单调性及单位元成员引理。 Lean4QIntegrability/Core/Physical/Family.lean PhysicalChainFamily、localSpace、localSpace_mono、one_mem_localSpace
- 🟣 **GPT 独立推导** 可直接复用归一化物理迹、平方范数及中心化定义。 Lean4QIntegrability/Core/Physical/Thermodynamic.lean normalizedTrace、hsSquared、hsSquared_eq、hsSquared_nonneg、centered、centered_hermitian
- 🟣 **GPT 独立推导** 旧 Charges 对能量要求正极限方差，未表达本次投稿。 Lean4QIntegrability/Core/Quasilocal/Charges.lean Independent、Charges、Charges.energy，另见同目录 Density.lean 的 QL

库内依据　[`QuasilocalHierarchy`](../../../catalog/criteria/quasilocal_hierarchy.md) · [`CompressedLocalConservedQuantityHierarchy`](../../../catalog/criteria/compressed_local_conserved_quantity_hierarchy.md) · [`LocalConservedQuantityHierarchy`](../../../catalog/criteria/local_conserved_quantity_hierarchy.md)

### 适用范围

[Ilievski 等的原文](https://arxiv.org/pdf/1603.00440v2#page=7)第 2.1 节以固定有限单点维数的张量积链、无限温度迹和局域密度的平移和为起点。式 (2.7) 及其后文字要求广延方差和非零局域重叠，式 (2.8)–(2.9) 对正交密度分量施加指数衰减。作者讨论开边界，并说明周期与扭转边界的处理。式 (2.10) 还讨论充分聚类的其他状态。[Sanatani 等](https://arxiv.org/html/2411.02163v1#S4)第 IV 节讨论的是短程系统的局域荷刻画及其完备性问题。

投稿固定边界和嵌入，允许位置及长度依赖的系数、任意约束、任意作用程、稀疏无界尺寸集。每个允许尺寸的物理空间都必须非零。逼近由物理迹衡量，所有对易关系在物理空间上检验。无需物理空间保持循环平移，也无需全空间代表保持物理子空间。指定非恒等满射酉嵌入时同样使用该嵌入。

清单中五个模型均可在各自登记边界上进入此适用域。`SpinHalfNearestNeighbor`、`SpinOneNearestNeighbor`、`XXZ` 已形式化，可经恒等嵌入处理。前两者周期尺寸从 2 开始，开链从 1 开始。XXZ 的 `staggeredField` 只检验正偶数尺寸，且 hₛΔ≠0。`RydbergBlockade4` 和 `AlternatingPXP` 仍为 proposed，分别取周期 L≥6 和偶数 L≥6，使用阻塞基的自然嵌入。后者的对数哈密顿量没有预设一致有限作用程，因而尤其适合本判据。`goldenRatio`、`nonGolden` 均在范围内，其真值尚未确定。

可以进一步允许随位置变化的有限单点维数，只需相应改写张量积和区间局域空间。若允许局域维数随长度无限增长，单点本身就可能贡献任意多方向，物理解释发生变化。推广到一般图、无限维玻色空间或以 Gibbs 态取代归一化迹，还需新几何、有限性或忠实性条件，不能直接宣称与本条等价。

- 🔵 **文献证明** 来源采用中心化 HS 内积、广延性、局域重叠及正交密度的指数衰减，并讨论边界和一般聚类态。 [第 2.1 节，第 6–8 页，式 (2.1)–(2.10)](https://arxiv.org/pdf/1603.00440v2)
- 🔵 **文献证明** 短程模型中无穷多个局域守恒量与足以指定本征态之间存在逻辑差距。 [第 4 节最后两段](https://arxiv.org/html/2411.02163v1#S4)
- 🟣 **GPT 独立推导** 五个模型的尺寸、物理空间和哈密顿量均与投稿适用条件相容，适用性本身不决定真值。 PROJECT_STATUS.jsonl 第 1–5 行及各自 spec 的 Hamiltonian、Physical constraint、Parameters and subdomains
- 🟣 **GPT 独立推导** 普通链和阻塞链已有保持局域空间的物理链族适配。 Lean4QIntegrability/Core/Physical/Adapters.lean ChainFamily.toPhysical、BlockadeFamily.toPhysical 及各自的 toPhysical_localSpace

库内依据　[`QuasilocalHierarchy`](../../../catalog/criteria/quasilocal_hierarchy.md) · [`SpinHalfNearestNeighbor`](../../../catalog/models/spin_half_nearest_neighbor.md) · [`SpinOneNearestNeighbor`](../../../catalog/models/spin_one_nearest_neighbor.md) · [`XXZ`](../../../catalog/models/xxz.md) · [`RydbergBlockade4`](../../../catalog/models/rydberg_blockade4.md) · [`AlternatingPXP`](../../../catalog/models/alternating_pxp.md)

### 文献应用

下表中“投稿成立／失败”表示依据所列结果再作数学推导。仅有相关守恒量构造或数值外推时，保留其证据强度。

|模型|参数|边界|判定|证据类型|文献定位|
|---|---|---|---|---|---|
|自旋 1/2 XXZ|零场，Δ∈ℝ|周期|投稿成立|库内严格局域层级已验收，再由包含关系推出|[Sanatani 等](https://arxiv.org/html/2411.02163v1#S3)表 1，结合下列 Lean 目标|
|自旋 1/2 XXX|Δ=1，零场|自由开边界|投稿成立，允许只保留偶阶荷|局域层级构造及库内验收|[Grabowski–Mathieu](https://arxiv.org/pdf/hep-th/9604079v2#page=2)第 1–2 节，式 (2.14)|
|自旋 1/2 XXZ|Δ=cos(πl/m)，0&lt;l&lt;m，互素|周期或固定扭转|精确对易的准局域族，周期零场另有上述正例|解析构造，单凭该复算符族尚需核对自伴化与统一独立性|[Prosen](https://arxiv.org/pdf/1406.2258#page=9)式 (46)–(47)、定理 1、第 7 节式 (76)–(80)|
|同一 XXZ|同上|自由开边界|该文 Z 算符含边界对易余项，不能直接充当投稿见证|严格边界恒等式|[Prosen](https://arxiv.org/pdf/1406.2258#page=7)式 (35)–(37)、定理 1|
|自旋 1/2 XXX|零场，辅助自旋 s、实谱参量 t|周期|构造与局域荷对易的新准局域荷|解析与数值混合，原文主导谱性质严格证明至 s≤3/2|[Ilievski–Medenjak–Prosen](https://arxiv.org/pdf/1506.05049#page=2)式 (5)–(8)，式 (17) 后说明|
|自旋 1 ZF|q=exp(iπl/m)，互素，1≤l&lt;m/2|周期|支持准局域荷及输运结论，投稿完整真值未由该文确定|解析构造，关键谱条件含数值验证|[Piroli–Vernier](https://arxiv.org/pdf/1601.07289#page=13)式 (1)–(6)、(39)、(70)、(77) 后的条件 (iii)|
|XXZ 加次近邻 ZZ|Δ=Δ₂=0.5，非零扭转通量|扭转环|数值支持除能量与总磁化外无额外准局域荷，投稿失败未获证明|有限尺寸数值，L=10…18|[Mierzejewski 等](https://arxiv.org/pdf/1412.6974#page=3)式 (1)、图 1 及正文|
|混合场 Ising|J hₓ h_z≠0|周期及自由开链|严格有限程非平凡荷被排除，投稿真值未知|严格解析排除，仅及有限范围|[Chiba](https://arxiv.org/pdf/2307.16703v3#page=10)第 III、V 节，式 (11)、(132)|
|特殊构造的 d=64 自旋链|第 5、24 节作用程至多四的扩充族，按第 28 节选定同一组系数|有限周期环|投稿在 n=2 失败|预印本定理 G 加独立推导|[Hexagon 2612.02299v1](https://hexagonmath.org/pdf/2612.02299v1#page=98)第 24 节式 (24.1)，第 28 节|

最后一行的推导尤其相关。定理 G 对任意 ν>0，断言所有与 H_L 对易且正交于 I、H_L、N_L 的非零算符，其指数加权平方范数与原平方范数之比的下确界趋于无穷，其中 N_L 为上步数。若投稿 n=2 成立，则 V_L 比 spanℝ{I,H_L} 至少多两维，在 V_L 中再施加与 N_L 正交仍有非零无迹方向。其加权比由形式化一节的等价估计一致有界，矛盾。这里使用有限环定理 G，不能仅从该文无限链主定理 A1 得到结论。该文是 2026 年 12 月 15 日发布的 [Hexagon v1 预印本](https://hexagonmath.org/2612.02299v1)，页面披露主要由 AI 生成、人工理解部分内容。本次核对了定理、模型条件及证明收尾，未独立重证全部 127 页论证，宜单独标明证据成熟度。

投稿引用的 `Sanatani2026b` 与[期刊正式署名](https://journals.aps.org/prb/abstract/10.1103/8l6f-z1jm)一致，所链接 arXiv v1 的第一作者署名为 Mizuki Yamaguchi。可同时给出期刊链接方便核查。检索因本地 paperlink 技能文件无读取权限，采用网页检索并核对原文，未使用其他审核意见。

- 🟢 **Lean 已验证** 周期 XXZ 在 zeroField 全部实各向异性上满足严格局域对易层级。 [`XXZ_LocalConservedQuantityHierarchy_periodic_zeroField`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_periodic_zeroField.json)
- 🟢 **Lean 已验证** 自由开边界 XXX 满足严格局域层级。 [`XXZ_LocalConservedQuantityHierarchy_openFree_xxx`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_openFree_xxx.json)
- 🔵 **文献证明** 根单位易平面 XXZ 的周期及扭转构造精确守恒，开链构造有边界余项。 [式 (35)–(37)、(46)–(47)，第 5 节定理 1，第 7 节](https://arxiv.org/pdf/1406.2258)
- 🔵 **文献证明** XXX 的转移矩阵族对易，原文明确限定其严格谱证明的辅助自旋范围。 [第 2–3 页，式 (5)–(8)、(17) 及随后说明](https://arxiv.org/pdf/1506.05049)
- 🟡 **数值证据** ZF 构造的主导本征值条件 (iii) 在 m≤10 的样本上得到数值检查。 https://arxiv.org/pdf/1601.07289 第 13 页，式 (77) 后
- 🟡 **数值证据** 次近邻扰动 XXZ 的相关矩阵谱随尺寸衰减，不能据此断言任意位置依赖见证均不存在。 https://arxiv.org/pdf/1412.6974 第 2–4 页，图 1 及其前后讨论
- 🔵 **文献证明** 混合场 Ising 的排除定理针对至多半链的严格局域守恒量。 [第 III 节式 (11)，第 V 节式 (132)](https://arxiv.org/pdf/2307.16703v3)
- 🔵 **文献证明** Hexagon 预印本定理 G 声明特选有限环模型中，正交于三个已知方向的精确守恒量之指数权重一致发散。 [第 98 页定理 G、式 (24.1)，第 112–114 页证明及参数选择](https://hexagonmath.org/pdf/2612.02299v1)
- 🟣 **GPT 独立推导** 在该预印本定理 G 成立的条件下，投稿 n=2 必失败。 实维数余量与指数加权等价式

库内依据　[`QuasilocalHierarchy`](../../../catalog/criteria/quasilocal_hierarchy.md) · [`XXZ`](../../../catalog/models/xxz.md) · [`SpinHalfNearestNeighbor`](../../../catalog/models/spin_half_nearest_neighbor.md) · [`SpinOneNearestNeighbor`](../../../catalog/models/spin_one_nearest_neighbor.md) · [`LocalConservedQuantityHierarchy`](../../../catalog/criteria/local_conserved_quantity_hierarchy.md) · [`XXZ_LocalConservedQuantityHierarchy_periodic_zeroField`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_periodic_zeroField.json) · [`XXZ_LocalConservedQuantityHierarchy_openFree_xxx`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_openFree_xxx.json) · [`SpinHalfNearestNeighbor_NoHigherLocalCharges_openFree_isingMixed`](../../../catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_openFree_isingMixed.json) · [`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingMixed`](../../../catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingMixed.json)

### 判据关系

以下用 Q 表示投稿，L 表示普通严格局域层级，CL 表示压缩严格局域层级，N、CN 分别表示普通和压缩的无高阶局域荷。所有跨系统类型的关系均先通过相应物理链族适配。

|方向或关系|前提|依据及状态|
|---|---|---|
|L ⇔ CL|普通链，J=I|局域空间逐级相等，两条自然语言条件相同。CL 仍为 proposed|
|L ⇒ Q，CL ⇒ Q|各自适用域，同一边界和嵌入|取前 n 个精确范围见证，见下方证明。新增推导|
|scope(L)=scope(N) ⊆ scope(Q)|普通链，两种已登记边界|前一等式已验收。后者去掉最终有限作用程要求|
|scope(CL)=scope(CN) ⊆ scope(Q)|使用相同物理链族|自然语言定义直接比较，前两条尚未形式化|
|Q ⇏ L，Q 与 N 可同时成立|普通有限程链，允许位置依赖|下方断开混合场 Ising 块例|
|Q ⇏ CL，Q 与 CN 可同时成立|给定压缩嵌入，有限程|下方单激发子空间例|
|Q 与 N 覆盖周期 SpinHalfNearestNeighbor.all|该模型全参数域|已验收 L、N 覆盖，再用 L ⇒ Q。不能由覆盖推出互斥|
|GeneralizedReshetikhinCondition ⇒ ThreeLocalConservedQuantity ⇒ Q|第二步限周期 SpinHalfNearestNeighbor.all|已有一般第一步与该模型的严格层级蕴含。一般反向需双侧单射和二阶唯一性|
|ThreeLocalConservedQuantity ⇒ Q 的 n=1 子条件|其适用域|三阶自伴荷在范围二之外。一般维数的任意多方向仍需证明|
|ReshetikhinCondition、RegularTwoParameterRMatrix ⇒ ParametrizedReshetikhinCondition|周期，各自适用域|两条箭头已验收。继续到 L 的一般带条件关系仍为 waiting|
|上述 Reshetikhin 类条件 ⇒ Q|若另有严格层级定理，或对应模型已验收该层级|普通及参数化版本的知识库论证要求严格相互作用双侧单射及允许长度一时 H₁ 自伴。一般广义版本还要求二阶唯一性，文档明确为猜想|
|HokkyoNonintegrability ⇒ N|周期，满足该判据自身前提|已验收。尚无到 ¬Q 的一般推论|
|ConstrainedReshetikhinCondition ⇒ Q 的 n=1 子条件|规定的周期阻塞链|修正荷非平凡、范围至多 2r−1。取自伴实部或虚部之一仍非平凡。完整层级未知|
|Q 与旧 Core.Charges 不等价|普通周期环已经足以区分|标量能量通过 Q，违反旧能量正方差要求|

作用域还应注意普通和参数化 Reshetikhin 条件对允许的 H₁ 不加限制。若 H₁ 非自伴，它们的适用域不能直接包含于 Q。RegularTwoParameterRMatrix 已自行要求 H₁ 自伴。严格局域判据的适用域包含是严格的，长程指数尾正例见代表性案例。

**蕴含证明。** 设精确范围依次为 k₁<⋯&lt;kₙ，取能量最终范围界和前 n 个阈值的最大值。对应荷同长同时存在。非平凡线性关系中最大范围荷不可能被其余较小范围荷及 I、H 消去，故模去 I、H 后独立。取这些算符的实张成空间，整个空间落入 W_{kₙ}。任取 μ>0、C=exp(μkₙ)，小于 kₙ 时以中心化所减标量逼近，其余范围误差为零。

**普通链分离例。** 取允许长度 L=m²，在自由开链上切成 m 个长度 m 的互不耦合混合场 Ising 块，每块 J=hₓ=h_z=1。H 是各块能量之和，最终范围二。m 个块能量互相对易且独立，每个固定 n 在 m≥n+1 后满足 Q。对固定 k，取 m>2k。按每块算符空间分解为标量与无迹部分，将任意 k 局域守恒量正交分解为仅涉及单块、或涉及两个相邻块的分量。各分量在与 H 取交换子时保持所属分解。跨块分量只支撑在接缝两侧的窄条内。若最左非平凡格为 i，则左侧 ZZ 键迫使该分量与 Zᵢ 对易，可写成 IᵢA+ZᵢB。其交换子的 Yᵢ 分量只来自非零横场，故 B=0，与最左格非平凡矛盾。单块分量由 Chiba 的开链定理落在 I 与块能量的张成中。因此 N 成立，L 失败。该模型具有位置依赖的断键，不属于库中均匀最近邻模型的全参数覆盖定理。

**压缩链分离例。** 物理基只取恰有一个激发的 L 个字。压缩后的 nⱼ 是各基态投影。取 H=Σ j nⱼ，编号 j=1,…,L，谱简单且 r=1。所有守恒量都是对角算符，全部属于 W₁，故 CN 成立，CL 失败。实对角空间维数 L，Q 成立。反过来，若只保留首格自由、其余固定为空，H=0，则 W₁ 已有非标量方向，CN 失败，物理维数恒为二又使 Q 失败。这也排除了任意压缩链上的普遍二分覆盖。

- 🟣 **GPT 独立推导** 严格层级的不同精确范围保证模去能量和单位元后独立，一致有限范围给出整个实空间的指数界。 catalog/criteria/compressed_local_conserved_quantity_hierarchy.md 条件 1–3，另见 catalog/criteria/local_conserved_quantity_hierarchy.md
- 🟢 **Lean 已验证** 周期普通严格层级和无高阶局域荷判据适用范围相同。 [`LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_periodic`](../../../catalog/results/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_periodic.json)
- 🟢 **Lean 已验证** 自由开链上两条严格局域判据适用范围相同。 [`LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_openFree`](../../../catalog/results/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_openFree.json)
- 🟢 **Lean 已验证** 周期均匀最近邻自旋 1/2 模型的全部参数由 L 与 N 覆盖。 [`LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor_periodic`](../../../catalog/results/LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor_periodic.json)
- 🟢 **Lean 已验证** 周期均匀最近邻自旋 1/2 模型上，确切三阶荷蕴含严格局域层级。 [`ThreeLocalImpliesHierarchyOnPeriodicSpinHalf_periodic`](../../../catalog/results/ThreeLocalImpliesHierarchyOnPeriodicSpinHalf_periodic.json)
- 🟢 **Lean 已验证** 广义 Reshetikhin 条件蕴含三阶荷。 [`GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic`](../../../catalog/results/GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic.json)
- 🟢 **Lean 已验证** 反向由三阶荷推出广义条件需要已登记的附加前提。 [`ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic`](../../../catalog/results/ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic.json)
- 🟢 **Lean 已验证** 普通 Reshetikhin 条件蕴含参数化条件。 [`ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic`](../../../catalog/results/ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic.json)
- 🟢 **Lean 已验证** 正则双参数 R 矩阵蕴含参数化条件。 [`RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition_periodic`](../../../catalog/results/RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition_periodic.json)
- 🟢 **Lean 已验证** Hokkyo 判据蕴含无高阶严格局域荷。 [`HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic`](../../../catalog/results/HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic.json)
- 🟢 **Lean 已验证** 单个均匀混合场 Ising 开链满足无高阶严格局域荷。 [`SpinHalfNearestNeighbor_NoHigherLocalCharges_openFree_isingMixed`](../../../catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_openFree_isingMixed.json)
- 🔵 **文献证明** 分块例所用的每个开链块在范围不超过半链时只有单位元和能量的线性组合。 [第 V 节，Result for OBC，式 (132)](https://arxiv.org/pdf/2307.16703v3)
- 🟣 **GPT 独立推导** 断开块例与单激发例分别证明普通和压缩共同适用域内的严格分离。 本节两项分离例
- ⚪ **猜想或未知** 三个一般 Reshetikhin 类条件到局域层级的带前提关系在清单中均为 waiting，不能按已验收关系传递。 PROJECT_STATUS.jsonl relations 中三条 waiting 登记

库内依据　[`QuasilocalHierarchy`](../../../catalog/criteria/quasilocal_hierarchy.md) · [`LocalConservedQuantityHierarchy`](../../../catalog/criteria/local_conserved_quantity_hierarchy.md) · [`CompressedLocalConservedQuantityHierarchy`](../../../catalog/criteria/compressed_local_conserved_quantity_hierarchy.md) · [`NoHigherLocalCharges`](../../../catalog/criteria/no_higher_local_charges.md) · [`NoHigherCompressedLocalCharges`](../../../catalog/criteria/no_higher_compressed_local_charges.md) · [`ThreeLocalConservedQuantity`](../../../catalog/criteria/three_local_conserved_quantity.md) · [`GeneralizedReshetikhinCondition`](../../../catalog/criteria/generalized_reshetikhin_condition.md) · [`ReshetikhinCondition`](../../../catalog/criteria/reshetikhin_condition.md) · [`ParametrizedReshetikhinCondition`](../../../catalog/criteria/parametrized_reshetikhin_condition.md) · [`RegularTwoParameterRMatrix`](../../../catalog/criteria/regular_two_parameter_r_matrix.md) · [`HokkyoNonintegrability`](../../../catalog/criteria/hokkyo_nonintegrability.md) · [`ConstrainedReshetikhinCondition`](../../../catalog/criteria/constrained_reshetikhin_condition.md) · [`SpinHalfNearestNeighbor`](../../../catalog/models/spin_half_nearest_neighbor.md) · [`LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_periodic`](../../../catalog/results/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_periodic.json) · [`LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_openFree`](../../../catalog/results/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_openFree.json) · [`LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor_periodic`](../../../catalog/results/LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor_periodic.json) · [`ThreeLocalImpliesHierarchyOnPeriodicSpinHalf_periodic`](../../../catalog/results/ThreeLocalImpliesHierarchyOnPeriodicSpinHalf_periodic.json) · [`GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic`](../../../catalog/results/GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic.json) · [`ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic`](../../../catalog/results/ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic.json) · [`GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf_periodic`](../../../catalog/results/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf_periodic.json) · [`ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic`](../../../catalog/results/ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic.json) · [`RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition_periodic`](../../../catalog/results/RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition_periodic.json) · [`HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic`](../../../catalog/results/HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic.json) · [`SpinHalfNearestNeighbor_NoHigherLocalCharges_openFree_isingMixed`](../../../catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_openFree_isingMixed.json) · [`GeneralizedReshetikhinConditionImpliesLocalConservedQuantityHierarchy_periodic`](../../../catalog/knowledge/generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) · [`ReshetikhinConditionImpliesLocalConservedQuantityHierarchy_periodic`](../../../catalog/knowledge/reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) · [`ParametrizedReshetikhinConditionImpliesLocalConservedQuantityHierarchy_periodic`](../../../catalog/knowledge/parametrized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md)

### 假设的必要性

**不可随意删除的条件。** 无界尺寸集排除选取超过所有尺寸的阈值造成的空真。非零物理空间保证归一化迹有定义。等距性保证压缩保单位，压缩局域空间形成包含标量的嵌套序列。指定嵌入固定了局域性的物理含义。若任由见证选择嵌入，哈密顿量的局域性可能被全局换基改变。

精确守恒与两两对易承担不同要求。只要求分别与 H 对易会允许非阿贝尔对称性生成元。自伴实空间给出可联合测量的可观测量。若改成复线性空间，需要额外要求对取伴随封闭，才能由 X=(X+X†)/2+i(X−X†)/(2i) 恢复等价的实自伴部分。一般非正规对易族不能直接这样处理。

常数须在每个固定 n 下对所有充分大 L、所有 k 和全部方向统一。放宽为逐 L 选常数时，有限链在 k≥L 已能精确表示任何算符，条件将失去局域性筛选能力。只检验生成元会遗漏指数小扰动经线性组合放大的方向。若以未中心化范数作尺度并同时检验整个含 I 的 V，原条件其实仍等价，因为 Â∈V 且 δₖ(A)=δₖ(Â)。显式中心化可以避免在逐生成元实现时把任意标量偏移误算为局域贡献。

把 H 纳入统一界是实质假设。若只要求其他荷与 H 对易，H=Z^{⊗L} 会因所有 Zⱼ 都守恒而通过。允许 n 依赖的 C、μ 是保留任意严格局域层级作为充分条件的自然选择。要求所有 n 共用常数会加强定义，现有蕴含证明不能直接沿用。

**可等价放宽。** k=0 可删除后把 C 增至至少 1。两种目录边界下只需检查 0≤k&lt;L。阈值可随 n 单调增大，不需要见证空间嵌套。要求 I∈V 可通过给中心化见证空间补上 I 实现。固定长度上归一化迹与普通迹诱导的范数只差同一正因子，只要中心化仍用归一化平均，距离比不变。

**范围约定。** 所有允许长度均自伴是合理的物理与项目声明要求。仅要求最终自伴虽不改变大尺寸检验，却会改变 `not_applicable` 的归类。固定 d≥2 可以在更一般数学框架放宽，d=1 且物理空间非零时判据必失败。平移对称、转移矩阵解析性、谱隙、根单位参数、正极限方差、作用程有界均来自其他定义或证明方法。指数衰减改成幂律会改变判据。

- 🟣 **GPT 独立推导** 整个含单位元的空间上，中心化尺度和未中心化尺度给出等价判定。 catalog/criteria/quasilocal_hierarchy.md 条件 1、3，利用 Â∈V 和 I∈Wₖ
- 🟣 **GPT 独立推导** 若 H 不受统一逼近界约束，全链 Pauli 字会通过大量单点守恒量绕过对能量的局域性要求。 catalog/criteria/quasilocal_hierarchy.md 第 88–89 行测试
- 🔵 **文献证明** 开放 XXZ 的准局域密度衰减可以与非零边界交换子并存，支持区分准局域性及精确守恒。 [第 3 节式 (35)–(37) 及第 5 节定理 1](https://arxiv.org/pdf/1406.2258)

库内依据　[`QuasilocalHierarchy`](../../../catalog/criteria/quasilocal_hierarchy.md) · [`LocalConservedQuantityHierarchy`](../../../catalog/criteria/local_conserved_quantity_hierarchy.md) · [`CompressedLocalConservedQuantityHierarchy`](../../../catalog/criteria/compressed_local_conserved_quantity_hierarchy.md)

### 代表性案例

|案例|投稿判定|理由及测试价值|
|---|---|---|
|普通自旋 1/2 环，H 为标量|成立|I 与 n 个单点 Z 构成 n+1 维见证。检验能量与单位元线性相关的分支|
|H=Z₀，候选 Q′=H+exp(−L)Z^{⊗L}|候选空间失败，链族成立|相消产生完整 Pauli 字。另取 Z₁,…,Zₙ 即可通过|
|H=Z^{⊗L}|失败|k=L−1 时能量的相对距离恒为 1。长作用程仍在范围内|
|H=Z₀+exp(−L)Z^{⊗L}|成立|取 I、H、Z₁,…,Zₙ。中心化后各方向正交，k≥1 的相对尾界至多 exp(−L)，k≥L 为零|
|H=Z₀+L⁻¹Z^{⊗L}|失败|能量在 k=L−1 的相对误差为 1/√(L²+1)，不受任何固定正指数控制|
|同一物理 H=Z₀，改用满射酉嵌入 J，满足 JHJ†=Z^{⊗L}|恒等嵌入成立，所给 J 下失败|两者谱重数相同，存在该酉映射。固定嵌入确实影响判定|
|任一允许尺寸物理空间为零，或尺寸集有界|不适用|违反适用域，即使异常只发生在阈值以下也一样|
|任意大允许尺寸物理维数为一|失败|适用但 n=1 无额外方向。一般地，联合对角化给出 dimℝV≤dimℂHphys，故物理维数必须趋于无穷|
|RydbergBlockade4.diagonal，a=b=k=0|成立，独立推导|压缩 nⱼ 与 H 全部对角，H∈W₄。真空及每个单激发态证明 I、n₀,…,n_{L−1} 独立，取它们与 H 的张成即可|
|XXZ.zeroField|周期成立，自由开链亦可由模型分支推出|周期有直接验收。开链 Δ=0、1 分别为 XX、XXX，其余对应 J=diag(1,1,Δ)、b=0 的 xxzAxialField。开链全域结论属于组合推导|
|XXZ.staggeredField，正偶数 L，hₛΔ≠0|适用，真值未知|两边界严格层级均已验收为失败，无高阶严格局域荷均成立，尚不足以排除指数尾|
|AlternatingPXP.goldenRatio 或 nonGolden|适用，真值未知|需要完整对数能量与整个守恒空间的尺寸一致估计|

还可用下述更强的长程正例说明新判据的独立内容。普通链尺寸 D=2^L，令 P 为均匀叠加态的秩一投影，U=I+(i−1)P，H₀=Σ_{j=0}^{L−1}2^{-j}Zⱼ，H=UH₀U†。H₀ 谱简单。取所有对角自伴算符中由 I、Zⱼ 张成的子空间并整体用 U 共轭。对任一原对角成员 A，有 ‖UAU†−A‖₂=2D⁻¹ᐟ²‖Â‖₂，由对易子 [P,A] 的矩阵元直接求和可得。故对 1≤k&lt;L，以 A 作逼近即可取 C=2、μ=log(2)/2，整个空间通过。

另一方面，每个与 H 对易的自伴算符都是 U diag(dₓ) U†。若其属于 Wₖ，则汉明距离超过 k 的矩阵元为零。比较 x,y 和 y,x 两个矩阵元，利用系数 i−1 的虚部非零，得到 dₓ=dᵧ。L≥k+2 时，距离大于 k 的边构成连通图，因为翻转全部位和翻转除某一位外的全部位可合成单比特翻转。因此固定 k 下最终只有标量守恒量。该例通过投稿，严格有限程判据对其能量不适用。它也揭示归一化 HS 范数允许物理维数中占比极小的全局扰动，不能把结论升级为算符范数准局域性。

- 🟣 **GPT 独立推导** 原文测试及指数尾、幂律尾、酉嵌入测试均可由 Pauli 字正交性严格判定。 catalog/criteria/quasilocal_hierarchy.md 第 81–90 行及本节扩展案例
- 🟣 **GPT 独立推导** 阻塞链对角子域在整个参数范围内通过投稿。 catalog/models/rydberg_blockade4.md Hamiltonian、Physical constraint、diagonal 子域
- 🟢 **Lean 已验证** 零场周期 XXZ 有严格局域层级。 [`XXZ_LocalConservedQuantityHierarchy_periodic_zeroField`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_periodic_zeroField.json)
- 🟢 **Lean 已验证** 开边界 XX 有严格局域层级。 [`XXZ_LocalConservedQuantityHierarchy_openFree_xx`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_openFree_xx.json)
- 🟢 **Lean 已验证** 开边界 XXX 有严格局域层级。 [`XXZ_LocalConservedQuantityHierarchy_openFree_xxx`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_openFree_xxx.json)
- 🟢 **Lean 已验证** 开边界均匀最近邻自旋 1/2 的 xxzAxialField 子域满足严格层级。 [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_openFree_xxzAxialField`](../../../catalog/results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_openFree_xxzAxialField.json)
- 🟢 **Lean 已验证** 交错场 XXZ 周期边界的严格层级不成立。 [`XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField.json)
- 🟢 **Lean 已验证** 交错场 XXZ 自由开边界的严格层级不成立。 [`XXZ_LocalConservedQuantityHierarchy_openFree_staggeredField`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_openFree_staggeredField.json)
- ⚪ **猜想或未知** 交错场 XXZ 以及 AlternatingPXP 两个分支的投稿判定尚无清单验收或本次查到的充分证明。 PROJECT_STATUS.jsonl XXZ.staggeredField、AlternatingPXP.goldenRatio、AlternatingPXP.nonGolden
- 🟣 **GPT 独立推导** 均匀叠加态秩一共轭构造给出通过投稿、但没有非标量固定范围守恒量的长程链族。 本节最后两段

库内依据　[`QuasilocalHierarchy`](../../../catalog/criteria/quasilocal_hierarchy.md) · [`XXZ`](../../../catalog/models/xxz.md) · [`SpinHalfNearestNeighbor`](../../../catalog/models/spin_half_nearest_neighbor.md) · [`RydbergBlockade4`](../../../catalog/models/rydberg_blockade4.md) · [`AlternatingPXP`](../../../catalog/models/alternating_pxp.md) · [`LocalConservedQuantityHierarchy`](../../../catalog/criteria/local_conserved_quantity_hierarchy.md) · [`NoHigherLocalCharges`](../../../catalog/criteria/no_higher_local_charges.md) · [`XXZ_LocalConservedQuantityHierarchy_periodic_zeroField`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_periodic_zeroField.json) · [`XXZ_LocalConservedQuantityHierarchy_openFree_xx`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_openFree_xx.json) · [`XXZ_LocalConservedQuantityHierarchy_openFree_xxx`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_openFree_xxx.json) · [`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_openFree_xxzAxialField`](../../../catalog/results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_openFree_xxzAxialField.json) · [`XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField.json) · [`XXZ_LocalConservedQuantityHierarchy_openFree_staggeredField`](../../../catalog/results/XXZ_LocalConservedQuantityHierarchy_openFree_staggeredField.json) · [`XXZ_NoHigherLocalCharges_periodic_staggeredField`](../../../catalog/results/XXZ_NoHigherLocalCharges_periodic_staggeredField.json) · [`XXZ_NoHigherLocalCharges_openFree_staggeredField`](../../../catalog/results/XXZ_NoHigherLocalCharges_openFree_staggeredField.json) · [`Lean4QIntegrability.PauliWord.rangeLE_eq_span`](../../../Lean4QIntegrability/Knowledge/Pauli/Locality.lean) · [`Lean4QIntegrability.PauliWord.coeff_eq_zero_of_not_within`](../../../Lean4QIntegrability/Knowledge/Pauli/Locality.lean)

### 收录价值与必要性

清单共列 5 个模型、12 条判据，其中 8 条已形式化、4 条为 proposed。投稿是此次清单中的 proposed 条目，draft=false，没有已登记的 Lean 边界或对应验收命题。另有 192 条 verified 直接命题、37 条 verified 推论以及 28 条 verified 关系，不能将这些数量解释为投稿已获验证。

独立价值有三方面。第一，从精确作用程改为距离衰减，能处理能量本身带无限作用程尾部的系统，并给出可直接否定判据的定量条件。第二，以整个对易空间为检验单位，排除了逐生成元逼近造成的假独立性。第三，物理嵌入和物理迹使阻塞空间、非平移不变系统及普通链共享一条规则。

已有 L 与 CL 只能表达固定精确范围严格增长的层级。N 与 CN 控制严格局域交换子核，无法检测其附近是否存在精确守恒的长尾方向。旧 `Core.Quasilocal` 还要求周期密度及极限方差。三者均不能仅靠现有判据的逻辑组合完整恢复投稿。将其仅作为知识库中的蕴含定理收录，也会失去直接向新模型提出准局域存在或排除命题的接口。

需要保留对物理含义的限定。该定义允许方向随长度改变、允许分块能量、允许非广延荷、允许归一化 HS 意义下微小的全局扰动。这些现象与投稿明确选择的量词一致。其标签表达一种守恒量意义的可积性，不自动给出 Bethe 可解性、输运结论、广义 Gibbs 系综完备性或与所有不可积标签互斥的分类。原文已经说明原创改动、旧条件的区别和本征态限制。

依据贡献指南，自然语言投稿可以先于 Lean 和模型结果登记。双语正文、适用范围、量词、测试及来源说明均已具备。未发现需要改变定义、拆分 ID 或缩小范围的实质问题。

- 🟣 **GPT 独立推导** 投稿已有完整自然语言表述，项目允许在形式化之前独立收录该阶段成果。 catalog/criteria/README.zh.md 开头提交要求、何时另立判据、来源与依据
- 🟣 **GPT 独立推导** 清单中该 ID 为 proposed，空边界映射表示尚无登记实现，未发现关联 verified 目标。 PROJECT_STATUS.jsonl 第 14 行及 claims、derived、relations 各组
- 🟣 **GPT 独立推导** 严格局域层级与投稿可以在共同适用域产生不同判定，且旧方差条件排除投稿允许的标量能量。 catalog/criteria/quasilocal_hierarchy.md 第 94–100 行及本报告判据关系、代表性案例
- 🔵 **文献证明** 守恒量数量与本征态完备性之间的区别在来源文献中明确提出。 [第 4 节末段](https://arxiv.org/html/2411.02163v1#S4)

库内依据　[`QuasilocalHierarchy`](../../../catalog/criteria/quasilocal_hierarchy.md) · [`LocalConservedQuantityHierarchy`](../../../catalog/criteria/local_conserved_quantity_hierarchy.md) · [`CompressedLocalConservedQuantityHierarchy`](../../../catalog/criteria/compressed_local_conserved_quantity_hierarchy.md) · [`NoHigherLocalCharges`](../../../catalog/criteria/no_higher_local_charges.md) · [`NoHigherCompressedLocalCharges`](../../../catalog/criteria/no_higher_compressed_local_charges.md) · [`AlternatingPXP`](../../../catalog/models/alternating_pxp.md) · [`RydbergBlockade4`](../../../catalog/models/rydberg_blockade4.md)

</details>

<details><summary>后续研究建议（不影响收录，不自动登记）</summary>

| 建议研究的命题 | 已有证据 | 库内现状 | 研究价值 | 优先级 |
|---|---|---|---|---|
| 建立 L ⇒ Q、CL ⇒ Q 及相应作用域包含定理，并将周期均匀最近邻自旋 1/2 的现有覆盖关系传递到 Q 与 N。 | 严格范围过滤给出模去单位元和能量后的线性独立性，取有限个阈值的最大值即可得到统一界。清单已有严格层级与 N 的覆盖验收。 | 数学推导完成。Q、CL 尚无登记实现，跨系统类型需物理链族适配。 | 能将大量已有严格层级正例转化为新判据的结果，并避免重新证明每个模型。 | 高 |
| 形式化指数加权正交分解与相对距离界的等价性，并建立有限维已知守恒空间的统一排除引理。 | 嵌套正交投影的勾股分解给出双向估计。[有限环定理 G](https://hexagonmath.org/pdf/2612.02299v1#page=98)提供直接应用。 | 库中已有压缩局域子模和 HS 平方范数，尚无对应判据或加权排除定理。预印本长证明仍需独立核查。 | 提供严格反例的通用接口，尤其适合区分有限范围排除和真正准局域排除。 | 高 |
| 证明普通周期张量积链上，旧 Charges 对每个 n 成立可推出新判据，并研究压缩链所需的聚类估计。 | 普通链上中心化密度的互不相交平移项正交，半径 r 的平移和范数可按 √(L(4r+1)) 倍单项范数控制。旧正方差条件通过极化给出有限维极限 Gram 矩阵正定，从而获得一致最小特征值下界。 | 已有 Core/Quasilocal 的密度、方差和独立性定义。普通链具备证明路线，任意压缩嵌入的聚类性不能预设。 | 精确说明旧实现可保留的数学成果，并明确来源密度方法转入新判据需要的条件。 | 中 |
| 分别判定 AlternatingPXP 的 goldenRatio、nonGolden 以及交错场 XXZ 的准局域层级。 | 前者的对数能量没有预设一致有限作用程，后者已有严格局域层级失败的两边界验收，但均缺少投稿所需的统一指数估计。 | AlternatingPXP 为 proposed。XXZ 已形式化，交错场仅正偶数尺寸，要求 hₛΔ≠0。新判据真值未知。 | 检验新判据能否揭示现有严格局域分类之外的物理差异。 | 高 |
| 形式化断开混合场 Ising 块和单激发压缩空间的分离例，刻画何种额外条件可能恢复互斥。 | 块能量提供任意多方向，开链排除定理与边界剥离排除高阶严格局域荷。单激发空间的简单谱使交换子核完全落在压缩单点空间。 | 本报告给出独立推导。两例尚未作为模型或命题登记。均匀连通链上的一般互斥问题仍未知。 | 防止错误移植旧判据的互斥关系，并明确可积标签在非均匀和强约束系统中的解释边界。 | 中 |

</details>
