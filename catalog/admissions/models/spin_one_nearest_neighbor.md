# 模型收录评估 · `spin_one_nearest_neighbor`

> 2026-12-26 · gpt-6.3-astra · xhigh · GPT 建议仅供参考，由审核人决定是否收录。

## 按原文收录

建议保留 SpinOneNearestNeighbor 的完整 72 参数族、两种边界和现有 75 个命名子域。无迹偶极矩与四极矩基给出唯一、可重建的哈密顿量，短链及开链端点约定明确。现有其他模型不能表达完整的三态局域空间及其相互作用。清单中该模型已有两种边界、三个子域的 Lean 表述和 19 个已验收结果。原文引用的主要不可积定理与所列参数相符。建议后续补充复轴向耦合的必要条件、守恒场推广和更多判据证明，均不影响本次收录。

**收录前必须解决**

无

**待审核人裁决**

无须额外裁决

## 逐项评估

| 评估项目 | 结论 | 建议类别 | 建议 |
|---|---|---|---|
| 形式化 | 定义完整，参数坐标唯一，适合有限维矩阵和有限支撑算符的 Lean 证明。 | 建议改进 | 保留现有定义。后续增加生成元正交性、参数反演、标准形转换及三格点恒等式的公共引理。 |
| 模型族的选取 | 当前范围自然且足够一般，无须把模型缩减为双线性、反射对称或 U(1) 对称链。 | 无 | 按现有完整参数族收录。特殊端场、扭转、交错耦合及一般自旋作为独立扩展处理。 |
| 模型关系 | 与库中其他四个模型没有同物理空间的逐尺寸重复。存在多个精确内部特化，以及有独立研究价值的扇区映射。 | 建议改进 | 首先登记已命名子域之间的恒等参数特化。将扇区压缩、标量平移、整体缩放和酉共轭分别记录。 |
| 参数空间与子域 | 主参数没有连续冗余，现有分层和命名子域一致。可补充若干已有严格结论的较大子域、交集与退化点。 | 建议改进 | 优先补充复轴向必要条件的违反域、一般均匀场置换链、双线性满秩和截断 Motzkin 子域。保留现有子域 ID。 |
| 文献中的可积性结论 | 周期边界已有大范围严格正、负结果。BLBQ+D、部分轴向模型和 Motzkin 链的排除域明确，开放边界及一般复耦合仍需大量研究。 | 建议改进 | 按定理原有边界和非零条件登记结果。增加 HYC 定理 13 及 Hokkyo 的一般自旋 XYZ 命题，区分 Yang–Baxter 解、局域层级与排除定理。 |
| 已有判据的适用性 | 12 条判据均可明确划分适用范围。现有 19 个已验收结果全部集中于自由自旋和两个秩一子域，其他结论须分开标注来源。 | 后续研究 | 优先登记经典对角、Kitaev、BLBQ 负域、轴向负域及显式正向见证。建立从局域矩阵恒等式到周期链族的公共证明。 |
| 重要数学结构 | 该族同时包含不可约张量、SU(3) 置换、Temperley–Lieb、Onsager 和局域投影分解，可用于研究不同可积性机制及判据间的严格差异。 | 后续研究 | 把生成元分解、投影恒等式、守恒场和局域扇区分解做成可复用知识库引理。 |
| 收录价值与必要性 | 具备独立收录价值，当前自然语言版本达到数学定义和范围要求。 | 无 | 建议按原文收录，后续按子域逐步补充形式化和命题。 |

<details><summary>详细论证与文献依据</summary>

### 形式化

依据 catalog/models/README.zh.md、catalog/sites.md、catalog/boundaries.md，投稿已给出基序、系数、尺寸、方向、约束和分边界测试。Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean 使用 Fin 8 上的实矩阵及实向量，generator 的下标比正文小一，bondDensity 的两个张量因子顺序正确。Core/Lattice/Chain.lean 中 translationSum 按允许起点求和。开链 N=1 仅有 V，周期 N=2 的键为 B(K+Kᵀ)，开链 N=2 为 B(K)。抽查四条测试，特别是周期 N=3 的 ⟨202|H|000⟩=it，由闭合键上的 T₆⊗T₄ 给出，符号正确。

等价的无坐标定义是取 B=B†∈End(ℂ³⊗ℂ³)，Tr₁B=Tr₂B=0，V=V†∈End(ℂ³)，Tr V=0。令 n=(2,2,2,2,6,2,2,2)，则 Tr(TₐT_b)=nₐδₐb，Kₐb=Tr[(Tₐ⊗T_b)B]/(nₐn_b)，vₐ=Tr(TₐV)/nₐ。维数为 64+8，故两种参数化互逆。对 N≥3 的环，把 H_N 归一化偏迹到指定有向键，再投影到双无迹空间即得 B。单点偏迹即得 V。开链可直接用 H₂ 和 H₁ 反演。由此也说明 N=2 环上反对称部分消失不会造成链族参数冗余。

周期判据可取 h=B+(V⊗I+I⊗V)/2。全部表示同一周期族的自伴密度恰为 h+A⊗I−I⊗A，其中 A 自伴，取无迹可去除余下的标量自由度。这由双无迹投影及单点系数比较得到。开放边界应保持原定义，直接求和该对称密度会少两个半场。正文给出的原始键 L 的偏迹规范化及开链修正 −r₀−l_{N−1} 正确，包括 N=1。

Conditions.lean 和 catalog/models/spin_one_nearest_neighbor.toml 目前只登记 freeSpins、rankOneCommonProjector、rankOneNoCommonProjector。两个秩一谓词准确表达有符号特征值和单位轴，投影条件也与正文一致。其余 72 个子域仍需形式化。建议用有限矩阵元的磁量子数差检验轴对称性，避免对所有实角度量化。秩二等模条件可在 rank J=2 下写成 (tr J=0)∨((tr J)²=2tr(J²))，由两非零特征值相反或相等得到。

- 🟣 **GPT 独立推导** 八个生成元的迹 Gram 矩阵为 diag(2,2,2,2,6,2,2,2)，双无迹键和无迹势提供唯一坐标。 catalog/models/spin_one_nearest_neighbor.md Hamiltonian、Standard forms、Test cases
- 🟣 **GPT 独立推导** 静态核对 Lean 的生成元、张量位置、最小尺寸、平移和与三个已登记子域，均与正文一致。本次没有重新编译 Lean。 Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean generator、bondDensity、hamiltonian、family，同目录 Conditions.lean、Examples.lean、Lemmas.lean
- 🔵 **文献证明** 将最近邻相互作用分离为无迹双格点部分与单点势是适用于一般有限局域维数的表示。 [Sec. II.1，Eqs. (2)–(3)](https://arxiv.org/pdf/2501.18400)

库内依据　[`SpinOneNearestNeighbor`](../../../catalog/models/spin_one_nearest_neighbor.md)

### 模型族的选取

在固定局域空间 ℂ³、平移均匀的有向最近邻相互作用、均匀单点势、厄米性和零标量规范下，当前族覆盖全部双无迹键及单点势。允许 K 非对称非常重要，它保留定向交换、混合偶极矩与四极矩耦合、手征及若干顶点模型。若只取 K=Kᵀ，会从 72 维降至 44 维，若再限制双线性交换则只剩 14 维。

正文的整族是无约束链。磁化固定扇区、冻结构型、Kitaev 宇称扇区均是研究对象，在采用其投影作为物理空间时才形成另一类受约束问题。两种公共边界的尺寸下界合理。允许周期 N=1 将使一般定向键出现同点非对易乘积，实系数不足以保证自伴。

一个真正更大的模型可取一般自伴原始键并配两个独立端场，消去标量后写成 H_open(K,v)+A_L,0+A_R,N−1，其中 A_L、A_R 分别为无迹厄米矩阵，N=1 时相加。这样能精确容纳反射方程产生的边界及原始投影键开链。现行 openFree 已有明确意义，无须把这些端场并入它。一般 spinS 可用 d=2s+1 的 d²−1 个无迹生成元，产生 d²(d²−1) 个实系数。不同 s 的不可约张量及判据证明差异显著，现阶段保留具体 s=1 有利于开发四极矩方法。

- 🟣 **GPT 独立推导** 按局域算符空间的正交直和分解计数，完整、反射对称和反射对称双线性三个参数空间的维数分别为 72、44、14。 catalog/models/spin_one_nearest_neighbor.md Parameters and subdomains
- 🟣 **GPT 独立推导** 原始键的左右偏迹在开链上留下两个端点修正，说明独立端场属于可选推广。 catalog/boundaries.md openFree、Special boundaries defined in a model

库内依据　[`SpinOneNearestNeighbor`](../../../catalog/models/spin_one_nearest_neighbor.md)

### 模型关系

依 tasks/registry/specializations.zh.md，精确特化要求同边界、同允许尺寸、同物理空间且逐尺寸算符相等。PROJECT_STATUS.jsonl 中其余模型为 SpinHalfNearestNeighbor、XXZ、RydbergBlockade4、AlternatingPXP。前两者局域维数为二，后两者在二态链上有阻塞约束。XXZ 还允许非均匀场及周期 N=1。清单中没有涉及本模型的已验收特化。

**同边界逐尺寸相等的内部关系**

| 特例 | 一般族及参数映射 |
|---|---|
| heisenbergD、akltD、tbDNonzero、pureBiquadraticDNonzero | 均包含于 blbqDNegative，按原 K,v 恒等嵌入 |
| ulsD、uls | ulsDiagonal 取 v₃=0，再取 v₅=0。J=2t |
| ulsD、pureBiquadratic、tb | 分别为 hyc1 全正号、hyc2 的 s=1、hyc6 的 s=−1,x=1，共同尺度为 J₂ |
| zf | x≠±1/2 时等于 hyc6 的 s=−1 分支，尺度取反。x=1 得 tb |
| tlQ、perkSchultz | q=1 时分别为 pureBiquadratic 的 J₂=λ、uls 的 J₁=J₂=−λ |
| freeMotzkin | xxc 的 λ=x=1，规范化后两边界都相等 |
| fullMotzkin、areaMotzkin | g=t=1 时相等 |
| quadraticIsing、blumeCapel | rankOneCommonProjector，取 P=I−Z² |
| potts、superintegrablePotts | chiralPotts 分别取 l=1,a=b=0 且尺度为原尺度的 √3/2，以及 a=b=π/2 且尺度不变 |

**跨模型扇区映射**。在单点子空间 span{|+⟩,|−⟩} 上，(T₄,T₆,T₃) 正好限制为 (σˣ,σʸ,σᶻ)。取索引序列 ι=(4,6,3)，令 K_{ι(a),ι(b)}=J_ab、v_{ι(a)}=b_a，其余为零。每个中间态投影守恒，在无中间态扇区逐尺寸精确得到 SpinHalfNearestNeighbor(J,b)。再取 J=diag(1,1,Δ)、b=(0,0,h) 得均匀场 XXZ 在共同尺寸上的算符。保留 v₅ 时该扇区另有 Nv₅I。这也解释了为何不能把自旋 1 的普通双线性 XXZ 同自旋 1/2 的 XXZ 混同。

对 kitaevD，在所有键宇称为 +1 的周期扇区，以笛卡尔基的相邻 yx 对为占据，未占据位置用 z 填充，得到无相邻占据的键变量。X_jY_{j+1} 在允许时交换 zz 与 yx。每个占据使 ∑Z² 增加 2。故在共同尺寸 N≥6 上与 RydbergBlockade4 参数 (a,b,u,v,w,k)=(J,0,2D,0,0,0) 对应，并有 −2NDI/3 的标量差，D=3v₅。D=0 对应 pxp。原交替 XX/YY Kitaev 链到均匀形式的旋转在环上还要求偶长。AlternatingPXP 的对数演化定义不能由这个映射直接得到。

**其他等价**。链反射将 K 变为 Kᵀ，保持 v。共同单点酉变换 U 令 UTₐU†=∑_b M_baT_b，从而 (K,v)↦(MKMᵀ,Mv)，Mᵀdiag(n)M=diag(n)。物理 SO(3) 是其中的子群。BLBQ 原多项式与本族相差 [4mJ₂/3+2ND/3]I，周期 m=N，开链 m=N−1。这些关系保持许多守恒判据，登记时须区别于算符恒等。

- 🟣 **GPT 独立推导** 内部特化由坐标逐项比较得到，三维全空间与其他条目的二态或阻塞空间不同。 PROJECT_STATUS.jsonl models、relations，另见 tasks/registry/specializations.zh.md
- 🟣 **GPT 独立推导** T₄、T₆、T₃ 在 ±1 二态扇区正好构成 Pauli 三元组，给出完整自旋 1/2 均匀链的扇区实现。 catalog/models/spin_half_nearest_neighbor.md Hamiltonian，结合 catalog/sites.md 的 spinOne 矩阵
- 🔵 **文献证明** 均匀 Kitaev 旋转、局域宇称和全正宇称扇区到 detuned PXP 的映射。 [Eqs. (8)–(18)，Appendix A，Eqs. (A1)–(A5)](https://arxiv.org/pdf/2306.00690)
- 🟣 **GPT 独立推导** 恢复交换尺度、减去无迹规范的常数后，得到 (J,0,2D,0,0,0) 的阻塞链。 catalog/models/rydberg_blockade4.md Hamiltonian、hardBoson、pxp

库内依据　[`SpinOneNearestNeighbor`](../../../catalog/models/spin_one_nearest_neighbor.md) · [`SpinHalfNearestNeighbor`](../../../catalog/models/spin_half_nearest_neighbor.md) · [`XXZ`](../../../catalog/models/xxz.md) · [`RydbergBlockade4`](../../../catalog/models/rydberg_blockade4.md) · [`AlternatingPXP`](../../../catalog/models/alternating_pxp.md)

### 参数空间与子域

已核对中英文子域表和标准形表，各自覆盖清单中的 75 个命名子域。多数子域允许重叠。前三类确实互斥完备。对称双线性内部按秩、公共投影及秩二特征值分为六类。固定 z 轴分层由磁化改变量绝对值集合 Δ⊆{0,1,2,3,4} 决定，两个离散旋转同时保持只能有 Δ⊆{0}。纯四单位改变属于 Z2NotU1，保留更强的 Z₄ 对称性。由权重计数复核得到一般 U(1) 族 16 维，反射对称 U(1) 族 10 维，轴向时间反演族 9 维，实轴向族 6 维，颜色守恒族 12 维。正文的维数表正确。

辅助参数的多重表示不构成 (K,v) 的冗余。例如秩一轴 n 与 −n 等价，角参数具有周期性，颜色模型的九个原始对角元有一个标量及两个望远镜方向。对固定 K,v 无须再商掉整体尺度、共同旋转或反射，否则会丢失逐尺寸相等的含义。

**建议补充的子域**。沿用正文的 (a,b,c,d,e,h) 和规范化算符 𝒩，未列的系数取零。

| 建议名称 | 精确条件 | 物理意义与收录理由 |
|---|---|---|
| all | (K,v)∈ℝ⁸ˣ⁸×ℝ⁸ | 方便登记全族适用性和参数反演，不改变定义 |
| axialRealNegative | axialReal，abcde≠0，排除 hyc1 至 hyc6 的并 | 直接承接 HYC 定理 9 的不可积域 |
| axialComplexObstruction | axialTR，abcde≠0，HYC 附录 C 的 (C1)–(C10) 至少一式不成立，令 (e₀,e₊₁,f₀,f₊₁,f₊₂,h)=(a,b,c,d,e,h)，负指标取共轭 | 包含复交换振幅的已证排除域。十式全成立时保留未知 |
| bilinearXYZZeroField | B，det J≠0，v=0 | Hokkyo 命题 15 直接覆盖任意非零三轴交换 |
| bilinearXXZD | J=diag(p,p,q)，pq≠0，V=(D/3)T₅+uZ | 区分普通自旋 1 XXZ 与 zf，联系 rankThree 的一般场问题 |
| ulsUniformPotential | K=(J/2)diag(1,1,1,1,1/3,1,1,1)，J≠0，v 任意 | 置换交换与全部均匀单点生成元的总和对易。包含 ulsDiagonal |
| axialChemicalPotential | 取任一现有 U(1) 可积基点 (K,v)，加 v₃↦v₃+μ，μ∈ℝ | 对保持磁化的转移矩阵族可扩充守恒场，须逐族检查 |
| twistedXXC | 𝒩(−λ(P⁽³⁾+xP⁽²⁾),0)，λ≠0，x∈ℝ，组为 {0} 与 {+,−}，P⁽³⁾ 两个交换振幅为独立单位复数及其共轭，P⁽²⁾ 为同组投影 | 可积几何相位，能检验开链去相位与环上扭转的区别 |
| truncatedMotzkinI/II | 分别为 𝒩(M_u(1)+gM_f(1),0)、𝒩(M_d(1)+gM_f(1),0)，g∈ℝ非零 | 已有标准三格点阻碍，单射性失败，适合判据分离 |
| localProjector | 存在非平凡正交投影 P，使 [P,V]=[P⊗I,B]=[I⊗P,B]=0 | 将秩一公共投影、冻结颜色和部分经典链统一在同一可证明层级中 |
| pureQuadrupolarBLBQ | blbqD，x=0，y≠0 | 偶极块全消失但双格点作用仍非零，不能误归自由自旋 |
| zfDegenerate | zf，x=±1/2 | a=c=0，正好超出 hyc6 的非零假设，适合单独核对正向见证 |

特别注意极限。wkl 的 x=1 是负号 Heisenberg 点。izerginKorepin 在 η→0 趋向 uls。fullMotzkin 在 g→0 趋向 freeMotzkin。areaMotzkin 在 t=0 变为对角模型。hyc1 与 hyc6 在后者 x=0、前者 s₁=1、s₃=−1、s₂=s、h₀=4/9 相交。xxc 与 kmz4 在 x=0 且前者 λ=1 相交。原文已正确处理多数这些关系。

- 🔵 **文献证明** 实轴向非零交换的六个例外族，以及复轴向交换必须满足的十个多项式条件。 [Sec. V，Eq. (99)、Theorem 9，Appendix C，Theorem 13，Eqs. (C1)–(C10)](https://arxiv.org/pdf/2411.04945)
- 🔵 **文献证明** XXC 有两个颜色组之间的独立交换参数，单位模时给出厄米扭转。 [Eqs. (9)–(18)，尤其 (10)–(12)、(18)](https://arxiv.org/pdf/solv-int/9712008)
- 🔵 **文献证明** 两种截断 Motzkin 链及其单射性和补偿项阻碍。 [Appendix H，Eqs. (H1a)–(H1b)、(H13)–(H17)](https://arxiv.org/pdf/2612.00796)
- 🟣 **GPT 独立推导** 置换链可增加任意均匀无迹势，局域公共投影可推广到任意实耦合矩阵。 catalog/models/spin_one_nearest_neighbor.md Standard forms、Equivalences and related models

库内依据　[`SpinOneNearestNeighbor`](../../../catalog/models/spin_one_nearest_neighbor.md)

### 文献中的可积性结论

下表的“排除”指对每个 3≤k≤N/2 不存在确切范围 k 的守恒算符，允许非平移不变的候选。它给出库内 NoHigherLocalCharges 所要求的充分长链结论。正向的 Bethe ansatz、R 矩阵和显式局域守恒量分别注明。文献中的可积性用语不自动满足库中所有同标签判据。

| 参数子域 | 边界 | 判据或方法 | 结论 | 证据类型及原文定位 |
|---|---|---|---|---|
| blbqDNegative | 周期 | 局域算符展开、最高支撑消元 | 排除。含 heisenbergD、akltD、tbDNonzero、pureBiquadraticDNonzero | 文献证明，[HYC](https://arxiv.org/pdf/2411.04945) 定理 1、2，式 (1)–(2) |
| blbqNegative | 周期 | 独立图论及代数方法 | D=0 的三个非平凡可积方向之外排除，包括 AKLT | 文献证明，[Park–Lee](https://arxiv.org/pdf/2410.23286) 主结果，另见 HYC 定理 1 |
| ulsD、tb、pureBiquadratic | 周期 | 置换、19 顶点、Temperley–Lieb 转移矩阵 | 相应非零交换方向可积，ULS 可加 D。J₁=J₂=0 另属自由自旋 | 文献证明，[HYC](https://arxiv.org/pdf/2411.04945) 式 (2)、(99)–(102)、定理 9 后说明及注 [75] |
| B，rank J=3，V=0 | 周期 | 两端单射、二阶唯一、三格点阻碍 | 排除任意三轴非零的自旋 1 XYZ | 文献证明，[Hokkyo](https://arxiv.org/pdf/2501.18400) 附录 C 命题 15，式 (C1)–(C14) |
| axialReal，abcde≠0，六个 hyc 族之外 | 周期 | 局域系数多项式消元 | 排除，h 可为零 | 文献证明，[HYC](https://arxiv.org/pdf/2411.04945) 定理 9、附录 C |
| axialTR，abcde≠0，任一 (C1)–(C10) 失败 | 周期 | 复系数必要条件 | 排除。全部成立不能单凭该定理宣告可积 | 文献证明，同文定理 13 |
| hyc1 至 hyc6 | 周期 | 已知 Yang–Baxter 解及守恒场 | 六族有正向构造，hyc1 的自由 h 由守恒数延拓 | 文献证明，[HYC](https://arxiv.org/pdf/2411.04945) 定理 9 后及注 [75]，[Bibikov–Nuramatov](https://arxiv.org/pdf/1408.4385) 显式 R 矩阵，另见下节独立恒等式核验 |
| sw1 至 sw6，含 wkl | 周期 | Hokkyo 方法和多项式矛盾 | 排除。a,b≠0，c,d,e 中恰一或二个非零，允许复振幅和任意实 h | 文献证明，[Sengoku–Watanabe](https://arxiv.org/pdf/2608.17548) 式 (5)–(9)、定理 1、命题 2、定理 3–4 的应用 |
| zf，所有实 x | 周期 | Fateev–Zamolodchikov 19 顶点 | 可积，包括 x=±1/2 | 文献证明，[HYC](https://arxiv.org/pdf/2411.04945) 式 (101)–(102)，[Fireman 等](https://arxiv.org/pdf/nlin/0110048) 式 (4.1) |
| izerginKorepin | 周期体项 | 正则 19 顶点 R 矩阵 | 产生可积周期族。原文的开边界另有端场 | 文献证明及参数转换，[Fireman 等](https://arxiv.org/pdf/nlin/0110048) 式 (2.18)、(5.1)–(5.2) |
| fkm1、perkSchultz、ulsDiagonal | 周期 | 三色 R 矩阵和守恒颜色数 | H1、H4 及数算符延拓可积 | 文献证明，[Freyhult 等](https://arxiv.org/pdf/hep-th/0510221) §5，H1、H4 代表及其 R 矩阵 |
| xxc、kmz4、freeMotzkin | 周期 | 六顶点对应、转移矩阵、boost | 可积。freeMotzkin 另有显式三、四格点荷 | 文献证明，[Klümper 等](https://arxiv.org/pdf/cond-mat/9409116) §§3.1–3.2，式 (46)、(53)，[Fan 等](https://arxiv.org/pdf/2612.00796) §IV，式 (49)–(52) |
| tlQ | 周期 | 变形单态投影的 TL 代数与 Baxter 化 | 有可积转移矩阵。q=1 为 PBQ | 文献证明，[Nepomechie–Pimenta](https://arxiv.org/pdf/1601.04378) 式 (2.2)–(2.5)、附录 A |
| fullMotzkin，g≠0 | 周期 | 两端单射、全动量二阶唯一、三阶阻碍 | 排除，g=0 例外 | 文献证明，[Fan 等](https://arxiv.org/pdf/2612.00796) 引理 3–4、定理 5、附录 C–D |
| areaMotzkin，t≠0 | 周期 | 带权投影键及消元 | 排除，t=1 与上一族重合 | 文献证明，[Sengoku–Watanabe](https://arxiv.org/pdf/2608.17548) 附录 C，式 (C1)–(C6)、(C53)–(C56) |
| minimalMotzkinI、II、Int | 周期 | 冻结构型和任意支撑对角荷 | 存在任意长局域荷。I、II 的标准 boost 加任意两格点修正仍有阻碍 | 文献证明，[Fan 等](https://arxiv.org/pdf/2612.00796) §V，式 (64)–(77)、附录 G |
| chiralPotts、potts、superintegrablePotts | 周期 | 手征 Potts 可积曲面、对偶、Onsager 代数 | cos a=l cos b 为已知可积曲面，a=b=π/2 有 Dolan–Grady 结构。仅自对偶一般不足 | 文献证明，[Honecker 等](https://arxiv.org/pdf/hep-th/9409170) 式 (1)–(4)，[Fjelstad–Månsson](https://arxiv.org/pdf/1109.6503) 式 (5)–(6)、(53)–(57)、(63)–(65) |
| quadraticIsing | 周期及自由开链 | 空穴分解、二态横场 Ising 区段 | 各空穴配置可精确求解，有共同局域投影 | 文献证明及边界直接推导，[Yang 等](https://arxiv.org/pdf/0811.2275) 式 (2)–(3)、(26) 及其后 |
| uls、pureBiquadratic | 自由开链 | 开链 SU(3) XXX、无变形 TL | 有开链可积结构。更一般的原始 TL 开链需核对端场 | 文献证明，[Grabowski–Mathieu](https://arxiv.org/pdf/hep-th/9604079) 末节 SU(N) 推广，[Nepomechie–Pimenta](https://arxiv.org/pdf/1601.04378) 式 (1.2)、(2.20)–(2.21) |
| classicalDiagonal、freeSpins、共同投影类、kitaevD、三个最小 Motzkin | 两者 | 局域对易投影或宇称乘积 | 可构造库定义的对易局域层级。这与各扇区散射可解性是不同问题 | GPT 独立推导，见下两节 |

HYC 的例外条件以原始耦合表示为 J₁=J₂，或 D=0 且 J₁∈{0,−J₂}。代入 J₁=x+y、J₂=2y、D=3v₅，正好得到投稿两个 Negative 子域。HYC 定理 9 的非零条件约束交换振幅，式 (99) 明确 h∈ℝ。Sengoku–Watanabe 的六种零模式顺序和正文相符。Watanabe–Katsura–Lee 的[式 (15)](https://arxiv.org/pdf/2310.16881) 取 J=Δ=x 给出正文 wkl 及每键标量 (1+2x)²/(9x)，其无挫折性质与排除局域荷相容。

**尚未解决或本次未核实**。没有找到完整 72 参数族的分类。复轴向多项式共同零点的充分性、一般非轴向多极矩、秩一无公共投影的全局域层级、秩二的任意高阶荷、绝大多数自由开链的正负判定仍需研究。本次未把含端场的 19 顶点或 TL 开链结果无条件移植到 openFree。论文中的无高阶严格局域荷也不排除准局域、非局域或扇区守恒量。

- 🔵 **文献证明** BLBQ+D 的严格排除域，实轴向六族及复轴向必要条件。 [Theorems 1、2、9、13，Eqs. (1)–(2)、(99)–(106)，Appendix C，注 [75]](https://arxiv.org/pdf/2411.04945)
- 🔵 **文献证明** 周期自旋 S≥1 的无场 XYZ，JₓJᵧJ_z≠0，无 3 至 N/2 格点守恒量。 [Appendix C，Proposition 15，Eqs. (C1)–(C14)](https://arxiv.org/pdf/2501.18400)
- 🔵 **文献证明** 六种轴向非零模式及带权周期 Motzkin 链的局域荷排除。 [Theorem 1，Sec. III–IV，Appendix C，尤其 (C53)–(C56)](https://arxiv.org/pdf/2608.17548)
- 🔵 **文献证明** 周期完整 Motzkin 排除、自由模型的 boost 层级、最小模型的冻结守恒荷与截断模型的有限阻碍。 [Theorem 5，Secs. IV–V，Appendices G–H](https://arxiv.org/pdf/2612.00796)
- 🔵 **文献证明** 轴对称自旋 1 模型的显式 Yang–Baxter 解。 [解的分类与显式 R 矩阵，特别是 Eqs. (53)–(55) 和 Fateev–Zamolodchikov 分支](https://arxiv.org/pdf/1408.4385)
- 🔵 **文献证明** ZF、IK 的正则 R 矩阵和适用开链的具体边界项。 [Eqs. (2.18)–(2.27)、(4.1)–(4.9)、(5.1)–(5.2)](https://arxiv.org/pdf/nlin/0110048)
- 🔵 **文献证明** 三色守恒模型 H1–H4 的 R 矩阵和数算符自由度。 [Sec. 5，pp. 11–12](https://arxiv.org/pdf/hep-th/0510221)
- 🔵 **文献证明** 模型 III、IV 对应整个实各向异性范围的 XXC 与 kmz4。 [Secs. 3.1–3.2，Eqs. (39)、(46)、(53)](https://arxiv.org/pdf/cond-mat/9409116)
- 🔵 **文献证明** 一般自旋 TL 生成元、开链转移矩阵及周期链构造。 [Secs. 1–2，Eqs. (2.2)–(2.5)、(2.20)–(2.21)，Appendix A](https://arxiv.org/pdf/1601.04378)
- 🔵 **文献证明** 三态手征 Potts 哈密顿量、角度关系及超可积条件。 [Sec. 1，Eqs. (1)–(4)](https://arxiv.org/pdf/hep-th/9409170)
- 🔵 **文献证明** 手征 Potts 的耦合 TL、广义 boost 低阶关系和 Dolan–Grady 结构，作者在文中明确区分完整递推的猜想。 [Secs. 2–4，Eqs. (5)–(6)、(53)–(57)、(63)–(65)](https://arxiv.org/pdf/1109.6503)
- 🔵 **文献证明** 二次横场自旋 1 Ising 的空穴分解和各区段精确解。 [Eqs. (2)–(3)、(26) 及随后对角化](https://arxiv.org/pdf/0811.2275)
- 🔵 **文献证明** 开链守恒量的端点修正及 SU(N) XXX 推广。 [Sec. 3 和末节关于 su(N) 的讨论，p. 21](https://arxiv.org/pdf/hep-th/9604079)
- 🔵 **文献证明** wkl 的原始无挫折键及正参数范围。 [Eq. (15)，p. 4](https://arxiv.org/pdf/2310.16881)

库内依据　[`SpinOneNearestNeighbor`](../../../catalog/models/spin_one_nearest_neighbor.md) · [`NoHigherLocalCharges`](../../../catalog/criteria/no_higher_local_charges.md) · [`HokkyoNonintegrability`](../../../catalog/criteria/hokkyo_nonintegrability.md) · [`LocalConservedQuantityHierarchy`](../../../catalog/criteria/local_conserved_quantity_hierarchy.md) · [`ReshetikhinCondition`](../../../catalog/criteria/reshetikhin_condition.md) · [`GeneralizedReshetikhinCondition`](../../../catalog/criteria/generalized_reshetikhin_condition.md) · [`RegularTwoParameterRMatrix`](../../../catalog/criteria/regular_two_parameter_r_matrix.md)

### 已有判据的适用性

查阅 catalog/criteria/ 下全部 12 条表述及 Lean4QIntegrability/Criteria/ 下 8 条已形式化定义。以下用 R 表示 ReshetikhinCondition，P 表示 ParametrizedReshetikhinCondition，Y 表示 RegularTwoParameterRMatrix，G 表示 GeneralizedReshetikhinCondition，T 表示 ThreeLocalConservedQuantity，H 表示 HokkyoNonintegrability，L 表示 LocalConservedQuantityHierarchy，N 表示 NoHigherLocalCharges，Q 表示 QuasilocalHierarchy。✓表示成立，×表示不成立，—表示不适用，? 表示未知或当前证据不足，混表示域内不能统一判定。只有明确标为 Lean 的结果已经验收。

**清单核对**

| 子域及边界 | R | P | Y | G | T | H | L | N |
|---|---|---|---|---|---|---|---|---|
| freeSpins 周期 | ✓ | ✓ | × | — | — | — | ✓ | × |
| freeSpins 开链 | — | — | — | — | — | — | ✓ | × |
| rankOneCommonProjector 周期 | ? | ? | ? | × | ✓ | — | ✓ | × |
| rankOneCommonProjector 开链 | — | — | — | — | — | — | ✓ | × |
| rankOneNoCommonProjector 周期 | ? | ? | ? | × | ? | — | ? | ? |
| rankOneNoCommonProjector 开链 | — | — | — | — | — | — | ? | ? |

上述所有非问号的模型专属周期结果和四组开链 L/N 结果，正好是清单中的 18 个直接 verified 目标及 freeSpins 的 1 个派生 verified 目标。开链的周期专用判据由边界定义排除。清单没有登记其余子域的模型专属证明。

**逐项适用范围**

| 判据 | 适用性和判别要点 |
|---|---|
| R | 全部周期参数适用。检验存在一种表示密度及双重对易子的两格点差分。否定时须排除全部望远镜规范 |
| P | 与 R 同作用域。要求一条在整个实开区间满足微分恒等式的光滑自伴曲线，常值曲线包含 R |
| Y | 全部周期参数适用。严格两格点非零是结论内部要求，K=0 时不成立。需要双圆盘解析、正则性、YBE、实对角自伴导数及链族匹配 |
| G | 周期且 K≠0。要求 i∑[B_j,B_{j+1}]+∑A_j 确切三格点并守恒，A 全尺寸共用 |
| T | 周期且 K≠0。允许每个尺寸独立选取任意自伴三格点荷，包括位置依赖项 |
| H | 周期，另要求 B 两端单射及所有充分大尺寸上严格二阶解恰为 ℂ∑B_j。条件检验所有 [H,Q] 范围≤2 的三格点候选，强于排除三格点守恒量 |
| L、N | 两边界全部参数。最终确切相互作用范围 r 在 K≠0、K=0 且 v≠0、全零三种情况下分别为 2、1、0。二者不能在一般模型中当作互补判据 |
| CompressedLocalConservedQuantityHierarchy、NoHigherCompressedLocalCharges | 两边界全部参数，J_N=I 时定义分别与 L、N 相同。目前均为 proposed，无相应 Lean 验收 |
| ConstrainedReshetikhinCondition | 需要周期二态 Rydberg 阻塞空间及指定密度，整个投稿均不适用，包括拥有 PXP 扇区的点 |
| Q | 全部周期参数适用，开链不适用。要求平移平均、指数尾界、与能量共同的正极限方差独立性。全零点不成立 |

**其余子域的数学判断**。下表均为周期，未标 Lean。H 栏的“若适用×”表示已知三格点守恒量可反驳性质，但尚未逐点检查作用域。

| 子域 | R | P | Y | G | T | H | L | N | Q |
|---|---|---|---|---|---|---|---|---|---|
| classicalDiagonal，K≠0，包括 classicalIsing、blumeCapel、beg | ✓ | ✓ | ✓ | × | ✓ | — | ✓ | × | ✓ |
| freeSpins，v≠0 | ✓ | ✓ | × | — | — | — | ✓ | × | ✓ |
| rankOneCommonProjector，含 quadraticIsing | ? | ? | ? | × | ✓ | — | ✓ | × | ✓ |
| rankThree，含 heisenbergD | × | × | × | × | × | ✓ | × | ✓ | ? |
| rankTwoEqualMagnitude、rankTwoUnequalMagnitude | × | × | × | × | × | — | ? | ? | ? |
| blbqDNegative、blbqNegative，含 akltD、tbDNonzero、pureBiquadraticDNonzero | × | × | × | × | × | ? | × | ✓ | ? |
| axialReal 全非零六族外、复轴向违反必要式 | × | × | × | × | × | ? | × | ✓ | ? |
| sw1–sw6、wkl、fullMotzkin、areaMotzkin | × | × | × | × | × | ✓ | × | ✓ | ? |
| uls、tb、pureBiquadratic、hyc2–hyc6、zf | ✓ | ✓ | ✓ | ✓ | ✓ | 若适用× | ✓ | × | ✓ |
| hyc1 允许一般 h、ulsD、ulsDiagonal | 混 | ✓ | ✓ | ✓ | ✓ | 若适用× | ✓ | × | ✓ |
| izerginKorepin、tlQ、fkm1、perkSchultz、xxc、kmz4、freeMotzkin | ✓ | ✓ | ✓ | ✓ | ✓ | 若适用× | ✓ | × | ✓ |
| minimalMotzkinI、II | × | × | × | × | ✓ | — | ✓ | × | ✓ |
| minimalMotzkinInt | ? | ? | ? | ? | ✓ | — | ✓ | × | ✓ |
| kitaev、kitaevD | × | × | × | × | ✓ | — | ✓ | × | ✓ |
| chiralPotts，含 potts、superintegrablePotts | ? | ? | ? | × | ? | — | ? | ? | ? |
| 其余一般参数及仅按秩以外对称性命名的父域 | 混 | 混 | 混 | 混 | 混 | 按前提 | 混 | 混 | ? |

最后一行表示需要继续按子域判别，不主张每一个父域已分别找到所有正反例。Potts 三行的问号保留的是库中精确谓词的对接问题，其文献可积结构见上一节。superintegrablePotts 的 T 可进一步由 Dolan–Grady 关系得到，见数学结构一节。周期限定的结论不能直接填到开链。开链另可确定 classicalDiagonal、三个最小 Motzkin、kitaevD、共同投影类的 L✓、N×，以及对应压缩判据的相同真值。其余开链 L/N 多数尚未核实，已知开链转移矩阵也要证明确切范围增长。

**推导依据与可复算检查**

1. G 与 T 的作用域相同，G⇒T 已验收。逆向需要 H 的两个额外假设。H⇒N、N 排斥 T、R⇒P、Y⇒P 均有已验收关系。P 的微分恒等式求周期和给出守恒量 −i∑[h_j,h_{j+1}]+∑ḣ_j。若 [B₁₂,B₂₃]≠0，它的首尾严格无迹分量确保确切范围三，取负号可改写成 G 形式。因此这些非对易键上，T 或 G 的否定可排除 P、R、Y。对易键上这一推理失效，解释了经典链与秩一交换的不同判定。

2. 经典对角键取对角 h，R 的差分见证为零，编织形式取 C(u,v)=exp(i(u−v)h)，各嵌入彼此对易，满足编织方程及导数条件。共同投影 P₀ 存在时取 D=P₀−Tr(P₀)I/3，连续 k 个 D 的乘积在两边界守恒且互相对易。非零首尾无迹分量给出确切范围。平移和的不同 k 以归一化迹正交，按格点方差为 (Tr D²/3)^k>0，可取 k>2 以与能量正交。这还直接验证 Q，前提是 H 本身有正方差，故排除全零点。

3. 对称双线性秩三的任意 V 结论是本次独立延拓。旋转至 J 对角，二阶唯一性不受势影响，沿用 Hokkyo 附录 C 的 (C3)–(C6)。其定理 2 把三阶最高项限制为 ∑[B₁₂,B₂₃] 的倍数。考察 (C8) 所用的 Sᶻ⊗Sᶻ⊗((Sˣ)²−2I/3) 系数，在独立的两种对角四极矩基中得到非零 J_zJₓ²。一般 V 与最高项的对易子也不能贡献该系数。前两格相同的 Sᶻ 在最高项中不存在，对前两格施加 V 又不能把第三格变成四极矩。任意两格点修正的贡献由 Tr(Z[Z,A])=0 排除。故 H 的三阶阻碍仍成立。无场部分是文献定理，任意 V 延拓未验收。

4. 秩二旋转至 J=diag(p,q,0)，pq≠0。两端单射成立，因为 X,Y 不可约。严格二阶候选的系数矩阵 C_j 限于 X,Y 平面，最高阶消去给 C_j E J₂=J₂ E C_{j+1}，其中 J₂=diag(p,q)，E₁₂=−E₂₁=1。递推平方为恒等，任意偶长环都有超过一维的二阶解，故 H 不适用。由 Hokkyo 定理 2，三阶最高项只能由 S^a⊗Z⊗S^b 组成，a,b∈{x,y}。对每个 a，投影 [H,Q] 到 S^a⊗S^a⊗四极矩。只有第三阶项与右键的碰撞能贡献，并给出该行系数乘以 {S^b,S^c} 的无迹部分，c 是与 a 不同的活动轴，系数含非零 J_c。固定 c 时这两个四极矩线性独立，故每行都必须为零。这样排除 T，尚不能据此排除任意高阶。此为独立推导。

5. Kitaev 的 B=JX⊗Y 不满足单射性，最高三阶对易子正比 X⊗Z⊗Y。与右键对易产生 X⊗Y⊗(Y²−2I/3) 的非零分量，两格点修正不能产生它，因为 Tr(Y[Y,A])=0，单离子场也无法贡献该分量。因此 G×。另一方面相邻的两个键宇称相乘已经给出确切三格点荷。最小 Motzkin I、II 的 G× 可直接使用 Fan 等附录 G 的补偿项排除。Potts 三行的严格键均由 s、s† 的交换乘积构成，相邻严格键对易，G×。

6. 对多组正向模型，本次在 27 维三格点空间做了精确整数和代数数运算。令 F=[h₁₂+h₂₃,[h₁₂,h₂₃]]，取双格点见证 W_{ab,cd}=F_{0ab,0cd}+δ_bd F_{00a,00c}，直接检查 F=I⊗W−W⊗I。这个公式在差分成立时恰恢复 W 至一个标量。采用对半分场的轴向密度，核验 hyc1 的 h=2λ(s₁−s₃)/9、hyc2–5 所有符号，hyc6 两种符号及全部实 x，因而也覆盖 zf 的退化点。hyc4 使用 u⁴=u²+1、u=√φ，hyc5 使用 (√2)²=2。hyc6 的残差次数≤6，在七个整数点精确为零。xxc、kmz4 的次数≤3，在四点核验。原始密度去标量后核验 fkm1、perkSchultz、tlQ、IK。分别乘 t、q、q²、2e^{5η} 清分母后残差次数上界为 6、6、12、30，分别用 7、7、13、31 个不同正整数点，IK 变量为 e^η。残差全部严格为零，多项式插值遂给出各自整族恒等式。这是可复算的独立代数推导，未提交 Lean 证明。

7. 对这些具有差分见证的自伴密度，[Sanatani–Shiraishi–Ishii](https://arxiv.org/pdf/2607.29660) 定理 1 给出正则解析差分 R，按谱参数乘 i、归一化并去标量可满足本库导数约定。结合 [Hokkyo](https://arxiv.org/pdf/2508.20713) 定理 1、式 (3) 和推论 19，在两端单射时，递归嵌套对易子的最高项非零，得到逐尺寸可同时使用的局域层级。上述正向顶点族的单射性可由各端算符张成空间的共同对易代数仅有标量核查，例如颜色交换连通三个颜色，ZF 退化点也仍含一对不可约升降算符。固定有限支撑平移和的最高项保证不同阶相对于能量的正方差独立性，因而给出 Q。

8. 对可加守恒场 V 的基点，若编织解 C₀ 与 V₁+V₂ 对易，取 C(u,v)=exp(iuV₁)C₀(u,v)exp(−ivV₁)。在有序三条谱线上用 exp(i[(q+r)V₁+rV₂]) 作基变换即可验证编织关系，导数在零点增加 V₁，实对角仍自伴。适用于 ULS 的任意均匀场和 hyc1 的守恒 T₅ 场。这也说明为什么可积守恒场下要区分 R 和 P、Y。对 ULS 的非标量场，固定密度 R 实际不成立。任意场分配的能流在去除零场守恒流后，严格二格点部分均正比 [P_swap,I⊗V]，不能属于交换项的一维二阶解空间，因此不存在满足 R 的场分配。hyc1 中既有这种点，也有上述 R 见证点。

清单中的 GeneralizedReshetikhinConditionImpliesLocalConservedQuantityHierarchy_periodic、ParametrizedReshetikhinConditionImpliesLocalConservedQuantityHierarchy_periodic、ReshetikhinConditionImpliesLocalConservedQuantityHierarchy_periodic 均为 waiting 且含额外假设。自旋 1/2 的覆盖关系不能转用。本节正向推导使用明确的局域见证和文献条件。

- 🟢 **Lean 已验证** 周期 freeSpins 的 R 成立。 [`SpinOneNearestNeighbor_ReshetikhinCondition_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_ReshetikhinCondition_periodic_freeSpins.json)
- 🟢 **Lean 已验证** 周期 freeSpins 的 P 成立，属派生验收。 [`SpinOneNearestNeighbor_ParametrizedReshetikhinCondition_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_ParametrizedReshetikhinCondition_periodic_freeSpins.json)
- 🟢 **Lean 已验证** 周期 freeSpins 的 Y 不成立。 [`SpinOneNearestNeighbor_RegularTwoParameterRMatrix_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_RegularTwoParameterRMatrix_periodic_freeSpins.json)
- 🟢 **Lean 已验证** 周期 freeSpins 的 G 不适用。 [`SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_freeSpins.json)
- 🟢 **Lean 已验证** 周期 freeSpins 的 T 不适用。 [`SpinOneNearestNeighbor_ThreeLocalConservedQuantity_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_ThreeLocalConservedQuantity_periodic_freeSpins.json)
- 🟢 **Lean 已验证** 周期 freeSpins 的 H 不适用。 [`SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_freeSpins.json)
- 🟢 **Lean 已验证** 周期 freeSpins 的 L 成立。 [`SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_periodic_freeSpins.json)
- 🟢 **Lean 已验证** 周期 freeSpins 的 N 不成立。 [`SpinOneNearestNeighbor_NoHigherLocalCharges_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_NoHigherLocalCharges_periodic_freeSpins.json)
- 🟢 **Lean 已验证** 自由开链 freeSpins 的 L 成立。 [`SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_openFree_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_openFree_freeSpins.json)
- 🟢 **Lean 已验证** 自由开链 freeSpins 的 N 不成立。 [`SpinOneNearestNeighbor_NoHigherLocalCharges_openFree_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_NoHigherLocalCharges_openFree_freeSpins.json)
- 🟢 **Lean 已验证** 周期秩一有公共投影的 G 不成立。 [`SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_rankOneCommonProjector.json)
- 🟢 **Lean 已验证** 周期秩一有公共投影的 T 成立。 [`SpinOneNearestNeighbor_ThreeLocalConservedQuantity_periodic_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_ThreeLocalConservedQuantity_periodic_rankOneCommonProjector.json)
- 🟢 **Lean 已验证** 周期秩一有公共投影的 H 不适用。 [`SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_rankOneCommonProjector.json)
- 🟢 **Lean 已验证** 周期秩一有公共投影的 L 成立。 [`SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_periodic_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_periodic_rankOneCommonProjector.json)
- 🟢 **Lean 已验证** 周期秩一有公共投影的 N 不成立。 [`SpinOneNearestNeighbor_NoHigherLocalCharges_periodic_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_NoHigherLocalCharges_periodic_rankOneCommonProjector.json)
- 🟢 **Lean 已验证** 自由开链秩一有公共投影的 L 成立。 [`SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_openFree_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_openFree_rankOneCommonProjector.json)
- 🟢 **Lean 已验证** 自由开链秩一有公共投影的 N 不成立。 [`SpinOneNearestNeighbor_NoHigherLocalCharges_openFree_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_NoHigherLocalCharges_openFree_rankOneCommonProjector.json)
- 🟢 **Lean 已验证** 周期秩一无公共投影的 G 不成立。 [`SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_rankOneNoCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_rankOneNoCommonProjector.json)
- 🟢 **Lean 已验证** 周期秩一无公共投影的 H 不适用。 [`SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_rankOneNoCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_rankOneNoCommonProjector.json)
- 🟢 **Lean 已验证** G 蕴含 T。 [`GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic`](../../../catalog/results/GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic.json)
- 🟢 **Lean 已验证** 在两端单射及二阶唯一的附加前提下，T 蕴含 G。 [`ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic`](../../../catalog/results/ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic.json)
- 🟢 **Lean 已验证** H 蕴含 N。 [`HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic`](../../../catalog/results/HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic.json)
- 🟢 **Lean 已验证** N 排斥 T。 [`NoHigherLocalChargesExcludesThreeLocalConservedQuantity_periodic`](../../../catalog/results/NoHigherLocalChargesExcludesThreeLocalConservedQuantity_periodic.json)
- 🟢 **Lean 已验证** R 蕴含 P。 [`ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic`](../../../catalog/results/ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic.json)
- 🟢 **Lean 已验证** Y 蕴含 P。 [`RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition_periodic`](../../../catalog/results/RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition_periodic.json)
- 🔵 **文献证明** 两端单射下的最高支撑空间同构，以及附加二阶唯一时的高阶排除方法。 [Theorems 1–3，Eqs. (4)–(13)，Appendix C](https://arxiv.org/pdf/2501.18400)
- 🔵 **文献证明** 固定 boost 的三阶守恒产生相互对易的局域量，单射性保证最高支撑增长，有限环可在无绕回范围内使用。 [Eq. (3)、Theorem 1、Theorem 13、Appendix A Corollary 19](https://arxiv.org/pdf/2508.20713)
- 🔵 **文献证明** 有限局域维数及充分长链可对角化时，Reshetikhin 条件产生正则解析差分 R 矩阵。 [v2，Eq. (4)、Theorem 1、补充材料 Theorem S.2](https://arxiv.org/pdf/2607.29660)
- 🟣 **GPT 独立推导** 通过差分见证的三格点矩阵元反演及精确多项式插值，核验本文列出的实轴向、颜色、IK 和 TL 正向族。 catalog/models/spin_one_nearest_neighbor.md Standard forms，结合 catalog/criteria/reshetikhin_condition.md 的 LocalIdentity
- 🟣 **GPT 独立推导** 对称双线性秩三任意势的三阶阻碍、秩二的三阶排除及二阶不唯一、Kitaev 的广义条件阻碍，均尚无本模型 Lean 验收。 本节推导第 3–5 项

库内依据　[`SpinOneNearestNeighbor`](../../../catalog/models/spin_one_nearest_neighbor.md) · [`ReshetikhinCondition`](../../../catalog/criteria/reshetikhin_condition.md) · [`ParametrizedReshetikhinCondition`](../../../catalog/criteria/parametrized_reshetikhin_condition.md) · [`RegularTwoParameterRMatrix`](../../../catalog/criteria/regular_two_parameter_r_matrix.md) · [`GeneralizedReshetikhinCondition`](../../../catalog/criteria/generalized_reshetikhin_condition.md) · [`ThreeLocalConservedQuantity`](../../../catalog/criteria/three_local_conserved_quantity.md) · [`HokkyoNonintegrability`](../../../catalog/criteria/hokkyo_nonintegrability.md) · [`LocalConservedQuantityHierarchy`](../../../catalog/criteria/local_conserved_quantity_hierarchy.md) · [`NoHigherLocalCharges`](../../../catalog/criteria/no_higher_local_charges.md) · [`CompressedLocalConservedQuantityHierarchy`](../../../catalog/criteria/compressed_local_conserved_quantity_hierarchy.md) · [`NoHigherCompressedLocalCharges`](../../../catalog/criteria/no_higher_compressed_local_charges.md) · [`ConstrainedReshetikhinCondition`](../../../catalog/criteria/constrained_reshetikhin_condition.md) · [`QuasilocalHierarchy`](../../../catalog/criteria/quasilocal_hierarchy.md) · [`SpinOneNearestNeighbor_ReshetikhinCondition_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_ReshetikhinCondition_periodic_freeSpins.json) · [`SpinOneNearestNeighbor_ParametrizedReshetikhinCondition_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_ParametrizedReshetikhinCondition_periodic_freeSpins.json) · [`SpinOneNearestNeighbor_RegularTwoParameterRMatrix_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_RegularTwoParameterRMatrix_periodic_freeSpins.json) · [`SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_freeSpins.json) · [`SpinOneNearestNeighbor_ThreeLocalConservedQuantity_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_ThreeLocalConservedQuantity_periodic_freeSpins.json) · [`SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_freeSpins.json) · [`SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_periodic_freeSpins.json) · [`SpinOneNearestNeighbor_NoHigherLocalCharges_periodic_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_NoHigherLocalCharges_periodic_freeSpins.json) · [`SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_openFree_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_openFree_freeSpins.json) · [`SpinOneNearestNeighbor_NoHigherLocalCharges_openFree_freeSpins`](../../../catalog/results/SpinOneNearestNeighbor_NoHigherLocalCharges_openFree_freeSpins.json) · [`SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_rankOneCommonProjector.json) · [`SpinOneNearestNeighbor_ThreeLocalConservedQuantity_periodic_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_ThreeLocalConservedQuantity_periodic_rankOneCommonProjector.json) · [`SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_rankOneCommonProjector.json) · [`SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_periodic_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_periodic_rankOneCommonProjector.json) · [`SpinOneNearestNeighbor_NoHigherLocalCharges_periodic_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_NoHigherLocalCharges_periodic_rankOneCommonProjector.json) · [`SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_openFree_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_LocalConservedQuantityHierarchy_openFree_rankOneCommonProjector.json) · [`SpinOneNearestNeighbor_NoHigherLocalCharges_openFree_rankOneCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_NoHigherLocalCharges_openFree_rankOneCommonProjector.json) · [`SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_rankOneNoCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_GeneralizedReshetikhinCondition_periodic_rankOneNoCommonProjector.json) · [`SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_rankOneNoCommonProjector`](../../../catalog/results/SpinOneNearestNeighbor_HokkyoNonintegrability_periodic_rankOneNoCommonProjector.json) · [`GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic`](../../../catalog/results/GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic.json) · [`ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic`](../../../catalog/results/ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic.json) · [`HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic`](../../../catalog/results/HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic.json) · [`NoHigherLocalChargesExcludesThreeLocalConservedQuantity_periodic`](../../../catalog/results/NoHigherLocalChargesExcludesThreeLocalConservedQuantity_periodic.json) · [`ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic`](../../../catalog/results/ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic.json) · [`RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition_periodic`](../../../catalog/results/RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition_periodic.json) · [`GeneralizedReshetikhinConditionImpliesLocalConservedQuantityHierarchy_periodic`](../../../catalog/knowledge/generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) · [`ParametrizedReshetikhinConditionImpliesLocalConservedQuantityHierarchy_periodic`](../../../catalog/knowledge/parametrized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) · [`ReshetikhinConditionImpliesLocalConservedQuantityHierarchy_periodic`](../../../catalog/knowledge/reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md)

### 重要数学结构

**偶极矩与四极矩。** 无迹厄米算符在物理旋转下分解为自旋 1 与自旋 2 两个不可约空间，维数 3+5。对易子满足 [偶,偶]⊆偶、[偶,四极]⊆四极、[四极,四极]⊆偶，均理解为去掉 i 后的实空间关系。可用这一分解减少最高支撑方程的变量。固定 z 轴下，U=(X+iY)/√2、G={Z,U}、U² 的权重分别为 1、1、2。U(1) 的两格点磁化块大小为 1、2、3、2、1，Z₂ 为 5、4，Z₃ 为 3、3、3。时间反演同时排除单偶极势和偶极矩—四极矩混合键。

**总自旋与精确点。** A=S₁·S₂ 在总自旋 0、1、2 上的本征值为 −2、−1、1。故 P₀=(A²−I)/3，P₂=(A²+3A+2I)/6，P_swap=A²+A−I。由此 AKLT 的正尺度键去标量后为自旋 2 投影，有精确价键基态。其周期无高阶局域荷定理说明精确基态与整个谱的局域可积性可以分离。ULS 的严格键为 J(P_swap−I/3)，在 V=0 时有 SU(3) 对称性，在任意 V 下仍与 ∑V_j 对易。任意这样的 V 可由共同 U(3) 共轭对角化。PBQ 的生成元 e=3P₀ 满足 e²=3e、e_je_{j±1}e_j=e_j，tlQ 将回路参数改为 q²+1+q⁻²。

**共同投影和冻结量。** 秩一对称交换旋转到 Z 后，由于 Z 谱简单，有非平凡公共投影等价于 V 有一个磁化基向量作为本征向量，也等价于 V 的非零非对角元连接图不连通。quadraticIsing 中 P=I−Z² 标记空穴，非空穴区段上是 Jσᶻσᶻ+v₄σˣ 加标量。minimalMotzkinI/II 有未参与交换颜色的单点投影。minimalMotzkinInt 可用长度 k 的字串 +^{k−2}0− 的对角投影，内外均无可改变它的局域跃迁。取每个 k≥3 的固定位置投影即可构成相互对易层级，平移和的最高支撑非零也支持准局域方差检验。

**Kitaev 宇称。** W_j=exp(iπY_j)exp(iπX_{j+1})。整数自旋的三个 π 旋转在 SO(3) 中互相对易，因而 W_j 也彼此对易。它们与交换及 Z² 势对易。连续 k−1 个 W 的乘积首尾为非标量旋转，内部为第三轴旋转，故确切范围 k。周期平移和取不同长度，展开为无迹字串后按最高范围逐级独立。由此全链可有 L 和 Q，而某个扇区仍呈 PXP 动力学。

**Potts 与对偶。** τs=ωsτ 给出全局 Z₃。交换与时钟场的 Kramers–Wannier 对偶一般涉及周期扇区和扭转，不能直接登记为全空间逐尺寸恒等。超可积线取标准化的场 A₀ 和交换 A₁，使双重 Dolan–Grady 关系 [A_i,[A_i,[A_i,A_{1−i}]]]=16[A_i,A_{1−i}] 成立。令 H=A₀+lA₁、C=[A₀,A₁]，则 [A₀,C]−l[A₁,C]−16(1−l²)A₁ 与 H 对易，直接由 Jacobi 恒等式得到。含两个相邻交换的项给非零三格点分量。这为 superintegrablePotts 的 T 提供独立正向证明路线。其 G 仍因严格交换键彼此对易而失败。

**位置依赖旋转。** 对轴向族以单点角 jθ 旋转，开链能把电荷 1、2 的交换相位分别统一乘 e^{±iθ}、e^{±2iθ}，符号取决于共轭方向。环上闭合键留下总扭转 Nθ。只有满足相容条件的尺寸才能消去该扭转。这个区别对于复轴向子域的分类尤其重要。

- 🟣 **GPT 独立推导** 总自旋投影恒等式、公共投影的图判据以及局域投影和宇称乘积的确切范围证明。 catalog/models/spin_one_nearest_neighbor.md Known symmetries and conserved quantities、Equivalences and related models
- 🔵 **文献证明** TL 生成元及其变形回路参数。 [Eqs. (1.1)、(2.2)–(2.5)](https://arxiv.org/pdf/1601.04378)
- 🔵 **文献证明** 最小 Motzkin 链的任意支撑守恒荷与冻结机制。 [Sec. V C，Eqs. (65)–(77)](https://arxiv.org/pdf/2612.00796)
- 🔵 **文献证明** 三态手征 Potts 的 Onsager 及 Dolan–Grady 关系。 [Sec. 4，Eqs. (62)–(65)](https://arxiv.org/pdf/1109.6503)
- 🔵 **文献证明** 自对偶三态 Potts 链的时钟表示及对偶结构。 [Sec. II，Eqs. (1)–(6)](https://arxiv.org/pdf/1912.09464)
- 🟣 **GPT 独立推导** Dolan–Grady 关系给出超可积线的显式三格点守恒候选，周期链的最高三格点项来自相邻交换与共同位置时钟场的嵌套对易子。 本节 Potts 与对偶

库内依据　[`SpinOneNearestNeighbor`](../../../catalog/models/spin_one_nearest_neighbor.md) · [`RydbergBlockade4`](../../../catalog/models/rydberg_blockade4.md) · [`ThreeLocalConservedQuantity`](../../../catalog/criteria/three_local_conserved_quantity.md) · [`GeneralizedReshetikhinCondition`](../../../catalog/criteria/generalized_reshetikhin_condition.md) · [`LocalConservedQuantityHierarchy`](../../../catalog/criteria/local_conserved_quantity_hierarchy.md) · [`QuasilocalHierarchy`](../../../catalog/criteria/quasilocal_hierarchy.md)

### 收录价值与必要性

贡献指南要求完整模型能唯一重建物理空间与各尺寸哈密顿量，允许模型表述、子域形式化、命题登记和证明分阶段完成。当前投稿具有确定的算符基、尺寸与边界、参数空间、可区分键方向的测试及可追溯的标准形。清单把本次投稿也列为 formalized，应视为同一稳定 ID 的已有工作基础，不能据此判为重复，也不能据此认定全部子域已经形式化。

独立价值来自三方面。第一，自旋 1 的五个四极矩提供自旋 1/2 条目缺少的局域方向，涵盖一般 19 顶点、颜色守恒和手征相互作用。第二，BLBQ、AKLT、ULS、TB、PBQ 及其单离子扰动为正负判据提供参数连续且可严格比较的实例。第三，Kitaev 和最小 Motzkin 展示了局域投影层级、标准 boost、三格点守恒和扇区动力学之间的差异。删除本条目后，仅靠现有 XXZ、SpinHalfNearestNeighbor 或两个受约束条目不能保留这些模型的完整哈密顿量。

本次以 PROJECT_STATUS.jsonl 的 verified 记录判定 Lean 验收，没有重新构建仓库或重放回执。当前只读环境无法读取 paperlink 的技能文件，文献调查改用公开论文原文，已核对主要定理、矩阵约定和关键例外条件。没有查阅其他审核意见。未核实的开放边界和一般判据结论已保留为未知。上述限制不影响本次对定义正确性和独立价值的判断。

- 🟣 **GPT 独立推导** 现有四个其他模型均不能完整表示该无约束三态链的算符族。 PROJECT_STATUS.jsonl models 全部五条记录，含本投稿
- 🟣 **GPT 独立推导** 新增模型自然语言表述无需同时完成所有子域的 Lean 定义和证明。 catalog/models/README.zh.md 交付物、参数与子域、标准形、提交前检查，另见 CONTRIBUTING.zh.md 的贡献阶段说明

库内依据　[`SpinOneNearestNeighbor`](../../../catalog/models/spin_one_nearest_neighbor.md) · [`SpinHalfNearestNeighbor`](../../../catalog/models/spin_half_nearest_neighbor.md) · [`XXZ`](../../../catalog/models/xxz.md) · [`RydbergBlockade4`](../../../catalog/models/rydberg_blockade4.md) · [`AlternatingPXP`](../../../catalog/models/alternating_pxp.md)

</details>

<details><summary>后续研究建议（不影响收录，不自动登记）</summary>

| 建议研究的命题 | 已有证据 | 库内现状 | 研究价值 | 优先级 |
|---|---|---|---|---|
| 建立 spinOne 生成元正交基、双无迹键投影、周期密度规范和判据作用域的统一 Lean 引理。 | 迹 Gram 矩阵为 diag(2,2,2,2,6,2,2,2)，周期 N≥3 可反演严格键，开链 H₁、H₂ 可反演全部系数。 | 主模型已有 Lean 定义及生成元引理，清单仅三个子域有已验收结果。 | 消除大量重复矩阵计算，统一支持 75 个子域和多个周期判据。 | 高 |
| 形式化 blbqDNegative、axialRealNegative、sw1–sw6 和 HYC 复多项式违反域的 NoHigherLocalCharges。 | HYC 定理 1、9、13 及 Sengoku–Watanabe 定理 1，均有明确参数条件和 3≤k≤N/2 的周期排除结论。 | 文献已证，清单未登记这些模型专属结果。 | 一次覆盖 Heisenberg、AKLT、加场 TB、加场 PBQ 和大量轴向链。 | 高 |
| 证明对称双线性 rankThree 在任意单点势下满足 HokkyoNonintegrability，并进一步调查非对称满秩双线性交换。 | Hokkyo 命题 15 覆盖无场。本文的三格点四极矩投影显示一般单点势不贡献关键阻碍。 | 无场有文献证明，任意势为本次独立推导，非对称推广尚待核验。 | 有望把一个三轴耦合定理扩大到含任意偶极和四极势的整个满秩对称族。 | 高 |
| 为 ULS、PBQ、ZF、XXC、IK、TL 和 HYC 例外族提交显式 ReshetikhinCondition 见证，开发守恒场下的双参数编织解。 | 本次完成三格点差分的精确代数检查。正则 R 构造与 boost 递推有相应文献依据。 | 本模型目前只有 freeSpins 的 R、P 已验收。一般 R 或 P 到局域层级的库内关系仍为 waiting。 | 形成可复用的正向证明方法，并精确区分固定密度条件和守恒场可积性。 | 高 |
| 把任意共同单点投影、Kitaev 键宇称和冻结构型统一用于构造两边界的确切范围局域层级。 | 公共投影乘积、连续宇称乘积与最小 Motzkin 字串均给出显式见证。Fan 等还给出标准 boost 失败的例子。 | 秩一公共投影已验收，其他族未登记。QuasilocalHierarchy 仍为 proposed。 | 可产生判据间的严格反例，并为准局域方差独立性提供简单测试。 | 高 |
| 检验 rankTwoEqualMagnitude、rankTwoUnequalMagnitude 的任意高阶守恒荷及 rankOneNoCommonProjector 的完整分类。 | 秩二的二阶递推在偶长环有多个解，标准 Hokkyo 作用域失效。本次推导排除了秩二三格点守恒量。秩一无公共投影已知 G 失败、H 不适用。 | 任意高阶结论未知，清单没有可直接使用的自旋 1 覆盖定理。 | 研究二阶唯一性失效后的替代递推，避免由低阶阻碍误判全局域层级。 | 中 |
| 精确比较规范化 openFree 与反射方程开链，求出可积端场在本模型自由端约定中的交集。 | 原始键和规范化键在开链上相差端点偏迹。Fireman 等给出 19 顶点边界参数，Nepomechie–Pimenta 给出 TL 开链转移矩阵。 | 一般开放边界结论未核实。已验收的开链结果集中于自由自旋和秩一公共投影。 | 使开链正向结果可直接对接目录，同时防止将周期不可积定理越界使用。 | 中 |
| 研究复轴向十个必要多项式的共同零点、扭转 XXC、截断 Motzkin 和手征 Potts 的精确判据。 | HYC 附录 C、Maassarani 的交换相位、Fan 等附录 H 和 Dolan–Grady 关系提供明确的代数起点。 | 部分子域尚未命名，部分已有文献可积结构但未对接本库谓词。 | 扩大已知可积流形，并检验非差分 R、广义三格点条件和局域层级的区别。 | 中 |

</details>
