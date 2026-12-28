"""CD-008. Public reading notes and proposed splits, with no assumed results."""

CASE = "CD-008"
PROJECT = "L-CD-008-MiLAC-Rigidity"
SOURCE = "formal/MiLACTree.lean"
TARGET = "LCD008_MiLACRigidity.Conjecture"
CONTEXT = (
    "N ≥ 4，P = N+2。先固定简单图 G 和任意端口排列 σ。E 输入两路，W 在天线端输出指定的 F，在两个射频端为零。F 取 Haar 酉矩阵的前两列。B 为实对称电纳矩阵，非边的非对角元为零，对角元自由。记 Z = E+W、Y = −i(E−W)。所有维数按实数计。",
    "N ≥ 4, P = N+2. Fix a simple graph G and any port permutation σ first. E injects the two inputs. W places the prescribed F on the antennas and zeros at the RF ports. F is the first two columns of a Haar unitary. B is real symmetric with free diagonal and zeros at off-diagonal nonedges. Write Z = E+W and Y = −i(E−W). Count dimensions over ℝ.")
SPEC = dict(
    slug="milac", module="MiLAC", target=TARGET, path="layers", from_id="mw-v1",
    title=("双流 MiLAC 三维刚性猜想", "Three-dimensional rigidity for dual-stream MiLACs"),
    question=("元件一样多，换一种接线就会丢掉波束吗？",
              "Can rewiring the same components put beams out of reach?"),
    summary=("两路射频信号要同时送到一组天线。能否只看连接图在三维空间中是否刚性，就知道电路能否精确实现几乎所有目标波束对？",
             "Can rigidity of a wiring graph in three dimensions tell us whether two RF inputs can synthesize almost every prescribed pair of orthonormal beams?"),
    context=("微波线性模拟计算机（MiLAC）用可调元件直接分配两路射频信号。工程师要在布板前判断，少接几条线会不会让一整类波束无法实现。这里借用杆件框架的刚性来问这个问题，三维坐标仅用于检验图，与天线的实际位置无关。",
             "A microwave linear analog computer (MiLAC) routes two RF streams through tunable components. Before layout, can we tell which sparse wiring patterns would lose a family of beam pairs? We borrow rigidity from bar frameworks. Their 3D coordinates test the graph and do not describe antenna positions."),
    formula="Pr₍Haar₎[∃ B ∈ 𝓑(G),  S(B) E = W(F)] = 1   ⇔   rankᵍᵉⁿ R₃(G) = 3P − 6",
    claim=("对每个 N ≥ 4、每张 P = N+2 个端口的简单图和每种预先固定的射频端口安排，猜想电路能零反射地精确生成几乎所有正交归一波束对，当且仅当该图在三维空间中具有泛型无穷小刚性。",
           "For every N ≥ 4, every simple graph on P = N+2 ports and every fixed RF layout, we conjecture that exact reflection-free synthesis of almost every orthonormal beam pair is equivalent to generic infinitesimal rigidity in three dimensions."),
    example=dict(
        caption=("64 根天线的两种候选布线", "Two candidate layouts for 64 antennas"),
        columns=[("布线", "Wiring"), ("端口间支路", "Couplings"), ("最大度", "Max degree")],
        rows=[["Stem", 192, 65], ["Path³", 192, 6]],
        note=("两者另有 66 个独立对地元件，共 258 个可调元件。最大度只计端口间连线。若猜想成立，低度数布线也有望达到相同的覆盖要求。这里没有估计线长或插入损耗。",
              "Each design adds 66 independent shunts for 258 tunable elements. Degree counts inter-port couplings only. The conjecture predicts the same coverage despite the lower maximum degree. Wiring length and insertion loss are outside the model.")),
    model=[
        ("端口与目标", "Ports and target",
         "固定 G 和排列 σ。按逻辑顺序，E = [I₂; 0]、W(F) = [0; F]，再用 σ 把各行送到相应顶点。F ∈ ℂᴺˣ² 满足 FᴴF = I₂。两列顺序、相位均给定，不允许事后数字旋转。",
         "Fix G and σ. In logical order E stacks I₂ above zero and W(F) stacks zero above F. Permute both by σ. The N × 2 complex matrix F satisfies FᴴF = I₂. Column order and phases are prescribed, with no digital post-rotation."),
        ("单频无损网络", "Lossless network",
         "互易、单频，参考导纳归一化。𝓑(G) 中的 B 实对称，非边处的非对角元为零。独立对地电纳使对角元自由，所有参数可取任意有限实数，允许为零。S(B) = (I+iB)⁻¹(I−iB)。",
         "Assume reciprocity, one frequency and normalized reference admittance. In 𝓑(G), B is real symmetric with off-diagonal zeros on nonedges. Independent shunts leave its diagonal free. Settings are arbitrary finite reals, including zero. S(B) = (I+iB)⁻¹(I−iB)."),
        ("几乎所有", "Almost every",
         "F 取 U(N) 上归一化 Haar 随机酉矩阵的前两列，即复 Stiefel 流形上的均匀分布。先定布线和端口，再抽 F，最后允许按 F 选 B。要求精确实现，极限逼近不够。",
         "Take the first two columns of a normalized Haar unitary in U(N), giving the uniform complex Stiefel law. Choose wiring and ports before drawing F. Settings may depend on F. A limit of approximations does not count."),
        ("三维刚性", "3D rigidity",
         "给每个顶点任意三维坐标。边 uv 的行在 u、v 的列块分别填 pᵤ−pᵥ、pᵥ−pᵤ，其余为零。取所有坐标中最大的秩，射频端口也可动。目标为 3P−6，既不要求全局刚性，也不固定某次嵌入。",
         "Assign 3D coordinates to every vertex. Edge uv contributes pᵤ−pᵥ at u and pᵥ−pᵤ at v, zero elsewhere. Maximize rank over placements, leaving RF vertices free. The target is 3P−6. Neither global rigidity nor a particular embedding is required."),
    ],
    boundary=("一个失败的 F 可能落在零测集里。柔性图成功一次也无法说明它覆盖几乎所有 F。容量相同、输出子空间相同、趋近目标和精确实现是不同要求。以下文献提供背景，未用作本猜想的证明。",
              "One failed frame could lie in a null set. A success on a flexible graph cannot establish almost-everywhere coverage either. Equal capacity, equal output spans, approximation and exact realization are distinct. The references provide context only."),
    bridge=("微波电路 × 框架刚性", "Microwave networks × rigidity theory",
            "FL-001 研究反射如何进入端口方程。这里追问哪些连接能够消除两路输入反射并保持指定输出。可以分别研究电路方程、图的秩、从秩到可实现性和反向的必要条件。四条路线都是待审的研究提案。",
            "FL-001 studies how reflections enter port equations. Here we ask which connections can suppress both input reflections while delivering the requested outputs. The four proposed branches study circuit equations, graph rank and the two directions between rank and feasibility."),
    related=[("L-FL-001-Microwave-Network-Reflections", "formal/index.html")],
    sources=[
        ("MiLAC architectures for MIMO · circuit model and stem construction", "https://arxiv.org/abs/2506.15052"),
        ("MiLAC RF chains and the fully digital Cramér–Rao bound", "https://arxiv.org/abs/2606.23986"),
        ("Gross & Sullivant · graph rank and rigidity", "https://arxiv.org/abs/1404.6989"),
        ("Hyperbanana graphs · the flexible double banana", "https://arxiv.org/abs/1308.3281"),
        ("Mergen · BD-RIS capacity suprema and rigidity (preprint abstract, different objective)", "https://www.gokhanmergen.com/agentic-information-theory/papers/ris-connectivity.html"),
    ],
)

NODES, SPLITS, GUIDES, POINTS, JOIN_POINTS = [], [], {}, {}, {}


def key(suffix):
    return CASE + ("-" + suffix if suffix else "")


def goal(code, decl, points, title, question, claim, reduction, risk, scope):
    tid = key(code)
    NODES.append(dict(id=tid, target="RT8." + decl if code else TARGET, title=title,
                      claim=claim, reduction=reduction, risk=risk, prerequisites=[]))
    GUIDES[tid] = (question, scope)
    POINTS[tid] = points


def plan(code, children, decl, points, assembly, hardest, question, scope):
    tid = key(code)
    SPLITS.append(dict(parent=tid, children=[key(c) for c in children.split()],
                       join="RT8." + decl, assembly=assembly, hardest=hardest))
    GUIDES[tid + "-JOIN"] = (question, scope)
    JOIN_POINTS[tid + "-JOIN"] = points


goal("", "", 500, SPEC["title"], SPEC["question"], SPEC["claim"],
     ("分别核对物理方程、图秩和两个方向的可实现性，避免把布线计数当成充分条件。",
      "Check the circuit equation, graph rank and both directions of feasibility independently. A component count alone is inconclusive."),
     ("不要调换“对每种端口安排”和“几乎处处”，也不要用某个信道的容量相等代替指定双列。",
      "Keep each port layout fixed before taking the almost-everywhere statement. Capacity on a chosen channel is a different goal."),
     ("验收完整等价式。左右两边分别是精确实现概率为 1 和三维刚性矩阵的最大秩为 3N。",
      "Prove the whole equivalence. The left side is probability one of exact synthesis. The right side is maximum 3D rigidity rank 3N."))

goal("A", "Circuit", 150, ("散射与线性方程", "Scattering and linear equations"),
     ("固定一次调参后，两种方程对同一组输出的判定是否完全相同？",
      "For one setting, do the scattering and linear equations agree on the requested outputs?"),
     ("对任意实对称 B、端口排列和复矩阵 F，Exact σ F B 与 BZ = Y 等价。",
      "For any real symmetric B, layout and complex F, Exact σ F B is equivalent to BZ = Y."),
     ("只研究一次设置。可逆性与端口等式可各自检查，不涉及图的秩和概率。",
      "Work at a single setting. Check invertibility and port balance separately, independently of graph rank or probability."),
     ("两边必须使用同一个 B，且 Exact 含有可逆性约束。",
      "Both sides must use the same B. Exact includes the invertibility requirement."),
     ("任意 N、F 都要成立，不能额外假设 F 的列正交。", "Cover every N and F without adding an orthogonality hypothesis."))

goal("A1", "Invertible", 100, ("分母能否奇异", "Invertibility of I + iB"),
     ("实对称电纳会让散射公式的分母奇异吗？",
      "Can real symmetric susceptances make the scattering denominator singular?"),
     ("实对称 B 满足 det(I+iB) 在 ℂ 中可逆。",
      "For real symmetric B, the complex determinant of I+iB is a unit."),
     ("只处理一个方阵，去掉输入、输出、图和 Haar 分布。",
      "Handle a single square matrix. No input, output, graph or Haar distribution appears."),
     ("B 可以有负特征值，也可以奇异。不能附加正定性。",
      "B may be singular or have negative eigenvalues. Positive definiteness is unavailable."),
     ("证明行列式为单位。不能用 Lean 在奇异矩阵上也定义了逆来跳过这个条件。",
      "Establish a unit determinant. Lean’s total inverse operation does not certify invertibility."))

goal("A2", "Balance", 0, ("端口等式的符号", "Signs in port balance"),
     ("把入射波和出射波移到两边，虚数单位的符号是否一致？",
      "Do the signs of the imaginary unit agree in both forms of port balance?"),
     ("对任意实矩阵 B，(I−iB)E = (I+iB)W 与 B(E+W) = −i(E−W) 等价。",
      "For any real B, (I−iB)E = (I+iB)W is equivalent to B(E+W) = −i(E−W)."),
     ("从已经清除分母的等式出发，练习复标量和矩阵的运算。",
      "Start with the cleared equation. The exercise only involves complex scalars and matrices."),
     ("本题不假设 B 对称。不能改变 E 或 W 的列顺序。",
      "Symmetry of B is unavailable. Preserve the column order of E and W."),
     ("零分练习。提交两个方向的等价性，不需要证明逆矩阵存在。",
      "Unscored exercise. Check both directions without any claim about the inverse."))

goal("B", "RigidityTest", 200, ("响应秩与三维刚性", "Response rank and rigidity"),
     ("先允许任意测试矩阵，最大响应秩能否恰好识别刚性图？",
      "With arbitrary test matrices, can the maximum response rank identify rigid graphs?"),
     ("Peak G 表示存在复双列 Z，使所有允许 B 产生的 BZ 的实线性张成空间维数至少 4N+2。猜想 Peak G ↔ Rigid G。",
      "Peak G means that for some complex pair Z the real span of all allowed BZ has dimension at least 4N+2. Test Peak G ↔ Rigid G."),
     ("先研究仿射坐标、换坐标的可行性和刚性秩上限。这里的 Z 无须来自真实波束。",
      "Separate affine coordinates, the existence of a chart witness and a rigidity ceiling. No physical frame is required for Z."),
     ("3N 来自刚性矩阵，4N+2 来自实响应空间。两者的定义和单位不同。",
      "3N counts rigidity rank. 4N+2 counts real response dimensions. Keep the two definitions separate."),
     ("对同一张图证明双向判据。这里没有射频端口指派或概率论的前提。",
      "Establish the equivalence on the same graph without assuming a port layout or a probability law."))

goal("B1", "ChartRank", 150, ("仿射坐标中的秩", "Rank in an affine chart"),
     ("把三维点写成两列复数后，两种秩的差是否总等于端口数？",
      "After encoding 3D points as two complex columns, is the rank difference always the port count?"),
     ("对每个 p，令 Z 的行为 (1+ix, y+iz)。检验 responseRank G Z = P + rank R₃(G,p)。",
      "At each placement p take rows (1+ix, y+iz). Test responseRank G Z = P + rank R₃(G,p)."),
     ("给定坐标即可研究秩恒等式，无须找最大值或生成均匀波束。",
      "Study a pointwise rank identity at fixed coordinates. No maximization or random frame is needed."),
     ("允许点重合和退化。刚性矩阵的两条反向行不能分别计作独立约束。",
      "Allow coincident and degenerate placements. Repeated edge orientations cannot be counted separately."),
     ("同一组坐标下比较两个实维数，不能只验证一般位置。",
      "Compare the two real dimensions at the same placement, including nongeneric ones."))

goal("B2", "ChartWitness", 150, ("仿射坐标中的见证", "A chart witness"),
     ("若某个 Z 达到秩门槛，能否在第一列实部全为 1 时也达到？",
      "If a test reaches the rank threshold, can another reach it with first real coordinate one at every port?"),
     ("Peak G 蕴含存在三维点列 p，使 chart p 达到 Full 门槛。",
      "Peak G implies that some 3D placement p has Full G (chart p)."),
     ("只比较两种测试矩阵的取值范围，完全不涉及刚性矩阵的元素。",
      "Compare two classes of test matrices without manipulating any rigidity matrix."),
     ("给定的见证可以有零坐标。结论允许另选见证，但图不能换。",
      "The initial witness can have zero coordinates. The new witness may differ, the graph must stay fixed."),
     ("需要一个同时适用于全部端口的新见证，不能按边单独选取。",
      "Produce one witness for all ports at once. Separate choices per edge are insufficient."))

goal("B3", "RankCap", 100, ("三维刚性秩上限", "3D rank ceiling"),
     ("退化的点配置会超过通常的三维秩上限吗？",
      "Can a degenerate placement exceed the usual 3D rigidity ceiling?"),
     ("对 P = N+2 个顶点的任意图和三维点列，刚性矩阵的秩至多 3N。",
      "For any graph on P = N+2 vertices and any 3D placement the rigidity rank is at most 3N."),
     ("只用实数和图，去掉电路、复数和响应空间。",
      "Work with real coordinates and a graph. No complex circuit or response space is involved."),
     ("所有点重合或共线时，不能直接假设六种刚体运动线性独立。",
      "Do not assume six independent rigid motions when points coincide or are collinear."),
     ("保留 N ≥ 4，覆盖每张简单图和每个点列，不能钉住输入顶点。",
      "Keep N ≥ 4 and handle all simple graphs and placements without pinning the inputs."))


goal("C", "Sufficiency", 200, ("从秩到波束", "From rank to beams"),
     ("任意测试达到门槛后，真实双流波束是否几乎处处可解？",
      "Does a high enough unrestricted rank give solutions for almost every physical frame?"),
     ("对每种固定 σ，Peak G 蕴含 Haar 几乎处处存在满足图约束的 B 使 BZ = Y。",
      "For each fixed σ, Peak G implies that a graph-supported B solves BZ = Y for Haar-almost every frame."),
     ("把找一个物理见证、推广到几乎处处和求解一个确定的线性系统分开。",
      "Separate a physical witness, a measure-one statement and a deterministic linear system."),
     ("普通复矩阵上的一般性未必会延伸到正交归一的双列矩阵上。",
      "Genericity among all complex matrices need not transfer to the orthonormal frames."),
     ("仅证明充分方向的线性可行性。不能预设 F 的分布在整个矩阵空间有密度。",
      "Prove the sufficient direction for linear feasibility. The law of F need not have a density on the ambient matrix space."))

goal("C1", "FrameWitness", 150, ("找一个物理见证", "One physical frame"),
     ("输入行固定、天线列正交归一时，还能找到达到门槛的 Z 吗？",
      "Does a threshold witness exist with fixed input rows and orthonormal antenna columns?"),
     ("若 Peak G 成立，对任意固定 σ，存在 FᴴF = I₂ 且 Full G (E+W(F))。",
      "Given Peak G, for each fixed σ seek F with FᴴF = I₂ and Full G (E+W(F))."),
     ("只找一个符合端口约束的双列，无须证明典型性或构造电纳。",
      "Find one physical frame without proving typicality or constructing a network."),
     ("直接把任意见证的两列正交化可能改变两行输入或响应秩。",
      "Orthogonalizing arbitrary columns could change the input rows or the response rank."),
     ("给定任意布局后再选 F，同一 F 必须同时满足正交与秩条件。",
      "For each given layout the same F must satisfy both the frame and rank requirements."))

goal("C2", "TypicalRank", 150, ("从一点到几乎处处", "Typical frame rank"),
     ("如果一个正交波束对达到秩门槛，随机目标几乎必然也能达到吗？",
      "If one orthonormal pair reaches the threshold, does a random target almost surely reach it?"),
     ("给定一个满足 Full 的物理见证，证明 Haar 抽取的 F 几乎必然为正交归一双列且满足同一秩门槛。",
      "From one physical Full witness, show that a Haar draw is almost surely an orthonormal frame meeting the same rank threshold."),
     ("见证已给定，只处理分布和秩，不用寻找满足 BZ = Y 的 B。",
      "The witness is supplied. Address the distribution and rank without solving BZ = Y."),
     ("非空开集只能直接给出局部信息。结论要求例外集测度为零。",
      "A nonempty open set provides only local information. The exceptional set must be null."),
     ("概率针对 U(N) 的归一化 Haar 测度与前两列映射。保留同一 G 和 σ。",
      "Use normalized Haar measure on U(N) and the first two columns, with G and σ unchanged."))

goal("C3", "FullSynthesis", 150, ("固定目标的合成", "Synthesis of one target"),
     ("目标达到秩门槛以后，是否存在完全符合布线的实对称解？",
      "When the target meets the threshold, is there a real symmetric solution with exactly the allowed wiring?"),
     ("若 FᴴF = I₂ 且 Full G Z 成立，求允许的 B 使 BZ = Y。",
      "For an orthonormal F with Full G Z, seek an allowed B with BZ = Y."),
     ("分别检查右端相容性、四列独立性、实对称延拓和稀疏实现。没有几乎处处量词。",
      "Separate compatibility, column independence, real symmetric extension and sparse realization. There is no almost-everywhere quantifier."),
     ("秩达到门槛不能直接当成对任意右端满射。",
      "The threshold alone must not be read as surjectivity onto all right-hand sides."),
     ("任意满足两个前提的固定 F 都要有有限解，包含可能的特殊点。",
      "Require a finite solution at each F meeting both premises, including exceptional frames."))

goal("C31", "Compatibility", 100, ("两种转置的相容性", "Two compatibility tests"),
     ("目标波束强制出的右端会同时满足两种对称关系吗？",
      "Does the prescribed right-hand side meet both symmetry requirements?"),
     ("FᴴF = I₂ 时，检验 ZᴴY 是 Hermitian 矩阵且 ZᵀY 对称。",
      "Under FᴴF = I₂, check that ZᴴY is Hermitian and ZᵀY is symmetric."),
     ("只比较两个 2 × 2 乘积。无需处理电纳矩阵、稀疏图或测度。",
      "Compare two 2 × 2 products. There is no network matrix, sparse graph or measure."),
     ("转置与共轭转置不能互换，不能把复正交误写成实正交。",
      "Distinguish transpose from conjugate transpose and complex orthogonality from real orthogonality."),
     ("两项都要成立，且使用同一个端口排列和相同的复数符号约定。",
      "Establish both conditions with a common layout and the prescribed complex sign convention."))

goal("C32", "Independence", 100, ("四个实列的独立性", "Four real columns"),
     ("如果两列复场分出的四个实列线性相关，响应还可能达到门槛吗？",
      "Can a response reach the threshold when its four real columns are dependent?"),
     ("任意 G、Z 若满足 Full，拼接 [Re Z, Im Z] 后的实秩为 4。",
      "For any G and Z with Full G Z, the real rank of [Re Z, Im Z] equals four."),
     ("只推断输入的实秩，不需要求解右端或施加波束约束。",
      "Infer only the real input rank. No right-hand side or frame constraint is needed."),
     ("两列在复数域上线性独立不足以替代四个实列独立。",
      "Independence of two complex columns alone is weaker than the four-real-column requirement."),
     ("不限制 Z 来自物理波束，结论必须对所有达到响应门槛的 Z 成立。",
      "Allow unrestricted Z and cover every witness reaching the response threshold."))

goal("C33", "SymmetricExtension", 150, ("实对称延拓", "Real symmetric extension"),
     ("指定四个独立实列上的作用后，两项相容条件足以找到实对称延拓吗？",
      "Do the two compatibility tests suffice to extend the prescribed action on four independent real columns?"),
     ("给定实列秩为 4 的 Z 和相容的 Y，求实对称 B 使 BZ = Y。",
      "Given Z of real column rank four and compatible Y, seek a real symmetric B with BZ = Y."),
     ("允许所有端口互连。问题不依赖图、抽样、射频安排或具体目标。",
      "Allow all port connections. The question does not use graph structure, sampling or an RF layout."),
     ("复 Hermitian 解未必为实矩阵。必须同时满足实性与对称性。",
      "A complex Hermitian solution need not be real. Both reality and symmetry are required."),
     ("输入是任意相容的 Z、Y，输出是一个对两个复列都有效的实对称矩阵。",
      "For any compatible Z and Y provide one real symmetric matrix acting on both complex columns."))

goal("C34", "Sparsification", 150, ("保留作用的稀疏化", "Sparse realization"),
     ("达到门槛后，能否按给定的稀疏图复现稠密网络的作用？",
      "Once the threshold is met, can a sparse graph reproduce the action of a dense network?"),
     ("给定 Full G Z，任意实对称 B 应存在满足图约束的 A，使 AZ = BZ。",
      "Given Full G Z, for every real symmetric B seek an allowed A with AZ = BZ."),
     ("右端已有稠密网络作见证。只比较两个响应空间。",
      "A dense network already witnesses the right-hand side. Compare the two response spaces."),
     ("只要求在给定的 Z 上相等，不能临时增加支路或改变 Z。",
      "Equality is required at the specified Z. Extra edges or changes to Z are unavailable."),
     ("A 可依赖 B 和 Z，必须保持精确相等，不能只控制一个误差界。",
      "A may depend on B and Z and must preserve their action exactly. An error bound alone is insufficient."))


goal("D", "Necessity", 200, ("从波束回到秩", "From beams back to rank"),
     ("几乎所有目标都有解，能否排除响应秩始终不足的布线？",
      "If almost every target is feasible, can a wiring pattern always fall short of the response threshold?"),
     ("对固定 G、σ，若 Haar 几乎处处有线性解，则存在一个 Z 使 Full G Z 成立。",
      "For fixed G and σ, almost-everywhere linear feasibility should imply Full G Z for some Z."),
     ("单独研究反射方向、解对目标变化的响应和一个确定的维数不等式。",
      "Examine reflection directions, responses to target variations and a deterministic dimension inequality separately."),
     ("只能得到存在一个高秩测试的结论。可行性的前提是测度为一，不能从单次成功出发。",
      "The conclusion asks for one high-rank test. The premise needs measure one, not an isolated success."),
     ("只研究必要方向。不可预设能光滑地、唯一地或有界地选择所有电纳解。",
      "Treat necessity alone. A smooth, unique or bounded global choice of settings is unavailable."))

goal("D1", "ReflectionRank", 150, ("对地元件的反射维数", "Shunt reflection dimension"),
     ("仅改变各端口的对地元件，能否覆盖六个实反射方向？",
      "Can changes to shunts alone span six real reflection directions?"),
     ("Haar 几乎处处，所有实对角 H 产生的 ZᵀHZ 的实张成维数至少为 6。",
      "For almost every frame, the real span of ZᵀHZ over real diagonal H has dimension at least six."),
     ("只研究端口行和实对角变化，不需要电纳解、图或切空间。",
      "Use port rows and real diagonal changes alone. No network solution, graph or tangent space is needed."),
     ("两路输入固定为实标准基向量，天线行受列正交约束，不能当成独立复高斯行。",
      "Input rows are fixed real basis vectors. Antenna rows obey column orthogonality and cannot be treated as independent complex Gaussians."),
     ("从 N = 4 开始覆盖每个布局，使用普通转置并按实数计维。",
      "Cover each layout starting at N = 4, using ordinary transpose and real dimension."))

goal("D2", "RegularLift", 150, ("同一设置的局部变化", "Local variations at one setting"),
     ("几乎处处能解，是否几乎处处还能用同一工作点跟随任意切向变化？",
      "Does almost-everywhere feasibility allow all tangent variations at a common setting for almost every frame?"),
     ("几乎处处存在一个可行 B，使每个切向 T 都有符合图约束的 H 满足 HZ = i(I+iB)W(T)。",
      "At almost every frame seek a single feasible B such that each tangent T admits an allowed H with HZ = i(I+iB)W(T)."),
     ("只需局部一阶条件，不要求估计反射维数、证明刚性或选择全局连续解。",
      "Ask only for first-order lifting. There is no reflection count, rigidity statement or global continuous selection."),
     ("先选 B 再量化 T。每个 T 各自选不同的 B 会削弱命题。",
      "Choose B before quantifying over T. A separate operating point for each T weakens the claim."),
     ("保留前提中的几乎处处可行性。结论中 H 可依赖 T，且允许剔除零测集。",
      "Use only the stated almost-everywhere feasibility. H may depend on T and a null exceptional set is permitted."))

goal("D3", "DimensionBudget", 150, ("两类变化的维数预算", "Dimension budget"),
     ("一个工作点既能跟随波束变化又有六个反射方向，响应空间需要多大？",
      "How large must the response space be at a setting supporting both beam variations and six reflection directions?"),
     ("给定同一个 F 和可行 B，若 Rich 与 Lifts 同时成立，则 responseRank G Z ≥ 4N+2。",
      "At one F and one feasible B with both Rich and Lifts, test responseRank G Z ≥ 4N+2."),
     ("先独立研究切空间大小、反射为零的变化和变化映射的单射性。无须证明工作点存在。",
      "Separate tangent dimension, reflection-free variations and injectivity. Existence of the operating point is supplied."),
     ("两个维数不能未经论证直接相加。需对应同一响应空间、同一工作点。",
      "Adding dimensions requires justification inside the same response space and at the same operating point."),
     ("只在给定全部前提时要求实维数下界，不涉及概率或例外点。",
      "Obtain a real dimension lower bound under the stated pointwise hypotheses, without probability or exceptional sets."))

goal("D31", "TangentDimension", 100, ("双列波束的切空间", "Tangent dimension"),
     ("保持两列正交归一时，有多少独立的一阶变化？",
      "How many independent first-order variations preserve column orthonormality?"),
     ("若 FᴴF = I₂，满足 FᴴT + TᴴF = 0 的 T 所张成的实空间维数为 4N−4。",
      "For FᴴF = I₂, the real span of T satisfying FᴴT + TᴴF = 0 has dimension 4N−4."),
     ("只需一个复矩阵空间里的维数，不涉及布线或反射计算。",
      "Compute a dimension in a complex matrix space, independently of wiring or reflection."),
     ("两列各自的相位仍是目标的一部分，不能对酉旋转取商。",
      "The column phases belong to the target. Do not quotient by unitary rotations."),
     ("Lean 把等式写成维数加 4 等于 4N，避免自然数减法的截断。",
      "Lean states dimension plus four equals 4N to avoid truncated subtraction of natural numbers."))

goal("D32", "ReflectionKernel", 100, ("变化的反射投影", "Reflection of variations"),
     ("一个可行设置对应的输出变化，在两路输入端的反射投影是否为零？",
      "Does the reflection projection vanish on output variations at a feasible setting?"),
     ("实对称 B 满足 BZ = Y 时，任意 T 都满足 Zᵀ i(I+iB)W(T) = 0。",
      "When real symmetric B satisfies BZ = Y, test Zᵀ i(I+iB)W(T) = 0 for every T."),
     ("只核对一个矩阵恒等式。无需维数估计和测度论。",
      "Check a single matrix identity without dimension estimates or measure theory."),
     ("这里是 Zᵀ 而非 Zᴴ。T 无需满足切向约束。",
      "Use Zᵀ in this projection. T is unrestricted, even outside the tangent space."),
     ("给定对称性和端口线性方程，覆盖任意 F 和 T，不能另加图或正交条件。",
      "Rely only on symmetry and port balance. Cover arbitrary F and T without graph or orthogonality restrictions."))

goal("D33", "InjectiveResponse", 100, ("输出变化能否区分", "Distinguishing variations"),
     ("两种不同的天线变化能否在电路方程中留下完全相同的响应？",
      "Can distinct antenna variations produce the same response in the circuit equation?"),
     ("对实对称 B，映射 T ↦ i(I+iB)W(T) 为单射。",
      "For real symmetric B, test injectivity of the map T ↦ i(I+iB)W(T)."),
     ("仅比较两组输出变化。去掉切向、可行性和六维反射条件。",
      "Compare only two output variations. No tangent, feasibility or reflection-rank hypothesis remains."),
     ("必须处理任意排列 σ，不能假设两个射频输入恰好排在物理端口的最前面。",
      "Support any permutation σ. The two RF inputs need not occupy the first physical ports."),
     ("证明整个复双列空间上的单射性。A1 是相关方向，未在本题中假设成立。",
      "Cover the full complex two-column space. A1 is related but is not assumed here."))


plan("", "A B C D", "RootJoin", 0,
     ("仅把电路等价式、刚性判据、充分性和必要性作为前提，检查是否足以恢复原题。",
      "Check whether circuit equivalence, the rigidity criterion, sufficiency and necessity together entail the root."),
     ("最难的反向问题只要求从典型线性可行性得到一个高秩见证，不再涉及散射逆矩阵或三维图。",
      "The converse seeks a single rank witness from typical linear feasibility, without the scattering inverse or 3D framework."),
     ("四条分支若都成立，是否恰好覆盖原猜想的全部量词？",
      "If all four branches hold, do they cover every quantifier of the original conjecture?"),
     ("仅验收含四个前提的蕴含式。不能据此宣布任一前提或原题成立。",
      "Only the implication with four premises is checked. This establishes neither the premises nor the root."))

plan("A", "A1 A2", "CircuitJoin", 0,
     ("在可逆条件与清除分母后的等价式均成立的前提下，检查两种表达是否一致。",
      "Assume invertibility and the cleared equivalence and check the two representations agree."),
     ("可逆性只涉及一个实对称矩阵，另一个分支只涉及矩阵等式。",
      "One branch deals with a real symmetric matrix alone, the other with matrix equality alone."),
     ("A1 和 A2 足以恢复含有真正逆矩阵的电路条件吗？",
      "Do A1 and A2 recover the circuit condition with a genuine inverse?"),
     ("条件练习。保留同一个 B 的双向关系，不能略去行列式为单位的要求。",
      "Conditional exercise. Keep the equivalence for one B and the unit determinant requirement."))

plan("B", "B1 B2 B3", "RigidityJoin", 0,
     ("假定逐点秩恒等式、坐标见证和刚性秩上界，检查图的两个判据是否一致。",
      "Assume the pointwise identity, a chart witness and the rigidity ceiling. Compare the two graph criteria."),
     ("秩恒等式只涉及一个固定点列，见证转化只涉及响应矩阵。没有子题同时比较两个最大秩。",
      "The identity concerns a fixed placement and the witness transfer involves response matrices alone. No child compares both maximal ranks."),
     ("三项前提能否给出同一图上的双向判据？",
      "Can the three premises yield both directions on the same graph?"),
     ("条件练习。区分特定点列达到门槛和任意点列都服从上界。",
      "Conditional exercise. Separate attainment at one placement from a universal upper bound."))

plan("C", "C1 C2 C3", "SufficiencyJoin", 0,
     ("分别假定物理见证、典型秩与逐点合成，把三项要求放在同一图和同一布局下。",
      "Assume the frame witness, typical rank and pointwise synthesis for the same graph and layout."),
     ("最难的测度问题有一个已给的见证，且只需判断秩，无须同时求电路解。",
      "The measure question starts with a supplied witness and asks for rank alone, without synthesis."),
     ("一个物理见证、测度结论与合成条件是否足以保证几乎处处可行？",
      "Do the witness, measure and synthesis conditions ensure almost-everywhere feasibility?"),
     ("条件练习。保留 μ 及其 Haar 条件，不要求存在适合所有 F 的同一个 B。",
      "Conditional exercise. Preserve the Haar law μ without requiring a single B for all F."))

plan("C3", "C31 C32 C33 C34", "SynthesisJoin", 0,
     ("核对右端、列秩、稠密解与布线限制四项条件能否在相同 Z 和 Y 上衔接。",
      "Check compatibility, column rank, dense extension and graph restrictions at a common Z and Y."),
     ("最难的稠密延拓不限制布线，稀疏化则已经给定一个稠密解。",
      "The extension has no wiring restriction. Sparsification begins with a dense solution."),
     ("四个线性代数前提合在一起是否给出原图上的精确解？",
      "Do the four linear algebra premises give an exact solution on the original graph?"),
     ("条件练习。只检查四个前提到 FullSynthesis 的蕴含，不接受数值残差。",
      "Conditional exercise. Verify only the implication to FullSynthesis. Numerical residuals do not qualify."))

plan("D", "D1 D2 D3", "NecessityJoin", 0,
     ("给定反射维数、局部变化和单点维数预算，检查同一布局上是否存在高秩见证。",
      "Assume the reflection rank, local lift and pointwise dimension bound. Seek a rank witness for the same layout."),
     ("局部变化问题只需对几乎每个目标找到一个工作点，无须求秩、求反射维数或判定刚性。",
      "The local question needs a setting at almost every frame, without computing response rank, reflection dimension or rigidity."),
     ("两个几乎处处结论和一个单点结论能否给出必要条件？",
      "Can two almost-everywhere conditions and a pointwise bound give the necessary direction?"),
     ("条件练习。必须让两项典型性共用同一个测度，不能用任意两个不同的见证。",
      "Conditional exercise. Keep both typicality claims under the same measure and use a common witness."))

plan("D3", "D31 D32 D33", "DimensionJoin", 80,
     ("以切空间维数、反射投影消失和单射性为前提，验证响应空间的实维数下界。",
      "Given the tangent dimension, vanishing reflection and injectivity, establish the real response dimension bound."),
     ("三个子题各只约束一个空间或映射。如何把这些条件转成同一空间的维数下界，仍由本组合题验收。",
      "The children constrain individual spaces or maps. This assembly still needs a dimension comparison in the common response space."),
     ("不同类型的变化是否能同时贡献所需的独立实维数？",
      "Can both types of variations contribute the required independent real dimensions at once?"),
     ("这里还需要维数论证。只验收由 D31、D32、D33 推出 DimensionBudget 的条件命题。",
      "A dimension argument remains. Only the implication from D31, D32 and D33 to DimensionBudget is checked."))
