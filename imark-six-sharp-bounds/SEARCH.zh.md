# 命题来源、查重与贡献范围

核对日期为 2026 年 12 月 2 日。目标是最坏起点的**最小统一猜值收敛步数**。给出有限上界、给出有限区间内的最大观测值、证明真实 Grundy 值出现的间隔，分别对应不同的命题。原作者在表 1 明确区分实验列和证明列，未将每一行单独编号为猜想。[原文定义与表 1](https://arxiv.org/html/2503.23196v1#S4)

| 最接近的工作 | 具体核对与本包的关系 |
|---|---|
| Sopena，*i-MARK: A New Subtraction Division Game* | 给出游戏模型，并处理若干真实局面值序列。沿用其合法着法和 mex 递推。[原文](https://arxiv.org/abs/1509.04199) |
| Friman、Nivasch，*Some i-Mark Games* | 对包含除数 2、3 的游戏研究各 Grundy 值出现频率和间隔，并处理若干单除数游戏。本文的同步时间涉及由不同种子开始的猜值轨迹。[论文](https://arxiv.org/abs/2007.00721) |
| Nivasch、Rubinstein，*A convergence technique for the game i-Mark* | 第 2 节定义猜值轨迹。第 3 节证明对任意两个除数有统一上界，使用真实零值、相邻约束和使轨迹一致的局面。第 4 节逐行报告本包涉及的六个数，实验范围至一百万个起点。本文沿用相关局部思想，证明每一行的实验值对全部自然数起点有效，并证明最优性。[arXiv 正文](https://arxiv.org/html/2503.23196v1) · [期刊 DOI](https://doi.org/10.1016/j.tcs.2025.115557) |
| GitHub 上的同游戏工作 | 作者仓库含游戏计算、间隔计算和测试。另有一份公开提交，在相同的双除数游戏中报告真实值 3 的精确间隔 240，采用仿射余数类和局部证书，与本包的证书方法接近。本包的新增内容是关于猜值轨迹同步时间的六个精确界。[作者仓库](https://github.com/ofriman/i-MARK) · [提交说明，第 2 节](https://github.com/1337isnot1337/solved-conjectures/issues/997) |

**查重范围。** 通过 arXiv 全文及书目检索题名、作者、i-Mark、subtraction division games、Sprague-Grundy、guess sequence、bottleneck、exact/optimal convergence，组合规则和表中常数检查后续结果。Crossref 和 OpenAlex 用于定位期刊记录及关联工作。GitHub 按论文号、作者、游戏名、Grundy 和 convergence 的组合检索仓库、issues（含 PR）和 commits，并检查作者仓库的目录及提交记录。相关公开提交中的 240 是出现间隔。所查材料未找到上述六个最小同步常数的既有完整证明。未公开、未索引的工作及措辞相异的材料仍可能遗漏。[Crossref](https://api.crossref.org/works/10.1016%2Fj.tcs.2025.115557) · [OpenAlex](https://api.openalex.org/works/https://doi.org/10.1016/j.tcs.2025.115557) · [作者仓库 PR](https://github.com/ofriman/i-MARK/pulls?q=is%3Apr) · [作者仓库提交](https://github.com/ofriman/i-MARK/commits) · [检索记录](search-log.txt)

**与先前证明包的衔接。** 先前的偶除数分类已处理含 2 且所有除数均为偶数的情形，包括表 1 的 {2,4} 行。此前的三除数包证明了 $12\le C(\{2,3,5\})\le16$，并给出了起点 28066。本包重新验证该下界，实质推进是将上界降至 12。此前的数论包与平面 leaper 包研究其他命题。

**已跳过的候选。** 原文第 5 节给出所有合法减数和除数具有公因子时的不收敛机制；取 $S=\{2\},D=\{2,4\}$ 即可涵盖表中相应行。该特例无需重复证明。下一项待查的是 $S=\{2\},D=\{2,3\}$ 的 14 步实验值；其种子有两个分量，需要检查两个连续位置均已同步。[表 1 与第 5 节](https://arxiv.org/html/2503.23196v1#S5)
