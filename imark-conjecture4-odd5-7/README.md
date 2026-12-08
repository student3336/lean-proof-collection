# 减三、除五和除七时的全部 Grundy 二值位置

Friman–Nivasch 猜想 4 为单减数、单除数的 i-MARK 游戏列出了 Grundy 值可以等于 2 的候选位置。这里固定减数为 3。在常规玩法下，令 $T_d(x)=d(x+3)$，令 $O_d(a)$ 表示从 $a$ 出发反复应用 $T_d$ 的轨道（包含 $a$ 自身）。两个固定游戏的完整答案如下。[原论文猜想 4，第 7–8 页](https://arxiv.org/pdf/2007.00721)

| 除数 | 所有且仅有的 Grundy 二值位置 |
|---|---|
| 5 | $\{15\}\cup O_5(30)$ |
| 7 | $\{21\}\cup O_7(7)\cup O_7(14)\cup O_7(42)$ |

除以 5 时，最先出现的五个二值位置为 15、30、165、840、4215。原猜想只给出必要条件，轨道 $O_5(5)$ 和 $O_5(10)$ 可以剔除。它们与所保留轨道不相交：第一步以后的轨道值都有唯一的迭代前驱，三个起点中没有一个是另外一个起点的后代。除以 7 时，猜想所列必要条件在本例也是充分条件。两项结论均覆盖所有堆大小。

## 证明

合法减法后继为 $n-3$（若非负）；非空堆可精确整除时另有后继 $n/d$。对后继值取 mex 得到 $G_d(n)$。Game.lean 给出这一定义并证明数表查找与递推一致。

对每个除数，本包给出一张有限状态表。依次读取 $n$ 的 $d$ 进制数字，由高位到低位转移，最后的状态输出 0、1 或 2。表的构造参考了有限前缀中形如 $G(d^e n+r)$ 的子序列，表的正确性由以下独立证书给出。

1. 除数 5 的表有 26 个状态，另列 30 对相邻状态；除数 7 的相应数量为 36 和 42。相邻状态表示 $q,q+1$。Lean 验证在低位添任一数字后如何更新这对状态，特别处理末位进位。对位数归纳可知，每对真实相邻输入都在表内。
2. 写 $m=dq+r$。通过 $q,q+1$ 的状态可读出 $m,m+3$ 的输出。Lean 对每对状态、每个数字核查，$m+3$ 处的输出恰好等于合法后继输出的 mex。0、1、2 三个小堆与初值吻合。再对堆大小强归纳，自动机输出等于真正的 $G_d$。
3. 第二个有限证书给出统一的下降等价式。对两种除数和每个 $m\ge 0$，$G_d(d(m+3))=2$ 当且仅当 $m=0$、$m=3$，或同时满足 $m\ne 3d$ 和 $G_d(m)=2$。状态额外记录截断到 $3d+1$ 的输入，以精确识别三个例外。
4. 大于等于 $3d$ 的二值位置必为 $d$ 的倍数，否则最多只有一个后继。反复应用下降式，堆大小严格变小。$n<15$ 时除五没有二值位置；$n<21$ 时除七只有 7 和 14。与下降式的两个初始分支合并可得表中候选集。沿每条保留轨道正向归纳验证充分性；单点 $3d$ 的后代不由该单点产生。

## 查重及贡献边界

核对 Friman–Nivasch 正文中关于减数 2 配奇除数的已证公式、对一般互素参数提出的猜想，以及 Sopena 的单除数几乎周期性结果。另核对 Nivasch–Rubinstein 的收敛定理，该文研究从猜测初值恢复真实序列。MathDB 已公开给出减数 3 配偶除数时的反例。上述结果均应与本包两个固定奇除数的二值分类区分。[Friman–Nivasch](https://doi.org/10.1016/j.tcs.2021.06.032) · [Sopena](https://arxiv.org/pdf/1509.04199) · [Nivasch–Rubinstein](https://arxiv.org/html/2503.23196v1) · [MathDB 偶除数反例](https://mathdb.com/p/347098/the-i-mark-conjecture-on-positions-with-sprague-grundy-value)

检索 arXiv、论文索引、公开网页和 GitHub。查找名称与等价表述包括 conjecture 4、Grundy value two、singleton subtraction、S3D5 / S3D7、subtract three、divide five / seven、odd divisor、exact characterization、automatic sequences、affine orbits。所查范围中未定位到直接涵盖这两项完整分类的既有证明。GitHub 的首批直接请求遇到 HTTP 403，后续 PR 和提交查询的实际结果见 search-github-audit.json；Crossref 的书目命中与 OpenAlex 限流见 bibliography-and-general-search.json。

## 复现

只需 Lean 4.16.0 的 Std 和 Python 3。在安装 elan 后于本目录运行：

~~~sh
elan toolchain install leanprover/lean4:v4.16.0
python3 verify.py
~~~

脚本在新的临时目录中重建七个模块，将警告视为错误，扫描占位符，并审计十一个声明的公理依赖。局部表通过普通 decide 在内核中检查。主结果为 OddFive.exactPositions 和 OddSeven.exactPositions；verification.txt 保存了实际输出。

## 下一个待证问题

已验证的两个参数提示一个更一般的陈述。对所有与 3 互素的奇数 $d\ge 5$，若 $d\equiv 5\pmod6$，二值位置可能恰为单点 $3d$ 与轨道 $O_d(6d)$；若 $d\equiv 1\pmod6$，则可能还应加上 $O_d(d),O_d(2d)$。附带的 check-odd-candidate.py 在 $5\le d<100$ 中全部 32 个合格除数、每个 $0\le n<150000$ 上逐项比较集合，未得到反例。本段属于后续研究线索；包中覆盖任意 $n$ 的奇除数定理目前只有 $d=5,7$。
