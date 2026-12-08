# i-MARK 猜想 4 的反例密度

固定减数 3，固定偶除数 $d\ge 4$，并假设 3 不整除 $d$。记 $G(n)$ 为常规玩法下大小为 $n$ 的堆的 Sprague–Grundy 值，记 $V_d(N)$ 为区间 $[0,N)$ 内违反 Friman–Nivasch 猜想 4 的位置数。本文证明

$$
\lim_{N\to\infty}\frac{V_d(N)}{N}=\frac{1}{2(d+1)}.
$$

此外，对每个整数 $t\ge 7$，位置 $d(dt+2)$ 都是反例。例如 $d=4$ 时有整条数列 120、136、152、……。所有反例占全部局面的比例为十分之一。$d=8$ 时比例为十八分之一。

## 问题与已知工作

每一步可以从堆中减去 3，或在堆非空且大小是 $d$ 的倍数时除以 $d$。$G$ 是合法后继函数值的 mex，即其中没有出现的最小非负整数。对减数 3，原猜想说 $G(n)=2$ 必须满足以下条件之一：$n=3d$，或者 $n$ 属于从 $d,2d,6d$ 中某个种子开始反复应用 $T(x)=d(x+3)$ 所得的轨道。轨道包含种子。本包用归纳类型逐字表达这个条件。[Friman 与 Nivasch，猜想 4，PDF 第 7–8 页](https://arxiv.org/pdf/2007.00721) · [期刊版](https://doi.org/10.1016/j.tcs.2021.06.032)

MathDB 上 Shivam Patel 的公开投稿已经对相同的参数族逐一给出了 $n=4d$ 的反例，其中包括 $d=4,n=16$。原猜想的反驳及该例应归于此前工作。这里研究每个固定游戏中的反例集，证明其精确自然密度，并给出一条完全由反例组成的无穷等差数列。[公开投稿及其证明](https://mathdb.com/p/347098/the-i-mark-conjecture-on-positions-with-sprague-grundy-value)

## 证明

1. **从 $6d$ 起，奇数局面恰好是零值局面。** 直接由游戏规则得到 $G(1)=G(2)=G(6)=0$。所以 $d,2d,6d$ 均为偶数非零值局面：每个都有一个值为零的整除后继。这三个数覆盖模 3 的所有剩余类。从其中一个偶数堆出发，每次加 3。到奇数时不能除以 $d$，唯一后继值非零，故当前值是零；下一次到偶数时，减法后继为零，故当前值非零。三个剩余类分别归纳即得结论。
2. **整除前后的计数互补。** 记 $H(n)=1_{G(n)=2}$。从 $n\ge 6d+3$ 起，$dn-3$ 为零值。于是 $G(dn)=2$ 当且仅当 $G(n)=1$。奇数处 $G(n)=0$，偶数处 $G(n)$ 只能是 1 或 2，故 $H(dn)+H(n)=1_{2\mid n}$。非 $d$ 倍数的位置最多一个后继，取不到 2。
3. **密度确实存在。** 令 $A(N)=\sum_{n<N}H(n)$。上一步按长度 $d$ 分块求和得到 $A(dq)+A(q)=\lceil q/2\rceil+K_d$，适用于所有 $q\ge 6d+3$，其中 $K_d$ 是与 $q$ 无关的整数。令 $D(N)=|2(d+1)A(N)-N|$，并写 $N=dq+r$。余块长度 $r<d$，所以存在只依赖 $d$ 的常数 $C$，对足够大的 $N$ 有 $D(N)\le D(q)+C$。迭代即得 $D(N)=O_d(\log(N+2))$。Lean 直接证明等价于所需极限的整数不等式：对任意正整数 $p$，最终总有 $pD(N)\le N$。做法是先用强归纳证明对每个 $p$ 存在 $K$ 使 $pD(N)\le N+K$，再用 $2p$ 代回。
4. **大堆上所有 2 值都违反猜想。** 从 $n\ge d(6d+3)$ 起，若 $G(n)=2$，则 $d\mid n$ 且 $n/d$ 为偶数。原猜想列出的每条轨道从偶数出发，所有后继仍是偶数；一旦迭代一次，$T(x)/d=x+3$ 为奇数。有限种子和单点 $3d$ 均低于此阈值。因此 $A(N)$ 与 $V_d(N)$ 仅差有界项，密度相同。
5. **显式反例。** 令 $k=dt+2$，$t\ge 7$。此时 $k$ 为偶数且不能被 $d$ 整除，后继 $k-3$ 的值为零，所以 $G(k)=1$。在 $dk$ 处，两种后继值恰为 0 和 1，故 $G(dk)=2$。$k$ 为偶数也排除了轨道条件。

## Lean 声明与复现

| 文件 | 主要声明 |
|---|---|
| Game.lean | 游戏递推、计数、原猜想轨道与反例集 |
| Family.lean | familyParity、progression |
| General.lean | familyComplement、familyScaling、allFrequencies |
| Result.lean | familyOutside、counterexampleDensity、four、eight |

安装 elan 和 Python 3 后在本目录运行。只使用 Lean 自带的 Std。

~~~sh
elan toolchain install leanprover/lean4:v4.16.0
python3 verify.py
~~~

脚本在新目录从源码重建，警告视为错误，检查占位符及八个声明的公理依赖。编译版本和输出见 verification.txt。HasDensity 使用整数形式表达自然密度，gap 为绝对差。经典选择用于判定轨道命题等逻辑步骤。实际公理检查只出现 propext、Classical.choice、Quot.sound。
