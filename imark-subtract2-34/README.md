# A uniform convergence bound of 22 for subtraction 2 and divisors 3,4

> **Superseded:** the sharp bound is now [exactly 18](../imark-subtract2-34-exact18/). This earlier partial certificate remains for reference.

论文的实验值为 18。本包证明最小常数介于 18 和 22 之间。若堆大小模 12 余 3 或模 16 余 4，除以 3 或 4 可到达模 4 余 1 的奇数，故整除后继包含零。若模 12 余 5，或模 4 余 2 且不能被 3 整除，则无合法除数。按起点模 48 的余数逐一检查，每条轨迹的前十一次更新必依次遇到上述两类位置。这给出统一上界 22。起点 3，种子 (0,0)、(0,1) 在偏移 17，即堆大小 20，分别给出 2、1，故统一上界至少为 18。

## 证明与原文约定

对堆大小的奇偶性分别递推。从堆 m 的整除后继取真实 Grundy 值，从 m−2 取前一个猜值。零出现于 mex 输出，当且仅当所有输入都非零。在奇数堆，减二和合法的除三均在模 4 余 1 和余 3 两类之间切换，除以偶数不可用。强归纳得奇数堆的真实值为零当且仅当模 4 余 1。若沿猜值轨迹，整除后继包含零的情况从真变为假，则前一步所有猜值非零，下一步全部归零并永久同步。以真实值为种子也是其中一条轨迹。统一性涵盖所有起点，少一步的反例使用两组合法种子。

## 来源与查重

Nivasch 与 Rubinstein，第 2 节定义，第 4 节表 1 给出至一百万起点的实验。原文的统一双除数定理要求减数为 1。Friman 与 Nivasch 的相关定理处理减二及单个奇除数的真实局面值。核对 arXiv、Crossref 题名及书目信息、GitHub 仓库、issues、PR 和提交，并考虑按奇偶拆分、种子同步、uniform convergence、exact convergence time 等表述。在所查范围中未定位到针对本规则和本常数的已有完整证明。OpenAlex 的补充检索受到限流。
[原文](https://arxiv.org/html/2503.23196v1#S4) · [期刊](https://doi.org/10.1016/j.tcs.2025.115557) · [相关论文](https://arxiv.org/abs/2007.00721) · [作者仓库](https://github.com/ofriman/i-MARK) · [同游戏的另一间隔问题](https://github.com/1337isnot1337/solved-conjectures/issues/997)

## 复现

安装 elan 与 Python 3，在解压后的目录运行以下命令。验证脚本检查版本、源码占位符与三个结论的公理依赖。仅依赖 Lean 自带库。

~~~sh
elan toolchain install leanprover/lean4:v4.16.0
python3 verify.py
~~~
