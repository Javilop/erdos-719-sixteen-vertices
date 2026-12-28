# Six integer certificates on sixteen vertices

At `ef5de48` there are two different conclusions. The [dense row](data/dense.json) alone gives $13h\le25m+4787$ for **every** triple family, where $h$ is its size and $m$ its maximum number of tetrahedra without repeating a triple. The other five rows concern a least failure of $h-3m\le T_{16}$, with $T_j$ the tetrahedron-free maximum. Only that reduction uses the [inherited premises](formal/Twenty.lean#L13-L18).

## A direct case of #719 without the four premises

Let $m$ be the maximum number of tetrahedra with pairwise disjoint sets of triples. A maximum packing, followed by every unused triple as an individual part, costs $h-3m$. Use only the existing bound $13h\le 4787+25m$ and the cyclic lower bound $T_{16}\ge 335$. If $h-3m>T_{16}$, then $h\ge 336+3m$, so $14m\le 419$. This forces $m\le 29$ and hence $h\le 424$. The [formal conclusion](formal/Bridge.lean#L166-L179) applies if **either** $h\ge 425$ **or** $m\ge 30$. It uses no earlier order or cover input.

The pair $(h,m)=(424,29)$ satisfies the displayed packing bound and violates the cost test with $T_{16}$ replaced by 335. This only limits the deduction from the two scalar inequalities. It makes no claim that this pair is realizable. The two added edits in [the negative controls](ci/negative-lean.py) lower the thresholds individually.

## What the six rows add up to

Use $d=560-h$ holes, $L=780000000$ and $\lambda=39/25$ for dense, $1$ otherwise. The table gives **total contributions of each type** after multiplying the local minima by their multiplicities. With $b=16-a$ marked vertices, a minimum indexed by $j$ marks on an $r$-set occurs with multiplicity $\binom a{r-j}\binom bj$. Every triple contributes at least $T$, including holes. Only complete four-sets carry the last score. Their number is between zero and 1820, so a positive floor contributes **zero** to this lower bound.

| Row | Five-sets | Points | Pairs | $560T$ | $1820\min(0,F)$ | Excess over target |
|---|---:|---:|---:|---:|---:|---:|
| [12](data/a12.json) | −10812 | −166326210096 | 348490913508 | −16800 | −7280 | 7444668520 |
| [13](data/a13.json) | 393664249836 | −113010899328 | −101584997457 | −12880 | 0 | 4348340171 |
| [14](data/a14.json) | −53508 | −91370684108 | 267917867371 | −24080 | 0 | 1827105675 |
| [15](data/a15.json) | 222739171200 | −47932177164 | −9870 | 0 | −18200 | 86965966 |
| [16](data/a16.json) | 326760557760 | 0 | −151398476880 | 0 | 0 | 642080880 |
| [Dense](data/dense.json) | 359729086080 | 0 | −126412276800 | −19600 | 0 | 65589680 |

The target is $224L=174720000000$ in the first five rows and $3\cdot2492L/25=233251200000$ in the last. For the tightest marked case, $a=15$, the point column is $15(-2516883772)-10178920584$. The pair column is $105(-82)+15(-84)$. This gives a check on the convention for marks.

## Why these are lower bounds on a packing quantity

[Sampling](paper.tex#L79-L135) gives each tetrahedron weight $w=(13-12q)^{-1}$. On assigning the sixteen binary labels, a block is selected with probability $1/13$. Otherwise the four completing labels are distinct and outside the block. The points bearing them are a uniform sample without replacement. In descending face degrees $c_i$, at least $(13-c_i-i)_+$ good choices remain at exposure $i$, as at most $i$ previously used points were good. Dividing the product by $12\cdot11\cdot10\cdot9$ gives $q$. The identity $1/13+12qw/13=w$ proves the expected bound. Empty selections give equality, so for a nonempty family some **nonempty** selection meets the bound. On the surviving family the sorted degrees can only decrease, hence weights only increase. Induction gives $m\ge\sum w$.

A five-set starts with $L\lambda/78$ per hole. Each hole occurs 78 times. A tetrahedron starts with $\lfloor3Lw\rfloor$. The initial total is at most $L(\lambda d+3m)$. Here is a check on all subsequent changes, using the [integer evaluator](ci/check.py#L24-L119). Put $t_p$ equal to the hole count on pair $p$ and $s_f=\sum_{p\subset f}t_p$ for the three pairs of a triple.

* [Five-sets and faces](paper.tex#L229-L250). A block appears twelve times. Two distinct blocks sharing a face have a unique five-set union. For a block in a five-set each hole uses the outside point and a block pair. Exactly two block faces contain that pair, giving the factor $2$ in `cross`. The two extension counts for a four-set with $r$ marks are $a-4+r$ and $b-r$. Their charges are the other count with opposite signs.
* [Stars and pairs](paper.tex#L253-L282). Two holes through a fixed centre sharing a second point extend to twelve five-sets. When they meet only at the centre, their union itself gets weight twelve. At a pair the three outside points are chosen from four bins, split by mark and by hole status. This gives exactly the product of four binomial coefficients. Of the fourteen triples through that pair, $14-t_p$ are present.
* [Second moment](paper.tex#L284-L292). Expanding $\sum_f s_f^2$ gives fourteen copies of each $t_p^2$. The ordered cross terms have a unique common vertex $v$. Their total is $\sum_v(2d_v)^2-2\sum_p t_p^2$, with $d_v$ the hole degree. This gives the coefficients 12 and 4.
* [Blocks](paper.tex#L295-L314). Each present face of degree $c$ is paid $c$ times. For `spread(c,j)` a neighbour of degree at least $13-j>c$ has at least $1+13-j$ present triples on the common pair. Thus $t_p\le j$. Distinct neighbours in the same block use different pairs of the face. The subtraction at that face pays for every ordered charge. Only these multipliers require nonnegativity.

For a present triple the blocked outside points are a union of three sets of sizes $t_p$, giving $\max t_p\le13-c_f\le s_f$. For a hole all three values are positive. [The ranges](paper.tex#L316-L346) include these possibilities. Unattainable local records can only lower the minima. The [checker](ci/check.py#L122-L177) exhausts the ten-bit masks at each mark count, enforces the sign constraint and compares all minima and totals.

## Closing the implications

**Dense.** All points are unmarked and each has hole cap 105. The strict comparison gives $13d+25m>2492$, hence $13h\le25m+4787$ by integrality. At $h=426$, $13h=5538$ exceeds $25\cdot30+4787$ by one.

**Other rows.** [Section 3](paper.tex#L137-L198) uses the numeric fifteen-point result and the pair cover through packing size nine. The [fifteen-point source](https://github.com/Javilop/erdos-719-fifteen-vertices/tree/36993ded89a838093819bf0cd96f5cddb461e41f/formal) has 119 Lean modules besides its bridge and audit, all retained byte for byte here. The cyclic construction gives $T_{16}\ge335$. If $T_{15}\ge278$, a maximum-degree vertex has degree at least 56. Clone it and add two common tips forming a missing link pair at degree 56, or one tip at higher degree. This gains at least 58 without a tetrahedron. For smaller $T_{15}$ the same increment follows from 335.

At $v$ take a maximum pair-disjoint packing of $p$ opposite faces. Deleting these and $v$ leaves packing number at most $m-p$, so the present degree is at least $59+2p$. If the nonempty opposite-face family had a $2p$-pair cover, deleting the packed faces and adjoining $v$ to the cover pairs removes one to $3p$ triples with the same packing drop, contradicting minimality. Thus $p\ge10$ at active points. A split into two parts of at most five points each would give twenty covering pairs, so $a\ge12$. The hole caps are $105-79=26$ and $105-59=46$. The five certificates force $d+3m>224$, contradicting $h\ge336+3m$.

## Lean and arithmetic checks

[Lean scores](formal/Rates16.lean#L40-L84) are twice the paper scores. In particular the block input is twice the floor, with the floor taken first. [The translation](ci/prices.py#L25-L62) leaves twin and star prices undoubled because the formal counts are ordered, and takes suffix sums for spread. The [two thresholds](formal/Floors16.lean#L75-L85) are doubled too. The [dense certificate](formal/CheckedDense.lean#L19-L25) enters [the unconditional conclusion](formal/DenseSixteen.lean#L17-L26). [The other five](formal/SixteenFinal.lean#L21-L35) first prove the numerical implication for [Fits](formal/CutsSixteen.lean#L79-L116), then use the inherited assumptions to reach it.

Run `python3 -B ci/check.py` and compare with [counts.txt](counts.txt). Run `python3 -B ci/prices.py` without arguments to compare the generated price tables. [The formal bridge](formal/Bridge.lean#L137-L164) distinguishes the two statements. This guide was prepared with OpenAI Codex. The arithmetic comparison alone does not establish the four inherited inputs.
