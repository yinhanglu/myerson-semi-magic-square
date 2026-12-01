# Permutation support of semi-magic squares over the field with three elements

## Abstract

Let $\beta(A)$ be the least number of permutation matrices needed to express a semi-magic square $A$ as a linear combination over $\mathbb F_3$. We prove the bound $\beta(A)\le\lceil 3n/2\rceil$ asked for by Gerry Myerson. A signed integer lift obtained by controlled rounding gives the stronger worst-case bound $4n/3+O(1)$. A family with opposite constant-sign rows shows that the leading constant $4/3$ is optimal and attains the zero-line-sum upper bound for every multiple of three at least six.

## 1. Statements

An $n\times n$ matrix over $\mathbb F_3$ is *semi-magic* if every row and every column has the same sum $s\in\mathbb F_3$. We call $s$ its line sum. Let $\beta(A)$ count only distinct permutation matrices with nonzero coefficients. Coefficients $1,-1$ suffice, since these are the two nonzero field elements. Repetitions can be grouped and zero terms discarded. All modular equalities below are in $\mathbb F_3$.

**Theorem 1 (Myerson's bound).** Every semi-magic square of order $n$ satisfies $\beta(A)\le \lceil 3n/2\rceil$.

**Theorem 2 (residue-dependent bounds).** A semi-magic square with line sum zero satisfies $\beta(A)\le 2\lfloor(2n+2)/3\rfloor$. A square with nonzero line sum satisfies $\beta(A)\le 2\lfloor(2n+1)/3\rfloor+1$.

**Theorem 3 (optimal leading constant).** Let $W(n)$ be the maximum of $\beta(A)$ over semi-magic squares of order $n$. For $n\ge6$,
$$
4\left\lfloor\frac n3\right\rfloor\ \le\ W(n)\ \le\
\left\lfloor\frac{4n}3\right\rfloor+2.
$$
In particular $W(n)/n\to 4/3$. If $n=3k$ with $k\ge2$, the maximum over squares with line sum zero is exactly $4k$.

All three theorems have Lean counterparts listed in the [README](README.md). The limit follows from the explicit integer inequalities.

## 2. Signed integer lifts

For an integer matrix $D$, define the negative mass of a line $L$ to be $N_L(D)=\sum_{(i,j)\in L}\max(-D_{ij},0)$.

**Lemma 1.** If $D$ reduces to $A$ modulo $3$, has integer line sum $p-q$, and has negative mass at most $q$ on every line, where $p,q\ge0$ are integers, then $\beta(A)\le p+q$.

**Proof.** Write $D=D^+-D^-$ with the two parts entrywise nonnegative. The deficits of the row sums of $D^-$ from $q$ and the corresponding column deficits have equal totals. They are the margins of a nonnegative integer matrix $Z$: while the common remaining total is positive, choose a row and column with positive remaining deficits and allocate one unit to their intersection. Thus $D^-+Z$ has all line sums $q$. Since $D^+-D^-=D$, the line sums of $D^++Z$ are $p$.

A nonnegative integer matrix with line sum $k>0$ contains a permutation in its positive support. For a set of rows $S$, its total $k|S|$ lies in neighboring columns each containing at most $k$ units from those rows. Hall's condition follows. Subtract the supported permutation matrix and repeat until the line sum is zero. The resulting decompositions of $D^++Z$ and $D^-+Z$ have $p$ and $q$ terms. Subtract them and reduce modulo $3$. $\square$

## 3. Controlled rounding

**Lemma 2.** Suppose an integer matrix $m$ has every row and column sum divisible by $3$, and any set of its cells is marked. There is an integer matrix $x$ satisfying all of the following.

- Each $x_{ij}$ is the floor or ceiling of $m_{ij}/3$.
- The sum of $x$ on each line is the sum of $m/3$ on that line.
- The sum of $x$ over marked cells on each line is the floor or ceiling of the corresponding subtotal of $m/3$.

**Proof.** First consider a directed graph with real edge values and integer divergences (outflow minus inflow). Write each edge value as its floor plus a fractional part $\theta\in[0,1)$. Allocate weight $\theta$ to its tail and weight $1-\theta$ to its head. The total weight at a vertex is its indegree plus the divergence of the fractional parts there, so it is a nonnegative integer. Give each vertex that many slots. Join each edge to the slots at its endpoints where the edge has positive weight. Any set of edges has at least as many neighboring slots as edges because every edge allocates total weight one, and each vertex has as many slots as its total weight. By Hall's theorem, assign each edge to a distinct slot. All slots are used because there are as many slots as edges. Round up an edge assigned to its tail, and down an edge assigned to its head. Integral edges have zero tail weight and are fixed. The integer allocation to each vertex equals its original total weight, so all divergences are preserved.

For $m/3$, use a vertex for each row and column and an auxiliary vertex for the marked cells of each row and column. Route an unmarked cell directly from row to column. Route each marked cell from its row through the row's auxiliary vertex and the column's auxiliary vertex to its column. The individual cell values are on separate edges. The two sets of shared edges carry the marked subtotals. The original vertices have integer divergence, and the auxiliary ones have zero divergence. Apply graph rounding. The resulting zero divergences at the auxiliary vertices identify the rounded shared-edge values with the marked subtotals of $x$, proving the lemma. $\square$

In this application all values are multiples of $1/3$, so rounding changes a value by at most $2/3$.

## 4. The residue-dependent upper bounds

Call a position *allowed* if it is nonzero or is a zero with another zero in its row and another zero in its column. If the common line sum is $1$, there is a permutation supported on allowed positions. Otherwise Hall's theorem would give row and column sets $S,T$ with $|S|+|T|>n$ and no allowed position in $S\times T$. This rectangle consists of zeros. If each side has at least two elements, every position in it is allowed. If either side is a singleton, the other side has size $n$, giving a zero row or column and contradicting the line sum $1$.

Negation exchanges the two nonzero line sums and preserves $\beta$, so consider $s=0,1$. Set $e=0$ for $s=0$, and use the indicator matrix $e$ of an allowed permutation for $s=1$. Let $a_{ij}\in\{0,1,2\}$ represent $A_{ij}$ as an integer. Entrywise define $U=a$ for $a\ne0$, and $U=3e$ for $a=0$. Put $m=U-e$. All its line sums are divisible by $3$ since $U$ lifts $A$ and $e$ has line sum $s$. Use Lemma 2 with the cells of residue $1$ marked. The lift $D=U-3x$ has integer line sum $s$.

The possible values of $m$ are $0,1,2$, so $x$ is $0$ or $1$. For $x=0$ there is no negative mass. For $x=1$, an entry of residue $1$ contributes $2$, an entry of residue $2$ contributes $1$, and a zero contributes $0$ since $m>0$ then forces $e=1$ and $U=3$. In particular, on a line $L$,
$$
3N_L(D)\le 3\sum_L x+3\sum_{L:\,a=1}x
\le \sum_L m(1+\mathbf 1_{a=1})+2.
$$
The second inequality uses the preserved line total and the rounding error bound on the marked subtotal. Every summand $m(1+\mathbf 1_{a=1})$ is at most $2$. When $s=1$, each line has at least one summand at most $1$. If its matched cell is nonzero, that cell has weight at most $1$. If its matched cell is zero, an unmatched zero on the line has weight $0$.

Thus $N_L(D)\le q=\lfloor(2n+2-s)/3\rfloor$. Lemma 1 with $p=q+s$ gives $2q+s$ terms, proving Theorem 2. This argument applies at every positive order. At order zero the empty decomposition suffices.

## 5. The exact conjectured bound at every order

For $s=0$, Theorem 2 is at most $\lceil3n/2\rceil$ for $n\ge3$. For $s=1$, it meets that target for $n\ge3$ except at $n=4$. For example, check $n=3,\ldots,8$ for $s=0$, and $n=3,5,6,7,8,10$ for $s=1$. Increasing the order by six increases the left bound by eight and the right bound by nine. For $n=0,1$ the empty or single permutation suffices. At order two the equal line sums give a square with both diagonal entries equal and both off-diagonal entries equal, so the two permutation matrices suffice.

It remains to treat $n=4$ and line sum $1$, since line sum $2$ follows by negation. Choose an allowed permutation $P$ as above. There is an allowed permutation $Q$ sharing no residue-$2$ cell with $P$. Indeed, a Hall obstruction to finding $Q$ would give sets $S,T$ with $|S|+|T|>4$, such that any cell of $S\times T$ outside $P$ is zero. If $S$ or $T$ is a singleton, its full line is zero off $P$, so the entry on $P$ is $1$ and is eligible for $Q$. Otherwise both sides have at least two elements, and one has at least three. If $|S|\ge3$, choose distinct columns $j,j'\in T$. Choose $i\in S$ outside the two rows used by $P$ in $j,j'$, and $i'\in S$ distinct from $i$ and outside the row used by $P$ in $j$. All three cells $(i,j),(i,j'),(i',j)$ are zero. Hence $(i,j)$ is allowed and lies outside $P$, so it is eligible for $Q$. The case $|T|\ge3$ follows by transposing. This contradicts the assumed obstruction.

Use $e=P+Q$ as an integer matrix. Apply Lemma 2 to $m=a+e$, marking the cells where $a=0$. All line totals of $m$ are divisible by $3$, and its entries lie between $0$ and $3$ because $P,Q$ never overlap on a $2$. Thus $x$ is $0$ or $1$. In each line the marked subtotal of $m/3$ is at most $2/3$, so at most one zero is selected by $x=1$. Such a zero must lie on $P$ or $Q$, and therefore has another zero in that line.

Now $D=a-3x$ lifts $A$ with integer line sum $-2$. The integer sum $r$ of $a$ on a line is $1$, $4$, or $7$, and the number of selected cells is $(r+2)/3$. A selected cell contributes $3-a$ to the negative mass. For $r=1$ this gives at most $3$. For $r=4$ there are two selections. If both are nonzero, the cost is at most $4$. If a zero is selected, the line has at least two zeros and hence its other two entries must both be $2$. The second selection is nonzero and costs $1$, giving $4$ in total. For $r=7$ the four entries are $1,2,2,2$, and three selections cost at most $4$. So Lemma 1 with $p=2,q=4$ proves the six-term bound and completes Theorem 1.

## 6. Optimality of the leading constant

Let $m=3\lfloor n/3\rfloor$ and suppose $n\ge6$. In the first $m$ columns of the first $m$ rows, put $1$ in the first three rows and $-1$ in the remaining $m-3$ rows. Put zero elsewhere. Each active row sums to $m$ or $-m$ and each active column sums to $3-(m-3)$, all of which vanish modulo $3$. The other lines are zero.

Consider any representation with $p$ positive and $q$ negative coefficients after dropping zeros and grouping repetitions. In a row with $m$ entries equal to $1$, at least $m-p$ of those entries receive no positive term. Each such entry needs at least two negative terms. A negative term contributes in only one cell of this row, so $q\ge2(m-p)$. Applying the same argument to a row with $m$ entries equal to $-1$ gives $p\ge2(m-q)$. Thus $3(p+q)\ge4m$, so the exhibited square needs at least $4\lfloor n/3\rfloor$ terms.

The two bounds in Theorem 2 are each at most $\lfloor4n/3\rfloor+2$, by considering $n$ modulo $3$. Combining the lower and upper bounds proves the squeeze. For $n=3k$, the zero-sum upper bound from Theorem 2 is exactly $4k$, and the constructed square attains it.

The Lean supplement uses an equivalent weighted proof of the lower bound. Give residues $0,1,-1$ weights $0,2,1$. This weight is subadditive, as the nine pairs of residues show. The weight sum in a row of a represented matrix is at most the sum of the coefficient weights, because each permutation contributes at one position of that row. Apply this to the $+1$ row and then to the negative of the $-1$ row. The two rows have total weight at least $4m$, while a coefficient and its negative have total weight at most $3$. This yields the same inequality.

## 7. Exhaustive check at order four

The upper-left $3\times3$ block and the common line sum give ten free coordinates in $\mathbb F_3$. They determine the last row and column by the line constraints, with the two formulas for the bottom-right cell agreeing since both use the same common sum. Breadth-first search from zero adds or subtracts one permutation matrix at each step. Each walk gives a combination of at most its length, and any combination of $t$ distinct matrices with nonzero coefficients gives a walk of length $t$. The shortest distance is therefore exactly $\beta$.

The [Python source](scripts/order_four.py) visits all $3^{10}=59{,}049$ squares and gives maxima $6,5,5$ for line sums $0,1,2$. The [complete result](verification/order-four.json) gives histograms and witnesses. An [independent cross-check](scripts/order_four_crosscheck.py) enumerates every distinct signed support of size at most five, then uses Theorem 1 to classify the remaining states. These three exact finite maxima are computational conclusions. The analytic theorem for order four and the general bounds above have Lean proofs.
