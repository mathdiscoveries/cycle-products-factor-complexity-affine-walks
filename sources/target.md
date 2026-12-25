# Target statement

## Definitions

Let $G=(V,E)$ be a finite directed multigraph ($V$ and $E$ finite; loops and parallel edges allowed). Every edge $e$ has a source $s(e)$, a target $t(e)$ and a slope $a_e\in\mathbb Q_{>0}$.

* A *walk* of length $m\ge0$ is a word $W=e_0e_1\cdots e_{m-1}$ of edges with $t(e_i)=s(e_{i+1})$ for $0\le i<m-1$. It is *closed* if it ends at its starting vertex.
* A *simple cycle* is a closed walk of length $m\ge1$ whose vertices $s(e_0),\dots,s(e_{m-1})$ are pairwise distinct. Cyclic rotations of one edge word count as the same simple cycle.
* The *slope* of $W$ is $a(W)=a_{e_0}a_{e_1}\cdots a_{e_{m-1}}$, and $a(W)=1$ for the empty walk.
* Two vertices are *equivalent* if each can be reached from the other by a walk. The equivalence classes are the *strongly connected components*. A cycle *lies in* a component if all its vertices do. A product over a multiset counts multiplicities.
* Given *translations* $b_e\in\mathbb Q$ (one per edge), put $f_e(x)=a_ex+b_e$. Rationals $x_0,\dots,x_m$ are *states along* $W$ if $x_{i+1}=f_{e_i}(x_i)$ for $0\le i<m$.
* For a finite word $w$ over a finite alphabet, a *factor of length $n$* is a block of $n$ consecutive letters, and $p_w(n)$ is the number of distinct factors of length $n$. A walk is a word over the alphabet $E$.
* For $x\in\mathbb Q$, $\operatorname{den}(x)\ge1$ is its denominator in lowest terms.

**Condition (I).** No strongly connected component of $G$ contains a nonempty finite multiset of simple cycles whose product of slopes is an integer.

**Condition (II).** For all translations $(b_e)\in\mathbb Q^E$ and all reals $A>0$, $B\ge1$ and $0<\eta\le1$, there are integers $K\ge2$ and $n_0\ge1$ with the following property. Whenever $n\ge n_0$ is an integer, $W=e_0\cdots e_{Kn-1}$ is a walk of length $Kn$, and $x_0,\dots,x_{Kn}$ are states along $W$ with
$$|x_0|\le2^{Bn},\qquad |x_i|\ge2^{\eta n}\quad\text{and}\quad\operatorname{den}(x_i)\le2^{Bn}\qquad(0\le i\le Kn),$$
then $p_W(n)>An$.

**Last-digit maps.** For an even integer $b\ge2$, the map $T_b$ on the positive integers is $T_b(x)=x/2$ for even $x$, and $T_b(x)=\bigl((x\bmod b)\,x+1\bigr)/2$ for odd $x$, where $x\bmod b\in\{0,\dots,b-1\}$. For a positive integer $x_0$ with orbit $x_{t+1}=T_b(x_t)$, the *parity word* is the infinite word $\epsilon_0\epsilon_1\cdots$ with $\epsilon_t=x_t\bmod2$, and $P(n)$ is the number of distinct words $\epsilon_t\epsilon_{t+1}\cdots\epsilon_{t+n-1}$, $t\ge0$. The orbit is *eventually periodic* if $x_t=x_{t'}$ for some $t<t'$.

## Claim

**Theorem A.** For every finite directed multigraph $G$ with positive rational slopes, conditions (I) and (II) are equivalent. More precisely:

(a) if (I) holds, then (II) holds;

(b) if (I) fails, there are reals $A\ge1$ and $B\ge1$ such that for all integers $K\ge2$ and $n\ge K$ there are a walk $W$ of length $Kn$ and positive integers $x_0,\dots,x_{Kn}$ which are states along $W$ for the zero translations $b_e=0$, with $x_0\le2^{Bn}$, $x_i\ge2^n$ for all $i$, and $p_W(n)\le An$. In particular (II) fails already for the zero translations, for these $A$ and $B$, and for $\eta=1$, with all states positive integers.

**Theorem B.** Let $b\ge2$ be an integer with $b\equiv2\pmod4$ and let $x_0$ be a positive integer. Either the $T_b$-orbit of $x_0$ is eventually periodic, or its parity word satisfies $P(n)/n\to\infty$ as $n\to\infty$. This holds in particular for the decimal map $T_{10}$, for every orbit, including orbits that pass infinitely often between multiples of $5$ and states congruent to $1$ modulo $5$.
