# Integer cycle products and the factor complexity of affine walks on a graph with rational slopes

> This package omits the external script described here.

## 0. Statements, notation and plan

### 0.1 Notation

$G=(V,E)$ is a finite directed multigraph: every edge $e$ has a source $s(e)$ and a target $t(e)$; loops and parallel edges are allowed. Every edge carries a slope $a_e\in\mathbb Q_{>0}$.

A *walk* of length $m\ge0$ is a word $W=e_0\cdots e_{m-1}$ of edges with $t(e_i)=s(e_{i+1})$ ($0\le i<m-1$). Its *vertices* are $y_i=s(e_i)$ ($i<m$) and $y_m=t(e_{m-1})$; it goes from $y_0$ to $y_m$. Each vertex carries an empty walk (length $0$) from itself to itself. We write $|W|=m$. $W$ is *closed* if $y_0=y_m$. A *simple path* is a walk whose vertices $y_0,\dots,y_m$ are pairwise distinct; a *simple cycle* is a closed walk of length $m\ge1$ whose vertices $y_0,\dots,y_{m-1}$ are pairwise distinct. Rotations of one edge word have the same edges and slope and are counted as one simple cycle. The *slope* is $a(W)=\prod_{i<m}a_{e_i}$ and the *inverse slope* is $M(W)=a(W)^{-1}$ (both $1$ for the empty walk). $WW'$ denotes concatenation when the target of $W$ is the source of $W'$.

Strongly connected components are defined as in the target statement; all vertices of a closed walk lie in one component. For a component $H$ we also write $H$ for the graph with the vertices of $H$ and all edges of $G$ having both ends in $H$; a walk *in* $H$ uses only such edges.

With translations $b_e\in\mathbb Q$, $f_e(x)=a_ex+b_e$, and states along a walk are as in the target statement.

For a word $w=w_0\cdots w_{T-1}$ and $0\le r\le r'\le T$ we write $w[r,r')=w_r\cdots w_{r'-1}$. $F_n(w)$ is the set of factors of length $n$ and $p_w(n)=|F_n(w)|$.

For $x\in\mathbb Q$, $\operatorname{den}(x)$ is its denominator in lowest terms. For a prime $p$ and $x\in\mathbb Q^\times$, $v_p(x)$ is the exponent of $p$ in $x$.

Conditions (I), (II), the maps $T_b$, $P(n)$, Theorem A and Theorem B are exactly as in the target statement; we refer to them by these names.

### 0.2 Plan

Section 1 turns (I) into the existence of positive weights on prime valuations. Section 2 proves Theorem A(b). Sections 3–10 prove Theorem A(a): Section 3 collects heights, a weak form of the Fine–Wilf theorem, and the two external theorems; Section 4 reduces a counterexample sequence to one component; Section 5 analyses words with few factors; Sections 6–8 turn a counterexample sequence into an arithmetic object called a *system*; Section 9 proves that no system exists; Section 10 assembles the proof and lists the order in which every constant is chosen. Section 11 proves Theorem B.

**External results.** Apart from linear algebra over $\mathbb Q$, the product formula, the Chinese remainder theorem and the fact that finitely generated torsion-free abelian groups are free, the only results used without proof are:

* **Theorem SU** — finiteness of nondegenerate solutions of $S$-unit equations (Evertse; van der Poorten–Schlickewei);
* **Theorem ST** — the Subspace Theorem with finitely many places (Schlickewei's $p$-adic generalization of Schmidt's Subspace Theorem).

Both are stated exactly in Section 3.3. Gordan's theorem of the alternative and the needed form of the Fine–Wilf theorem are proved in the text.

Some letters are reused: $H$ is a component (in Sections 6–8 the graph under study) and, with an argument, a height; $P$ is a path in Sections 1–2, the function $P(n)$ in Section 11, a constant in Sections 6–8, and an element of a ring in Section 9; $m$ is a length in Sections 0–6 and $b/2$ in Section 11. Letters introduced inside the proof of Proposition 2.1 are local to Section 2.

---

## 1. The cycle condition

### 1.1 Erasing cycles

**Lemma 1.1.** Let $W$ be a walk from $u$ to $v$. There are a simple path $P$ from $u$ to $v$ and simple cycles $C_1,\dots,C_s$ ($s\ge0$) such that every edge occurs in $W$ exactly as often as in $P,C_1,\dots,C_s$ together. Hence
$$|W|=|P|+\sum_j|C_j|,\quad a(W)=a(P)\prod_ja(C_j),\quad|P|\le|V|-1,\quad|C_j|\le|V|,\quad s\ge\frac{|W|-|V|+1}{|V|}.$$
If $W$ is closed, $P$ is empty. If $W$ is a walk in a component $H$, then $P$ and all $C_j$ are walks in $H$ and $|V|$ may be replaced by the number $h_H$ of vertices of $H$.

*Proof.* Induction on $|W|=m$. If the vertices $y_0,\dots,y_m$ are pairwise distinct, $W$ is a simple path and $s=0$. Otherwise choose $i<j$ with $y_i=y_j$ and $j-i$ least. Then $C=e_i\cdots e_{j-1}$ is closed of positive length and its vertices $y_i,\dots,y_{j-1}$ are pairwise distinct by minimality, so $C$ is a simple cycle. The word $e_0\cdots e_{i-1}e_j\cdots e_{m-1}$ is a walk from $u$ to $v$ of smaller length: if $0<i$ and $j<m$ because $t(e_{i-1})=y_i=y_j=s(e_j)$; if $i=0$ it is $e_j\cdots e_{m-1}$, starting at $y_j=y_0=u$; if $j=m$ it is $e_0\cdots e_{i-1}$, ending at $y_i=y_m=v$ (the empty walk at $u=v$ if also $i=0$). Apply the induction hypothesis to it. A simple path from $u$ to $u$ is empty. A simple path has $|P|+1$ distinct vertices and a simple cycle has $|C|$ distinct vertices, which gives the length bounds, and $|W|\le|V|-1+s|V|$ gives the bound on $s$. All pieces use only edges of $W$, so they lie in $H$ if $W$ does. $\blacksquare$

### 1.2 Valuation vectors and Gordan's theorem

Fix a finite set $\mathcal P$ of primes containing every prime dividing the numerator or denominator of some slope. For an edge $e$ and a walk $W=e_0\cdots e_{m-1}$ put
$$d(e)=\bigl(v_p(1/a_e)\bigr)_{p\in\mathcal P}\in\mathbb Z^{\mathcal P},\qquad d(W)=\sum_{i<m}d(e_i)=\bigl(v_p(M(W))\bigr)_{p\in\mathcal P}.$$
A positive rational whose prime factors lie in $\mathcal P$ is an integer iff all its valuations at $\mathcal P$ are $\ge0$. So for simple cycles $C_j$ and integers $m_j\ge0$
$$\textstyle\prod_ja(C_j)^{m_j}\in\mathbb Z\iff\sum_jm_jd(C_j)\le0\ \text{coordinatewise}.\tag{1.1}$$

**Theorem G (Gordan).** Let $N$ be a real $\mathsf r\times\mathsf c$ matrix ($\mathsf r,\mathsf c\ge1$). Exactly one holds: (i) there is $x\in\mathbb R^{\mathsf c}$ with every coordinate of $Nx$ positive; (ii) there is $y\in\mathbb R^{\mathsf r}$, $y\ge0$, $y\ne0$, with $y^{\mathsf T}N=0$.

*Proof.* Not both: if $Nx>0$ and $y\ge0$, $y\ne0$, then $y^{\mathsf T}Nx>0$. Let $N_1,\dots,N_{\mathsf r}$ be the rows and $\mathcal K=\{\sum y_jN_j:y\ge0,\sum y_j=1\}$, a nonempty compact convex set. If $0\in\mathcal K$, (ii) holds. Otherwise let $x\in\mathcal K$ have least Euclidean norm; $x\ne0$. For each $j$ and $0<t\le1$, $x+t(N_j-x)\in\mathcal K$, so $2t\,x\cdot(N_j-x)+t^2|N_j-x|^2\ge0$; divide by $t$ and let $t\to0$: $x\cdot N_j\ge|x|^2>0$. So (i) holds. $\blacksquare$

**Lemma 1.2.** Let $N$ be a rational matrix with $\mathsf r$ rows and suppose $\Pi=\{y\in\mathbb R^{\mathsf r}:y\ge0,\ y^{\mathsf T}N=0,\ \sum y_j=1\}\neq\emptyset$. Then $\Pi$ contains a rational point.

*Proof.* Take $y\in\Pi$ with fewest nonzero coordinates, support $J$. The system $\sum_{j\in J}z_jN_j=0$, $\sum_{j\in J}z_j=1$ has the solution $(y_j)_{j\in J}$. If it had another, there would be $\zeta\ne0$ on $J$ with $\sum\zeta_jN_j=0$, $\sum\zeta_j=0$; then some $\zeta_j<0$, and with $\tau=\min\{y_j/(-\zeta_j):\zeta_j<0\}$ the point $y+\tau\zeta$ lies in $\Pi$ with smaller support, a contradiction. So the solution is unique, hence rational (Gaussian elimination over $\mathbb Q$). $\blacksquare$

### 1.3 Weights

**Lemma 1.3.** Let $H$ be a component and $\mathcal C_H$ the finite set of simple cycles in $H$. The following are equivalent:

(i) no nonempty multiset of elements of $\mathcal C_H$ has an integer product of slopes;

(ii) there is $\lambda\in\mathbb Z_{>0}^{\mathcal P}$ with $\lambda\cdot d(C)\ge1$ for every $C\in\mathcal C_H$;

(iii) there is $\lambda\in\mathbb R_{\ge0}^{\mathcal P}$ with $\lambda\cdot d(C)>0$ for every $C\in\mathcal C_H$.

Hence (I) holds iff every component admits weights as in (ii).

*Proof.* (ii)$\Rightarrow$(iii) is clear. (iii)$\Rightarrow$(i): if integers $m_C\ge0$, not all $0$, give an integer product, then $\sum m_Cd(C)\le0$ by (1.1), so $0\ge\lambda\cdot\sum m_Cd(C)=\sum m_C\lambda\cdot d(C)>0$, absurd.

(i)$\Rightarrow$(ii). If $\mathcal C_H=\emptyset$ take $\lambda=(1,\dots,1)$. If $\mathcal C_H\ne\emptyset$ and $\mathcal P=\emptyset$, all slopes are $1$ and a cycle has integer slope, contrary to (i). Otherwise let $N$ have the rows $d(C)$ ($C\in\mathcal C_H$) followed by the unit vectors $\mathbf e_p$ ($p\in\mathcal P$). If alternative (ii) of Theorem G held, there would be reals $m_C,z_p\ge0$, not all $0$, with $\sum m_Cd(C)+z=0$; normalising the sum to $1$, Lemma 1.2 makes them rational, and clearing denominators makes them integers. Not all $m_C$ vanish (else $z=0$ too), and $\sum m_Cd(C)=-z\le0$, so by (1.1) the multiset has an integer product, contrary to (i). So alternative (i) holds: $x\in\mathbb R^{\mathcal P}$ with $x_p>0$ and $x\cdot d(C)>0$ for all $C$. These finitely many strict inequalities survive replacing $x$ by a nearby rational vector; clearing denominators gives $\lambda\in\mathbb Z_{>0}^{\mathcal P}$ with each $\lambda\cdot d(C)$ a positive integer. The final sentence holds because every simple cycle lies in one component. $\blacksquare$

**Lemma 1.4 (linear growth).** Let $H$ be a component with $h_H$ vertices and $\lambda\in\mathbb Z_{>0}^{\mathcal P}$ with $\lambda\cdot d(C)\ge1$ for every simple cycle $C$ in $H$. Put
$$c_H=\frac1{h_H},\qquad C_H=1+\max_P|\lambda\cdot d(P)|,\qquad\Lambda=\sum_{p\in\mathcal P}\lambda_p,$$
the maximum over the finitely many simple paths $P$ in $H$. Every walk $W$ in $H$ satisfies
$$\sum_p\lambda_pv_p(M(W))=\lambda\cdot d(W)\ge c_H|W|-C_H,\tag{1.2}$$
and if $\mathcal P\ne\emptyset$ there is a prime $p\in\mathcal P$ (depending on $W$) with
$$v_p(M(W))\ge\frac{c_H|W|-C_H}{\Lambda}.\tag{1.3}$$

*Proof.* By Lemma 1.1, $d(W)=d(P)+\sum_{j\le s}d(C_j)$ with $P,C_j$ in $H$ and $s\ge|W|/h_H-1$. So $\lambda\cdot d(W)\ge-(C_H-1)+s\ge c_H|W|-C_H$. Since $\lambda_p\ge0$, $\sum_p\lambda_pv_p\le\Lambda\max_pv_p$, and $\Lambda\ge1$. $\blacksquare$

**Lemma 1.5.** Assume (I). Then $a(W)\notin\mathbb Z$ for every closed walk $W$ of positive length; in particular $M(W)\neq1$.

*Proof.* By Lemma 1.1, $a(W)$ is the product of the slopes of a nonempty list of simple cycles, all in the component of $W$. $\blacksquare$

**Remark 1.6 (deciding (I)).** Weights as in Lemma 1.3(ii) exist for $H$ iff there are $\lambda\in\mathbb Q_{>0}^{\mathcal P}$ and $\varphi:V(H)\to\mathbb Q$ with
$$\lambda\cdot d(e)+\varphi(s(e))-\varphi(t(e))\ge1\quad\text{for every edge $e$ of $H$}.$$
Indeed, summing over a simple cycle gives $\lambda\cdot d(C)\ge|C|\ge1$ (then scale $\lambda,\varphi$ by a common denominator). Conversely, given $\lambda'$ as in (ii), let $\lambda=h_H\lambda'$ and $\omega(e)=\lambda\cdot d(e)-1$. Then $\omega(C)\ge h_H-|C|\ge0$ on simple cycles, hence (Lemma 1.1) on all closed walks, so $\varphi(v)=\min_W\omega(W)$ over walks in $H$ from a fixed vertex to $v$ is attained on a simple path and satisfies $\varphi(t(e))\le\varphi(s(e))+\omega(e)$. Dually, (I) fails for $H$ iff there is a nonzero nonnegative integer circulation $f$ on the edges of $H$ (inflow equals outflow at every vertex) with $\sum_ef_ed(e)\le0$. Indeed, a multiset of simple cycles of $H$ with integer product gives the circulation $f_e=$ (number of times $e$ is used), with $\sum_ef_ed(e)=\sum_Cm_Cd(C)\le0$ by (1.1). Conversely, a nonzero nonnegative integer circulation contains a simple cycle in its support (follow edges of positive flow from any vertex with positive outflow until a vertex repeats); subtracting $1$ along it leaves a circulation, so by induction $f$ is a sum of simple cycles of $H$, and (1.1) gives an integer product. With rational $f$ this is a linear feasibility problem, so by Lemma 1.3 exactly one of the two linear programs (weights with potentials, or a circulation with $\sum f_e=1$) is feasible. The external script decides (I) by solving both in exact rational arithmetic and verifying the certificate it obtains.

### 1.4 Examples

**Example 1.7.** One vertex, loops $e,f$ with slopes $3/2$ and $2/3$. In coordinates $(v_2,v_3)$, $d(e)=(1,-1)$, $d(f)=(-1,1)$; the multiset $\{e,f\}$ has product $1$, so (I) fails. With zero translations the walk $efef\cdots$ carries the integer states $2c,3c,2c,\dots$ and has two factors of each positive length.

**Example 1.8.** One vertex, loops $e,f$ with slopes $15/4$ and $10/3$. Here $d(e)=(2,-1,-1)$ and $d(f)=(-1,1,-1)$ in $(v_2,v_3,v_5)$. No single prime has positive valuation on both loops, but $\lambda=(2,3,0)$ gives $\lambda\cdot d(e)=\lambda\cdot d(f)=1$, and $(4,6,1)$ is a positive integer choice with the same values. So (I) holds: $(15/4)^i(10/3)^j=2^{j-2i}3^{i-j}5^{i+j}$ is an integer only for $i=j=0$. For every walk $W$ of length $L$, $2v_2(M(W))+3v_3(M(W))=L$, so $\max(v_2,v_3)(M(W))\ge L/5$, but which prime carries the growth depends on $W$.

**Example 1.9.** Vertices $u,v$; loop $3/2$ at $u$, loop $2/3$ at $v$, edges $u\to v$ of slope $1/5$ and $v\to u$ of slope $1/7$. One component; the two loops have product $1$, so (I) fails, although every closed walk using both loops also uses the edges $1/5,1/7$.

**Example 1.10.** Vertices $u,v$; loop $3/2$ at $u$, loop $2/3$ at $v$, one edge $u\to v$ of slope $1$. The components are $\{u\},\{v\}$; (I) holds with the weights $(2,1)$ on $\{u\}$ and $(1,2)$ on $\{v\}$, although the walk around the first loop $n$ times, across, and around the second loop $n$ times has slope $1$. This is why (I) is stated per component and why Section 4 first cuts a long walk down to one component.

---

## 2. The converse: Theorem A(b)

**Proposition 2.1.** Suppose (I) fails. There are an integer $A\ge1$ and an integer $B\ge1$ such that for all integers $K\ge2$ and $n\ge K$ there are a walk $W$ of length $Kn$ and positive integers $x_0,\dots,x_{Kn}$ with $x_{i+1}=a_{e_i}x_i$, $x_0\le2^{Bn}$, $x_i\ge2^n$ for all $i$, and $p_W(n)\le An$.

*Proof.* *Data.* Some component $H$ contains pairwise distinct simple cycles $C_1,\dots,C_r$ ($r\ge1$) and integers $m_\nu\ge1$ with $q:=\prod_\nu a(C_\nu)^{m_\nu}\in\mathbb Z_{\ge1}$. Let $v_\nu$ be the first vertex of $C_\nu$ and fix walks $P_\nu$ in $H$ from $v_\nu$ to $v_{\nu+1}$ ($v_{r+1}=v_1$; $P_\nu$ empty if $v_\nu=v_{\nu+1}$). Put
$$\sigma=\sum_\nu m_\nu|C_\nu|\ge1,\quad\pi=\sum_\nu|P_\nu|,\quad h=\prod_\nu a(P_\nu)=\frac{h_1}{h_2}\ (\gcd(h_1,h_2)=1),$$
let $\Delta\ge1$ be an integer with $\Delta a_e\in\mathbb Z$ for all $e$, $a_*=\min(1,\min_ea_e)$, $h_*=\min(1,h)$, and
$$c_h=\lceil\log_2h_2\rceil+\lceil\log_2(1/h_*)\rceil,\quad c_\Delta=\lceil\log_2\Delta\rceil+\lceil\log_2(1/a_*)\rceil,\quad A=\sigma+\pi,\quad B=1+c_h+(\sigma+\pi)c_\Delta.$$
These depend only on the graph and the fixed cycles and walks.

*Block.* For $n\ge1$ let $\Omega_n=C_1^{nm_1}P_1C_2^{nm_2}P_2\cdots C_r^{nm_r}P_r$, a closed walk from $v_1$ of length $\omega_n=n\sigma+\pi$ and slope $q^nh$. Every prefix of $\Omega_n$ has length $t'\le\omega_n$ and a slope $s'$ with
$$\Delta^{\omega_n}s'\in\mathbb Z,\qquad s'\ge a_*^{\omega_n}.\tag{2.1}$$

*Walk and start.* Fix $K\ge2$, $n\ge K$. Let $R=\lceil Kn/\omega_n\rceil$; since $\omega_n\ge n$, $R\le K\le n$. Let $W$ be the first $Kn$ edges of $\Omega_n^R$,
$$z=n+R\lceil\log_2(1/h_*)\rceil+\omega_n\lceil\log_2(1/a_*)\rceil,\qquad x_0=h_2^R\Delta^{\omega_n}2^z,$$
and $x_t=a(W[0,t))x_0$ ($0\le t\le Kn$), the states for zero translations.

*Integrality and size.* Write $t=\varrho\omega_n+t'$ with $0\le\varrho\le R$, $0\le t'<\omega_n$ ($t'=0$ if $\varrho=R$). Then $W[0,t)=\Omega_n^\varrho$ followed by a prefix of $\Omega_n$ of length $t'$ and slope $s'$, and
$$x_t=q^{n\varrho}h^\varrho s'x_0=q^{n\varrho}h_1^\varrho h_2^{R-\varrho}\bigl(\Delta^{\omega_n}s'\bigr)2^z,$$
a positive integer by (2.1). Since $q\ge1$, $h^\varrho\ge h_*^R$ and $s'\ge a_*^{\omega_n}$, $x_t\ge2^zh_*^Ra_*^{\omega_n}\ge2^n$ by the choice of $z$. Using $R\le n$ and $\omega_n\le(\sigma+\pi)n$,
$$\log_2x_0\le R\lceil\log_2h_2\rceil+\omega_n\lceil\log_2\Delta\rceil+z\le Rc_h+\omega_nc_\Delta+n\le Bn.$$

*Factors.* $W$ is a prefix of $\Omega_n^R$, so $W_j=W_{j+\omega_n}$ whenever both are defined; the factor $W[j,j+n)$ depends only on $j\bmod\omega_n$, and $p_W(n)\le\omega_n\le(\sigma+\pi)n=An$. $\blacksquare$

*Proof of Theorem A(b).* The first assertion is Proposition 2.1. For the second take $b_e=0$, these $A,B$ and $\eta=1$. Given $K\ge2$ and $n_0\ge1$, put $n=\max(n_0,K)$; the walk of the proposition has length $Kn$, integer states (so $\operatorname{den}=1\le2^{Bn}$), $|x_0|\le2^{Bn}$, $|x_i|\ge2^{\eta n}$, and $p_W(n)\le An$. So no pair $(K,n_0)$ works in (II). $\blacksquare$

**Remark 2.2.** $A$ and $B$ are fixed before $K$. The number $R\le K$ of repetitions grows with $K$, and with it the factors $h_2^R$ and $h_*^{-R}$ in the start; they are absorbed because $R\le K\le n$. The block length $\omega_n$, which bounds the number of factors, does not depend on $K$. In Example 1.9, $q=1$, $h=1/35$, $\sigma=\pi=2$: each traversal of the block multiplies the state by $1/35$, and there are at most $K$ traversals.

---

## 3. Heights, periods and the external theorems

### 3.1 Places and heights

The places of $\mathbb Q$ are $\infty$ and the primes; $|\cdot|_\infty$ is the usual absolute value and $|x|_p=p^{-v_p(x)}$, $|0|_p=0$. The product formula is $\prod_v|x|_v=1$ for $x\in\mathbb Q^\times$. For $x=N/D$ in lowest terms the height is $H(x)=\max(|N|,D)$; $H(0)=1$.

**Lemma 3.1.** Let $x,x'\in\mathbb Q$.

(a) $H(x)=\prod_v\max(1,|x|_v)=\operatorname{den}(x)\max(1,|x|)$. If $x=N'/D'$ with integers $N'$, $D'\ge1$ (not necessarily coprime), $H(x)\le\max(|N'|,D')$.

(b) $H(xx')\le H(x)H(x')$, $H(x+x')\le2H(x)H(x')$, and $H(1/x)=H(x)$ for $x\ne0$.

(c) $|x|\le H(x)$ and $\operatorname{den}(x)\le H(x)$; if $x\ne0$, $|x|\ge1/H(x)$ and $|v_p(x)|\le\log_2H(x)$ for every prime $p$.

(d) For every prime $p$: $v_p(x)\ge-\log_2\operatorname{den}(x)$ if $x\ne0$, and $v_p(x-x')\ge-\log_2(\operatorname{den}(x)\operatorname{den}(x'))$ if $x\ne x'$.

(e) If $x\ne0$ and $S$ is a finite set of places, $\prod_{v\in S}|x|_v\le H(x)$.

*Proof.* Write $x=N/D$, $x'=N'/D'$ in lowest terms. (a) $\max(1,|x|_p)=p^{v_p(D)}$ and $\max(1,|x|_\infty)=\max(1,|N|/D)$; the product is $\max(D,|N|)$. Cancelling a common factor only decreases $\max(|N'|,D')$. (b) Use the representations $NN'/(DD')$, $(ND'+N'D)/(DD')$ and (a); $1/x=\pm D/|N|$. (c) $|x|=|N|/D\le|N|$, $|x|\ge1/D$ if $N\ne0$, and $p^{|v_p(x)|}$ divides $N$ or $D$. (d) $v_p(x)\ge-v_p(D)\ge-\log_pD\ge-\log_2D$, and $\operatorname{den}(x-x')\mid DD'$. (e) Each factor is at most $\max(1,|x|_v)$ and all factors in (a) are $\ge1$. $\blacksquare$

*$S$-integers.* In Sections 3–10, $S_f$ is a finite set of primes and $S=S_f\cup\{\infty\}$. $\mathbb Z_S$ is the ring of rationals whose denominator has all prime factors in $S_f$, and $U_S^+$ the group of positive rationals whose numerator and denominator have all prime factors in $S_f$. For $u\in U_S^+$,
$$u=\prod_{p\in S_f}p^{v_p(u)},\qquad\prod_{v\in S}|u|_v=1.\tag{3.1}$$
For nonzero $\mathbf z\in\mathbb Q^m$ the projective height is $H(\mathbf z)=\prod_v\max_i|z_i|_v$.

**Lemma 3.2.** For nonzero $\mathbf z\in\mathbb Q^m$: $H(c\mathbf z)=H(\mathbf z)$ for $c\in\mathbb Q^\times$; if $\mathbf z$ has coprime integer coordinates, $H(\mathbf z)=\max_i|z_i|$; and $1\le H(\mathbf z)\le\prod_iH(z_i)$.

*Proof.* The first is the product formula. For coprime integer coordinates $\max_i|z_i|_p=1$ for all $p$. Every nonzero vector is a rational multiple of such a vector, so $H\ge1$. Finally $\max_i|z_i|_v\le\prod_i\max(1,|z_i|_v)$ at each place; use Lemma 3.1(a). $\blacksquare$

### 3.2 Periods

An *interval* is a finite set of consecutive integers. A word $w$ defined on an interval $I$ *has period* $p\ge1$ on $I$ if $w_x=w_{x+p}$ whenever $x,x+p\in I$. Then $w_x=w_{x'}$ for $x,x'\in I$ with $x\equiv x'\pmod p$, and $w$ has period $cp$ on $I$ for $c\ge1$.

**Lemma 3.3.** (a) If $w$ has periods $p,q$ on $I$ and $|I|\ge p+q$, then $w$ has period $\gcd(p,q)$ on $I$.

(b) Let $w$ be defined on $I_1\cup I_2$ ($I_1,I_2$ intervals), with period $p_1$ on $I_1$ and $p_2$ on $I_2$. If $|I_1\cap I_2|\ge p_1+p_2$, then $I_1\cup I_2$ is an interval and $w$ has period $\gcd(p_1,p_2)$ on it.

*Proof.* (a) Induction on $p+q$; assume $p\ge q$. If $p=q$ we are done. Let $p>q$, $d=p-q$. We show period $d$: let $x,x+d\in I$. If $x+p\in I$, $w_x=w_{x+p}=w_{x+d}$ (period $p$; then period $q$ on $x+d,x+p$). If $x+p\notin I$, then $x+p>\max I\ge\min I+p+q-1$, so $x-q\in I$ and $w_x=w_{x-q}=w_{x-q+p}=w_{x+d}$. Now $w$ has periods $d,q$ with $d+q=p<|I|$ and $\gcd(d,q)=\gcd(p,q)$; apply induction.

(b) Let $g=\gcd(p_1,p_2)$ and $O=I_1\cap I_2=\{o,\dots,o+|O|-1\}$. Two intervals with a common point have an interval as union. By (a), $w$ has period $g$ on $O$. Let $x,x+g\in I_1$ and let $\bar x\in\{o,\dots,o+p_1-1\}$, $\bar x\equiv x\pmod{p_1}$. Then $\bar x+g\le o+p_1+p_2-1\le o+|O|-1$, so $\bar x,\bar x+g\in O$ and $w_{x+g}=w_{\bar x+g}=w_{\bar x}=w_x$. Likewise for $I_2$. If $x\in I_1\setminus I_2$ and $x+g\in I_2\setminus I_1$ (or the reverse), then no $y\in O$ has $y\le x$ (else $x\in I_2$) or $y\ge x+g$ (else $x+g\in I_1$), so $|O|<g\le p_1+p_2$, excluded. $\blacksquare$

(The Fine–Wilf theorem gives (a) already for $|I|\ge p+q-\gcd(p,q)$; only the weak form is used.)

### 3.3 The two arithmetic theorems

**Theorem SU** (Evertse 1984; van der Poorten–Schlickewei 1982; quantitative form in Evertse–Schlickewei–Schmidt 2002, Theorem 1.1). Let $\Gamma_0$ be a finitely generated subgroup of $\mathbb Q^\times$, $\mathsf n\ge1$, and $a_1,\dots,a_{\mathsf n}\in\mathbb Q^\times$. There are only finitely many $(u_1,\dots,u_{\mathsf n})\in\Gamma_0^{\mathsf n}$ with $a_1u_1+\dots+a_{\mathsf n}u_{\mathsf n}=1$ and $\sum_{j\in I}a_ju_j\ne0$ for every nonempty $I\subseteq\{1,\dots,\mathsf n\}$.

We use it with $\Gamma_0$ generated by $-1$ and the primes of $S_f$; it contains $U_S^+$.

**Theorem ST** (Schlickewei 1977; see Bombieri–Gubler, *Heights in Diophantine Geometry*, Chapter 7). Let $S$ be a finite set of places of $\mathbb Q$ containing $\infty$, $m\ge2$, and for each $v\in S$ let $L_{1,v},\dots,L_{m,v}$ be linearly independent linear forms in $m$ variables with rational coefficients. For every $\varepsilon>0$, the set of nonzero $\mathbf z\in\mathbb Z^m$ with
$$\prod_{v\in S}\prod_{i=1}^m|L_{i,v}(\mathbf z)|_v\le\Bigl(\max_i|z_i|\Bigr)^{-\varepsilon}$$
is contained in a finite union of proper linear subspaces of $\mathbb Q^m$.

**Corollary 3.4.** In the setting of Theorem ST, the set of nonzero $\mathbf z\in\mathbb Z_S^m$ with
$$\prod_{v\in S}\prod_{i=1}^m|L_{i,v}(\mathbf z)|_v\le H(\mathbf z)^{-\varepsilon}\tag{3.2}$$
is contained in a finite union of proper linear subspaces.

*Proof.* Write $\mathbf z=c\mathbf z_0$ with $c\in\mathbb Q^\times$ and $\mathbf z_0$ a vector of coprime integers. For a prime $p\notin S$, some coordinate of $\mathbf z_0$ is a $p$-adic unit while $\mathbf z$ is $p$-integral, so $|c|_p\le1$; by the product formula $\prod_{v\in S}|c|_v\ge1$. The left side of (3.2) for $\mathbf z$ equals $\bigl(\prod_{v\in S}|c|_v\bigr)^m$ times the left side for $\mathbf z_0$, so $\mathbf z_0$ satisfies the inequality of Theorem ST with $\max_i|z_{0,i}|=H(\mathbf z_0)=H(\mathbf z)$ (Lemma 3.2). The subspaces containing $\mathbf z_0$ contain $\mathbf z$. $\blacksquare$

---

## 4. Reduction to one component

Fix translations $(b_e)$; put $a^+=\max(\{1\}\cup\{a_e:e\in E\})$ and $b^+=\max(\{0\}\cup\{|b_e|:e\in E\})$. These maxima are over nonempty finite sets also when $E=\emptyset$, in which case $a^+=1$, $b^+=0$, the only walks are the empty walks, and Lemma 4.1 reads $|x_0|\le|x_0|$.

**Lemma 4.1.** If $x_0,\dots,x_m$ are states along a walk, then $|x_t|\le(a^+)^t(|x_0|+tb^+)$.

*Proof.* $|x_{t+1}|\le a^+|x_t|+b^+\le(a^+)^{t+1}(|x_0|+tb^+)+b^+\le(a^+)^{t+1}(|x_0|+(t+1)b^+)$. $\blacksquare$

**Lemma 4.2.** Suppose (II) fails for $(b_e)$ and reals $A>0$, $B\ge1$, $0<\eta\le1$. Then there are a component $H$, a real $B_1\ge B$, an infinite set $\mathbb I\subseteq\mathbb N$, and for each $i\in\mathbb I$ integers $n_i\ge2$, $T_i\ge1$, a walk $w^{(i)}$ of length $T_i$ in $H$ and states $x^{(i)}_0,\dots,x^{(i)}_{T_i}$ along it, with $n_i\to\infty$, $T_i/n_i\to\infty$, and for all $i$:

* (R1) $|x^{(i)}_0|\le2^{B_1n_i}$;
* (R2) $|x^{(i)}_s|\ge2^{\eta n_i}$ and $\operatorname{den}(x^{(i)}_s)\le2^{Bn_i}$ ($0\le s\le T_i$);
* (R3) $p_{w^{(i)}}(n_i)\le An_i$.

*Proof.* For each integer $i\ge2$, failure of (II) with $K=n_0=i$ gives $n_i\ge i$, a walk $W^{(i)}$ of length $in_i$ and states $X^{(i)}_s$ with $|X_0|\le2^{Bn_i}$, $|X_s|\ge2^{\eta n_i}$, $\operatorname{den}(X_s)\le2^{Bn_i}$ and $p_{W^{(i)}}(n_i)\le An_i$.

If vertices $y_s,y_{s''}$ of a walk lie in one component and $s<s'<s''$, then $y_{s'}$ is reachable from $y_s$ and reaches $y_{s''}$, which reaches $y_s$; so $y_{s'}$ lies in that component. So the times spent in a given component form an interval and the walk is $W_1f_1W_2f_2\cdots f_{g-1}W_g$ with $g\le|V|$, each $W_\nu$ a (possibly empty) walk in one component, the components pairwise distinct, and each $f_\nu$ an edge between different components. Apply this to $W^{(i)}$ with $l^{(i)}_\nu=|W_\nu|$. Passing to an infinite set we may assume $g$ fixed and $l^{(i)}_\nu/n_i\to L_\nu\in[0,\infty]$. Since $\sum_\nu l_\nu=in_i-(g-1)$, some $L_\nu=\infty$; let $\nu_0$ be the least. $W_{\nu_0}$ starts at $\tau_i=\sum_{\nu<\nu_0}(l_\nu+1)\le C'n_i$ for a constant $C'$ (the $L_\nu$ for $\nu<\nu_0$ are finite). Pass to an infinite set on which the component $H$ of $W_{\nu_0}$ is fixed.

Put $w^{(i)}=W^{(i)}_{\nu_0}$, $T_i=l^{(i)}_{\nu_0}$, $x^{(i)}_s=X^{(i)}_{\tau_i+s}$. Then $T_i/n_i\to\infty$ (so $T_i\ge1$ after discarding finitely many $i$), $n_i\to\infty$, (R2) is inherited, and (R3) holds since factors of $w^{(i)}$ are factors of $W^{(i)}$. By Lemma 4.1 and $1+x\le2^{2x}$ ($x\ge0$),
$$|X_{\tau_i}|\le(a^+)^{\tau_i}(2^{Bn_i}+\tau_ib^+)\le2^{C'n_i\log_2a^+}2^{Bn_i}(1+C'n_ib^+)\le2^{B_1n_i},\quad B_1:=B+C'\log_2a^++2C'b^+.\ \blacksquare$$

---

## 5. Words with few factors

In this section $w=w_0\cdots w_{T-1}$ is a word over a finite alphabet.

**Lemma 5.1.** If $1\le j\le n\le T$, then $p_w(j)\le p_w(n)+n-j$.

*Proof.* A factor of length $j$ starting at $r\le T-n$ is a prefix of $w[r,r+n)$, giving at most $p_w(n)$ words; the remaining starts $T-n<r\le T-j$ are $n-j$ in number. $\blacksquare$

### 5.1 The graph of factors of order $k$

Fix $1\le k<T$. *Positions* are $0\le r\le T-k$; position $r$ carries the *node* $\mathsf v(r)=w[r,r+k)$. Each $u\in F_{k+1}(w)$ is a *transition* from the node $u[0,k)$ to the node $u[1,k+1)$; for $r<T-k$ the transition $w[r,r+k+1)$ leads from $\mathsf v(r)$ to $\mathsf v(r+1)$, and every transition arises so. $\operatorname{out}(v)$ is the number of transitions from $v$. A node is *special* if $\operatorname{out}(v)\ge2$. The *final node* is $\mathsf f=\mathsf v(T-k)$. *Marks* are the special nodes and $\mathsf f$; a position is *marked* if its node is a mark.

**Lemma 5.2.** (a) Every node other than $\mathsf f$ has $\operatorname{out}\ge1$, and $\sum_{v\in F_k(w)}(\operatorname{out}(v)-1)^+=p_w(k+1)-p_w(k)+D_k$ with $D_k\in\{0,1\}$.

(b) If $n\ge2$, $T>n$ and $p_w(n)\le An$, there is an integer $k$ with $n/2\le k\le n-1$ such that at order $k$ there are at most $3A+2$ marks, at most $6A+3$ transitions leading from marks, and $p_w(k)\le2(A+1)k$.

*Proof.* (a) A node $v\ne\mathsf f$ is $\mathsf v(r)$ for some $r<T-k$, and $w[r,r+k+1)$ leads from it. Each transition leads from one node, so $\sum_v\operatorname{out}(v)=p_w(k+1)$ and $\sum_v(\operatorname{out}(v)-1)=p_w(k+1)-p_w(k)$; the sum of positive parts exceeds this by the number $D_k$ of nodes with $\operatorname{out}=0$, and only $\mathsf f$ can be one.

(b) Write $\sigma(k)$ for the sum in (a). Over the $\lfloor n/2\rfloor\ge1$ integers $\lceil n/2\rceil\le k\le n-1$ (all $<T$), telescoping gives $\sum_k\sigma(k)\le p_w(n)-p_w(\lceil n/2\rceil)+\lfloor n/2\rfloor\le An+\lfloor n/2\rfloor$. Since $n\le3\lfloor n/2\rfloor$ for $n\ge2$, some $k$ has $\sigma(k)\le3A+1$. There are at most $\sigma(k)$ special nodes, so at most $3A+2$ marks. Transitions from special nodes number $\sum_{\text{special}}(\operatorname{out}-1)+\#\text{special}\le2\sigma(k)$, and $\mathsf f$, if not special, adds at most one: at most $6A+3$. By Lemma 5.1, $p_w(k)\le p_w(n)+n-k\le(A+1)n\le2(A+1)k$. $\blacksquare$

**Lemma 5.3 (arcs).** Fix $1\le k<T$ and let $r_0<r_1<\dots<r_{\bar\nu}=T-k$ be the marked positions.

(a) Every unmarked node has $\operatorname{out}=1$.

(b) $r_0\le p_w(k)-1$ and $1\le r_{\nu+1}-r_\nu\le p_w(k)$ for $0\le\nu<\bar\nu$.

(c) For $0\le\nu<\bar\nu$, the word $w[r_\nu,r_{\nu+1})$ and the mark $\mathsf v(r_{\nu+1})$ depend only on the transition $w[r_\nu,r_\nu+k+1)$.

*Proof.* (a) By Lemma 5.2(a), since an unmarked node is not special and not $\mathsf f$.

(b) Claim: there are no positions $r<r'$ with $\mathsf v(r)=\mathsf v(r')$ and $\mathsf v(r),\dots,\mathsf v(r'-1)$ all unmarked. Otherwise let $\mathcal U$ be the set of these nodes; we show by induction that every integer $x\ge r$ is a position with $\mathsf v(x)\in\mathcal U$, which is absurd. For $r\le x\le r'$ this holds. If it holds for $x\ge r'$, say $\mathsf v(x)=\mathsf v(y)$ with $r\le y<r'$, then $\mathsf v(x)$ is unmarked, so $x\ne T-k$, $x+1$ is a position, and by (a) $\mathsf v(x+1)=\mathsf v(y+1)\in\mathcal U$ (using $\mathsf v(r')=\mathsf v(r)$ if $y+1=r'$). The positions $0,\dots,r_0-1$ are unmarked, and so, for each $\nu$, are the positions strictly between $r_\nu$ and $r_{\nu+1}$. Distinctness holds within each of these intervals separately: if $r<r'$ lie in one of them, all positions $r,\dots,r'-1$ are unmarked, so $\mathsf v(r)\ne\mathsf v(r')$ by the claim. Nodes in two different intervals may coincide (for $w=baba$ and $k=1$ the marked positions are $1,3$ and positions $0,2$ both carry $b$), and the bounds below use one interval at a time. The interval $0,\dots,r_0-1$ has $r_0$ pairwise distinct unmarked nodes, and the interval strictly between $r_\nu$ and $r_{\nu+1}$ has $r_{\nu+1}-r_\nu-1$ of them; there are at most $p_w(k)-1$ unmarked nodes because $\mathsf f$ is a mark.

(c) $\mathsf v(r_\nu+1)$ is the node to which the transition leads; for $r_\nu<x<r_{\nu+1}$, $\mathsf v(x)$ is unmarked and $\mathsf v(x+1)$ is reached by its only transition. So $\mathsf v(r_\nu+1),\dots,\mathsf v(r_{\nu+1})$ are determined by the transition, by following unique transitions until a mark is reached, and $w[r_\nu,r_{\nu+1})$ consists of the first letters of $\mathsf v(r_\nu),\dots,\mathsf v(r_{\nu+1}-1)$. $\blacksquare$

*Arcs.* By Lemma 5.3(c) each transition $\varepsilon$ leading from a mark determines a word and an *end mark*, namely $w[r_\nu,r_{\nu+1})$ and $\mathsf v(r_{\nu+1})$ for any $\nu<\bar\nu$ with $w[r_\nu,r_\nu+k+1)=\varepsilon$ (such $\nu$ exists: $\varepsilon$ occurs at some position, which is marked). The transition with this word and end mark is an *arc*; its length is the length of its word, at most $p_w(k)$ by Lemma 5.3(b). The *arc sequence* is $\kappa_0,\dots,\kappa_{\bar\nu-1}$ with $\kappa_\nu$ the arc of the transition at $r_\nu$. The number of arcs is at most the number of transitions leading from marks.

### 5.2 Sequences of words

**Lemma 5.4.** Let $\mathbb I\subseteq\mathbb N$ be infinite and for $i\in\mathbb I$ let $w^{(i)}$ be a word of length $T_i$ over a fixed finite alphabet and $n_i\ge2$ an integer with $n_i\to\infty$, $T_i/n_i\to\infty$ and $p_{w^{(i)}}(n_i)\le An_i$. For $i$ with $T_i>n_i$ choose $k_i$ by Lemma 5.2(b). Then $k_i\to\infty$, $T_i/k_i\to\infty$, and after replacing $\mathbb I$ by an infinite subset there are an integer $\beta\ge1$, a real $\vartheta>0$ and integers $\ell_i\ge1$ with $\ell_i/k_i\to0$ such that for all $i\in\mathbb I$, at order $k_i$:

(a) $w^{(i)}$ has exactly $\beta$ marks and at most $\beta'=\lfloor6A+3\rfloor$ arcs;

(b) every arc has length at most $L_*k_i$, $L_*=2(A+1)$, and is either *long* (length $\ge\vartheta k_i$) or *short* (length $\le\ell_i$);

(c) $k_i\ge(3\beta+1)\ell_i$ and $\ell_i<\vartheta k_i$.

*Proof.* $k_i\ge n_i/2$ and $T_i/k_i\ge T_i/n_i$. The number of marks lies in $[1,3A+2]$ and the number of arcs is at most $6A+3$; pass to an infinite subset on which both are constant, $\beta$ and $\beta''$, and enumerate the arcs as $\kappa^{(i)}_1,\dots,\kappa^{(i)}_{\beta''}$. Their lengths are $\le p_{w^{(i)}}(k_i)\le L_*k_i$; pass to a subset on which $|\kappa^{(i)}_c|/k_i\to\theta_c\in[0,L_*]$. Labels with $\theta_c>0$ are long, the others short; $\vartheta$ is half the least positive $\theta_c$ (or $1$), and $\ell_i$ is the largest length of a short-label arc (or $1$). Then $\ell_i/k_i\to0$, and after discarding finitely many $i$ long-label arcs have length $\ge\vartheta k_i$ and (c) holds. $\blacksquare$

**Lemma 5.5 (runs of short arcs).** In the situation of Lemma 5.4 fix $i$ and write $w,k,\ell$. Let $\rho_0<\dots<\rho_q$ ($q\ge0$) be consecutive marked positions such that the $q$ arcs between them are short, and $\mu_y=\mathsf v(\rho_y)$.

(1) If $\mu_0,\dots,\mu_q$ are pairwise distinct, then $q\le\beta-1$ and $\rho_q-\rho_0\le(\beta-1)\ell$.

(2) Otherwise let $y_2$ be the least index with $\mu_{y_2}\in\{\mu_0,\dots,\mu_{y_2-1}\}$ and $y_1<y_2$ the index with $\mu_{y_1}=\mu_{y_2}$. Then $y_2\le\beta$, $\rho_{y_1}-\rho_0\le(\beta-1)\ell$, $\pi:=\rho_{y_2}-\rho_{y_1}$ satisfies $1\le\pi\le\beta\ell$, and $w$ has period $\pi$ on
$$\bigl[\rho_{y_1},\ \rho_q+k-(\beta-1)\ell\bigr),$$
an interval contained in $[0,T)$ and containing $[\rho_{y_1},\rho_q+2\beta\ell]$.

*Proof.* Consecutive positions in the run differ by at most $\ell$, and there are $\beta$ marks. This gives (1), and in (2) $\mu_0,\dots,\mu_{y_2-1}$ are distinct, so $y_2\le\beta$, $y_1\le\beta-1$, $y_2-y_1\le\beta$, whence the bounds on $\rho_{y_1}-\rho_0$ and $\pi$. The interval lies in $[0,T)$ since $\rho_q+k\le T$, and contains $[\rho_{y_1},\rho_q+2\beta\ell]$ since $k-(\beta-1)\ell\ge(2\beta+2)\ell$ by Lemma 5.4(c).

If $y<y'$ and $\mu_y=\mu_{y'}$ then $w[\rho_y,\rho_y+k)=w[\rho_{y'},\rho_{y'}+k)$, so
$$w\text{ has period }\rho_{y'}-\rho_y\text{ on }J(y,y'):=[\rho_y,\rho_{y'}+k).\tag{5.1}$$
*Case $q\le\beta$.* $w$ has period $\pi$ on $J(y_1,y_2)$, and $\rho_q-\rho_{y_2}\le(q-y_2)\ell\le(\beta-1)\ell$ since $y_2\ge1$.

*Case $q\ge\beta+1$.* For $0\le y\le q-\beta$ the $\beta+1$ marks $\mu_y,\dots,\mu_{y+\beta}$ are not distinct; choose $y\le j(y)<j'(y)\le y+\beta$ with $\mu_{j(y)}=\mu_{j'(y)}$, taking $(j(0),j'(0))=(y_1,y_2)$. Let $J_y=J(j(y),j'(y))$, $\pi_y=\rho_{j'(y)}-\rho_{j(y)}\le\beta\ell$; $w$ has period $\pi_y$ on $J_y$ and $\pi_0=\pi$. For $y<q-\beta$,
$$|J_y\cap J_{y+1}|=k+\min(\rho_{j'(y)},\rho_{j'(y+1)})-\max(\rho_{j(y)},\rho_{j(y+1)})\ge k-(\rho_{y+\beta}-\rho_{y+1})\ge k-(\beta-1)\ell\ge2\beta\ell,$$
since the indices under the min are $\ge y+1$ and those under the max are $\le y+\beta$. By induction on $y$, $J_0\cup\dots\cup J_y$ is an interval on which $w$ has period $g_y=\gcd(\pi_0,\dots,\pi_y)$: the step is Lemma 3.3(b), since the intersection with $J_{y+1}$ contains $J_y\cap J_{y+1}$ and $2\beta\ell\ge g_y+\pi_{y+1}$. The interval $J_0\cup\dots\cup J_{q-\beta}$ contains $\rho_{y_1}$ and reaches at least to $\rho_{j'(q-\beta)}+k\ge\rho_{q-\beta+1}+k\ge\rho_q+k-(\beta-1)\ell$; on it $w$ has period $g_{q-\beta}$, which divides $\pi$, hence period $\pi$. $\blacksquare$

---

## 6. Inverse branches, anchors and groups

### 6.1 Standing hypotheses

Until the end of Section 8 we fix:

* **(H1)** $H$ is a finite directed multigraph with positive rational slopes, strongly connected, with at least one edge, satisfying (I); $(b_e)$ are rational translations on its edges.
* **(H2)** $A>0$, $B_1\ge B\ge1$, $0<\eta\le1$ are reals.
* **(H3)** $\mathbb I\subseteq\mathbb N$ is infinite and for each $i\in\mathbb I$ there are integers $n_i\ge2$, $T_i\ge1$, a walk $w^{(i)}=e_0\cdots e_{T_i-1}$ in $H$ and states $x_0,\dots,x_{T_i}$ along it satisfying (R1)–(R3), with $n_i\to\infty$ and $T_i/n_i\to\infty$.

The index $i$ is the *scale* and is usually suppressed. Sections 6–9 show that (H1)–(H3) are contradictory.

*Constants of $H$.* Let $S_f$ be the set of primes dividing the numerator or denominator of some $a_e$ or the denominator of some $b_e$, and $S=S_f\cup\{\infty\}$. $H$ has a closed walk of positive length, whose slope is not $1$ (Lemma 1.5), so $S_f\ne\emptyset$. Let $q_0$ be the least common multiple of the denominators of the numbers $1/a_e$ and $b_e/a_e$ (its primes lie in $S_f$), and
$$\bar\alpha=\max(1,\max_ea_e^{-1}),\qquad\varkappa=\max_e|b_e/a_e|,\qquad h_1=\log_2\bigl(q_0\bar\alpha(1+\varkappa)\bigr)\ge0,$$
$a^+=\max(1,\max_ea_e)$, $b^+=\max_e|b_e|$. Fix weights $\lambda\in\mathbb Z_{>0}^{S_f}$ as in Lemma 1.3(ii) with $\mathcal P=S_f$, and let $c_H,C_H,\Lambda$ be as in Lemma 1.4.

### 6.2 Inverse branches

For an edge $e$ let $I_e(z)=(z-b_e)/a_e$, and for a walk $W=e_0\cdots e_{m-1}$ let $I_W=I_{e_0}\circ\dots\circ I_{e_{m-1}}$ (identity if $m=0$). By induction on $m$,
$$I_W(z)=g(W)+M(W)z,\qquad g(W)=\sum_{s<m}\Bigl(-\frac{b_{e_s}}{a_{e_s}}\Bigr)M(e_0\cdots e_{s-1}).\tag{6.1}$$
Since $I_{WW'}=I_W\circ I_{W'}$,
$$g(WW')=g(W)+M(W)g(W'),\qquad M(WW')=M(W)M(W'),\tag{6.2}$$
and if $x_0,\dots,x_m$ are states along $W$,
$$x_0=I_W(x_m)=g(W)+M(W)x_m.\tag{6.3}$$

**Lemma 6.1.** For a walk $W$ of length $m$ in $H$: $M(W)\in U_S^+$, $g(W)\in\mathbb Z_S$; $q_0^mM(W)$ and $q_0^mg(W)$ are integers; $0<M(W)\le\bar\alpha^m$, $|g(W)|\le m\varkappa\bar\alpha^m$; and $H(M(W))\le2^{h_1m}$, $H(g(W))\le2^{h_1m}$.

*Proof.* $M(W)$ is a product of $m$ numbers $1/a_e\in U_S^+$, each $\le\bar\alpha$ and integral after multiplication by $q_0$. The $s$-th term of (6.1) is $-b_{e_s}/a_{e_s}$ times a product of $s$ such numbers; it is integral after multiplication by $q_0^{s+1}\mid q_0^m$ and has absolute value $\le\varkappa\bar\alpha^m$. By Lemma 3.1(a) with denominator $q_0^m$, $H(M(W))\le(q_0\bar\alpha)^m$ and $H(g(W))\le q_0^m\max(1,m\varkappa\bar\alpha^m)\le(q_0\bar\alpha(1+\varkappa))^m$, using $m\varkappa\le(1+\varkappa)^m$. $\blacksquare$

### 6.3 Anchors

For a closed walk $Z$ of positive length in $H$, $M(Z)\ne1$ (Lemma 1.5), so $I_Z$ has exactly one fixed point, the *anchor*
$$Q(Z)=\frac{g(Z)}{1-M(Z)}.$$

**Lemma 6.2.** Let $Z$ be a closed walk of length $\pi\ge1$ in $H$.

(a) $H(Q(Z))\le2^{2h_1\pi+1}$.

(b) $Q(Z^c)=Q(Z)$ for every integer $c\ge1$.

(c) Let $Z=Z'Z''$ be a splitting of the edge word, $c\ge0$ and $V=Z^cZ'$. Then $Z''Z'$ is a closed walk and $I_V(z)=Q(Z)+M(V)\bigl(z-Q(Z''Z')\bigr)$ for all $z$.

*Proof.* (a) Lemma 3.1(b) and 6.1: $H(Q)\le H(g(Z))\cdot2H(M(Z))\le2^{2h_1\pi+1}$. (b) $I_{Z^c}=I_Z^{\circ c}$ fixes $Q(Z)$, and its fixed point is unique since $M(Z^c)\ne1$. (c) $Z''$ ends at the last vertex of $Z$, which is the first vertex of $Z'$, and $Z'$ ends where $Z''$ begins; so $Z''Z'$ is a closed walk (it is $Z$ if $Z'$ or $Z''$ is empty). Put $Q^\circ=Q(Z''Z')$. Then $I_Z(I_{Z'}(Q^\circ))=I_{Z'Z''Z'}(Q^\circ)=I_{Z'}(I_{Z''Z'}(Q^\circ))=I_{Z'}(Q^\circ)$, so $I_{Z'}(Q^\circ)=Q(Z)$ and $I_V(Q^\circ)=I_Z^{\circ c}(Q(Z))=Q(Z)$. As $I_V$ is affine with slope $M(V)$, the formula follows. $\blacksquare$

### 6.4 The scale and the periodic runs

By (R3), Lemma 5.4 applies to the $w^{(i)}$ over the alphabet of edges of $H$. Discard the scales with $T_i\le n_i$, fix $k_i$ and pass to the infinite subset of that lemma, obtaining $\beta,\beta',L_*,\vartheta,\ell_i$. Since $n_i/2\le k_i<n_i$,
$$k\le n\le2k,\qquad|x_s|\ge2^{\eta k},\qquad\operatorname{den}(x_s)\le2^{Bn}\le2^{2Bk},\qquad|x_0|\le2^{B_1n}\le2^{2B_1k}.\tag{6.4}$$
At scale $i$ we use the positions, nodes, marks, arcs, marked positions $r_0<\dots<r_{\bar\nu}=T-k$ and arc sequence of $w$ at order $k$, and write $m(t)=M(w[0,t))$ ($0\le t\le T$).

**Lemma 6.3 (periodic runs).** At scale $i$ let $\rho_0<\dots<\rho_q$ be a run as in Lemma 5.5, in case (2), with $y_1,y_2,\pi$ as there. Put $t=\rho_{y_1}$, $L=\rho_q-\rho_{y_1}$, $Z=w[t,t+\pi)$, $V=w[t,t+L)$, $Z^\circ=w[t+L,t+L+\pi)$.

(a) $Z$ and $Z^\circ$ are closed walks of length $\pi$ and $I_V(z)=Q(Z)+M(V)(z-Q(Z^\circ))$. In particular
$$x_t-Q(Z)=M(V)\bigl(x_{t+L}-Q(Z^\circ)\bigr).\tag{6.5}$$

(b) For every real $c'>0$ there is a real $c''>0$, depending only on $c'$, $\beta$ and the standing data, such that for all large $i$ and every such run at scale $i$: if $t\le c'k$ then $L\le c''k$.

*Proof.* (a) By Lemma 5.5(2), $w$ has period $\pi$ on an interval containing $[t,t+L+\pi]$ (note $L+\pi\le\rho_q-\rho_{y_1}+\beta\ell$), so $w_x=Z_{(x-t)\bmod\pi}$ for $t\le x\le t+L+\pi$. Write $L=c\pi+\pi'$, $0\le\pi'<\pi$, and $Z=Z'Z''$ with $|Z'|=\pi'$; then $V=Z^cZ'$ and $Z^\circ=Z''Z'$. Since $w_{t+\pi}=w_t$ and $w_{t+\pi-1}w_{t+\pi}$ are consecutive edges of a walk, the target of the last edge of $Z$ is the source of its first edge: $Z$ is closed, hence so is $Z^\circ$ (Lemma 6.2(c)). Lemma 6.2(c) gives the formula, and (6.5) is the formula at $z=x_{t+L}$, by (6.3).

(b) By Lemma 6.2(a) and $\pi\le\beta\ell$ both anchors have height $\le2^{2h_1\beta\ell+1}$. As $\ell/k\to0$, for large $i$ (uniformly in the run) $2^{\eta k}>2^{2h_1\beta\ell+1}\ge|Q(Z)|$, while $|x_t|\ge2^{\eta k}$; so $x_t\ne Q(Z)$ and both sides of (6.5) are nonzero. By (1.3) applied to the walk $V$ in $H$ there is $p\in S_f$ with $v_p(M(V))\ge(c_HL-C_H)/\Lambda$. On the right of (6.5), Lemma 3.1(c),(d) and (R2) give
$$v_p\bigl(x_{t+L}-Q(Z^\circ)\bigr)\ge-\log_2\bigl(\operatorname{den}(x_{t+L})\operatorname{den}(Q(Z^\circ))\bigr)\ge-(Bn+2h_1\beta\ell+1).$$
On the left, by Lemma 3.1(a)–(c), (R1), (R2) and Lemma 4.1 (with $H(x_t)=\operatorname{den}(x_t)\max(1,|x_t|)$),
$$v_p\bigl(x_t-Q(Z)\bigr)\le1+\log_2H(x_t)+\log_2H(Q(Z))\le2+Bn+t\log_2a^++B_1n+\log_2(1+tb^+)+2h_1\beta\ell.$$
Taking $v_p$ of (6.5),
$$\frac{c_HL-C_H}{\Lambda}\le3+2Bn+B_1n+t\log_2a^++\log_2(1+tb^+)+4h_1\beta\ell.$$
With $n\le2k$, $t\le c'k$ and $\ell\le k$ the right side is at most $c'''k$ for a constant $c'''$ and all large $i$, so $L\le(\Lambda c'''k+C_H)/c_H\le c''k$. $\blacksquare$

**Lemma 6.4 (boundary times).** For every integer $j\ge0$ there are a real $c_j>0$ and an index $i_j$, with $i_0\le i_1\le\cdots$, $i_j\to\infty$, such that for all $i\in\mathbb I$ with $i\ge i_j$: the arc sequence contains at least $j+1$ long arcs, and if $t_0<\dots<t_j$ are the positions where the first $j+1$ long arcs start, then
$$t_j\le c_jk,\qquad t_{j'+1}-t_{j'}\ge\vartheta k\ (0\le j'<j),\qquad t_j<T-k.$$

*Proof.* Induction on $j$; $c''(\cdot)$ is the function of Lemma 6.3(b).

*Base.* $r_0<p_w(k)\le L_*k$ (Lemmas 5.3(b), 5.2(b)). Let $\nu_0\le\bar\nu$ be least with $\nu_0=\bar\nu$ or $\kappa_{\nu_0}$ long. Then $r_0<\dots<r_{\nu_0}$ is a run joined by short arcs. In case (1) of Lemma 5.5, $r_{\nu_0}\le r_0+(\beta-1)\ell$. In case (2), $\rho_{y_1}\le r_0+(\beta-1)\ell\le(L_*+1)k$ and, for large $i$, $r_{\nu_0}\le\rho_{y_1}+c''(L_*+1)k$. So $r_{\nu_0}\le c_0k$ with $c_0=L_*+1+c''(L_*+1)$. As $T/k\to\infty$, for large $i$, $c_0k<T-k=r_{\bar\nu}$; hence $\nu_0<\bar\nu$, $\kappa_{\nu_0}$ is long, and $t_0=r_{\nu_0}$.

*Step.* Let $i\ge i_j$ and $t_j=r_\nu$ with $\kappa_\nu$ long; $\vartheta k\le r_{\nu+1}-r_\nu\le L_*k$. Let $\nu'>\nu$ be least with $\nu'=\bar\nu$ or $\kappa_{\nu'}$ long. The run $r_{\nu+1}<\dots<r_{\nu'}$ is joined by short arcs and starts at $r_{\nu+1}\le(c_j+L_*)k$. As in the base case, for large $i$, $r_{\nu'}\le c_{j+1}k$ with $c_{j+1}=c_j+L_*+1+c''(c_j+L_*+1)$; for large $i$ this is $<T-k$, so $\nu'<\bar\nu$, $\kappa_{\nu'}$ is long, $t_{j+1}=r_{\nu'}$ and $t_{j+1}-t_j\ge\vartheta k$. Choose $i_{j+1}\ge\max(i_j,j+1)$ accordingly. $\blacksquare$

### 6.5 Groups

Let $j\ge0$ and $i\ge i_{j+1}$. The $j$-th *group* is $w[t_j,t_{j+1})$. With $\nu<\nu'$ as in the proof of Lemma 6.4, $t_j=r_\nu$, $t_{j+1}=r_{\nu'}$, $\kappa_\nu$ is long, and $\rho_y=r_{\nu+1+y}$ ($0\le y\le q=\nu'-\nu-1$) is a run joined by the short arcs $\kappa_{\nu+1},\dots,\kappa_{\nu'-1}$. Define words $U_j,V_j$ with $w[t_j,t_{j+1})=U_jV_j$ and rationals $Q^{\rm in}_j,Q^{\rm out}_j,R_j$:

* in case (1) of Lemma 5.5: $U_j=w[t_j,t_{j+1})$, $V_j$ empty, $Q^{\rm in}_j=Q^{\rm out}_j=0$;
* in case (2): with $y_1,Z,V,Z^\circ$ as in Lemma 6.3, $U_j=w[t_j,\rho_{y_1})$, $V_j=V$, $Q^{\rm in}_j=Q(Z)$, $Q^{\rm out}_j=Q(Z^\circ)$;

and in both cases $R_j=g(U_j)+M(U_j)Q^{\rm in}_j$. The *initial block* is $W_*=w[0,t_0)$.

**Lemma 6.5.** Let $j\ge0$ and $i\ge i_{j+1}$.

(a) $x_{t_j}=R_j+\dfrac{m(t_{j+1})}{m(t_j)}\bigl(x_{t_{j+1}}-Q^{\rm out}_j\bigr)$, and $x_0=g(W_*)+m(t_0)x_{t_0}$.

(b) $|U_j|\le L_*k+(\beta-1)\ell$, and $H(Q^{\rm in}_j),H(Q^{\rm out}_j)\le2^{2h_1\beta\ell+1}$.

(c) At every scale the triples $(R_j,Q^{\rm in}_j,Q^{\rm out}_j)$, over all $j$ for which the group is defined, form a set of at most $P:=\beta\beta'\sum_{c=0}^{\beta}\beta'^c$ elements.

*Proof.* (a) By (6.3) and (6.2), $x_{t_j}=g(U_j)+M(U_j)I_{V_j}(x_{t_{j+1}})$ and $M(U_j)M(V_j)=m(t_{j+1})/m(t_j)$. In case (1) $I_{V_j}$ is the identity; in case (2) $I_{V_j}(z)=Q^{\rm in}_j+M(V_j)(z-Q^{\rm out}_j)$ by Lemma 6.3(a). The second identity is (6.3) for $W_*$.

(b) $U_j$ consists of the long arc $\kappa_\nu$ (length $\le L_*k$) and at most $\beta-1$ short arcs ($q\le\beta-1$ in case (1), $y_1\le\beta-1$ in case (2)). The heights follow from Lemma 6.2(a) and $\pi\le\beta\ell$.

(c) Let $c=q$ in case (1) and $c=y_2$ in case (2); $c\le\beta$. Consider the long arc $\kappa_\nu$, the list $(\kappa_{\nu+1},\dots,\kappa_{\nu+c})$ of short arcs and the mark $\mu_q$ at $t_{j+1}$. The marks $\mu_0,\dots,\mu_c$ are the end marks of $\kappa_\nu,\dots,\kappa_{\nu+c}$; they are distinct in case (1) and not in case (2), so the arcs determine the case and, in case (2), $y_1<y_2=c$. In case (1) $U_j$ is the concatenation of the words of $\kappa_\nu,\dots,\kappa_{\nu+c}$ and the triple is $(g(U_j),0,0)$. In case (2) $U_j$ is the concatenation of the words of $\kappa_\nu,\dots,\kappa_{\nu+y_1}$, $Z$ that of $\kappa_{\nu+y_1+1},\dots,\kappa_{\nu+y_2}$, $\pi=|Z|$, and $Z^\circ=w[\rho_q,\rho_q+\pi)$ is the prefix of length $\pi<k$ of $\mu_q$. So the triple is a function of (long arc, list, mark), and there are at most $\beta'\cdot\sum_{c\le\beta}\beta'^c\cdot\beta$ such data. $\blacksquare$

---

## 7. Real sizes

**Lemma 7.1.** At every scale:

(a) for $0\le t\le T$, $m(t)=\dfrac{x_0}{x_t}\displaystyle\prod_{s<t}\Bigl(1+\frac{b_{e_s}}{a_{e_s}x_s}\Bigr)$, hence $m(t)\le|x_0|2^{-\eta n}\exp(\varkappa t2^{-\eta n})$;

(b) for $0\le t\le t'\le T$, $m(t)\,g(w[t,t'))=\sum_{t\le s<t'}(-b_{e_s}/a_{e_s})\,m(s)$.

*Proof.* (a) States are nonzero by (R2), and $x_{s+1}=a_{e_s}x_s(1+b_{e_s}/(a_{e_s}x_s))$; multiply over $s<t$. Use $|1+u|\le e^{|u|}$, $|b_{e_s}/(a_{e_s}x_s)|\le\varkappa2^{-\eta n}$ and $|x_t|\ge2^{\eta n}$. (b) By (6.1), $g(w[t,t'))=\sum_s(-b_{e_s}/a_{e_s})M(w[t,s))$ and $m(t)M(w[t,s))=m(s)$. $\blacksquare$

**Lemma 7.2 (the gap).** Fix $j\ge0$. There is a sequence $\varepsilon_i\to0$ such that for all large $i$:

(a) $|x_0-g(W_*)|\ge\frac12|x_0|$; (b) $m(t_j)|R_j|\le|x_0|2^{(-\eta+\varepsilon_i)k}$; (c) $m(t_{j+1})|Q^{\rm out}_j|\le|x_0|2^{(-\eta+\varepsilon_i)k}$.

*Proof.* All times involved are $\le t_{j+1}\le c_{j+1}k\le c_{j+1}n$ and $n2^{-\eta n}\to0$, so by Lemma 7.1(a), for large $i$, $m(t)\le2|x_0|2^{-\eta n}$ for $0\le t\le t_{j+1}$. (a) By Lemma 7.1(b) with $t=0$, $|g(W_*)|\le t_0\varkappa\cdot2|x_0|2^{-\eta n}\le\frac12|x_0|$ for large $i$. (b) By (6.2) and Lemma 7.1(b), $m(t_j)R_j=\sum_{t_j\le s<t_j+|U_j|}(-b_{e_s}/a_{e_s})m(s)+m(t_j+|U_j|)Q^{\rm in}_j$, so by Lemma 6.5(b) and 3.1(c) $m(t_j)|R_j|\le(c_{j+1}k\varkappa+2^{2h_1\beta\ell+1})\cdot2|x_0|2^{-\eta n}$; since $n\ge k$ and $\ell/k\to0$ this is $\le|x_0|2^{(-\eta+\varepsilon_i)k}$ with $\varepsilon_i=k^{-1}\log_2(2c_{j+1}k\varkappa+2^{2h_1\beta\ell+2})\to0$. (c) Likewise $m(t_{j+1})|Q^{\rm out}_j|\le2^{2h_1\beta\ell+1}\cdot2|x_0|2^{-\eta n}$. $\blacksquare$

---

## 8. Systems

**Definition 8.1.** Let $S_f$ be a finite nonempty set of primes, $S=S_f\cup\{\infty\}$. A *system over $S$* consists of: an infinite $\mathbb I\subseteq\mathbb N$ and integers $k_i\ge1$ with $k_i\to\infty$; an integer $\mathsf m\ge1$ and numbers $Y^{(i)}_0,\dots,Y^{(i)}_{\mathsf m}\in\mathbb Z_S$ with $Y^{(i)}_0\ne0$; integers $N_i\ge0$ with $N_i\to\infty$, numbers $M^{(i)}_0,\dots,M^{(i)}_{N_i}\in U_S^+$, indices $\phi^{(i)}_j,\psi^{(i)}_j\in\{1,\dots,\mathsf m\}$ ($0\le j<N_i$), and rationals $\xi^{(i)}_N$ ($0\le N\le N_i$); reals $C_0>0$, $C'_j>0$ ($j\ge0$), $\eta_*>0$, $c_*>0$, $C_*\ge0$, $B_*\ge0$ and $\lambda_p\ge0$ ($p\in S_f$) with $\Lambda=\sum\lambda_p>0$; such that (superscripts omitted):

* **(S1)** for all $i$ and $0\le N\le N_i$: $Y_0-\sum_{j<N}M_jY_{\phi_j}+\sum_{j<N}M_{j+1}Y_{\psi_j}=M_N\xi_N$;
* **(S2)** $H(Y_\iota)\le2^{C_0k_i}$ ($0\le\iota\le\mathsf m$) and $H(M_j)\le2^{C'_jk_i}$ ($0\le j\le N_i$);
* **(S3)** for every fixed $j\ge0$ (with $\log_20=-\infty$): $\limsup_i\frac1{k_i}\log_2\frac{|M_jY_{\phi_j}|}{|Y_0|}\le-\eta_*$ and $\limsup_i\frac1{k_i}\log_2\frac{|M_{j+1}Y_{\psi_j}|}{|Y_0|}\le-\eta_*$;
* **(S4)** for all $i$ and $0\le j\le N_i$: $\sum_p\lambda_pv_p(M_j)\ge c_*jk_i-C_*$;
* **(S5)** for all $i$, all $N\le N_i$ with $\xi_N\ne0$, and all $p\in S_f$: $v_p(\xi_N)\ge-B_*k_i$.

The number $\mathsf m$ of coordinates and the constant $C_0$ do not depend on how many terms of (S1) are used.

**Proposition 8.2.** Under (H1)–(H3) there is a system over $S$.

*Proof.* Use the $k_i$ of Section 6.4 and the $i_j$ of Lemma 6.4. For $i\ge i_0$ let $N_i$ be the largest $N$ with $i_N\le i$; $N_i\to\infty$, and $t_0<\dots<t_{N_i}$ and the groups $j<N_i$ are defined.

*Coordinates.* By Lemma 6.5(c) the triples of the groups $j<N_i$ can be listed (repeating, or padding with $(0,0,0)$) as $(R^{(\tau)},Q^{{\rm in},(\tau)},Q^{{\rm out},(\tau)})$, $1\le\tau\le P$; let $\tau(j)$ be a label carrying the triple of group $j$. Put
$$\delta=\operatorname{den}(x_0)\prod_{\tau=1}^P\operatorname{den}(Q^{{\rm in},(\tau)})\operatorname{den}(Q^{{\rm out},(\tau)}),\qquad\mathsf m=2P,$$
$$Y_0=\delta(x_0-g(W_*)),\quad Y_{2\tau-1}=\delta R^{(\tau)},\quad Y_{2\tau}=\delta Q^{{\rm out},(\tau)},\quad M_j=m(t_j),\quad\phi_j=2\tau(j)-1,\quad\psi_j=2\tau(j),\quad\xi_N=\delta x_{t_N}.$$
*Integrality.* $\delta x_0\in\mathbb Z$, $g(W_*),g(U),M(U)\in\mathbb Z_S$ (Lemma 6.1), $\delta Q\in\mathbb Z$ for listed anchors; so $Y_0$, $\delta R^{(\tau)}=\delta g(U)+M(U)\delta Q^{{\rm in},(\tau)}$ and $\delta Q^{{\rm out},(\tau)}$ lie in $\mathbb Z_S$, and $M_j\in U_S^+$.

*(S1).* By Lemma 6.5(a), $m(t_j)x_{t_j}=m(t_j)R_j-m(t_{j+1})Q^{\rm out}_j+m(t_{j+1})x_{t_{j+1}}$, and $x_0-g(W_*)=m(t_0)x_{t_0}$. Sum over $j<N$ and multiply by $\delta$.

*(S2) and $Y_0\ne0$.* $H(M_j)\le2^{h_1t_j}\le2^{h_1c_jk}$ (Lemma 6.1); $C'_j=h_1c_j$. By (6.4) and Lemma 6.5(b), $\log_2\delta\le2Bk+2P(2h_1\beta\ell+1)$. By Lemmas 3.1 and 6.1, (6.4) and 6.5(b),
$$\log_2H(Y_0)\le\log_2\delta+1+(2B+2B_1)k+h_1c_0k,\quad\log_2H(\delta R^{(\tau)})\le\log_2\delta+2+2h_1(L_*k+(\beta-1)\ell)+2h_1\beta\ell,$$
and $\log_2H(\delta Q^{{\rm out},(\tau)})\le\log_2\delta+2h_1\beta\ell+1$. As $\ell/k\to0$ all are $\le C_0k$ for large $i$, with $C_0:=4B+2B_1+h_1c_0+2h_1L_*+1$. By Lemma 7.2(a) and (R2), $Y_0\ne0$ for large $i$. Discard the finitely many scales where any of this fails.

*(S3)* with $\eta_*=\eta$: for fixed $j$ and large $i$, Lemma 7.2 gives $|Y_0|\ge\frac12\delta|x_0|$, $|M_jY_{\phi_j}|=\delta m(t_j)|R_j|\le\delta|x_0|2^{(-\eta+\varepsilon_i)k}$ and $|M_{j+1}Y_{\psi_j}|=\delta m(t_{j+1})|Q^{\rm out}_j|\le\delta|x_0|2^{(-\eta+\varepsilon_i)k}$.

*(S4)* with $\lambda$ of Section 6.1, $c_*=c_H\vartheta$, $C_*=C_H$: by (1.2), $\sum\lambda_pv_p(M_j)\ge c_Ht_j-C_H$, and $t_j\ge j\vartheta k$ (Lemma 6.4).

*(S5)* with $B_*=2B$: $\delta\in\mathbb Z$, so $v_p(\xi_N)\ge v_p(x_{t_N})\ge-\log_2\operatorname{den}(x_{t_N})\ge-Bn\ge-2Bk$ by Lemma 3.1(d), (R2), (6.4). $\blacksquare$

---

## 9. There is no system

**Proposition 9.1.** No system exists.

Assume a system over $S$ is given (notation of Definition 8.1); we derive a contradiction. The index set will be replaced by infinite subsets several times; (S1)–(S5) and $N_i\to\infty$ pass to infinite subsets.

### 9.1 Extraction

Pass to an infinite subset on which:

* **(E1)** for every $j\ge0$, $\phi^{(i)}_j$ and $\psi^{(i)}_j$ are constant for large $i$; call the values $\phi_j,\psi_j$;
* **(E2)** for every $\iota$, either $Y^{(i)}_\iota=0$ for all large $i$, or $Y^{(i)}_\iota\ne0$ for all large $i$ and $\alpha_\iota=\lim_ik_i^{-1}\log_2|Y^{(i)}_\iota|$ exists (the quantity is bounded by $C_0$ in absolute value, by (S2) and Lemma 3.1(c)); for $\iota=0$ the second case holds;
* **(E3)** for every $j\ge0$ and $p\in S_f$, $w_{j,p}=\lim_iv_p(M^{(i)}_j)/k_i$ exists ($|v_p(M_j)|\le C'_jk_i$ by (S2) and Lemma 3.1(c));
* **(E4)** for every finitely supported integer sequence $(g_j)$ and every $u\in U_S^+$, either $\prod_jM_j^{g_j}=u$ for all large $i$, or $\prod_jM_j^{g_j}\ne u$ for all large $i$.

These are countably many requirements, each concerning only large indices, each achievable on an infinite subset of any infinite set, and each persisting on further infinite subsets. Enumerate them, choose $\mathbb I\supseteq\mathbb I_1\supseteq\mathbb I_2\supseteq\cdots$ with the $\nu$-th requirement holding on $\mathbb I_\nu$, pick $i_1<i_2<\cdots$ with $i_\nu\in\mathbb I_\nu$, and use $\{i_1,i_2,\dots\}$; for every $\nu$ all but finitely many of its elements lie in $\mathbb I_\nu$.

Dividing (S4) by $k_i$ and letting $i\to\infty$:
$$\sum_p\lambda_pw_{j,p}\ge c_*j,\qquad\text{hence}\qquad\max_{p\in S_f}w_{j,p}\ge c_*j/\Lambda\qquad(j\ge0).\tag{9.1}$$
By (3.1), $k_i^{-1}\log_2M_j=\sum_p(v_p(M_j)/k_i)\log_2p\to\rho(M_j):=\sum_pw_{j,p}\log_2p$. So (S3) and (E2) give, for every $j$,
$$\rho(M_j)+\alpha_{\phi_j}\le\alpha_0-\eta_*\ \text{ if }Y_{\phi_j}\ne0,\qquad\rho(M_{j+1})+\alpha_{\psi_j}\le\alpha_0-\eta_*\ \text{ if }Y_{\psi_j}\ne0,\tag{9.2}$$
where "$Y_\iota\ne0$" means the second case of (E2).

### 9.2 Germs and monomials

For infinite $\mathbb J\subseteq\mathbb I$, $\mathcal G(\mathbb J)$ is the ring of *germs* of rational sequences on $\mathbb J$: functions from cofinite subsets of $\mathbb J$ to $\mathbb Q$, identified when they agree at all large $i$, with pointwise operations. A germ is invertible iff it is nonzero at all large $i$. For infinite $\mathbb J'\subseteq\mathbb J$, restriction $\mathcal G(\mathbb J)\to\mathcal G(\mathbb J')$ is a ring homomorphism. Since $N_i\to\infty$, each $M_j$, $Y_\iota$ and $\xi_N$ is a germ in $\mathcal G(\mathbb I)$.

A *monomial* is a germ $u\prod_jM_j^{g_j}$ with $u\in U_S^+$ and $(g_j)$ a finitely supported integer sequence. The monomials form a countable multiplicative group $\mathfrak M$ with values in $U_S^+$; the constant monomials form a subgroup $\mathfrak U$; $\Gamma=\mathfrak M/\mathfrak U$, and $[\mu]$ denotes the class of $\mu$.

**Lemma 9.2.** Let $\mu\in\mathfrak M$.

(a) If $\mu(i)$ takes one value for infinitely many $i\in\mathbb I$, then $\mu\in\mathfrak U$.

(b) If $\mu^d\in\mathfrak U$ for some integer $d\ge1$, then $\mu\in\mathfrak U$. So $\Gamma$ is torsion-free.

(c) For each $p\in S_f$, $\lim_iv_p(\mu(i))/k_i$ exists, and so does $\rho(\mu)=\lim_ik_i^{-1}\log_2\mu(i)$; $\rho$ is a homomorphism from $\mathfrak M$ to $(\mathbb R,+)$ vanishing on $\mathfrak U$, so it induces $\rho:\Gamma\to\mathbb R$.

(d) There is $C_\mu\ge1$ with $H(\mu(i))\le2^{C_\mu k_i}$ for all large $i$.

*Proof.* Write $\mu=u\prod_jM_j^{g_j}$. (a) If $\mu(i)=u'$ for infinitely many $i$, then $\prod_jM_j^{g_j}=u'/u$ for infinitely many $i$, hence for all large $i$ by (E4); so $\mu$ is the constant germ $u'$. (b) For large $i$, $\mu(i)$ is a positive rational whose $d$-th power is a fixed number, so $\mu(i)$ is constant for large $i$. (c) $v_p(\mu)=v_p(u)+\sum_jg_jv_p(M_j)$; use (E3), $k_i\to\infty$ and (3.1). (d) By (S2) and Lemma 3.1(b), $H(\mu(i))\le H(u)\prod_j2^{|g_j|C'_jk_i}$, and $H(u)\le2^{k_i}$ for large $i$. $\blacksquare$

**Lemma 9.3 (independence).** Let $s\ge1$, let $\mu_1,\dots,\mu_s\in\mathfrak M$ have pairwise distinct classes, and let $c_1,\dots,c_s\in\mathbb Q^\times$. Then $\sum_\nu c_\nu\mu_\nu(i)\ne0$ for all large $i$.

*Proof.* Suppose the sum vanishes for infinitely many $i$. Among the nonempty $I\subseteq\{1,\dots,s\}$ for which $\mathbb J_I=\{i:\sum_{\nu\in I}c_\nu\mu_\nu(i)=0\}$ is infinite, choose one minimal for inclusion. Each term is nonzero, so $|I|\ge2$. For each nonempty proper $I'\subset I$ the set $\mathbb J_{I'}$ is finite, so the set $\mathbb J$ of $i\in\mathbb J_I$ lying in no $\mathbb J_{I'}$ is infinite. Fix $\nu_0\in I$. For $i\in\mathbb J$,
$$\sum_{\nu\in I\setminus\{\nu_0\}}\Bigl(-\frac{c_\nu}{c_{\nu_0}}\Bigr)\frac{\mu_\nu(i)}{\mu_{\nu_0}(i)}=1,$$
and no nonempty subsum of the left side vanishes, since it is a nonzero multiple of $\sum_{\nu\in I'}c_\nu\mu_\nu(i)$ for a nonempty proper $I'\subset I$. The ratios lie in $U_S^+$. By Theorem SU only finitely many tuples of ratios occur for $i\in\mathbb J$, so one tuple occurs for infinitely many $i$. For any $\nu_1\in I\setminus\{\nu_0\}$ the monomial $\mu_{\nu_1}/\mu_{\nu_0}$ then takes one value infinitely often and lies in $\mathfrak U$ by Lemma 9.2(a), contradicting $[\mu_{\nu_1}]\ne[\mu_{\nu_0}]$. $\blacksquare$

**Lemma 9.4.** Let $\mathcal R$ be the $\mathbb Q$-linear span of $\mathfrak M$ in $\mathcal G(\mathbb I)$.

(a) $\mathcal R$ is a subring. Every $P\in\mathcal R$ can be written $P=\sum_{\nu=1}^sc_\nu\mu_\nu$ with $s\ge0$, $c_\nu\in\mathbb Q^\times$ and $\mu_\nu\in\mathfrak M$ of pairwise distinct classes; the set $\operatorname{supp}(P)=\{[\mu_1],\dots,[\mu_s]\}$ and the terms $c_\nu\mu_\nu$ depend only on $P$; and $P=0$ iff $\operatorname{supp}(P)=\emptyset$.

(b) If $P\ne0$, then $P(i)\ne0$ for all large $i$.

(c) $\mathcal R$ is an integral domain and $F=\{P/P':P,P'\in\mathcal R,\ P'\ne0\}$ is a subfield of $\mathcal G(\mathbb I)$. Every nonzero $f\in F$ is nonzero at all large $i$, and for every infinite $\mathbb J\subseteq\mathbb I$ restriction $F\to\mathcal G(\mathbb J)$ is injective.

(d) For $\mu\in\mathfrak M$ and $P,P'\in\mathcal R$: $\operatorname{supp}(\mu P)=[\mu]\operatorname{supp}(P)$; $\operatorname{supp}(P+P')\subseteq\operatorname{supp}(P)\cup\operatorname{supp}(P')$; and if $h\in\operatorname{supp}(P)\setminus\operatorname{supp}(P')$, then $h\in\operatorname{supp}(P+P')$.

(e) For every $f\in F$ there is $C_f$ with $H(f(i))\le2^{C_fk_i}$ for all large $i$.

*Proof.* (a) The span of a group is a ring. If $[\mu']=[\mu]$ then $\mu'=u\mu$ with a constant $u\in U_S^+$ and $c\mu+c'\mu'=(c+c'u)\mu$; collecting terms in this way and dropping zero coefficients gives the representation. If two such representations of one germ differed in a class, or in the term belonging to a class, their difference after collecting would be a nonempty sum as in Lemma 9.3, nonzero at large $i$, although it is the zero germ. The same argument shows that a nonempty representation is not the zero germ. (b) is Lemma 9.3. (c) If $PP'=0$ and $P\ne0$, $P$ is invertible by (b), so $P'=0$. Nonzero elements of $\mathcal R$ are invertible in $\mathcal G(\mathbb I)$, so the quotients are germs and form a field; a nonzero quotient has nonzero numerator, hence is nonzero at all large $i$, in particular at all large $i\in\mathbb J$. (d) follows from uniqueness in (a). (e) For $P=\sum_{\nu\le s}c_\nu\mu_\nu$, Lemmas 3.1(b) and 9.2(d) give $H(P(i))\le2^s\prod_\nu H(c_\nu)H(\mu_\nu(i))$, and $H(P(i)/P'(i))\le H(P(i))H(P'(i))$. $\blacksquare$

### 9.3 Real rates

**Lemma 9.5.** (a) For every nonzero $P\in\mathcal R$, $\displaystyle\lim_{i\to\infty}\frac1{k_i}\log_2|P(i)|=\max_{h\in\operatorname{supp}(P)}\rho(h)$.

(b) For every nonzero $f\in F$, $\rho(f)=\lim_ik_i^{-1}\log_2|f(i)|$ exists, is the same along every infinite subset of $\mathbb I$, and $\rho(ff')=\rho(f)+\rho(f')$; on $\mathfrak M$ it is the $\rho$ of Lemma 9.2(c).

*Proof.* (a) Write $P=\sum_{\nu=1}^sc_\nu\mu_\nu$ as in Lemma 9.4(a) and $\rho_{\max}=\max_\nu\rho(\mu_\nu)$. Since $|P(i)|\le s\max_\nu|c_\nu|\max_\nu\mu_\nu(i)$, the upper limit is $\le\rho_{\max}$. If $s=1$ the limit is $\rho(\mu_1)$. Let $s\ge2$ and suppose the lower limit is $<\rho_{\max}$. Fix $\nu_0$ with $\rho(\mu_{\nu_0})=\rho_{\max}$. There are $\varepsilon>0$ and an infinite $\mathbb J\subseteq\mathbb I$ with $|P(i)|\le2^{-\varepsilon k_i}\mu_{\nu_0}(i)$ for $i\in\mathbb J$. Consider $\mathbf z(i)=(\mu_1(i),\dots,\mu_s(i))\in\mathbb Z_S^s$ and the forms in $X_1,\dots,X_s$: at each $v\in S_f$ the coordinate forms $X_1,\dots,X_s$; at $\infty$ the forms $X_\nu$ ($\nu\ne\nu_0$) and $\sum_\nu c_\nu X_\nu$, which are independent because $c_{\nu_0}\ne0$. By (3.1) the product of all $|\mu_\nu(i)|_v$ over $v\in S$ and all $\nu$ is $1$, so the product in (3.2) equals $|P(i)|/\mu_{\nu_0}(i)\le2^{-\varepsilon k_i}$. By Lemmas 3.2 and 9.2(d), $1\le H(\mathbf z(i))\le2^{Ck_i}$ for a constant $C>0$ and large $i$. So (3.2) holds for $\mathbf z(i)$, $i\in\mathbb J$ large, with the exponent $\varepsilon/C$, and $s\ge2$. By Corollary 3.4 one proper subspace contains $\mathbf z(i)$ for infinitely many $i$: there are rationals $a_\nu$, not all zero, with $\sum_\nu a_\nu\mu_\nu(i)=0$ for infinitely many $i$. This contradicts Lemma 9.3 applied to the $\mu_\nu$ with $a_\nu\ne0$.

(b) Write $f=P/P'$ and apply (a) to $P$ and $P'$; limits pass to subsequences, and additivity is clear. $\blacksquare$

**Lemma 9.6 (an order on $\Gamma$).** There is a total order $\preceq$ on $\Gamma$ such that $h\preceq h'$ implies $hh''\preceq h'h''$ for all $h''$, and $\rho(h)<\rho(h')$ implies $h\prec h'$.

*Proof.* $\Gamma$ is countable and torsion-free (Lemma 9.2(b)). Enumerate it as $\theta_1,\theta_2,\dots$ and, for $n=1,2,\dots$, *select* $\theta_n$ if there is no relation $\theta_n^d=\prod\theta_{n'}^{e_{n'}}$ with $d\ge1$ over selected indices $n'<n$. Let $\zeta_1,\zeta_2,\dots$ be the selected elements in order. They are multiplicatively independent: in a nontrivial relation $\prod_\tau\zeta_\tau^{e_\tau}=1$ the last $\zeta_\tau$ with $e_\tau\ne0$ would have a power equal to a product of powers of earlier selected elements. Every $h\in\Gamma$ satisfies $h^d=\prod_\tau\zeta_\tau^{e_\tau}$ for some $d\ge1$ and finitely supported integers $e_\tau$ (if $h=\theta_n$ was not selected, by definition; if it was, trivially). The vector $\chi(h)=(e_\tau/d)_\tau$ does not depend on the choice, by independence; $\chi$ is a homomorphism into the additive group of finitely supported rational sequences, and it is injective: $\chi(h)=0$ means $h^d=1$, so $h=1$. Order such sequences lexicographically (the sign of the first nonzero coordinate of the difference decides); this order is total and compatible with addition. Put $h\prec h'$ if $\rho(h)<\rho(h')$, or $\rho(h)=\rho(h')$ and $\chi(h)<\chi(h')$. Since $\rho$ and $\chi$ are homomorphisms and $\chi$ is injective, this is a total order compatible with multiplication. $\blacksquare$

### 9.4 A basis adapted to real sizes

For infinite $\mathbb J\subseteq\mathbb I$, $\mathcal G(\mathbb J)$ is an $F$-vector space via the restriction of Lemma 9.4(c). Let $\mathcal V_{\mathbb J}$ be the $F$-subspace spanned by the germs of $Y_0,\dots,Y_{\mathsf m}$ on $\mathbb J$, and $r(\mathbb J)=\dim_F\mathcal V_{\mathbb J}\le\mathsf m+1$.

**Lemma 9.7 (stable rank).** There is an infinite $\mathbb J\subseteq\mathbb I$ with $r(\mathbb J')=r(\mathbb J)$ for every infinite $\mathbb J'\subseteq\mathbb J$. For such $\mathbb J$, with $r=r(\mathbb J)$: (a) $r\ge1$; (b) if $v\in\mathcal V_{\mathbb J}$ and $v(i)=0$ for infinitely many $i\in\mathbb J$, then $v=0$.

*Proof.* For $\mathbb J'\subseteq\mathbb J$ restriction is $F$-linear and maps $\mathcal V_{\mathbb J}$ onto $\mathcal V_{\mathbb J'}$, so $r(\mathbb J')\le r(\mathbb J)$. Choose $\mathbb J$ with $r(\mathbb J)$ least. Then every such surjection is a map between spaces of the same finite dimension, hence injective. (a) $Y_0$ is nonzero at all large $i$. (b) The restriction of $v$ to the infinite set where it vanishes is $0$, so $v=0$. $\blacksquare$

We fix $\mathbb J$ and $r$ as in Lemma 9.7. **From now on all indices $i$ are in $\mathbb J$**, "large $i$" means large $i\in\mathbb J$, and identities between germs are identities in $\mathcal G(\mathbb J)$. By Lemmas 9.4(c) and 9.5(b) restriction is injective on $F$ and the rates $\rho$, as well as $\alpha_\iota$ and $w_{j,p}$, are unchanged along $\mathbb J$.

**Lemma 9.8 (adapted basis).** There are indices $\iota_1,\dots,\iota_r\in\{0,\dots,\mathsf m\}$ such that, with $Z_b=Y_{\iota_b}$:

(a) $Z_1,\dots,Z_r$ is an $F$-basis of $\mathcal V_{\mathbb J}$; each $Z_b(i)\ne0$ for all large $i$; and if $P_1,\dots,P_r\in F$ satisfy $\sum_bP_b(i)Z_b(i)=0$ for infinitely many $i$, then $P_1=\dots=P_r=0$.

(b) Write $Y_\iota=\sum_{b=1}^rc_{\iota b}Z_b$ with $c_{\iota b}\in F$. Whenever $c_{\iota b}\ne0$, $Y_\iota$ is a nonzero germ and
$$\rho(c_{\iota b})+\alpha_{\iota_b}\le\alpha_\iota.\tag{9.3}$$

(c) There is a nonzero $D\in\mathcal R$ with $d_{\iota b}:=Dc_{\iota b}\in\mathcal R$ for all $\iota,b$, and every $h\in\operatorname{supp}(d_{\iota b})$ satisfies
$$\rho(h)\le\rho(D)+\alpha_\iota-\alpha_{\iota_b}.\tag{9.4}$$

*Proof.* Some $r$ of the $Y_\iota$ form a basis; fix one as a reference. For an ordered $r$-tuple $I=(\iota_1,\dots,\iota_r)$ let $\det I\in F$ be the determinant of the matrix whose columns are the coordinate vectors of $Y_{\iota_1},\dots,Y_{\iota_r}$ in the reference basis. $I$ is a basis iff $\det I\ne0$; then each $Y_{\iota_b}$ is a nonzero germ and $\alpha_{\iota_b}$ is defined by (E2). Among the finitely many $I$ with $\det I\ne0$ choose one maximizing $\Phi(I)=\rho(\det I)-\sum_b\alpha_{\iota_b}$ and put $Z_b=Y_{\iota_b}$.

(a) $Z_b\ne0$ in $\mathcal V_{\mathbb J}$, so it vanishes at only finitely many $i$ by Lemma 9.7(b). If $\sum P_b(i)Z_b(i)=0$ infinitely often, then $\sum_bP_bZ_b=0$ by Lemma 9.7(b), and all $P_b=0$ by the basis property.

(b) Let $c_{\iota b}\ne0$ and let $I'$ be $I$ with $\iota_b$ replaced by $\iota$. By multilinearity and the alternating property, $\det I'=c_{\iota b}\det I\ne0$; so $Y_\iota\ne0$ and $\Phi(I')\le\Phi(I)$ reads $\rho(c_{\iota b})+\rho(\det I)-\sum_{b'\ne b}\alpha_{\iota_{b'}}-\alpha_\iota\le\rho(\det I)-\sum_{b'}\alpha_{\iota_{b'}}$, which is (9.3).

(c) Take for $D$ the product of the denominators $P'\in\mathcal R\setminus\{0\}$ of the finitely many $c_{\iota b}$. If $h\in\operatorname{supp}(d_{\iota b})$, then $d_{\iota b}\ne0$ and by Lemma 9.5 and (9.3), $\rho(h)\le\rho(d_{\iota b})=\rho(D)+\rho(c_{\iota b})\le\rho(D)+\alpha_\iota-\alpha_{\iota_b}$. $\blacksquare$

### 9.5 The leading class

For $N\ge0$ and $1\le b\le r$ put
$$J_{Nb}=d_{0b}-\sum_{j<N}M_jd_{\phi_jb}+\sum_{j<N}M_{j+1}d_{\psi_jb}\in\mathcal R.$$

**Lemma 9.9 (leading class).** (a) For every $N\ge0$, $\sum_{b=1}^rJ_{Nb}Z_b=DM_N\xi_N$ in $\mathcal G(\mathbb J)$.

(b) There are $b_*\in\{1,\dots,r\}$ and $h_*\in\Gamma$, not depending on $N$, such that for every $N\ge0$: $h_*\in\operatorname{supp}(J_{Nb_*})$ and every other $h\in\operatorname{supp}(J_{Nb_*})$ satisfies $h\prec h_*$.

*Proof.* (a) For large $i$ we have $N_i\ge N$ and (E1) applies to all $j<N$; multiply (S1) by $D(i)$ and substitute $DY_\iota=\sum_bd_{\iota b}Z_b$ for $\iota=0,\phi_j,\psi_j$.

(b) For large $i$, $0<|D(i)Y_0(i)|\le r\max_b|d_{0b}(i)Z_b(i)|$. Choose $b_*$ at which the maximum is attained for infinitely many $i$. Then $d_{0b_*}\ne0$, and taking $\log_2$, dividing by $k_i$ and passing to the limit along these $i$ (Lemma 9.5(b), (E2)),
$$\rho(d_{0b_*})+\alpha_{\iota_{b_*}}\ge\rho(D)+\alpha_0.\tag{9.5}$$
Let $h_*$ be the $\preceq$-greatest element of $\operatorname{supp}(d_{0b_*})$. By Lemma 9.5(a) and the second property of $\preceq$, $\rho(h_*)=\rho(d_{0b_*})$. Let $j\ge0$ and $h\in\operatorname{supp}(M_jd_{\phi_jb_*})$. Then $d_{\phi_jb_*}\ne0$, so $Y_{\phi_j}\ne0$ by Lemma 9.8(b), and $h=[M_j]h'$ with $h'\in\operatorname{supp}(d_{\phi_jb_*})$ by Lemma 9.4(d). By (9.4), (9.2) and (9.5),
$$\rho(h)\le\rho(M_j)+\rho(D)+\alpha_{\phi_j}-\alpha_{\iota_{b_*}}\le\rho(D)+\alpha_0-\eta_*-\alpha_{\iota_{b_*}}\le\rho(h_*)-\eta_*.$$
The same bound holds for $h\in\operatorname{supp}(M_{j+1}d_{\psi_jb_*})$, by the second part of (9.2). By Lemma 9.4(d), every class in $\operatorname{supp}(J_{Nb_*})$ lies in $\operatorname{supp}(d_{0b_*})$ or has $\rho(h)<\rho(h_*)$; $h_*$ lies in $\operatorname{supp}(d_{0b_*})$ and not in the support of $J_{Nb_*}-d_{0b_*}$, so $h_*\in\operatorname{supp}(J_{Nb_*})$; and every other $h$ in $\operatorname{supp}(J_{Nb_*})$ is $\prec h_*$, by the choice of $h_*$ or because $\rho(h)<\rho(h_*)$. $\blacksquare$

The gap $\eta_*$ of (S3) is what makes the greatest class of column $b_*$ independent of the number $N$ of terms.

### 9.6 The constant $C_1$, the cut-off $N$ and the prime $p$

Fix a monomial $\mu_*$ with $[\mu_*]=h_*$. The three germs $D$, $Z_{b_*}$, $\mu_*$ are nonzero at all large $i$ and have heights at most $2^{Ck_i}$ for a constant $C$ (Lemma 9.4(e), (S2), Lemma 9.2(d)). Since $|v_p(z)|\le\log_2H(z)$ for **every** prime $p$ (Lemma 3.1(c)), there is a constant $C_1\ge0$, depending only on $D$, $b_*$ and $\mu_*$, such that for all large $i$ and all primes $p$
$$v_p(D(i))-v_p(Z_{b_*}(i))-v_p(\mu_*(i))\ge-C_1k_i.\tag{9.6}$$
At this point $C_0$, $B_*$, $r$ and $C_1$ are fixed, and none of them depends on a cut-off or on a prime. By (9.1) choose an integer $N\ge1$, and then a prime $p\in S_f$, with
$$w_{N,p}>C_1+B_*+2(C_0r+1).\tag{9.7}$$
From here on $N$ and $p$ are fixed.

### 9.7 The box and the linear forms

Let $\Gamma_N$ be the subgroup of $\Gamma$ generated by $[M_N]$ and the finite sets $\operatorname{supp}(J_{Nb})$, $1\le b\le r$. It is finitely generated and torsion-free, hence free of finite rank $\mathsf d$. By (9.7), $w_{N,p}>0$, so $v_p(M_N(i))\to\infty$, $M_N\notin\mathfrak U$, and $\mathsf d\ge1$. Choose monomials $\gamma_1,\dots,\gamma_{\mathsf d}$ whose classes form a basis of $\Gamma_N$, and put $\gamma^e=\prod_\nu\gamma_\nu^{e_\nu}$ for $e\in\mathbb Z^{\mathsf d}$; $e\mapsto[\gamma^e]$ is a group isomorphism $\mathbb Z^{\mathsf d}\to\Gamma_N$. A monomial of class $[\gamma^e]$ is a constant of $U_S^+$ times $\gamma^e$, so by Lemma 9.4(a) there are finite sets $\mathcal A_b\subseteq\mathbb Z^{\mathsf d}$ and rationals $q_{b,e}\ne0$, independent of $i$, with
$$J_{Nb}=\sum_{e\in\mathcal A_b}q_{b,e}\gamma^e\qquad(1\le b\le r).\tag{9.8}$$
Let $e_*\in\mathcal A_{b_*}$ be the exponent with $[\gamma^{e_*}]=h_*$; then $\gamma^{e_*}=u_N\mu_*$ with a constant $u_N\in U_S^+$, and by Lemma 9.9(b)
$$[\gamma^e]\prec[\gamma^{e_*}]\qquad(e\in\mathcal A_{b_*},\ e\ne e_*).\tag{9.9}$$
Let $\mathcal A=\bigcup_b\mathcal A_b$ and let $K_N$ be the largest absolute value of a coordinate of an element of $\mathcal A$. Fix an integer $\Theta>K_N$ with $(2(\Theta-K_N)+1)^{\mathsf d}\ge\frac12(2\Theta+1)^{\mathsf d}$ (possible since the ratio tends to $1$ as $\Theta\to\infty$), and put
$$\mathcal B=\{-\Theta,\dots,\Theta\}^{\mathsf d},\qquad\Sigma=\{s\in\mathbb Z^{\mathsf d}:s+\mathcal A\subseteq\mathcal B\}\supseteq\{-(\Theta-K_N),\dots,\Theta-K_N\}^{\mathsf d},$$
so that $|\Sigma|\ge\frac12|\mathcal B|$. The variables are $X_{b,e}$ for $1\le b\le r$ and $e\in\mathcal B$; there are $r|\mathcal B|\ge3$ of them. For large $i$ let
$$\mathbf z(i)=\bigl(Z_b(i)\gamma^e(i)\bigr)_{(b,e)}\in\mathbb Z_S^{r|\mathcal B|},$$
all of whose coordinates are nonzero (Lemma 9.8(a)). For $s\in\Sigma$ define
$$\mathcal L_s=\sum_{b=1}^r\sum_{e\in\mathcal A_b}q_{b,e}X_{b,s+e},$$
which makes sense because $s+e\in\mathcal B$. By (9.8) and Lemma 9.9(a), for large $i$,
$$\mathcal L_s(\mathbf z(i))=\gamma^s(i)\sum_bJ_{Nb}(i)Z_b(i)=\gamma^s(i)D(i)M_N(i)\xi_N(i).\tag{9.10}$$
Let $\mathcal T=\{(b_*,s+e_*):s\in\Sigma\}$, a set of $|\Sigma|$ pairs. The forms are chosen as follows: at every place $v\in S$ other than $p$, all coordinate forms $X_{b,e}$; at $p$, the coordinate forms $X_{b,e}$ with $(b,e)\notin\mathcal T$ together with the forms $\mathcal L_s$, $s\in\Sigma$. All have rational coefficients independent of $i$.

**Lemma 9.10 (independence of the forms at $p$).** The $r|\mathcal B|$ forms chosen at $p$ are linearly independent.

*Proof.* Suppose $\sum_{(b,e)\notin\mathcal T}\omega_{b,e}X_{b,e}+\sum_{s\in\Sigma}\omega_s\mathcal L_s=0$. For $s,s'\in\Sigma$ the coefficient of $X_{b_*,s'+e_*}$ in $\mathcal L_s$ is $q_{b_*,e_*+s'-s}$, with $q_{b_*,e}=0$ for $e\notin\mathcal A_{b_*}$. For $s'=s$ it is $q_{b_*,e_*}\ne0$. If it is nonzero for some $s'\ne s$, then (9.9) gives $[\gamma^{e_*+s'-s}]\prec[\gamma^{e_*}]$, that is, $[\gamma^{s'}]\prec[\gamma^s]$. The variables $X_{b_*,s'+e_*}$ ($s'\in\Sigma$) do not occur among the chosen coordinate forms, so comparing their coefficients gives
$$\sum_{s\in\Sigma}\omega_sq_{b_*,e_*+s'-s}=0\qquad(s'\in\Sigma).$$
If not all $\omega_s$ vanish, let $s'$ be the element with $\omega_{s'}\ne0$ for which $[\gamma^{s'}]$ is greatest. In the equation for $s'$ every term with $s\ne s'$ vanishes: either $\omega_s=0$, or $[\gamma^s]\prec[\gamma^{s'}]$, so that $[\gamma^{s'}]\prec[\gamma^s]$ fails and the coefficient is $0$. The equation reduces to $\omega_{s'}q_{b_*,e_*}=0$, a contradiction. So all $\omega_s=0$, and then all $\omega_{b,e}=0$. $\blacksquare$

**Lemma 9.11 (the product).** There is $C_2>0$ such that for all large $i$
$$\prod_{v\in S}\prod_L|L(\mathbf z(i))|_v\le2^{-k_i|\mathcal B|}\qquad\text{and}\qquad H(\mathbf z(i))\le2^{C_2k_i},$$
where for each $v$ the inner product is over the forms chosen at $v$.

*Proof.* First take all coordinate forms at all places. By (3.1) each $\gamma^e(i)$ contributes $1$, so by Lemma 3.1(e) and (S2)
$$\prod_{v\in S}\prod_{(b,e)}|Z_b\gamma^e|_v=\prod_{b=1}^r\Bigl(\prod_{v\in S}|Z_b|_v\Bigr)^{|\mathcal B|}\le2^{C_0k_ir|\mathcal B|}.$$
Passing to the chosen forms multiplies this by $\prod_{s\in\Sigma}|\mathcal L_s(\mathbf z)|_p/|Z_{b_*}\gamma^{s+e_*}|_p$. If $\xi_N(i)=0$ the product is $0$ by (9.10). Otherwise, by (9.10) and $\gamma^{e_*}=u_N\mu_*$, each factor equals $p^{-\tau_i}$ with
$$\tau_i=v_p(D)+v_p(M_N)+v_p(\xi_N)-v_p(Z_{b_*})-v_p(\mu_*)-v_p(u_N)\ge v_p(M_N(i))-(C_1+B_*)k_i-v_p(u_N),$$
by (9.6) and (S5) (note $p\in S_f$). Since $v_p(u_N)$ does not depend on $i$ and $v_p(M_N(i))/k_i\to w_{N,p}$, (9.7) gives $\tau_i\ge2(C_0r+1)k_i$ for large $i$. As $p\ge2$ and $|\Sigma|\ge\frac12|\mathcal B|$, the whole product is at most
$$2^{C_0k_ir|\mathcal B|}\cdot2^{-2(C_0r+1)k_i|\Sigma|}\le2^{C_0k_ir|\mathcal B|-(C_0r+1)k_i|\mathcal B|}=2^{-k_i|\mathcal B|}.$$
The height bound follows from Lemma 3.2, Lemma 3.1(b), (S2) and Lemma 9.2(d): $H(\mathbf z(i))\le\prod_{(b,e)}H(Z_b(i))H(\gamma^e(i))$. $\blacksquare$

*End of the proof of Proposition 9.1.* By Lemma 9.11, for large $i$ the vector $\mathbf z(i)\in\mathbb Z_S^{r|\mathcal B|}$ satisfies (3.2) for the chosen forms with $\varepsilon=|\mathcal B|/C_2$, a number fixed before $i\to\infty$, because $2^{-k_i|\mathcal B|}=(2^{C_2k_i})^{-\varepsilon}\le H(\mathbf z(i))^{-\varepsilon}$. The forms are linearly independent at every place (Lemma 9.10 at $p$, coordinate forms elsewhere), and there are $r|\mathcal B|\ge2$ variables. By Corollary 3.4 finitely many proper subspaces contain all these vectors, so one of them contains $\mathbf z(i)$ for infinitely many $i$: there are rationals $c_{b,e}$, not all zero, with
$$\sum_{b=1}^r\Bigl(\sum_{e\in\mathcal B}c_{b,e}\gamma^e(i)\Bigr)Z_b(i)=0\qquad\text{for infinitely many }i.$$
Put $P_b=\sum_ec_{b,e}\gamma^e\in\mathcal R$. By Lemma 9.8(a), $P_b=0$ for every $b$. The $\gamma^e$, $e\in\mathcal B$, have pairwise distinct classes, so Lemma 9.4(a) gives $c_{b,e}=0$ for all $b,e$. This contradiction proves Proposition 9.1. $\blacksquare$

---

## 10. Proof of Theorem A(a), and the order of the choices

### 10.1 The proof

Assume (I), and suppose (II) fails for some translations $(b_e)$ and reals $A>0$, $B\ge1$, $0<\eta\le1$. Lemma 4.2 provides a component $H$, a real $B_1\ge B$, an infinite index set $\mathbb I$ and walks $w^{(i)}$ of length $T_i$ in $H$ with states satisfying (R1)–(R3), $n_i\to\infty$ and $T_i/n_i\to\infty$. $H$ has an edge since $T_i\ge1$, and it satisfies (I) because its simple cycles are simple cycles of $G$ lying in one component of $G$. So (H1)–(H3) hold. By Proposition 8.2 there is a system; by Proposition 9.1 there is none. Hence (II) holds. Together with Section 2 this proves Theorem A. $\blacksquare$

### 10.2 The order of the choices

Each item depends only on items above it; after each item the index set may have been replaced by an infinite subset.

1. **Given.** $G$ with its slopes, satisfying (I); $(b_e)$; $A,B,\eta$ for which (II) is supposed to fail. The failure is used for $(K,n_0)=(i,i)$, $i\ge2$.
2. **One component (Lemma 4.2).** $g$, the limits $L_\nu$, $\nu_0$, $H$, $C'$, and $B_1=B+C'\log_2a^++2C'b^+$ ($a^+,b^+$ formed for $G$).
3. **Constants of $H$ (Section 6.1).** $S_f,q_0,\bar\alpha,\varkappa,h_1$, $a^+,b^+$ for $H$; the weights $\lambda$; $\Lambda,c_H,C_H$.
4. **The scale (Lemmas 5.2, 5.4).** $k_i\in[n_i/2,n_i-1]$; $\beta\le3A+2$, $\beta'=\lfloor6A+3\rfloor$, $L_*=2(A+1)$, $\vartheta$, $\ell_i=o(k_i)$ with $k_i\ge(3\beta+1)\ell_i$.
5. **Periodic runs (Lemma 6.3(b)).** The function $c'\mapsto c''(c')$. The prime used in its proof depends on the run and is not retained.
6. **Boundary times (Lemma 6.4).** $c_0,c_1,\dots$ and $i_0\le i_1\le\cdots$; then $N_i$.
7. **The list (Lemma 6.5).** $P=\beta\beta'\sum_{c\le\beta}\beta'^c$ and $\mathsf m=2P$, independent of the number of groups.
8. **Constants of the system (Proposition 8.2).** $C_0=4B+2B_1+h_1c_0+2h_1L_*+1$ (it involves $c_0$ but no $c_j$, $j\ge1$); $C'_j=h_1c_j$; $\eta_*=\eta$; $c_*=c_H\vartheta$; $C_*=C_H$; $B_*=2B$.
9. **Extraction (Section 9.1).** $\phi_j,\psi_j$, $\alpha_\iota$, $w_{j,p}$, (E4); then $\Gamma,\mathcal R,F,\rho,\preceq$. Theorems SU and ST are applied inside Lemmas 9.3 and 9.5 along auxiliary index sets that are discarded; they do not change $\mathbb I$.
10. **Stable rank (Lemma 9.7).** $\mathbb J$ and $r\le\mathsf m+1$.
11. **Adapted basis (Lemma 9.8).** $\iota_1,\dots,\iota_r$, $c_{\iota b}$, $D$, $d_{\iota b}$.
12. **Leading class (Lemma 9.9).** $b_*$, $h_*$, $\mu_*$; they serve every cut-off $N$.
13. **The constant $C_1$ of (9.6).** From $D,Z_{b_*},\mu_*$; it bounds the valuations at every prime simultaneously, via $|v_p(z)|\le\log_2H(z)$.
14. **The cut-off.** $N\ge1$ with $\max_{p\in S_f}w_{N,p}>C_1+B_*+2(C_0r+1)$; it exists by (9.1) because the right side was fixed in items 8, 10 and 13. The term $B_*$ pays for the denominator of the end state $x_{t_N}$ and is charged here, before the box is built.
15. **The prime.** $p=p(N)\in S_f$ attaining the maximum in item 14.
16. **Laurent data.** $\Gamma_N$, $\mathsf d$, $\gamma_\nu$, $\mathcal A_b$, $q_{b,e}$, $e_*$, $u_N$, $K_N$.
17. **The box.** $\Theta,\mathcal B,\Sigma,\mathcal T$; then the linear forms, with fixed rational coefficients.
18. **The Subspace Theorem.** $C_2$ and $\varepsilon=|\mathcal B|/C_2$; then $i\to\infty$ in $\mathbb J$ with everything above fixed.

No single prime need work for all cut-offs: (S4) only says that a positive combination of the valuations of $M_N$ grows linearly in $N$, so the prime is chosen after $N$, which is chosen after the basis, the leading class and $C_1$. This is possible because $C_1$ is uniform over all primes. The hypotheses of (II) enter as follows: $|x_0|\le2^{Bn}$ gives (R1), hence the heights of $Y_0$ and of states at times $O(k)$; $|x_s|\ge2^{\eta n}$ gives the real gap (S3) and separates states from anchors in Lemma 6.3(b); the bound on all denominators gives $\delta$, Lemma 6.3(b) and (S5); and $p_W(n)\le An$ gives the bounded list of Section 5 and hence a number $\mathsf m$ of coordinates independent of $N$.

**Remark 10.1 (effectivity).** The integers $K$ and $n_0$ of (II) are not computed by the proof: it argues by contradiction through infinitely many extractions, and Theorem ST gives no bound for the exceptional subspaces.

---

## 11. The last-digit maps

Unless otherwise specified, $b=2m$ with $m\ge1$ odd, so $b\equiv2\pmod4$. Remark 11.5 and Proposition 11.6 change the base assumptions.

### 11.1 The residue graph

$G_b$ has vertex set $\mathbb Z/m$, and for every $r\in\mathbb Z/m$ and $\epsilon\in\{0,1\}$ one edge $e(r,\epsilon)$ with source $r$. Let $c(r,\epsilon)\in\{0,\dots,b-1\}$ be the unique integer with $c\equiv r\pmod m$ and $c\equiv\epsilon\pmod2$ (Chinese remainder theorem; $m$ is odd), and $2^{-1}$ the inverse of $2$ in $\mathbb Z/m$. Then

* $e(r,0)$ has target $2^{-1}r$, slope $\frac12$, translation $0$;
* $e(r,1)$ has target $2^{-1}(r^2+1)$, slope $\frac{c(r,1)}2$, translation $\frac12$.

The slopes are positive since $c(r,1)$ is odd.

**Lemma 11.1.** (a) Let $x$ be a positive integer, $r=x\bmod m$, $\epsilon=x\bmod2$, $e=e(r,\epsilon)$. Then $x\bmod b=c(r,\epsilon)$, $T_b(x)=a_ex+b_e$, and the target of $e$ is $T_b(x)\bmod m$.

(b) $v_2(a_e)=-1$ for every edge $e$ of $G_b$; consequently $G_b$ satisfies (I).

(c) Let $x_0,x_1,\dots$ be an orbit of $T_b$ with parity word $\epsilon_0\epsilon_1\cdots$, and $e_t=e(x_t\bmod m,\epsilon_t)$. Then $e_0e_1\cdots$ is an infinite walk in $G_b$; $x_t,\dots,x_{t+L}$ are states along $e_t\cdots e_{t+L-1}$; the word $e_t\cdots e_{t+n-1}$ is determined by $x_t\bmod m$ and $\epsilon_t\cdots\epsilon_{t+n-1}$; and every finite block $W=e_t\cdots e_{t+L-1}$ satisfies $p_W(n)\le mP(n)$ for $n\ge1$.

*Proof.* (a) $x\bmod b$ is congruent to $x$ modulo $m$ and modulo $2$, so it is $c(r,\epsilon)$. If $\epsilon=0$, $T_b(x)=x/2$ and $2T_b(x)=x\equiv r\pmod m$. If $\epsilon=1$, with $c=c(r,1)$, $T_b(x)=(cx+1)/2=\frac c2x+\frac12$ and $2T_b(x)=cx+1\equiv r^2+1\pmod m$.

(b) $v_2(\frac12)=-1$ and $v_2(\frac c2)=-1$ for odd $c$. A nonempty multiset of simple cycles with $\ell\ge1$ edges in total has a product of slopes of $2$-adic valuation $-\ell<0$, which is not an integer.

(c) By (a), the target of $e_t$ is $x_{t+1}\bmod m$, the source of $e_{t+1}$, and $x_{t+1}=a_{e_t}x_t+b_{e_t}$. The edge $e_t$ and its target are determined by $x_t\bmod m$ and $\epsilon_t$; induction on $n$ gives the determination. A factor of length $n$ of $W$ is $e_s\cdots e_{s+n-1}$, determined by one of $m$ residues and one of the at most $P(n)$ parity factors of length $n$. $\blacksquare$

### 11.2 Proof of Theorem B

**Lemma 11.2.** $T_b(x)\le mx$ for every positive integer $x$.

*Proof.* For even $x$, $T_b(x)=x/2$. For odd $x$, $T_b(x)\le\frac{(2m-1)x+1}2\le mx$ because $x\ge1$. $\blacksquare$

*Proof of Theorem B.* Let $x_0,x_1,\dots$ be an orbit of $T_b$ that is not eventually periodic. Then the $x_t$ are pairwise distinct positive integers, so only finitely many lie below any bound: $x_t\to\infty$.

Suppose $P(n)/n$ does not tend to infinity. Then there are a real $A>0$ and an infinite set $\mathcal N$ of positive integers with $P(n)\le An$ for $n\in\mathcal N$. By Lemma 11.1(b) and Theorem A(a), $G_b$ satisfies (II). Apply (II) to the translations of $G_b$ and the reals
$$A'=mA,\qquad B=1+\log_2m,\qquad\eta=1,$$
and let $K\ge2$, $n_0\ge1$ be the integers it provides. Choose $n\in\mathcal N$ with $n\ge n_0$ and $2^n>x_0$. The set of times $t$ with $x_t<2^n$ is finite and contains $0$; let $y-1$ be its largest element. Then
$$x_t\ge2^n\ (t\ge y),\qquad x_y=T_b(x_{y-1})\le mx_{y-1}<m2^n\le2^{Bn}$$
by Lemma 11.2 and $n\ge1$. Let $W=e_y\cdots e_{y+Kn-1}$. By Lemma 11.1(c), $x_y,\dots,x_{y+Kn}$ are states along $W$; they are integers, so their denominators are $1\le2^{Bn}$; and $|x_y|\le2^{Bn}$, $|x_{y+s}|\ge2^{\eta n}$ for $0\le s\le Kn$. By (II), $p_W(n)>mAn$. But $p_W(n)\le mP(n)\le mAn$ by Lemma 11.1(c). This contradiction shows $P(n)/n\to\infty$. $\blacksquare$

The two alternatives exclude each other: an eventually periodic orbit has a bounded number of parity factors of each length. The start $y$ is the first time after which the orbit stays at or above $2^n$; no minimum over the tail is needed, because the lower threshold in (II) is $2^{\eta n}$ with $n$ free.

### 11.3 Examples and the excluded moduli

**Example 11.3 ($b=2$).** $m=1$; $G_2$ has one vertex and two loops of slope $\frac12$ with translations $0$ and $\frac12$, and $T_2(x)=\lceil x/2\rceil$. Since $T_2(x)<x$ for $x\ge2$ and $T_2(1)=1$, every orbit reaches the fixed point $1$.

**Example 11.4 ($b=10$).** Here $m=5$ and $2^{-1}=3$ in $\mathbb Z/5$. The odd digits are $c(0,1)=5$, $c(1,1)=1$, $c(2,1)=7$, $c(3,1)=3$, $c(4,1)=9$, and the edges of $G_{10}$ are:

| source $r$ | $e(r,0)$: target, slope | $e(r,1)$: target, slope |
|---|---|---|
| $0$ | $0$, $\frac12$ | $3$, $\frac52$ |
| $1$ | $3$, $\frac12$ | $1$, $\frac12$ |
| $2$ | $1$, $\frac12$ | $0$, $\frac72$ |
| $3$ | $4$, $\frac12$ | $0$, $\frac32$ |
| $4$ | $2$, $\frac12$ | $1$, $\frac92$ |

The graph is strongly connected ($0\to3\to4\to2\to1\to3\to0$) and has six simple cycles: the loops at $0$ and $1$, and $0\to3\to0$, $1\to3\to4\to1$, $1\to3\to4\to2\to1$, $0\to3\to4\to2\to0$. The state $1$ is fixed and is the anchor of the loop $e(1,1)$, the fixed point of $z\mapsto\frac12z+\frac12$. The states $5,13,20,10$ form a cycle ($T_{10}(5)=13$, $T_{10}(13)=20$, $T_{10}(20)=10$, $T_{10}(10)=5$) following the closed walk $e(0,1)e(3,1)e(0,0)e(0,0)$ through the vertices $0,3,0,0,0$; its slope is $\frac52\cdot\frac32\cdot\frac12\cdot\frac12=\frac{15}{16}$, the composed map is $z\mapsto\frac{15}{16}z+\frac5{16}$, and its fixed point, the anchor, is $5$. The parity words of these two orbits are $1^\infty$ and $(1100)^\infty$. Theorem B says every other orbit of $T_{10}$ either enters a cycle or has $P(n)/n\to\infty$; it does not decide which orbits enter a cycle.

The table shows that the only edges with neither end in $\{0,1\}$ are $3\to4$ and $4\to2$, and that both edges from $2$ lead into $\{0,1\}$. So the walks avoiding the vertices $0$ (states divisible by $5$) and $1$ (states $\equiv1\pmod5$) are the subwalks of $3\to4\to2$, of length at most $2$, and every walk of length at least $3$, in particular every infinite walk, visits $0$ or $1$ among its first four vertices $y_0,\dots,y_3$. The premise on the length is needed: the walk $3\to4\to2$ of length $2$ avoids both vertices, and it is followed by the orbit segment $8\to4\to2$. For an orbit of $T_{10}$, whose walk is infinite (Lemma 11.1(c)), among any four consecutive states at least one is divisible by $5$ or $\equiv1\pmod5$. The vertices $0$ and $1$ are joined in both directions, by $0\to3\to4\to1$ and $1\to3\to0$, so $G_{10}$ has infinite walks that pass between $0$ and $1$ infinitely often. This is a statement about walks in the graph; whether some orbit of $T_{10}$ follows such a walk is not decided here. It is not settled by the round trip $0\to3\to4\to1\to3\to0$ either: its five edges compose to $z\mapsto\frac{135}{32}z+\frac{55}{32}$, with anchor $-\frac{55}{103}$, so an orbit that starts at $x$ and follows this round trip $j$ times in a row ends at $x_{5j}$ with $103x_{5j}+55=\bigl(\frac{135}{32}\bigr)^j(103x+55)$. As $103x_{5j}+55$ is an integer and $135$ is odd, $2^{5j}$ divides $103x+55$, so $j\le\frac15\log_2(103x+55)$: no orbit repeats this round trip forever. Theorem B applies to every orbit, in particular to any orbit that passes between the two regimes infinitely often, and makes no assumption about such behaviour: $G_{10}$ is one component, (II) holds for the whole graph, and the proof of Theorem B uses only walks in $G_{10}$.

**Remark 11.5 (why $b\equiv0\pmod4$ is excluded).** Let $4\mid b$ and let $x$ be odd with $c=x\bmod b$. Then $c\equiv x\pmod4$, so $cx+1\equiv x^2+1\equiv2\pmod4$ and $T_b(x)$ is odd. Hence odd states are followed only by odd states and every parity word is $0^j1^\infty$, with at most $n+1$ factors of length $n$, whether or not the orbit is eventually periodic. For such $b$ the second alternative of Theorem B never holds, and the dichotomy would assert that every orbit is eventually periodic, which is not claimed. The proof breaks at Lemma 11.1: for $4\mid b$, $x\bmod b$ is not determined by a residue modulo an odd number and the parity.

**Proposition 11.6 (digit words, every even $b$).** Let $b\ge2$ be even and let the $T_b$-orbit of $x_0$ not be eventually periodic. Then the number $P_b(n)$ of distinct words $c_t\cdots c_{t+n-1}$ ($t\ge0$) in the digit word $c_t=x_t\bmod b$ satisfies $P_b(n)/n\to\infty$.

*Proof.* Take the graph with one vertex and $b$ loops $e_0,\dots,e_{b-1}$, where $e_c$ has slope $\frac12$ and translation $0$ for even $c$, and slope $\frac c2$ and translation $\frac12$ for odd $c$. Every slope has $2$-adic valuation $-1$, so (I) holds as in Lemma 11.1(b). Since $b$ is even, $x_t$ and $c_t$ have the same parity, so $x_{t+1}=a_ex_t+b_e$ for $e=e_{c_t}$: the digit word is a walk with the states $x_t$. Also $T_b(x)\le\frac b2x$ as in Lemma 11.2. Repeat the proof of Theorem B with $A'=A$, $B=1+\log_2(b/2)$, $\eta=1$, using that the block $W=e_{c_y}\cdots e_{c_{y+Kn-1}}$ has $p_W(n)\le P_b(n)$. $\blacksquare$

For $b=2m\equiv2\pmod4$ the conclusions of Theorem B and Proposition 11.6 are equivalent: $P(n)\le P_b(n)$ because a digit determines its parity, and $P_b(n)\le mP(n)$ because by Lemma 11.1 the digits $c_t,\dots,c_{t+n-1}$ are determined by $x_t\bmod m$ and the parities $\epsilon_t,\dots,\epsilon_{t+n-1}$.

---

## 12. Finite checks

The external script (standard library only, deterministic seed, about 10 seconds, no data files) recomputes, in exact rational arithmetic wherever identities are concerned:

1. the order of choices of Section 10.2 as a dependency list ($C_1$ fixed before $N$ and $p$; $B_*$ charged before the box; $\varepsilon$ fixed before the scale limit); $|v_p(z)|\le\log_2H(z)$ for many rationals and primes; the independence of the forms at $p$ (Lemma 9.10) as exact rank computations for random Laurent data and random addition-compatible orders on $\mathbb Z^{\mathsf d}$, $\mathsf d\in\{1,2\}$, where the shifts are the full set $\Sigma=\{s\in\mathbb Z^{\mathsf d}:s+\mathcal A\subseteq\mathcal B\}$ of Section 9.7, including the shifts outside the box $\mathcal B$ (for the support $\{-2,-1\}$ and $\Theta=4$ the shift $5$ is one of them), with a control in which a non-leading exponent produces a singular system; and the exponent bookkeeping of Lemma 9.11;
2. the identity (6.5) and Lemma 6.2 on random closed walks in random graphs satisfying (I) with random translations, including the graph of Example 1.8 with weights $(2,3,0)$ and $(4,6,1)$; Lemma 1.4 and the inequality chain of Lemma 6.3(b); Lemmas 1.1, 4.1 and 6.1;
3. the weak Fine–Wilf lemma exhaustively for binary words of length at most $16$ and ternary words of length at most $10$; Lemma 3.3(b) on random instances; Lemmas 5.1–5.3 and 5.5 on Sturmian words, substitution fixed points and concatenations of powers, with $A=p_w(n)/n$, including the distinctness of the nodes within each unmarked interval in Lemma 5.3(b) and the control $w=baba$, $k=1$;
4. condition (I) for the examples of Section 1.4, for $G_b$ ($b=6,10,14,18,22$) and for 300 random graphs, by solving both exact linear programs of Remark 1.6 and verifying the certificate obtained (edge inequalities and every simple cycle, or a circulation decomposed into simple cycles with integer product), compared with brute force over multisets of at most four simple cycles. The brute force runs on every component with at most $30$ simple cycles, which includes every component met here (the component of $G_{22}$ has $19$ simple cycles); the number of components it covers and the number skipped (zero) are printed. It checks two implications: a multiset of at most four simple cycles with integer product found by the brute force implies that the weight program is infeasible, and when the circulation program is feasible and its certificate decomposes into at most four simple cycles, the brute force finds a multiset. It is not a proof that a multiset exists whenever the weight program is infeasible; that is the exact circulation certificate. The number of components in which the brute force found a multiset is printed as a statistic and is not counted among the checks;
5. the construction of Proposition 2.1 for graphs failing (I), for $2\le K\le6$ and many $n\ge K$: integer states, minimum state at least $2^n$, $x_0\le2^{Bn}$, and $p_W(n)\le An$ with $A$ independent of $K$;
6. Lemmas 11.1 and 11.2 for $b=6,10,14,18,22$ on many integers and orbits, $P(n)\le p_W(n)\le mP(n)$ and $P(n)\le P_b(n)\le mP(n)$ on orbit segments, Remark 11.5 for $4\mid b$, and Examples 11.3 and 11.4, including bounded $P(n)$ on the two $T_{10}$ cycles, that every walk of length $3$ in $G_{10}$ (hence every longer one) visits $0$ or $1$, that the length-$2$ walk $3\to4\to2$ avoids both and is followed by $8\to4\to2$, the round-trip identity $32(103x'+55)=135(103x+55)$ and the bound on its repetitions for every start $x<10^5$. As an illustration only, not a check, it prints which cycle the $T_{10}$ orbits of $x_0=1,\dots,2000$ enter.

These checks test finite identities and bounds used in the proof; they do not replace any part of the argument.

---

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006, Chapter 7.
* Yu. F. Bilu, *The many faces of the Subspace Theorem (after Adamczewski, Bugeaud, Corvaja, Zannier…)*, Séminaire Bourbaki, Exposé 967, Astérisque 317 (2008), 1–38.
* J.-H. Evertse, *On sums of $S$-units and linear recurrences*, Compositio Math. 53 (1984), 225–244.
* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Ann. of Math. 155 (2002), 807–836.
* N. J. Fine and H. S. Wilf, *Uniqueness theorems for periodic functions*, Proc. Amer. Math. Soc. 16 (1965), 109–114.
* P. Gordan, *Ueber die Auflösung linearer Gleichungen mit reellen Coefficienten*, Math. Ann. 6 (1873), 23–28.
* A. J. van der Poorten and H. P. Schlickewei, *The growth conditions for recurrence sequences*, Macquarie University Mathematics Report 82-0041, 1982.
* H. P. Schlickewei, *The $\mathfrak p$-adic Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. 29 (1977), 267–270.
* W. M. Schmidt, *Norm form equations*, Ann. of Math. 96 (1972), 526–551.
