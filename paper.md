# A nondense orbit of ×2 and ×3 on the two-torus

*Rusty · Research note for independent review · AI-assisted draft*

**Abstract.** We construct a point $(x,y)$ on the two-torus such that $1,x,y$ are rationally independent and the orbit $\{2^a3^b(x,y):a,b\ge0\}$ avoids an open square. The orbit projects densely onto each coordinate circle, yet its closure is not a finite union of translated subtori. This answers a question of H. Yu in the negative and gives a two-dimensional counterexample to his conjecture on orbit closures. Under translation by $(x+1/5,y+1/5)$, an open axis-parallel square meets its image at some time $2^a3^b$ if and only if its side length exceeds $1/10$.

## 1. A planar obstruction

Furstenberg’s theorem [F, Theorem IV.1] states that for every irrational $x$, the multiples $2^a3^b x$ are dense modulo one. On the two-torus, Yu [Y, Theorem 1.7] proved that the orbit of every totally irrational point is dense under simultaneous multiplication of both coordinates by $2$, $3$ and $5$. He asked whether $2$ and $3$ alone suffice [Y, Remark 1.10]. We show that they do not. The [Lean formalization](https://github.com/vibdev/torus-23) includes the question and its negation. Independent review and priority checks remain open.

Write $\mathbb T=\mathbb R/\mathbb Z$, let $\|t\|$ be the distance from $t$ to the nearest integer, and set
$$
\Gamma=\{2^a3^b:a,b\in\mathbb Z_{\ge0}\},\qquad
d(x)=\max(\|x_1\|,\|x_2\|)\quad(x\in\mathbb T^2).
$$
Let $\Gamma x=\{hx:h\in\Gamma\}$, with multiplication in both coordinates. A point $x$ is *totally irrational* if $1,x_1,x_2$ are linearly independent over $\mathbb Q$ for any lift.

**Theorem 1.** There exists a totally irrational $\theta\in\mathbb T^2$ such that
$$
\min\bigl(\|h\theta_1\|,\|h\theta_2\|,\|h(\theta_1+\theta_2)\|\bigr)
\le \frac16\qquad(h\in\Gamma). \tag{1}
$$
Its orbit misses $(1/4,5/12)^2$ and its closure is not a finite union of translated subtori.

For a point in this square, the sum of the coordinates lies in $(1/2,5/6)$. Thus all three distances in (1) exceed $1/6$. By continuity, (1) persists on the orbit closure.

**Proof idea.** The orbit stays in the union of three closed strips. Which strip contains a given multiple depends on the multiplier. We approximate the point by rational vectors whose denominators have no prime factors other than $2$ and $3$. At the first stage when both prime powers in the denominator exceed those in the multiplier, two congruences single out a vertex of a triangle. That vertex determines the strip. Cycling through the vertices prevents any fixed rational relation from persisting.

**Proposition 2.** For the point $\theta$ constructed in §3, let $\alpha=\theta+(1/5,1/5)$. Then $\alpha$ is totally irrational and
$$
\begin{aligned}
 d(h\alpha)&>1/10 &&(h\in\Gamma),\\
 2^{a_j}3^{b_j}\alpha&\longrightarrow(1/10,1/10)
 &&\text{for some }a_j,b_j\longrightarrow\infty.
\end{aligned} \tag{2}
$$
Consequently, for $T(x)=x+\alpha$ and any open axis-parallel square $Q$ of side $0<L\le1$,
$$
Q\cap T^hQ\ne\varnothing\ \text{for some }h\in\Gamma
\quad\Longleftrightarrow\quad L>1/10.
$$
Indeed, $Q-Q$ is the image of $(-L,L)^2$ modulo one, so a return at $h$ is equivalent to $d(h\alpha)<L$. This argument also covers squares that cross $0$ in either coordinate and the case $L=1$.

## 2. Orbit closures and prior work

**Structure of the orbit closure.** Each coordinate projection of the closure is the whole circle by Furstenberg’s theorem. Thus we obtain a proper topological self-joining, meaning a closed forward-invariant set projecting onto both factors. Yu [Y, Conjecture 1.4] proposed that every orbit closure for these two multipliers is a finite union of translated subtori.

If the closure were a finite union of translates, all would be proper. Each lies in a level set $w\cdot z=c\bmod1$ for some nonzero $w\in\mathbb Z^2$. For a singleton, any nonzero $w$ suffices. For a circle subgroup, compose its parametrization $\mathbb T\to\mathbb T^2$ with the quotient map $\mathbb R\to\mathbb T$ and lift the composite to a map $f:\mathbb R\to\mathbb R^2$ fixing zero. The continuous function $f(s+t)-f(s)-f(t)$ takes values in $\mathbb Z^2$ and vanishes at the origin, so $f$ is additive and hence linear. Since $f(1)=(m,n)\in\mathbb Z^2$, we may take $w=(n,-m)$. Irrationality makes the orbit points distinct, so infinitely many would lie in a single translate. Subtracting two such orbit points with multipliers $h\ne h'$ gives
$$
(h-h')w\cdot\theta\in\mathbb Z,
$$
contrary to total irrationality. This argument allows arbitrary translation vectors.

The same argument applies if we restrict both exponents to positive integers. Appending zero coordinates gives counterexamples in every higher dimension, since projection takes translated subtori to translated subtori. The resulting points are no longer totally irrational.

**The question.** Yu wrote “We do not think that all three actions are necessary” [Y, Remark 1.10]. Lindenstrauss [L, Question 1, p. 1127] attributes to Furstenberg a planar density question for relatively prime multipliers, listed as open in 2016. The printed hypothesis asks that $1,x,y$ be “multiplicatively independent over $\mathbb Q$”. Under the usual definition the entry $1$ alone prevents this. If the intended hypothesis is linear independence, Theorem 1 gives a counterexample with multipliers $2$ and $3$. We have not identified an original formulation by Furstenberg.

**Earlier constructions.** Maucourant [M, Theorem 2 and Lemmas 4.1–4.2] constructs a totally irrational example in four dimensions for two generators. The minimum of the four coordinate distances to zero tends to zero as the exponent sum grows. This already gives counterexamples to the finite-union conjecture in dimensions at least four by the same subtraction and projection argument, since each proper subtorus has a nonzero integral annihilator.

Abramoff, Berend and Kolesnik [ABK, pp. 181–182] recall Yu’s two-generator question. Their Theorem 3.15 realizes the union of the coordinate circles as the accumulation set for a finitely generated non-lacunary semigroup whose generators share a nontrivial divisor. The pair $2,3$ does not satisfy this last hypothesis.

**Returns of squares.** Frantzikinakis, Host and Kra [FHK, §3.2] shift Maucourant’s example by $1/5$ in each coordinate to obtain the lower bound $1/10$ for all but finitely many exponent pairs. Multiplying their shifted point by $6^k$ adds $k$ to both exponents and eliminates all exceptions for sufficiently large $k$. Proposition 2 computes the exact infimum for a planar example.

For every $n\ge1$ and $w\in\mathbb Z^2\setminus\{0\}$ the Fourier mode $w$ has eigenvalue $\exp(2\pi i n w\cdot\alpha)\ne1$ under $T^n$. Thus only constants are invariant in $L^2$ with respect to Haar measure, so the translation $T$ is totally ergodic. Dimension two is the smallest in which positive-measure recurrence along $\Gamma$ can fail for a totally ergodic torus translation. On the circle the angle must be irrational, so [F, Theorem IV.1] gives displacements arbitrarily close to zero. Every set of positive measure then returns by continuity of translations in measure.

**The three directions.** Lindenstrauss and Wang [LW, Theorem 1.5(2) and §6] use the three directions $x=0$, $y=0$, $x+y=0$ for a rank-two Cartan action by automorphisms. They split a lattice vector into three components so that $x,y,x+y$ lie along different common eigenspaces modulo the lattice. Along any sequence escaping to infinity, one can pass to a subsequence on which one of these three expressions contracts to zero. In our setting, multiplication by $2$ or $3$ expands every real direction and is noninvertible on the torus. To obtain a uniform strip bound, we prescribe the numerator of a rational approximation separately modulo the two prime powers in its denominator. Two edges of a triangle encode these congruences. Their common vertex determines which quantity in (1) is small.

## 3. A sequence of rational points

Let $\mathcal V=\{0,e_1,e_2\}$, where $e_1,e_2$ are the standard basis vectors. We recursively construct a permutation $(U_i,V_{2,i},V_{3,i})$ of $\mathcal V$ and a rational approximant $A_i/S_i$ with $A_i\in\mathbb Z^2$ and $S_i\in\Gamma$, starting with
$$
(U_0,V_{2,0},V_{3,0})=(0,e_1,e_2),\qquad
A_0=0,\quad S_0=1,\quad B_0=0.
$$
Let $p_i=2$ for odd $i$ and $p_i=3$ for even $i$. At stage $i$ put $p=p_i$, $s=p_{i+1}$, $N=v_p(S_i)$ and $M=v_s(S_i)$, where $v_q$ denotes the $q$-adic valuation. Choose the least even $R\ge i+3$ satisfying
$$
s^R(1-B_i)\equiv1\pmod{p^N},\qquad B_{i+1}=s^R. \tag{3}
$$
Exchange $U_i$ and $V_{s,i}$, keeping $V_{p,i}$ fixed, and set
$$
S_{i+1}=B_{i+1}S_i,\qquad
A_{i+1}=B_{i+1}A_i+U_{i+1}-U_i. \tag{4}
$$

**Existence of the exponents.** At $i=0$ the modulus is one, so $R=4$ and $S_1=16$. For $i\ge1$, $B_i$ is a power of $p$ with even exponent at least four, hence $N\ge4$. For $n\ge1$,
$$
v_3(4^n-1)=1+v_3(n),\qquad v_2(9^n-1)=3+v_2(n).
$$
Indeed, when $3\mid z$, cubing $1+z$ increases the $3$-adic valuation of the difference from $1$ by one, since $3+3z+z^2$ has $3$-adic valuation $1$. Similarly, when $4\mid z$, squaring increases the $2$-adic valuation by one, since $2+z$ has $2$-adic valuation $1$. Raising to an exponent coprime to the prime in question preserves the valuation by the geometric sum formula.

For $i\ge1$, put $c=v_p(s^2-1)$, so $c=1$ for $p=3$ and $c=3$ for $p=2$. The order of $s^2$ modulo $p^N$ is $p^{N-c}$. Its powers are all congruent to $1$ modulo $p^c$ and exhaust the $p^{N-c}$ such residues, including $(1-B_i)^{-1}$. Setting $R=2n$ and adding multiples of this order to $n$ yields arbitrarily large choices in (3).

**The two congruences.** We maintain
$$
\begin{aligned}
 A_i&\equiv(1-B_i)(U_i-V_{p,i})&&\pmod{p^N},\\
 A_i&\equiv U_i-V_{s,i}&&\pmod{s^M}.
\end{aligned} \tag{5}
$$
Both hold initially modulo one. Write $D_q=U_i-V_{q,i}$, with $D'_q$ the corresponding new edge, and $B=B_{i+1}$. The exchange gives $D'_p=D_p-D_s$ and $D'_s=-D_s$. Thus
$$
\begin{aligned}
 A_{i+1}=BA_i-D_s&\equiv B(1-B_i)D_p-D_s\equiv D'_p &&\pmod{p^N},\\
 BA_i-D_s&\equiv(B-1)D_s=(1-B)D'_s &&\pmod{s^{M+R}}.
\end{aligned}
$$
The first line uses (3). The second uses $s^M\mid A_i-D_s$ before multiplying by $s^R$. This proves (5) with the primes interchanged.

The first two nonzero approximants are $A_1/S_1=(1,0)/16$ and $A_2/S_2=(80,1)/1296$. The exponents grow rapidly, as the calculation in the appendix illustrates. Only their lower bounds enter the proof.

**The limit.** From (4) we obtain the real lift
$$
\theta=\lim_i A_i/S_i
=\sum_{i\ge0}\frac{U_{i+1}-U_i}{S_{i+1}}. \tag{6}
$$
Since $B_{i+1}\ge4$, the series converges absolutely. For $w\in\mathbb Z^2$ the geometric series gives
$$
\left|w\cdot(\theta-A_i/S_i)\right|
\le\frac{4(|w_1|+|w_2|)}{3S_{i+1}}. \tag{6a}
$$
If $w\cdot\theta=m/q$ with $q>0$, the integer $mS_i-qw\cdot A_i$ tends to zero by (6a) and $B_{i+1}\to\infty$. Thus $w\cdot A_i/S_i=m/q$ for all large $i$. Subtracting consecutive identities forces $w\cdot(U_{i+1}-U_i)=0$ for all large $i$. Starting at any even index, two exchanges take $(u,v_2,v_3)$ to $(v_3,u,v_2)$. Hence the triples repeat after six steps and $U_i$ cycles through $0,e_1,e_2$. The recurring edges $e_1,e_2-e_1$ force $w=0$. This proves that $\theta$ is totally irrational, a property preserved under rational shifts.

## 4. The three strips

**The three tests.** Associate to each vertex its affine barycentric coordinate on the triangle. Its linear part measures the change in that coordinate along an edge. Explicitly, set $\ell_0(x)=-x_1-x_2$ and $\ell_{e_j}(x)=x_j$. On vertex differences,
$$
\ell_v(u-u')=\mathbf1_{v=u}-\mathbf1_{v=u'}\qquad(u,u',v\in\mathcal V).
$$

**The first index.** Fix $h=2^a3^b$ and take the *first* $i$ with $v_2(S_i)>a$ and $v_3(S_i)>b$. Both valuations tend to infinity, and $i\ge2$ since $v_3(S_0)=v_3(S_1)=0$. Put
$$
D=S_i/h=2^r3^t,\quad r,t\ge1,\qquad
(U,V_2,V_3)=(U_i,V_{2,i},V_{3,i}).
$$
Only the $p_i$-adic valuation increased from $S_{i-1}$ to $S_i$. The other valuation therefore already exceeded that of $h$ at index $i-1$, so minimality of $i$ gives $v_{p_i}(S_{i-1})\le v_{p_i}(h)$. Thus $1\le v_{p_i}(D)\le v_{p_i}(B_i)$, and the factor $1-B_i$ reduces to $1$ modulo $p_i^{v_{p_i}(D)}$. From (5),
$$
A_i\equiv U-V_2\pmod{2^r},\qquad
A_i\equiv U-V_3\pmod{3^t}. \tag{7}
$$
In particular $\ell_U(A_i)\equiv1\pmod D$. Each $\ell_{V_p}(A_i)$ is $-1$ modulo the $p$-part of $D$ and zero modulo the other part. Thus $\ell_{V_p}(A_i/D)$ has reduced denominator $p^{v_p(D)}$.

**The sign of the tail.** Write $h\theta=A_i/D+\varepsilon$ in the real lift. For each *fixed* $v$, (6) gives
$$
\ell_v(\varepsilon)=\sum_{j\ge i}\frac{h}{S_{j+1}}
\bigl(\mathbf1_{v=U_{j+1}}-\mathbf1_{v=U_j}\bigr).
$$
The nonzero terms alternate in sign. For $v=U$ the first such term occurs at $j=i$ and is negative. For each of the other two vertices, the first nonzero term occurs at $j=i$ or $i+1$. It is positive and has magnitude at most $h/S_{i+1}$. The alternating series bound yields
$$
\begin{aligned}
-\delta\le\ell_U(\varepsilon)&\le0,\qquad
0\le\ell_{V_p}(\varepsilon)\le\delta\quad(p=2,3),\\
\delta&=\frac{h}{S_{i+1}}=\frac1{DB_{i+1}}\le\frac1{4D}.
\end{aligned} \tag{8}
$$
It follows that the fractional part of $\ell_U(h\theta)$ lies in $[1/D-\delta,1/D]\subset[3/(4D),1/D]\subset(0,1)$. Since $D\ge6$, this establishes (1) and completes the proof of Theorem 1.

**Example.** Take $h=216=2^3 3^3$. The first index is $i=2$, since $S_1=16$ and $S_2=2^4 3^4$. Here $D=6$, $U=e_2$ and $A_2=(80,1)$. The fractional parts of the coordinates of $A_2/6$ are $(1/3,1/6)$. The second coordinate lies on the boundary of its strip, and the sign in (8) moves it inward. A bound on the magnitude of the error alone would not suffice to prove (1).

**An accumulation point off the three circles.** For $i\equiv4\pmod6$, the triple is $(e_1,e_2,0)$. Set $h=S_i/6$. Then $v_q(h)=v_q(S_i)-1$ for $q=2,3$ and $v_{p_i}(S_{i-1})\le v_{p_i}(h)$, so $i$ is the first index for $h$. Hence $D=6$ and (7) gives $A_i\equiv(1,3)\pmod6$. As $i\to\infty$, the error bound $1/(6B_{i+1})$ in (8) tends to zero, so $h\theta\to(1/6,1/2)$ along this sequence of distinct multipliers. Neither coordinate nor their sum vanishes modulo one. In particular the three strips in (1) cannot simply be replaced by their central circles when describing accumulation points.

## 5. Computing the return threshold

**Excluding smaller displacements.** If $d(h\alpha)<1/10$, the fractional parts of $h\theta$ must both belong to the *same* interval
$$
I_k=\left(\frac{2k-1}{10},\frac{2k+1}{10}\right),\qquad
k\in\{1,2,3,4\},\quad k\equiv-h\pmod5,
$$
since $5\nmid h$ and undoing the shift subtracts $h/5$ from both coordinates. Let $i$ be the first index associated with $h$ as in §4.

**If $U=e_j$**, coordinate $j$ lies in $[3/(4D),1/D]$ modulo one. For $D\ge12$ this is below every $I_k$. The remaining possibility is $D=6$, in which case only $I_1$ intersects this interval. By (7), the other coordinate of $A_i/6$ is $1/2$ or $1/3$ modulo one, since its numerator is $3$ or $2$ modulo $6$. By (8), the tail increases this coordinate by at most $1/24$, so it remains outside $I_1$.

**If $U=0$**, let $x$ and $y$ be the fractional parts of $\ell_{V_2}(A_i/D)$ and $\ell_{V_3}(A_i/D)$ respectively. These are the two coordinates in some order, with reduced denominators $2^r$ and $3^t$. Their sum is $-1/D$ modulo one by (7), and
$$
0<x+y\le2-2^{-r}-3^{-t}<2-1/D.
$$
Hence $x+y=1-1/D$. If $x<1/2$ then $x\le1/2-2^{-r}$, forcing $y\ge1/2+2^{-r}-1/D>1/2$. So $\max(x,y)\ge1/2$. By (8), both errors are nonnegative and their *sum* is $-\ell_0(\varepsilon)\le1/(4D)$. The perturbed sum therefore remains below one, so neither coordinate wraps around modulo one and the smaller coordinate stays below $1/2$. No $I_k$ contains both coordinates, since each interval lies strictly on one side of $1/2$.

This proves $d(h\alpha)\ge1/10$. Equality would make a coordinate of $h\alpha$ rational, contradicting total irrationality.

**Approach at prescribed indices.** We now fix $i\equiv4\pmod6$ before choosing the multiplier. Since $i$ is even and at least $4$, we have $s=p_{i+1}=2$ and $v_2(S_i)\ge v_2(S_1)=4$. The triple is $(e_1,e_2,0)$, so the second line of (5) gives $A_i\equiv e_1-e_2\pmod2$. Thus both entries of $A_i$ are odd.

Choose $m_i\in\{0,1,2,3\}$ with $3^{m_i}S_i\equiv1\pmod5$. This is possible because the powers of $3$ exhaust the four nonzero residues modulo $5$. Set
$$
h_i=3^{m_i}S_i/2\in\Gamma,\qquad
v_2(h_i)=v_2(S_i)-1,\quad v_3(h_i)=v_3(S_i)+m_i.
$$
As $i\to\infty$, both exponents tend to infinity. Since $v_3(h_i)\ge v_3(S_i)$, this prescribed $i$ does not satisfy the first-index condition of §4, so we apply the unrestricted bound (6a) instead.

We have $2h_i\equiv1\pmod5$, so $h_i\equiv3\pmod5$. Also
$$
h_i A_i/S_i=3^{m_i}A_i/2\equiv(1/2,1/2)\pmod{\mathbb Z^2}.
$$
Applying (6a) to each standard basis vector gives an error of at most
$$
\frac{4h_i}{3S_{i+1}}
=\frac{2\cdot3^{m_i}}{3B_{i+1}}
\le\frac{18}{B_{i+1}}\longrightarrow0.
$$
Thus $h_i\theta\to(1/2,1/2)$ on the torus. Since $h_i(1/5,1/5)\equiv(3/5,3/5)\pmod{\mathbb Z^2}$, we obtain $h_i\alpha\to(1/10,1/10)$, proving Proposition 2. $\square$

## Appendix. The vertex cycle and the first four exponents

For $j\ge1$ write $R_j$ for the exponent in $B_j=p_j^{R_j}$. At the first step the modulus is one, so $R_1=4$. At the second step $1-B_1=-15\equiv1\pmod{16}$ and $3^4\equiv1\pmod{16}$, giving $R_2=4$. The table below records one full cycle of vertex triples, starting before the first exchange.

| $i\bmod 6$ | $U_i$ | $V_{2,i}$ | $V_{3,i}$ | Test at a first index |
|:---:|:---:|:---:|:---:|:---:|
| 0 | $0$ | $e_1$ | $e_2$ | $-x_1-x_2$ |
| 1 | $e_1$ | $0$ | $e_2$ | $x_1$ |
| 2 | $e_2$ | $0$ | $e_1$ | $x_2$ |
| 3 | $0$ | $e_2$ | $e_1$ | $-x_1-x_2$ |
| 4 | $e_1$ | $e_2$ | $0$ | $x_1$ |
| 5 | $e_2$ | $e_1$ | $0$ | $x_2$ |

At the third step, $B_2=81$ and (3) reduces to $4^{R_3/2}\equiv1\pmod{81}$. The order of $4$ modulo $81$ is $27$, so $R_3=54$. The next step gives $R_4=5\cdot2^{52}$. Here $B_3=2^{54}$ and $v_2(S_3)=58$, so (3) requires $3^R\equiv1+2^{54}\pmod{2^{58}}$. The valuation formula forces $R=2^{52}q$ with $q$ odd. Since $9^4=1+205\cdot2^5$ and $205\equiv13\pmod{16}$, successive squaring gives
$$
9^{2^k}\equiv1+13\cdot2^{k+3}\pmod{2^{k+7}}\qquad(k\ge2).
$$
Indeed, the quadratic term upon squaring is divisible by $2^{2k+6}$, hence by $2^{k+8}$. At $k=51$, this reduces the condition to $13q\equiv1\pmod{16}$, whose least positive solution is $5$. None of these large denominators need be evaluated explicitly in the proof.

## References

- <a id="ref-abk"></a>**[ABK]** M. Abramoff, D. Berend and G. Kolesnik, [Density modulo 1 and Hardy fields](https://doi.org/10.1007/s11856-024-2696-8), *Israel J. Math.* **267** (2025), 171–203.
- <a id="ref-fhk"></a>**[FHK]** N. Frantzikinakis, B. Host and B. Kra, [Bohr recurrence and density of non-lacunary semigroups of $\mathbb N$](https://doi.org/10.1090/proc/17006), *Proc. Amer. Math. Soc.* **153** (2025), 181–192.
- <a id="ref-f"></a>**[F]** H. Furstenberg, [Disjointness in ergodic theory, minimal sets, and a problem in Diophantine approximation](https://doi.org/10.1007/BF01692494), *Math. Systems Theory* **1** (1967), 1–49.
- <a id="ref-l"></a>**[L]** E. Lindenstrauss, Around Furstenberg’s $\times2\,\times3$ theorem, in [Diophantische Approximationen](https://doi.org/10.4171/OWR/2016/21), *Oberwolfach Rep.* **13** (2016), Report 21, 1127–1128.
- <a id="ref-lw"></a>**[LW]** E. Lindenstrauss and Z. Wang, [Topological self-joinings of Cartan actions by toral automorphisms](https://doi.org/10.1215/00127094-1593290), *Duke Math. J.* **161** (2012), 1305–1350.
- <a id="ref-m"></a>**[M]** F. Maucourant, [A nonhomogeneous orbit closure of a diagonal subgroup](https://doi.org/10.4007/annals.2010.171.557), *Ann. of Math.* (2) **171** (2010), 557–570.
- <a id="ref-y"></a>**[Y]** H. Yu, [Times two, three, five orbits on $\mathbb T^2$](https://doi.org/10.1016/j.aim.2022.108289), *Adv. Math.* **399** (2022), 108289.
