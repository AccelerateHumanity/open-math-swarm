# Question 3.6 of "Collaboration of Random Walks on Graphs": the answer is no

**Source.** P. S. Dey, D. Kim, G. Terlov, *Collaboration of Random Walks on Graphs*, arXiv:2302.14241, Question 3.6.

**Setting (their Assumption I).** X_1,...,X_k are independent copies of a time-homogeneous, reversible, irreducible,
aperiodic Markov chain on a finite set V, equivalently the random walk on a finite connected network with
conductances c. Here pi is the stationary law, R_i(t)={X_i(s): s<=t}, and R(t) is the range of one chain.

**Question 3.6.** Let t_1,...,t_k in N and t=t_1+...+t_k. Is it true that for any y>0
P_{pi^k}(|R_1(t_1) u ... u R_k(t_k)| >= y) >= P_pi(|R(t)| >= y)?

**Verdict.** No. The paper's Theorem 1.1, the same comparison for expectations, is not affected. Results below:

* **Explicit counterexample**, checked in Lean: 4 states, 1/2-lazy, k=2, t_1=t_2=2, y=4. It satisfies hypotheses (ii)
  and (iii) of Theorem 1.1 simultaneously.
* **Theorem 1** (discrete time). Fix k and lifespans t_i in {0,1,2,...}. The inequality holds for *all* chains and all y
  if and only if at most one t_i is nonzero, or exactly two are nonzero and both equal 1.
* **Theorem 2.** Simple unweighted graphs without loops also fail, for every k>=2 and all t_i>=5.
* **Theorem 3.** In continuous time (rate 1) the inequality fails for some chain whenever at least two t_i are positive.

Only the explicit counterexample is formalised in Lean. Theorems 1-3 are proved by hand below, with numerical checks.

**Mechanism.** Put almost all the mass on one sticky state h. One walk that covers V must be in the light part once, an
event of order 1/W. Several short walks must be there several times, an event of order 1/W^2.

## 1. Explicit counterexample (Lean: `solution.lean`)

Take the 4-cycle 0,1,2,3 with conductances c(01)=c(12)=1, c(23)=c(30)=7 and a loop of weight 2034 at 3. Take the
1/2-lazy walk. Then pi=(8,2,8,2048)/2066 and 4096 P has rows

    (2048, 256, 0, 1792), (1024, 2048, 1024, 0), (0, 256, 2048, 1792), (7, 0, 7, 4082).

For k=2, t_1=t_2=2, y=4 (exact sums over all trajectories):

    P(|R_1(2) u R_2(2)| >= 4) = 72879181/279730978816 = 0.00026053...
    P(|R(4)| >= 4)            = 41151593/138646913024 = 0.00029680...

Two smaller-looking non-lazy examples, where a loop is added at one vertex of a unit cycle:
4-cycle, loop 100, t=(1,1,1), y=4: 13/2187 < 13/1377; 5-cycle, loop 50, t=(2,2), y=5: 1/180 < 11/1248.

A common estimate, used throughout: by stationarity and a union bound, a walk of s steps started from pi meets a set L
with probability at most (s+1) pi(L).

## 2. Theorem 1

### 2a. Failure when at least two t_i are nonzero and t>=3

Let V={v_1,...,v_t,h}, with conductance 1 on v_j v_{j+1}, 3 on v_1h and v_th, and a loop W at h. The total is
T=W+2t+10, and the light set L={v_1,...,v_t} has pi(L)=(2t+4)/T. Take y=t+1=|V|.

*One walk.* The trajectory v_1,v_2,...,v_t,h has probability (4/T)(1/4)(1/2)^{t-2}(3/4)=(3/4)2^{-(t-2)}/T. By the symmetry
of the graph and by reversibility, so do v_t,...,v_1,h and the reversals of both. These four are distinct and cover V, so
P(|R(t)|>=t+1) >= 3*2^{-(t-2)}/T.

*k walks.* Suppose the union is V. At least one walk meets L.

- If two or more meet L: the probability is at most C(k,2)((t+1)(2t+4)/T)^2.
- If exactly one, walk i, meets L: the others stay at h, so walk i must visit all t vertices of L, and t_i>=t-1. Since
  another t_j is at least 1, t_i=t-1. As t-1>=2 and the remaining lifespans sum to 1, this i is unique. A walk with t-1
  steps has t positions, so it must be v_1,...,v_t or its reversal, each of probability (4/T)(1/4)(1/2)^{t-2}. The
  total is at most 2*2^{-(t-2)}/T.

So P(union>=t+1) <= 2*2^{-(t-2)}/T + O(1/T^2) < 3*2^{-(t-2)}/T for large W. (It suffices that
T > 2^{t-2} C(k,2) ((t+1)(2t+4))^2.)  QED

*Lazy version.* If max t_i <= t-2, the case "exactly one" is impossible, also for the 1/2-lazy walk on this graph,
and the single walk still has probability >= 3*2^{-(t-2)}2^{-t}/T. So the inequality fails for lazy chains
for all such lifespans. For lazy chains with lifespans (s,1) we have no general statement; exact computation shows failure
for (3,1) and (4,1).

### 2b. The inequality holds in the remaining cases

If at most one t_i is nonzero, the union contains the range of a walk with law R(t). If exactly two are nonzero and equal 1,
the other walks only enlarge the union, so it is enough to treat k=2, t_1=t_2=1. The cases y<=1 and y>3 are trivial.

Let m(x,y)=pi(x)P(x,y), which is symmetric with sum 1. Write p_x=pi(x), l_x=m(x,x), o_x=p_x-l_x, O=sum o_x.

*y in (1,2].* The complements have probability sum l_x^2 (two walks) and sum l_x^2/p_x (one walk), and p_x<=1.

*y in (2,3].* Let S_1=P(|R(2)|<=2) and S_2=P(|R_1(1) u R_2(1)|<=2). Conditioning on the middle state X(1)=x, X(0) and X(2)
are independent with law m(x,.)/p_x, so

    S_1 = sum_x (2 l_x - l_x^2/p_x) + sum_{x!=y} m(x,y)^2/p_x.

For two walks: both stay put; or one stays at an endpoint of the pair used by the other; or both use the same pair. So

    S_2 = (sum l_x)^2 + 4 sum_x l_x o_x + 2 sum_{x!=y} m(x,y)^2.

Using l=p-o and sum_{y!=x} l_y = 1-p_x-(O-o_x), one gets the exact identity

    D := S_1-S_2 = sum_x l_x o_x (1/p_x - 3) + sum_x l_x (O-o_x) + sum_{x!=y} m(x,y)^2 (1/p_x - 2).      (*)

We show D>=0. By symmetry of m, o_x=sum_{y!=x}m(y,x) <= O-o_x. If all p_x<=1/2, then
D >= sum l_x o_x(1/p_x-2) + sum m(x,y)^2(1/p_x-2) >= 0.

Otherwise exactly one state h has a:=p_h>1/2. Put b=1-a<1/2 and o=o_h. For y!=h put p=p_y (so p<=b<1/2), m_y=m(h,y), and
r_y=o_y-m_y>=0. Let R=sum r_y. Then sum m_y=o, O=2o+R, m_y+r_y<=p_y, and o<=b.

- The h-terms of the first two sums give (a-o)(o/a-2o+R) = o-2ao-(1/a-2)o^2 + (a-o)R.
- For y!=h, O-o_y>=o_y, so the first two sums give at least l_y o_y(1/p-2) = o_y(1-o_y/p)(1-2p)
  = m_y(1-m_y/p)(1-2p) + r_y(1-2p)(1-(2m_y+r_y)/p).
- The third sum gives m_y^2(1/a+1/p-4) for each y!=h, plus terms with both states different from h, which are >=0.

The terms without r add up, since m(1-m/p)(1-2p)+m^2(1/a+1/p-4)=m-2pm+(1/a-2)m^2, to

    2ob - 2 sum p_y m_y + (2-1/a)(o^2 - sum m_y^2) >= 2 sum_y m_y (b-p_y),

because a>1/2 and sum m_y^2<=o^2. For the terms with r: 2m_y+r_y<=p_y+m_y gives 1-(2m_y+r_y)/p_y>=-m_y/p_y. Also r_y<=p_y gives
2m_y(b-p_y) >= 2(r_y m_y/p_y)(b-p_y). Hence

    D >= sum_y r_y [ (a-o) - (m_y/p_y)( (1-2p_y) - 2(b-p_y) ) ] = sum_y r_y [ (a-o) - (m_y/p_y)(2a-1) ] >= 0,

since 1-2b=2a-1, a-o>=a-b=2a-1 and m_y<=p_y.  QED

`check11.py` verifies (*) and D>=0 exactly on 1500 random networks.

## 3. Theorem 2 (simple graphs, no weights, no loops)

Let k>=2 and all t_i>=5. Take a hub h with m leaves, a path v_1 v_2 ... v_t h, and a vertex w adjacent to v_1 and v_2. This graph
is simple and connected, and the triangle w v_1 v_2 makes the walk aperiodic. The degree sum is 2(m+t+2), and the light set
L={v_1,...,v_t,w} has degree sum 2t+3. Take y=t+1.

*One walk.* The trajectory v_1,...,v_t,h gives probability at least (1/(m+t+2))(1/2)(1/3)2^{-(t-2)}, of order 1/m.

*k walks.* Two or more meet L with probability at most C(k,2)((t+1)(2t+3)/(2(m+t+2)))^2=O(1/m^2). A walk that avoids L alternates between
h and leaves, so it sees at most floor(t_i/2)+1 leaves. If only walk j meets L, the union has size at most

    (t_j+1) + 1 + sum_{i!=j}(floor(t_i/2)+1) = t+2 - sum_{i!=j}(ceil(t_i/2)-1) <= t,

as ceil(t_i/2)>=3. If no walk meets L, the size is at most 1+sum_i(floor(t_i/2)+1) = t+1-sum_i(ceil(t_i/2)-1) < t+1. So the
k-walk probability is O(1/m^2), and the inequality fails for large m.  QED

`simple_graph.py` computes the case t=(5,5), y=11, m=100 exactly: 6.5623e-05 (two walks) < 8.1035e-05 (one walk).
A floating-point search over all connected non-bipartite simple graphs with 3 to 7 vertices found no failure for the lifespans
(2,1), (1,1,1), (2,2), (3,1), (3,2), (3,3), (4,4), (1,1,1,1), (2,2,2), (1,1,1,1,1,1).

## 4. Theorem 3 (continuous time)

Let at least two t_i be positive, so max t_i<t. Take the path v_1,...,v_n,h with c(v_j,v_{j+1})=n^{j-1} (v_{n+1}=h), a loop W at h,
and y=n+1=|V|. The number of clock rings by time s is Poisson(s), independent of the discrete skeleton. Let pi_1=pi(v_1)=1/T.

*One walk.* With exactly n rings, start v_1 and always moving towards h:
P(|R(t)|=n+1) >= e^{-t}(t^n/n!) pi_1 (n/(n+1))^{n-1} >= e^{-t-1}(t^n/n!) pi_1.

*k walks.* A walk of time s meets the light set L with probability at most (s+1)pi(L)=O_n(1/W) (average the discrete bound over the Poisson
number of rings), so two or more do so with probability O_n(1/W^2). If only walk i does, it must cover L, so it needs at least n-1
rings and must visit v_1. With s=t_i this has probability at most

    sum_{q>=n-1} e^{-s}(s^q/q!)(q+1)pi_1 <= (s^{n-1}/(n-1)!)(n+s) pi_1.

(Put q=n-1+j and use q!>=(n-1)!j!.) The ratio of the sum over i of these bounds to the lower bound for one walk is at most
sum_i e^{t+1} (n(n+t_i)/t) (t_i/t)^{n-1}, which tends to 0 as n grows. Fix n with ratio <1/2 and let W tend to infinity.  QED

`continuous.py` (floating point) agrees: for t=(1,1), n=5, W=10^6 it gives 5.467e-08 (two walks) < 7.477e-08 (one walk).

## 5. Verification code

`verify.py` (exact rationals: explicit examples and the Theorem 1 family), `check11.py`, `simple_graph.py`, `continuous.py`.
`solution.lean` proves `¬ Statement`, where `Statement` is the question for all finite reversible, irreducible, aperiodic chains.
Checker id: own_arXiv_2302_14241_Question_3_6_c1c86b0f.

## 6. What remains uncertain

* Theorems 1-3 have not been formalised or independently refereed; only the explicit counterexample has been checked in Lean.
* Not settled: lazy chains with lifespans (s,1) in general; which simple graphs, or classes such as vertex-transitive graphs,
  satisfy the inequality. The examples here have a very non-uniform stationary law.
* Prior art. Web searches and the local tracker and arXiv copies showed no answer. The GitHub issue search by paper number was
  rate-limited on every attempt; one phrase search went through and found nothing. Zenodo, the Palomar registry and
  Semantic Scholar (citing papers) could not be reached. So novelty is not established.

## References

* P. S. Dey, D. Kim, G. Terlov, Collaboration of Random Walks on Graphs, arXiv:2302.14241.
