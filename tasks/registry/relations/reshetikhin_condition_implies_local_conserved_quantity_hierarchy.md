# The Reshetikhin condition implies a hierarchy of commuting local conserved quantities under injectivity

English | [中文](reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md)

Stable ID: `ReshetikhinConditionImpliesLocalConservedQuantityHierarchy`.

Task boundaries: `periodic`

**Mathematical progress.** The argument below applies Hokkyo’s theorem to finite rings. The stronger claim covering every exact range from $3$ to $\lfloor N/2\rfloor$ requires separate verification.

**Catalog decision.** This remains a research task outside the theorem catalog. The [registration](reshetikhin_condition_implies_local_conserved_quantity_hierarchy.toml) still lacks a Lean predicate combining both hypotheses, so the generator has no proposition for this implication yet.

## Scope

Consider a chain family $H=(H_N)_{N\in S}$ in the scope of the [Reshetikhin condition](../../../catalog/criteria/reshetikhin_condition.md). The allowed positive lengths $S$ are unbounded. Every ring has the full space $V^{\otimes N}$ with the same $V=\mathbb C^d$, $2\le d<\infty$. Write $\mathcal D(H)$ for all self-adjoint two-site densities whose directed periodic sums equal $H_N$ for every $N\in S$ with $N\ge2$. The scope requires $\mathcal D(H)\ne\varnothing$.

## Hypotheses

1. **Two-sided injectivity.** Let $E=\operatorname{End}_0(V)$ be the complex space of traceless on-site operators. For each $h\in\mathcal D(H)$ let $v=h^{(2)}$ be its Hilbert–Schmidt orthogonal projection onto $E\otimes E$. Require

   $$
   \forall h\in\mathcal D(H),\quad \forall X\in E,\qquad
   \big([v,X\otimes I]=0\ \Longrightarrow\ X=0\big)
   \ \land\
   \big([v,I\otimes X]=0\ \Longrightarrow\ X=0\big).
   $$

2. **Length one.** If $1\in S$, require $H_1^\dagger=H_1$.

## Conclusion

For every periodic chain family $H$ satisfying the two hypotheses, if $H$ is in the scope of `ReshetikhinCondition` and satisfies its criterion condition, then $H$ is in the scope of the [hierarchy of commuting local conserved quantities](../../../catalog/criteria/local_conserved_quantity_hierarchy.md) and satisfies `LocalConservedQuantityHierarchy`. At each allowed length $N$, one can choose mutually commuting self-adjoint conserved quantities of every exact range $3\le n\le\lfloor N/2\rfloor$ simultaneously.

## Proof

### The strict interaction is determined by the family

Choose an allowed $N\ge3$. At this size each directed bond has a distinct pair of sites. In the orthogonal tensor decomposition from $\operatorname{End}(V)=\mathbb C I\oplus E$, project $H_N$ onto the component traceless on one fixed bond and scalar everywhere else. Only that bond contributes, giving its copy of $v$ for every representing density. Thus hypothesis 1 can be checked on any one density in $\mathcal D(H)$, including the witness to the local identity. Since $d\ge2$, injectivity forces $v\ne0$. At every allowed $N\ge3$ this projection vanishes on the space $\mathcal L_{N,1}$ of operators of range at most one, whereas the density sum belongs to $\mathcal L_{N,2}$. Unboundedness of $S$ gives least eventual Hamiltonian range $r=2$. Self-adjointness follows from the bond sum at every allowed $N\ge2$ and from hypothesis 2 at length one. This proves the scope of the target criterion.

### The local identity supplies Hokkyo’s conserved third quantity

Choose $h\in\mathcal D(H)$ and $K\in\operatorname{End}(V^{\otimes2})$ witnessing the source criterion. Decompose
$h=v+x\otimes I+I\otimes y+sI\otimes I$ with $x,y\in E$ self-adjoint and $s\in\mathbb R$. Write $g=h-sI\otimes I$ and $g_j$ for its copy on bond $(j,j+1)$. The local identity also holds for $g$. Its periodic sum is $H_N-NsI$ at every allowed $N\ge2$. In Hokkyo’s Eq. (2), take on-site potential $x+y$ and on-site boost correction $c=-y$. Then the density in the standard boost is precisely $g$, since $(x+y)_j+c_j-c_{j+1}=x_j+y_{j+1}$.

Use the formal operators on the infinite chain,

$$
Q^{(2)}=\sum_{j\in\mathbb Z}g_j,\qquad
B_g=\sum_{j\in\mathbb Z}j g_j,\qquad
Q^{(n+1)}=[B_g,Q^{(n)}].
$$

Equation (5) gives $Q^{(3)}=-\sum_j[g_j,g_{j+1}]$. In its commutator with $Q^{(2)}$, disjoint bonds commute and the four-site terms cancel in pairs by Jacobi. Writing $K_j$ for the bond translate of $K$, the remaining sum is

$$
[Q^{(2)},Q^{(3)}]
=-\sum_j[g_j+g_{j+1},[g_j,g_{j+1}]]
=-\sum_j(K_{j+1}-K_j)=0.
$$

The last equality holds componentwise on the infinite chain. Theorem 1 now gives translation-invariant, mutually commuting conserved quantities $Q^{(n)}$ for all $n\ge2$, each of range at most $n$. The same cancellation holds cyclically at any allowed length $N_0\ge6$. Such a length exists, so the periodized third quantity also satisfies the finite-ring hypothesis of Corollary 2.

### Injectivity gives a nonzero component at every range

Let $v_j$ be the translate of $v$ on bond $(j,j+1)$. Set $T_2=v_1$ and $T_{n+1}=[T_n,v_n]$, with identity factors on the unused sites. Equation (3) gives the range-$n$ component of $Q^{(n)}$ as $(-1)^n(n-2)!$ times the translation sum of $T_n$. To see why it survives, consider $D(X)=[X\otimes I,v]$ on $E$. In an expansion $v=\sum_\alpha u_\alpha\otimes w_\alpha$ in $E\otimes E$, one has $D(X)=\sum_\alpha[X,u_\alpha]\otimes w_\alpha\in E\otimes E$. Hypothesis 1 makes $D$ injective. Extending $T_n$ by one bond applies $D$ to its last tensor factor. Tensoring an injective map with the identity preserves injectivity, so $T_2\ne0$ gives $0\ne T_n\in E^{\otimes n}$ for all $n\ge2$.

### Finite rings and self-adjoint witnesses

Write $Q^{(n)}_{[N]}$ for the periodic sum of the infinite-chain densities as in Appendix A. Corollary 2 gives $[Q^{(n)}_{[N]},Q^{(m)}_{[N]}]=0$ for every $N\ge4$ and $2\le n,m\le\lfloor N/2\rfloor$. Taking $m=2$ gives conservation for the original $H_N=Q^{(2)}_{[N]}+NsI$ on those allowed rings.

For $N\ge2n$, project onto the tensor component traceless on a fixed interval of $n$ sites and scalar outside it. Each shorter interval misses at least one of these sites, even when it crosses the periodic bond. Other translates of $T_n$ occupy distinct intervals. The projection therefore gives exactly $(-1)^n(n-2)!$ times the copy of $T_n$ on that interval, also at $N=2n$. This is the component correspondence of Appendix A, Eq. (62). It proves $Q^{(n)}_{[N]}\in\mathcal L_{N,n}\setminus\mathcal L_{N,n-1}$, including against decompositions with site-dependent terms.

The formal boost is self-adjoint. Each commutator with it changes the adjoint sign, and periodization preserves adjoints. Hence $(Q^{(n)}_{[N]})^\dagger=(-1)^{n-2}Q^{(n)}_{[N]}$. Choose

$$
\begin{gathered}
k(a)=a+2,\qquad B(a)=2k(a)\quad(a\ge1),\\
A_N=\{a\ge1:B(a)\le N\},\qquad
Q_{N,a}=i^{k(a)-2}Q^{(k(a))}_{[N]}\quad(a\in A_N).
\end{gathered}
$$

The phase makes each operator self-adjoint and preserves commutation and exact range. The ranges start at $k(1)=3>r$ and increase strictly. At each $N\in S$ these choices give one commuting family for all of $A_N$, which is empty for $N<6$.

## Sources and rationale

Literature theorem. Akihiro Hokkyo, `Hokkyo2026`, arXiv v5, Section II, Eqs. (2)–(5) and Theorem 1, proves commutation for the standard boost and gives the leading component. Section V, Eq. (31), gives the two injectivity conditions. Equation (31) alone suffices for the nonvanishing argument. [Section II and Theorem 1](https://arxiv.org/html/2508.20713v5#S2) · [Eq. (31)](https://arxiv.org/html/2508.20713v5#S5.E31)

For finite rings, `Hokkyo2026`, Corollary 2 gives the joint range of indices. Appendix A, Eq. (62) identifies the finite support component, and Theorem 16 gives compatibility of periodization with commutators. The proof above supplies the density choice, the finite-ring hypothesis and the self-adjoint witnesses for this chain-family statement. [Corollary 2](https://arxiv.org/html/2508.20713v5#Thmthm2) · [Eq. (62)](https://arxiv.org/html/2508.20713v5#A1.E62) · [Theorem 16](https://arxiv.org/html/2508.20713v5#Thmthm16)
