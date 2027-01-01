# The Reshetikhin condition implies the parametrized Reshetikhin condition

English | [中文](reshetikhin_condition_implies_parametrized_reshetikhin_condition.zh.md)

Stable ID: `ReshetikhinConditionImpliesParametrizedReshetikhinCondition`. This is a relation between criteria: the [Reshetikhin condition](../criteria/reshetikhin_condition.md) (`ReshetikhinCondition`) implies the [parametrized Reshetikhin condition](../criteria/parametrized_reshetikhin_condition.md) (`ParametrizedReshetikhinCondition`) (`implies`).

## Scope

Consider a periodic chain family $H=(H_N)_{N\in S}$ (`periodic`). The two criteria have the same scope, item by item:

1. A single finite integer $d\ge2$ fixes the on-site space $V=\mathbb C^d$ at every site and allowed size, and the physical space is the full tensor product $V^{\otimes N}$.
2. The set $S$ of allowed positive chain lengths is unbounded.
3. The set $\mathcal D(H)$ of position- and size-independent self-adjoint two-site densities $a\in\operatorname{Herm}(V^{\otimes2})$ satisfying $Q_N[a]=H_N$ for every $N\in S$ with $N\ge2$ is nonempty. If $1\in S$, no condition is placed on $H_1$.

## Hypotheses

There are no extra hypotheses. The proof below uses only the common scope and the criterion condition of `ReshetikhinCondition`.

## Conclusion

For every periodic chain family $H$, if `ReshetikhinCondition` applies and holds, then `ParametrizedReshetikhinCondition` also applies and holds. A constant density curve suffices.

- `implication` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/ReshetikhinConditionImpliesParametrizedReshetikhinCondition.lean#L12) · [Lean proof](../../Lean4QIntegrability/Results/Relations/ReshetikhinConditionImpliesParametrizedReshetikhinCondition/Periodic.lean#L13) · Verification record [`ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic`](../results/ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic.json)

## Proof

Assume $H$ lies in the scope of `ReshetikhinCondition` and satisfies its criterion condition. Because both criteria share the same scope, $H$ belongs to the scope of `ParametrizedReshetikhinCondition`.

Choose witnesses $a\in\mathcal D(H)$ and $K_0\in\operatorname{End}(V^{\otimes2})$ satisfying

$$
[a_{12}+a_{23},[a_{12},a_{23}]]=(K_0)_{23}-(K_0)_{12}.
$$

Set $\epsilon=1>0$ and define the constant curve $h(t)=a$ on $I_1=(-1,1)$. Since $a$ is self-adjoint and independent of $t$, we have $h\in C^\infty(I_1,\operatorname{Herm}(V^{\otimes2}))$, $h(0)=a\in\mathcal D(H)$, and $\dot h(t)=0$ for every $t\in I_1$. The derivative terms in $F(h(t),\dot h(t))$ therefore vanish identically, so choosing $K=K_0$ at each $t\in I_1$ gives

$$
F(h(t),\dot h(t))=[a_{12}+a_{23},[a_{12},a_{23}]]=(K_0)_{23}-(K_0)_{12}.
$$

This verifies the criterion condition of `ParametrizedReshetikhinCondition`.

**Lean correspondence.** `ParametrizedReshetikhinCondition.criterion` reuses `ReshetikhinCondition.Applicable` directly. Taking `ε = 1` and the constant curve `fun _ => a` yields `deriv h t = 0`, reducing `ParametrizedReshetikhinCondition.LocalIdentity` to `ReshetikhinCondition.LocalIdentity`.

## Sources and rationale

Kind of rationale: a proof in this repository. The full derivation is in the “Proof” section and expands the first row of the “Test cases” table of the [parametrized Reshetikhin condition](../criteria/parametrized_reshetikhin_condition.md).
