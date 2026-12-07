# Criterion overview

English | [中文](INDEX.zh.md)

After each merge, CI runs `python3 tasks/status.py --write` to generate this page from the criterion specifications in this directory. It is for browsing only. Each entry quotes the linked specification, which is the authoritative statement. To add a criterion, see [Submitting a criterion specification](README.md). Progress is tracked in [Current status](../../STATUS.md).

Criteria are grouped by label. A label records whether the literature calls models that satisfy the criterion integrable or nonintegrable. The condition and settings of a criterion that still needs a rigorous specification are provisional.

## Labeled integrable

### [Reshetikhin condition](reshetikhin_condition.md)

`ReshetikhinCondition` · Lean declaration: `periodic` [`ReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean)

A uniform periodic nearest-neighbor chain satisfies the criterion if it admits a bond density whose double commutator on three sites is the difference of two translates of one two-site operator.

$$
\mathcal D(H)=
\left\{ h\in\operatorname{End}(V^{\otimes2})\ \middle|\
h^\dagger=h\ \land\
\bigl(\forall N\in S\cap\{2,3,\ldots\},\ Q_N[h]=H_N\bigr)
\right\}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

## Labeled nonintegrable

None.
