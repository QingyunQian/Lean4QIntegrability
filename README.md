# Lean4QIntegrability

English | [中文](README.zh.md)

Lean4QIntegrability is an open research project where people and AI work together to build a **continually evolving, machine-verifiable knowledge base for quantum integrability**.

We formalize quantum many-body models and integrability criteria separately, then automatically generate Lean propositions about whether a model satisfies a given criterion. Researchers can ask AI to prove or disprove these propositions directly. Lean checks the resulting proofs.

We aim to formalize existing results in quantum integrability and use established theorems to study new models and criteria. Anyone can reuse verified results. Maintainers also select theorems for the [theorem catalog](catalog/knowledge/README.md).

By systematically studying the logical relationships between integrability criteria and comparing where they agree and differ, we also hope to **move closer to a better definition of quantum integrability.**

**[Results](https://rainshed.github.io/Lean4QIntegrability/)** · **[Criteria](https://rainshed.github.io/Lean4QIntegrability/#/criteria)** · **[Contribute](https://rainshed.github.io/Lean4QIntegrability/#/participate)**

## Core idea and results

<a id="how-it-works"></a>

The table shows selected results we verified in [Lean 4](https://lean-lang.org/) for periodic boundary conditions.

| Model \ Criterion | [Reshetikhin condition](https://rainshed.github.io/Lean4QIntegrability/#/criteria/ReshetikhinCondition) | [Generalized Reshetikhin condition](https://rainshed.github.io/Lean4QIntegrability/#/criteria/GeneralizedReshetikhinCondition) | [Hierarchy of commuting local conserved quantities](https://rainshed.github.io/Lean4QIntegrability/#/criteria/LocalConservedQuantityHierarchy) | [No local conserved quantities beyond the interaction range](https://rainshed.github.io/Lean4QIntegrability/#/criteria/NoHigherLocalCharges) |
| :--- | :---: | :---: | :---: | :---: |
| [Zero-field XXZ](https://rainshed.github.io/Lean4QIntegrability/#/model/XXZ/periodic/zeroField) | ✅ | ✅ | ✅ | ❌ |
| [Staggered-field XXZ](https://rainshed.github.io/Lean4QIntegrability/#/model/XXZ/periodic/staggeredField) ($h_s\Delta\neq0$, even chain lengths) | ➖ | ➖ | ❌ | ✅ |
| [Transverse-field Ising](https://rainshed.github.io/Lean4QIntegrability/#/model/SpinHalfNearestNeighbor/periodic/isingTransverse) | ✅ | ❌ | ✅ | ❌ |
| [Mixed-field Ising](https://rainshed.github.io/Lean4QIntegrability/#/model/SpinHalfNearestNeighbor/periodic/isingMixed) | ❌ | ❌ | ❌ | ✅ |

✅ Proved to hold　　❌ Proved to fail　　➖ Proved inapplicable

Select a model to check the exact domain, Lean proposition, selected proof and verification records. Select a criterion to explore its relationships with other criteria. The results site shows verified results by default. Showing expected results also reveals work in progress and leaves the verified counts unchanged. Only a verified `holds` supports the label of that particular criterion.

Each new model adds a row of questions, and each new criterion adds a column. Once we prove that one model is a special case of another or that one criterion implies or excludes another, we can answer some of these questions directly from existing theorems.

## Contribute with AI

<a id="taking-part"></a>

**You can contribute even if you have never used Lean.**

### Start with an existing task

[Browse research tasks](https://rainshed.github.io/Lean4QIntegrability/#/participate), choose one that interests you and copy its prompt into your AI agent.

You can also ask AI to suggest tasks that match your research background or challenge it to find a Lean proof for one of the remaining propositions.

### Start with your own research

If you have a paper, a Hamiltonian or a conjecture, send it to your AI agent along with this prompt.

> First, read [AGENTS.md](AGENTS.md) at the root of https://github.com/rainshed/Lean4QIntegrability. Compare the material I provide with the project's existing results, then help me investigate it further or contribute new results.

Follow a [contribution from proposal to review](CONTRIBUTING.md#from-proposal-to-review) or [check the evidence for a target](docs/local_setup.md#inspect-a-target).

## Learn more about the project

**Lean can check that a mathematical proof is correct. How do we know the theorem captures the physics we set out to study?**

We review the mathematical specifications of models and criteria, check that the formal definitions faithfully capture those specifications, and verify the proofs. The definitions, proofs and review records are public.

You can ask an AI agent to answer your questions using the project’s current documentation, code and review records.

> First, read [AGENTS.md](AGENTS.md) at the root of https://github.com/rainshed/Lean4QIntegrability. Use the current files in the repository to answer my question. Give concrete examples where possible and link to the relevant files.

**Correctness and trust**

- How does the project check that the results in the knowledge base are correct? What must we trust, and what are the limits of these checks?
- How does the project check that Lean definitions faithfully capture the original mathematical specifications?
- How does the project check that an AI hasn’t changed the proposition it was asked to prove?
- When the definition of a model or criterion changes, how does the project check that existing results still hold?

**How the project is designed and run**

- What is the overall architecture of the project? How do its modules work together?
- What reviews does each of the eight types of external contributions require? How do AI, automated tools and human reviewers share the work?
- How does continuous integration (CI) determine what a change affects and which checks to rerun?

[Project status](STATUS.md) · [Models](catalog/models/INDEX.md) · [Criteria](catalog/criteria/INDEX.md) · [Literature](catalog/references/INDEX.md)

[Contributing guide](CONTRIBUTING.md) · [Review and merge process](docs/pull_requests.md) · [Local setup](docs/local_setup.md) · [CI guide](docs/ci.md)

---

Join the discussion on [GitHub Issues](https://github.com/rainshed/Lean4QIntegrability/issues) or [Discord](https://discord.gg/MjvGh2Tsw).

## License

Copyright © 2026 Lean4QIntegrability contributors.

This project is licensed under the [Apache License 2.0](LICENSE). See the [commit history](https://github.com/rainshed/Lean4QIntegrability/commits/main/) and [pull requests](https://github.com/rainshed/Lean4QIntegrability/pulls?q=is%3Apr+is%3Amerged) for individual contributions.

[How to cite this project](CITATION.md)
