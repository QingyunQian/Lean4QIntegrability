# Lean4QIntegrability

English | [中文](README.zh.md)

[![CI](https://github.com/rainshed/Lean4QIntegrability/actions/workflows/status.yml/badge.svg)](https://github.com/rainshed/Lean4QIntegrability/actions/workflows/status.yml)

Lean4QIntegrability formalizes the models and criteria studied in quantum integrability in [Lean 4](https://lean-lang.org/). Pair a model with a criterion and you get a proposition that a machine can check: does this model meet this criterion?

We hope to turn the conclusions in the literature about integrability and nonintegrability into verified theorems, one at a time, and to let people and AI reach new conclusions faster on these precise propositions.

**To see the results so far, open the [results site](https://rainshed.github.io/Lean4QIntegrability/).** Choose a model to read what each subdomain of its parameters concludes, with its Hamiltonian, the criteria that give the conclusion and whether each proof is verified. A second view draws the relations between criteria.

## Taking part

**Working with an AI agent?** Copy this sentence into your agent. You can add a paper, a Hamiltonian or a target ID if you already have one in mind.

> Please read `AGENTS.md` at https://github.com/rainshed/Lean4QIntegrability and help me choose a contribution based on my interests or material, do the work, run the relevant checks and prepare an issue or pull request for my review.

A different person can take each step, and you are welcome to do just one.

- **You know the literature on a model or a criterion.** Write its specification, or register an expected result. Neither requires writing Lean.
- **You write Lean.** Formalize an existing specification, or prove a generated proposition.
- **You use AI proving tools.** A generated proposition can serve directly as a proof target. Proofs submitted by people and by agents are verified to the same standard.

The [contributing guide](CONTRIBUTING.md) links the guides for all eight kinds of public contributions. The [status page](STATUS.md) lists the work that is open at each step. When submitting, choose a title prefix from the [PR guide](docs/pull_requests.md#titles).

## Goals

Models and criteria are formalized separately. Once a model has a Lean formalization, it can be combined with every criterion whose scope covers it. Once a criterion has a Lean formalization, it can be applied to every model in its scope. The formalization work grows with the number of models plus the number of criteria, while the questions that can be stated precisely grow with their combinations. We hope that this collection will:

- **Give formal proofs of conclusions in the literature.** A claim in the literature that a model is integrable or nonintegrable is registered as an expected result, written as a Lean proposition by the generator, and then paired with a proof that passes verification.
- **Make it easier for AI to take part in proving.** Each combination is an independent, precisely stated question whose answer a machine can check. The prover does not have to translate the physics into Lean.
- **Reach new conclusions about quantum integrability faster.** A conjecture can also be registered as an expected result and generate a proposition. Once proved, specializations between models and relations between criteria also carry a conclusion to other subdomains and criteria.

## How it works

Whether it comes from the literature or is a new conjecture, a conclusion goes through the same five steps from proposal to verification.

1. **Specification.** Each model and each criterion starts as a Markdown file that gives a rigorous definition in mathematical notation and prose and records its sources and rationale.
2. **Lean formalization.** A contributor writes the specification as Lean definitions. A model is declared one boundary condition at a time, and each of its parameter subdomains becomes a predicate.
3. **Expected result.** A registry entry picks a model, a boundary condition, a subdomain and a criterion. It states that the criterion condition holds on the whole subdomain, fails on the whole subdomain, or that the criterion does not apply, and it cites evidence.
4. **Proposition.** Once the model, the subdomain and the criterion all have Lean formalizations, the generator combines the entry into a Lean proposition. A tool generates the proposition, so the prover cannot change what is to be proved.
5. **Proof and verification.** A person or an agent submits a Lean proof. The verifier compares it with an independently generated proposition, checks the axioms it uses, and leaves a verification record.

The verifier can confirm that a proof is valid. It cannot confirm that the proposition says what was meant. If a Lean formalization differs subtly from the definition in the literature, even a rigorous proof proves the wrong thing. The first two steps are therefore each reviewed: a specification goes through independent blind reconstruction, and a Lean formalization is checked item by item against the reviewed specification.

## Current status

Models, criteria, expected results and proofs all enter the repository one at a time through public submission and review. CI regenerates the pages below after each merge, so they always match the contents of the repository.

- [Results site](https://rainshed.github.io/Lean4QIntegrability/): the place to read the results. Open a subdomain of a model to see every criterion there, what each result says and its Lean proposition, proof and receipt.
- [Current status](STATUS.md): how far each model, criterion and expected result has come, and the work that is open.
- [Model overview](catalog/models/INDEX.md) and [criterion overview](catalog/criteria/INDEX.md): everything in the catalog.
- [Literature overview](catalog/references/INDEX.md): the works that the catalog cites, and who cites each of them.

An expected result is only a registered claim. It counts as verified once a proof passes verification.

## Building and verifying

You need [elan](https://lean-lang.org/install/), Git and Python 3.11 or later. [mathlib](https://github.com/leanprover-community/mathlib4) is the only mathematical library the project depends on.

```sh
lake exe cache get
python3 tasks/generate.py --check
lake build --wfail
```

A target with a registered proof is verified again with `python3 verifier/check.py TARGET --self-test`. The verifier allows only the axioms `propext`, `Quot.sound` and `Classical.choice`, and checks the result again with `leanchecker`. Details are in the [local setup guide](docs/local_setup.md).

## License

The project is released under the [Apache License 2.0](LICENSE).
