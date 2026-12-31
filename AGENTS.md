# AGENTS.md

Use the user's preferred language and adapt explanations to their background.
Keep the repository read-only for questions and discussion.

## Research

- Start with the [README](README.md) for an overview or [STATUS](STATUS.md)
  for progress and queries. Follow relevant links as needed.
- Locally, use `tasks/status.py` to find targets and `tasks/explain.py` to
  inspect a target and its dependencies.
- Name the criterion and preserve assumptions, boundary conditions, parameter
  domains and quantifiers. Distinguish failure from inapplicability and from
  a question that remains unresolved.
- Report published evidence, conjectures and your own inferences separately
  from Lean verification. A missing Lean proof alone does not show a problem is open.
- Before calling a result verified, check the exact Lean proposition and the
  matching record for the selected proof in `catalog/results/`. Cite sources
  and flag discrepancies or anything you could not confirm.

## Contributions

- Start with [Working with an agent](CONTRIBUTING.md#working-with-an-agent)
  and follow the relevant task guide. Preserve the intended mathematical statement.
- Update both languages and [record the pair](docs/i18n/README.md) for
  bilingual pages and registry fields.
- Before adding Lean code, check [where it belongs](Lean4QIntegrability/README.md).
- Keep each PR in one review lane and follow the [title rules](docs/pull_requests.md#titles).
