# Shan's Problem 8.3 for r = 8: 9τ ≤ n + m for linear intersecting 8-uniform hypergraphs

Zenodo (permanent record of the note): [doi.org/10.5281/zenodo.25424145](https://doi.org/10.5281/zenodo.25424145)

Note: [PDF](paper/Fong-Shan-8.3-r8.pdf). Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026.

**Source.** E. Shan, arXiv:2612.20621, Problem 8.3.

`P034.main_theorem`: every linear intersecting 8-uniform hypergraph with n vertices and m edges satisfies 9τ ≤ n + m, and the coefficient c₈ equals exactly 1/9. This is the case r = 8 of Problem 8.3, the first case the paper leaves open; larger r are not covered.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P034.lean` against a pinned Mathlib, confirms that it contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P034.main_theorem` uses only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proof with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/shan-transversal-r8
cd shan-transversal-r8
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorem is machine-checked.
