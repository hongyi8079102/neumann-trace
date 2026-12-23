# Verification record

**23 December 2026** · [Manuscript](paper/NeumannTrace.pdf) · [Proof guide](FORMALIZATION.md)

This review covers the revised manuscript and the v0.24.0 formal development. The review used existing compiled modules with matching source files and replayed their declarations in the Lean kernel. It did not rebuild Mathlib from scratch.

## Proof checks

| Test | Result |
|---|---|
| [Release](check/Release.lean) | Both target types match their closed theorems. Only the three standard axioms occur. |
| [Eigenvalue](check/Eigenvalue.lean) | The strict count yields the corollary for every positive index, allowing zero eigenvalues and multiplicity. |
| [Lower bound dependencies](check/ClosedAudit.lean) | Polynomial proofs cover dimensions 2 through 41. Twenty identities handle dimensions 42 and above. |
| [Upper bound dependencies](check/TrialAudit.lean) | The proof uses the stripe construction, radial limit and the three polynomial moment checks. The separate 390-cell trial is absent from the dependency chain. |
| [Kernel replay](logs/kernel-v24.log) | 327 modules and 3,694 safe nonpartial declarations passed. |
| [Named theorem audit](logs/joint.log) | The joint dependency test covers 1,200 named theorems and three probability instances. |

The [targets](formal/Target.lean) use the variational definition of the spectrum and an integral representation of the trace quotient. The paper gives the classical passage to self-adjoint operators in Sections 2 and 8. The measurable-set extension in Section 4 is a separate written argument.

## Computational checks

| Check | Arb | Integer intervals and MPFR |
|---|---:|---:|
| Accepted intervals in dimensions 2–41 | 43,072 | 41,678 |
| Accepted intervals in dimensions 42 and above | 9,491 | 9,043 |
| Cells in the step-function trial | 390 | 390 |

Both implementations and the higher-precision replay reproduced the archived results. At $\gamma=0.30$, the explicit upper estimate, including the tail, lies in $[0.7325526097580223318966,0.7325526097580223318967]$. Both endpoints describe the computed majorant. Neither is a lower bound on the optimum. See the [Arb log](logs/ceiling.log), [MPFR log](logs/ind_dual.log) and [polynomial check](logs/global-dual.log).

## Changes to the manuscript

- Section 2 spells out the trace formulas and the role of the positive trace.
- Section 6 evaluates the trial function at the supremum in (33). The dual bound in (35) gives the opposite inequality.
- Section 7 records the nonnegativity used in the two cell estimates. All 390 entries agree across the PDF, the original text and the Lean table.
- Section 8 separates the variational and integral claims checked in Lean from the classical operator identifications.
- The revised manuscript cites 26 references. All 112 internal cross-references resolve.

[Lower-bound audit output](logs/closed-audit.log) · [Interval replay](logs/interval-replay.log) · [Global polynomial checks](logs/polynomial-replay.log)

The calculations share the same mathematical reductions. Independent peer review is pending.
