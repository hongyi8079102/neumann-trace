# A dimension-free Neumann counting bound and the limits of quadratic plane-wave traces

**Zhang Yiming** · Research manuscript · 23 December 2026

[Read the paper](paper/NeumannTrace.pdf) · [LaTeX source](paper/NeumannTrace.tex) · [Lean proof guide](FORMALIZATION.md) · [Theorem index](NeumannTrace_Lean_Index.md) · [Verification record](NeumannTrace_Audit.md)

## Results

Let $d\ge2$ and let $\Omega\subset\mathbb R^d$ be a nonempty bounded open set with compact embedding $H^1(\Omega)\hookrightarrow L^2(\Omega)$. The domain may be disconnected. We count the Neumann eigenvalues strictly below $R^2$, including zero and counting multiplicity.

For every $R>0$ the paper proves

$$
N_\Omega(R)>0.7234\, W_\Omega(R),\qquad
W_\Omega(R)=\frac{\omega_d |\Omega| R^d}{(2\pi)^d}.
$$

Here $\omega_d$ denotes the volume of the Euclidean unit ball. The second result concerns the best uniform constant obtainable from one quadratic plane-wave trace quotient. The frequency measure can be chosen separately for each domain and threshold.

$$
0.7234\le C_{\mathrm{tr}}<0.7326.
$$

The upper bound applies only to this trace quotient. The conjectured counting bound with coefficient one remains open in general.

## What Lean verifies

| Statement | Source | Check |
|---|---|---|
| Strict variational counting bound | [count_all](formal/LowerClosed.lean) | [Release log](logs/release.log) |
| Two bounds on the optimized kernel quotient | [trace_bounds](formal/TraceClosed.lean) | [Release log](logs/release.log) |
| Eigenvalue bound with zero-based indexing | [eigenvalue_lt](check/Eigenvalue.lean) | [Corollary log](logs/eigenvalue.log) |

The [target definitions](formal/Target.lean) use weak Sobolev gradients, variational levels and kernel integrals. The paper uses classical spectral theory to identify the levels with the eigenvalues of the self-adjoint Neumann Laplacian. Section 2 supplies the operator trace identities. These identifications are outside Lean.

The [release check](check/Release.lean) compares the exact theorem types and permits only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](logs/kernel-v24.log) checked 3,694 safe nonpartial declarations in 327 project modules. The formal proofs use polynomial identities and exact integration. The separate interval computations provide a numerical cross-check.

## Reproduce the formal proofs

Install Lean through [elan](https://github.com/leanprover/elan). The project pins Lean 4.22.0 and the corresponding Mathlib revision. Run these commands from the repository root.

```sh
cd formal
lake update
lake exe cache get
LEAN_NUM_THREADS=1 lake build Audit
lake env lean ../check/Release.lean
lake env lean ../check/Eigenvalue.lean
lake env lean ../check/ClosedAudit.lean
lake env lean ../check/TrialAudit.lean
lake env lean -s65536 ../check/Kernel.lean
```

The cache download is optional. The large polynomial reductions can use several GiB of memory. The [serial build](formal/serial.sh) can be run with `lake env bash serial.sh` in place of the build command. The last command replays all project modules and can take considerable time.

## Reproduce the computations and paper

Start at the repository root in a fresh shell. The PDF table check uses Poppler's `pdftotext`. The manuscript includes its bibliography and all tables.

```sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
make paper-table global
bash verify.sh
```

To rebuild the PDF, run `tectonic NeumannTrace.tex` from the [paper directory](paper). The checksum manifest describes the distributed files before rebuilding. PDF metadata can vary across builds.

| Directory | Contents |
|---|---|
| [formal](formal) | Lean sources, toolchain and build scripts |
| [check](check) | Release tests, kernel replay and independent calculations |
| [original](original) | Original interval implementations and integer witness |
| [logs](logs) | Verification logs for the manuscript, Lean proofs and computations |

## Attribution

The manuscript builds on the author's RN78 and RN79 working notes. [Sources and contributions](SOURCES.md) distinguishes earlier results from the claims of this paper. AI assistance was used in mathematical development, drafting and verification. The checks reported here are internal to the project. Independent peer review is pending.
