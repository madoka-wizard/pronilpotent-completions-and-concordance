# Pronilpotent completions of groups and concordance theory in Lean 4

Let $F$ be a free group of rank $r \ge 2$ and let $\widehat F$ be its pronilpotent completion. Theorem A determines the dimensions and second integral homology of $\widehat F$ as a discrete group.

$$
\operatorname{cd}_{\mathbb Z}\widehat F
= \operatorname{hd}_{\mathbb Z}\widehat F = 2,
\qquad
H_2(\widehat F;\mathbb Z) \cong \mathbb Z^{(r^{\aleph_0})}.
$$

The [paper](paper/pronilpotent.pdf) ([LaTeX](paper/pronilpotent.tex)) is by Vasily Ionin, Sergei O. Ivanov, Artem Kuzminskiy and Roman Mikhailov.

The Lean development covers Theorems A–E in the models described in the [proof map](docs/proof-map.md). Theorems F and G are partially formalized. The geometric realization and slicing results, Corollary F.1 and the full homology cobordism obstruction remain open in Lean.

## Build

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository root run

```sh
lake exe cache get
lake build
```

The project pins [Lean 4.33.1](lean-toolchain) and [Mathlib at `0df444a`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The default targets are the library and the [axiom audit](Audit.lean). The audit checks the theorems in `Parafree.Paper` against `propext`, `Classical.choice` and `Quot.sound`. The [development notes](docs/development.md) also describe the grouped build and kernel replay.

## Main results

[`Parafree/MainResults.lean`](Parafree/MainResults.lean) collects the main statements. The links in the last column lead to the proofs. Names in the table are relative to `Parafree.Paper`.

| Paper | Result | Lean declaration |
| --- | --- | --- |
| A | Dimensions, second homology and subgroups of the completion | [`theoremA`](Parafree/HmlTheoremA.lean) |
| B | Normal covers of prime-power index with free kernel, geometry and linearity | [`theoremB`](Parafree/HmlTheoremB.lean) |
| B.2 | Strong parafree conjecture | [`corollaryB2`](Parafree/HmlTheoremB.lean) |
| C | Discrete homology of free pro-$p$ groups | [`theoremC`](Parafree/HmlTheoremC.lean), [`theoremC_ii`](Parafree/HmlDeltaTheoremCii.lean) |
| D | Vanishing of second homology in a nilpotent genus | [`theoremD`](Parafree/HmlTheoremD.lean) |
| E | Nilpotent residual and kernels of the two closure maps | [`theoremE`](Parafree/HmlTheoremB.lean) |
| F(i), partial | Milnor decision procedure and the marked geometric converse | [`theoremF_i_algebra`](Parafree/HmlFConsequences.lean), [`theoremF_i_converse`](Parafree/LinkApplications.lean) |
| F(ii–iii), partial | Compact ambient space with the specified kernel and the asphericity input | [`theoremF_ii_compact`](Parafree/HmlCompactTheoremF.lean), [`theoremF_iii_aspherical`](Parafree/HmlFConsequences.lean) |
| G, partial | Ribbon groups, free splittings and a diagram obstruction | [`theoremG_i_indecomposable`](Parafree/HmlRibbonSplitting.lean), [`theoremG_iii_obstruction`](Parafree/HmlGConsequences.lean) |

## Definitions and usage

| Mathematical object | Lean declaration | Source |
| --- | --- | --- |
| Lower central subgroup $\gamma_{n+1}G$ | `Parafree.lowerCentral G n` | [Basic](Parafree/Basic.lean) |
| Free pronilpotent completion on a basis $X$ | `Parafree.Pro.P X` | [ProTests](Parafree/ProTests.lean), [ProLimit](Parafree/ProLimit.lean) |
| Free pro-$p$ group | `Parafree.Adic.Limit.Free X p` | [HmlAdicFree](Parafree/HmlAdicFree.lean) |
| Parafree group of finite rank | `Parafree.IsParafree G m` | [Basic](Parafree/Basic.lean) |
| Nilpotent residual $\gamma_\omega G$ | `Parafree.Pro.Homology.Revised.residual G` | [HmlResidual](Parafree/HmlResidual.lean) |
| Link diagram | `Parafree.Pro.Homology.Orr.Diagram` | [HmlDecision](Parafree/HmlDecision.lean) |

The first example extracts the direct sum in Theorem A. The second checks the exact lower central length statement in Proposition 9.2.

```lean
import Parafree.MainResults

open Parafree

example (X : Type) [Nontrivial X] :
    Nonempty (Pro.Homology.Surface.second ℤ (Pro.P X) ≃ₗ[ℤ] ((ℕ → X) →₀ ℤ)) :=
  (Paper.theoremA X).2.2.1

#check Paper.proposition92
```

Use `import Parafree` for the full library. The [proof map](docs/proof-map.md) lists all six introductory corollaries and the auxiliary results in Sections 2–9.

## Reproduce the checks

These checks use Python 3.10 or later and run offline without Lean.

```sh
python scripts/paper.py
python scripts/verify.py
```

To compile the proofs in groups, check the paper statements and replay the compiled declarations in the kernel, run `lake env python scripts/verify.py --lean` after fetching the cache.

See [third-party notices](THIRD-PARTY.md) for the adapted code.
