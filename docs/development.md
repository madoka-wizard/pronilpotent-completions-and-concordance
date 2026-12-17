# Building and checking the proofs

## Lake build

Use [Elan](https://github.com/leanprover/elan), Git and the versions in [lean-toolchain](../lean-toolchain) and [lake-manifest.json](../lake-manifest.json). Run all commands from the repository root. Lake fetches missing dependencies on the first run.

```sh
lake exe cache get
lake build
```

The [library root](../Parafree.lean) imports each module. [Audit.lean](../Audit.lean) prints the paper statements and fails on unexpected axioms in the public theorems under `Parafree.Paper`. It permits `propext`, `Classical.choice` and `Quot.sound`. Inspect the types as well as the axiom report. A hypothesis such as the realization map in F(i) is a parameter of a theorem.

To focus on one result, use the module name after `lake build`. To inspect an audit, build the library first.

```sh
lake build Parafree.LowerCentralLength
lake build Parafree
lake env lean Audit.lean
lake env lean scripts/audits/HomologyAudit.lean
lake env lean scripts/audits/TheoremFAudit.lean
lake env lean scripts/audits/TheoremGAudit.lean
lake env lean scripts/audits/MilnorTests.lean
lake env lean scripts/audits/Audit.lean
lake env lean --run scripts/Replay.lean
```

The [Milnor examples](../scripts/audits/MilnorTests.lean) cover the empty diagram, a crossing-free diagram on three components, a linked pair and a curl. [Replay.lean](../scripts/Replay.lean) loads the compiled declarations and replays them in a kernel environment initialized with the external imports. It excludes unsafe and partial runtime declarations and checks transitive axiom dependencies.

## Grouped verification

Python 3.10 or later suffices for the source checks. The Lean commands also need the Mathlib cache.

```sh
python scripts/verify.py
python scripts/verify.py --write
lake env python scripts/verify.py --lean
```

The [verification script](../scripts/verify.py) checks the source inventory and import order. It reads the [source map](../scripts/grouped/source-map.tsv) and [headers](../scripts/grouped/headers.json) to assemble the proofs in 18 blocks. Each row gives the start line, the number of closing commands, whether to wrap an outer section and the module name. The generated inputs stay under `.lake/grouped`. Use `--write` to inspect them without compiling.

After a proof edit changes line counts, run `python scripts/verify.py --update-map`. For a new library module, include its public import in [Parafree.lean](../Parafree.lean) and add a row in dependency order to the source map. Include new external dependencies in the corresponding header.

The `--lean` run compiles the blocks, then the three paper modules. It checks [the public statements](../Audit.lean), the detailed audits and the [geometric hypotheses](../scripts/grouped/Scope.lean), then runs [kernel replay](../scripts/grouped/GroupReplay.lean). Grouped compilation changes the import boundaries. Use the Lake build to check each module's own imports and visibility.

After an interrupted run, reuse unchanged blocks with

```sh
lake env python scripts/verify.py --resume
```

Reuse depends on the pinned toolchain, Lake configuration, manifest and content of all blocks through the one being checked. The three paper modules, audits and replay run again. For a fresh check use `--lean`.

## Updating the article

Keep the manuscript in [paper/pronilpotent.tex](../paper/pronilpotent.tex). To check the author list, numbered results, links and audit entries offline, run

```sh
python scripts/paper.py
```

To refresh line links and rebuild the PDF, install a TeX distribution with pdfLaTeX, latexmk, MnSymbol and TikZ. Then run

```sh
python scripts/paper.py --update-links --build
```

[The script](../scripts/paper.py) builds in `.lake/paper` with shell escape disabled. It compares the labels in the LaTeX auxiliary file with the [proof map](proof-map.md) before copying the PDF into `paper/`. A change to a mathematical statement still needs a review of the corresponding type and proof in Lean.
