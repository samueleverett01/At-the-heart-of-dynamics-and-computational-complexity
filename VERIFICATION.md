# What Lean checks

[Project overview](README.md) · [Reproducing the audits](#reproducing-the-audits)

The archives for the papers on SAT enumeration and entropy rigidity contain the Lean proofs, the statements of the hypotheses used in them and the results of the axiom audits. In each case we give examples below of how to compare the statements in Lean with those in the paper.

| Paper and Lean sources | Scope | Recorded audit |
| --- | --- | --- |
| [Parallel SAT · 19 files (ZIP)](applications/sat-enumeration/sat-enumeration-focused.zip) | Reductions and query bounds in an oracle model, with a statement map in `lean/README.md` | 39 selected statements in `lean/AXIOM_AUDIT.md` |
| [Entropy rigidity · 29 files (ZIP)](applications/entropy-rigidity/entropy-rigidity-focused.zip) | Individual steps and conditional implications in models of the surface argument, mapped to the paper in `FORMALIZATION_NOTES.md` | 2,399 declarations in the project namespace in `lean/AXIOM_AUDIT.md` |

Both audits report only `propext`, `Classical.choice` and `Quot.sound` or a subset of these. An audit traces the dependencies of a proof down to the axioms used in it. To determine which mathematical hypotheses enter the proof we must also read the statement of the theorem. For instance, we may assume a formula for the pressure and prove a bound on the entropy. The formula then occurs as a hypothesis in the statement and the paper supplies its proof.

## Reproducing the audits

Extract the archive in the directory containing the corresponding paper. With Elan installed, change to the extracted `lean/` directory and run

```sh
lake exe cache get
lake build
```

The file `lean-toolchain` specifies the version of Lean and `lake-manifest.json` specifies the versions of the dependencies. To compare the output of the audit with `AXIOM_AUDIT.md`, run the command for the paper in the same directory.

| Paper | Command |
| --- | --- |
| SAT enumeration | `lake env lean Audit.lean` |
| Entropy rigidity | `lake env lean EntropyRigidity/Audit.lean` |

## Parallel SAT · How much can the list get wrong?

The list has to contain the correct word. Its other entries may be wrong, even inconsistently so from one reply to the next. The Lean development separates three claims about the algorithm in [§2 of the paper](applications/sat-enumeration/sat-enumeration.pdf#page=4). The [focused paper and Lean verification (ZIP)](applications/sat-enumeration/sat-enumeration-focused.zip) includes the original manuscript, its source and the proof files below. Paths in the table are relative to `lean/SatEnumeration/` inside the archive.

| Question | Where to look |
| --- | --- |
| If every reply is valid, is the output a witness or a correct report of unsatisfiability? | `search_sound` in `EnumToSearch.lean`, line 79 |
| How many batches are submitted, how large are they, and when can the exhaustive fallback occur? | `search_resources` in `EnumToSearch.lean`, line 106 |
| For a fixed polynomial bound on list length in the number of questions, can sufficiently large instances still trigger the fallback? | `search_polynomial_lists` in `Asymptotics.lean`, line 129, rules this out. |

The model represents a circuit by its Boolean function. The paper supplies the circuit encodings, accounts for the work between queries and derives the complexity-class equivalences. The statement map in `lean/README.md` identifies the corresponding Lean declarations.

## Entropy rigidity · What happens at an exceptional vertex?

In the converse of [Theorem A](applications/entropy-rigidity/entropy-rigidity.pdf#page=2), the expansion exponent at a vertex can exceed the rate $a$ off the graph. Bounding entropy by that larger exponent would lose the desired inequality. The key observation is that a measure on a periodic orbit has entropy zero.

The [focused paper and Lean verification (ZIP)](applications/entropy-rigidity/entropy-rigidity-focused.zip) contains the original manuscript, the proof files and the guide `FORMALIZATION_NOTES.md`. [§1.6 of the expanded paper](applications/entropy-rigidity/entropy-rigidity.pdf#page=10) describes how the surface arguments enter the formalization. The following paths are relative to `lean/EntropyRigidity/` in the ZIP.

1. Read `TheoremA.converse_entropy` in `MainTheorems.lean`, line 147. The periodic case uses `ent_periodic`. The other case uses the exponent bound. The dichotomy and the almost-everywhere growth rate enter as hypotheses in `FlatExponentData` in `Axioms/InternalSteps.lean`, line 253.
2. Compare [Theorem D](applications/entropy-rigidity/entropy-rigidity.pdf#page=6) with `TheoremD.main` in `MainTheorems.lean`, line 426. This proof takes `PressureData` and `ToralInterface` as inputs. See `Axioms/InternalSteps.lean`, lines 43 and 166. The guide identifies the pressure formula and geometric arguments supplied by the paper.
