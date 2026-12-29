# Uniform Decidability of the Nondeterministic Rabin–Mostowski Parity Index Problem for Regular Languages of Infinite Trees

Qian Peng and Peiwei Wu  
December 29, 2026 · v1.0.2

Corresponding author — Qian Peng, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

[Zenodo record for all versions](https://doi.org/10.5281/zenodo.25755157)

## Result

Given a finite parity or Rabin tree automaton and an interval of priorities, the paper gives a single algorithm deciding whether some nondeterministic parity tree automaton using only those priorities recognizes the same language. The state space of a possible witness is unrestricted. Acceptance uses the largest recurrent priority on each branch.

The central question is whether one counter bound works for every tree in the language. Sections 2–3 construct increasing approximations. Theorem 4 in Sections 4–5 bounds the number of copies needed to refute acceptance after a change of counter bound. Lemma 5 in Section 6 gives a direct, self-contained proof that it is decidable whether every outcome of a strategy admits an accepting word run at a common cost bound (a decision statement specializing Colcombet's 2013 Proposition 7.42 on finite domination games, while Theorem 4 supplies the tree-to-game response-width bound). Section 7 combines these two results. The conclusion concerns nondeterministic output.

## Lean 4 formalization, stage 1

Four of the five numbered results are proved in context. Lemmas 1 and 2 and Corollary 3 use the fixed presentation and its guides where required. Theorem 4 covers the full term syntax with a different computable copy bound. Lemma 5 and the unnumbered main theorem are partial. The executable index test handles finite parity inputs with nonempty directions and an odd singleton target [b,b]. It returns a one-state witness with no transitions exactly when the input language is empty.

The checked word arguments concern summaries and paths under explicit block hypotheses. The stage machine, online policy and uniform strategy argument still need formal proofs. On the tree side the remaining steps include preparing a guidable input, compiling the word test, deriving an online strategy from the branch condition, and implementing general inclusion and witness search.

Place the separate archive beside this file. From this directory, extract into a new directory named `bundle` and check against the manuscript using Python 3.12 or later with LZMA support.

~~~sh
python3 -m tarfile --filter data -e Parity-lean4-stage1-v102.tar.gz bundle
python3 -B -W error bundle/verify_artifact.py main.tex
~~~

The archive contains the bundle files at its root. The offline check verifies hashes and recorded evidence for either manuscript revision. It does not run a proof assistant. See `bundle/SCOPE.md` for hypotheses and `bundle/README.md` for replay instructions.

## Reproduce the finite checks

Run the following command from this directory with Python 3.8 or later and assertions enabled. The program uses only the standard library.

~~~sh
python3 -B verify.py
~~~

| Test | Finite domain and interpretation |
|---|---|
| Interval count | All 87,381 words of length at most eight over the four event types. A dynamic program counts disjoint complete intervals independently of the greedy choices. |
| Monitor soundness | 70 capped graphs for source ceilings 0–4, target bottoms 1 or 2, tops through 4 and caps 0 or 1. The search checks 2,180 reachable states and 382,149 labelled edges in total for incompatible recurrent maxima. Equivalent output edges are merged. |
| Guided choices | 6,864 purely periodic pairs with even maxima, periods 1–3, source ceiling 4 and six target intervals. |
| Counted repetition | 1,122 arrivals through cap 16, assuming the threshold inequality used in the proof. |
| Phase changes | 54,901 transfers and 78 abstract edges for widths 1 and 2. Rank tuples use the chain 0–4 and infinity. The tests assume the component guarantees and check routing and cycles. |
| Counter profiles | 4,096 two-state matrices for one counter without priorities, including 590 idempotents and 365 stable idempotents. The class comparison uses sparse multipliers. The 9,898 terminal path profiles use atomic counter operations at caps 0–2. |
| Minimum-count obstruction | The projected policy admits a spurious restart cycle at caps 1, 2, 3, 8 and 32. |

These are regression checks. They do not implement the decision procedure or certify its unbounded inductions. The manuscript proves the general claims, including rank descent, uniform response width, the full ideal-class argument and the common cost bound.

## Integrity and typesetting

Check the distributed files before rebuilding the PDF. The manifest covers the paper, LaTeX source, verifier, this document and the citation file.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
~~~

The paper has a self-contained bibliography. Rebuild it with Tectonic using the following command. For reproducibility the build fixes the timestamp at midnight UTC on the date of the manuscript. Use the same Tectonic installation, fonts and TeX bundle.

~~~sh
SOURCE_DATE_EPOCH=1798502400 tectonic main.tex
~~~

## Citation

Qian Peng and Peiwei Wu. *Uniform Decidability of the Nondeterministic Rabin–Mostowski Parity Index Problem for Regular Languages of Infinite Trees*. Preprint, 2026.

[Project repository](https://github.com/zxcipo753/uniform-decidability-nondeterministic-rabin-mostowski-parity-index)
