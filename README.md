# Uniform Decidability of the Nondeterministic Rabin–Mostowski Parity Index Problem for Regular Languages of Infinite Trees

Qian Peng and Peiwei Wu  
December 29, 2026

Corresponding author — Qian Peng, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff) · [Archived preprint](https://doi.org/10.5281/zenodo.25755157)

The current text is [main.tex](main.tex). A PDF with SHA-256 beginning `2931282c952243de` is the [earlier edition](https://zenodo.org/records/25776852), which predates the revisions to Sections 6 and 7.

## Decision and construction

For a finite nondeterministic parity or Rabin automaton on full infinite trees and natural numbers i ≤ j, one algorithm decides whether an equivalent nondeterministic parity automaton exists with priorities in [i,j]. It constructs one on every positive instance. The direction set is finite, nonempty and part of the input. A transition selects one tuple for all children. Rows may be repeated or missing. The largest recurrent priority on each branch must be even. No bound on the number of target states is given.

Theorem 4 compresses refutations of acceptance. For any prescribed cap, a refutation at a sufficiently large cap yields one at the prescribed cap with a computable number of copies per position independent of both caps. Lemma 5 decides whether a single strategy and cost bound suffice in a finite word game. Each outcome may have its own accepting run. This decision statement specializes Colcombet’s Proposition 7.42. Section 6 gives a direct proof. Each stage stores one product. Entrywise inclusion controls the cost of realizing a profile, and descent in the two-sided ideal order moves a block to a later stage.

The time bounds below include the explicit output. Both inputs to separation use the same alphabet and direction set.

| Explicit tables | Index | Separation |
| --- | --- | --- |
| Parity | Fourfold exponential | Threefold exponential |
| Rabin | Fivefold exponential | Fourfold exponential |

For separation the parity bound still applies if only the positive input is Rabin. With a promised guidable parity presentation the index bound is threefold exponential, or doubly exponential for a fixed bound on the number of distinct source priorities. The general index test is EXPTIME-hard on binary trees for every fixed interval containing an even priority. The upper and lower bounds remain apart in general.

On binary trees the Büchi test for a language and its complement decides weak monadic second-order definability. The complement presentation from the first test can be reused. If one of two languages is given by a nondeterministic Büchi automaton, weak separation reduces to a Büchi separation test with that language on the negative side. For two disjoint Büchi automata a positional direction strategy gives a weak alternating separator with at most the product of their completed state counts.

Our [companion paper on independent counters](https://doi.org/10.5281/zenodo.25757615) builds on the response and word-game arguments. Its boundedness theorem also yields the index and separation tests on binary trees by the Colcombet–Löding reduction. The direct proofs and size bounds here are independent of that extension.

## Revision history

- [December 29, 2026](https://zenodo.org/records/25755158) is the original release date. The [archived formalization](https://zenodo.org/records/25762744) accompanies version 1.0.3.
- [Version 1.1.0](https://zenodo.org/records/25776852) sharpened the monitor and response estimates and gave separation and explicit time bounds.
- The 1.2.0 source replaces factorization recognizers by a product test, tightens the bound extracted from a winning strategy, and adds the applications to weak definability and separation in Section 7.5. The main theorem and five numbered statements are unchanged.

## Formalization

The [archived Lean 4 development](formalization/Parity-lean4-e2e-v103.tar.gz) proves the five numbered statements and the unnumbered main theorem. In `Parity/Uniform.lean`, `Parity.Pipeline.finite_input` takes a finite table, a positive number of directions, either state priorities or a family of Rabin pairs, and ordered natural endpoints. Both a positive decision and success of the constructor are equivalent to feasibility. Every returned table recognizes the original language and uses only priorities in the interval. The construction of the guidable presentation is included.

Lemma 2 is proved at the stated cap 3s + 2. Theorem 4 uses different copy counts and three segments per width increment. The archived proof of Lemma 5 recognizes explicit factorizations and uses a parity test on recurrent returns. An invalid candidate row goes to a rejecting sink. After a positive decision, the formal constructor searches encodings of finite tables. Their type enforces the upper endpoint. The search checks the lower endpoint and both language inclusions. Section 7 instead tests increasing approximants or computes a sufficient cap directly. Both constructions satisfy the same output specification.

The sharper estimates, monitor and word-game simplifications, separation, weak definability and elementary time analysis are mathematical arguments outside the recorded Lean proofs. No runtime bound for the formal search is claimed. The general procedures have not been benchmarked.

### Source correspondence

[Source correspondence](formalization/verification.json) records the digests of this source, the archived source, their six identical statement blocks and the original bundle. The bundle is unchanged. Its internal verifier accepts only the historical manuscript digests it lists. It will reject this source as a whole. The correspondence file documents a comparison of statements and does not extend the recorded kernel runs.

To inspect the bundle in a new directory with Python 3.12 or later and LZMA support, first check the distribution and then run

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -m tarfile --filter data -e formalization/Parity-lean4-e2e-v103.tar.gz bundle
python3 -B -W error bundle/verify_artifact.py
```

For the historical statement check, put [the archived source](https://zenodo.org/records/25762744/files/main.tex?download=1) at `history/archived.tex` in a fresh subdirectory. The bundle checks the historical digest of any `verify.py` beside that file. The present regression program has changed. The following commands compare the six statement blocks byte for byte, allowing their line numbers to differ.

```sh
python3 -B -W error bundle/verify_artifact.py history/archived.tex
python3 -B -W error - <<'PYTHON'
from pathlib import Path
from hashlib import sha256
import json

record = json.loads(Path("formalization/verification.json").read_text())
def blocks(source, key, digest):
    data = Path(source).read_bytes()
    assert sha256(data).hexdigest() == record[digest]
    lines = data.splitlines(keepends=True)
    return [b"".join(lines[a-1:b]) for a, b in
            (item[key] for item in record["statements"])]

old = blocks("history/archived.tex", "archived_lines", "archived_manuscript_sha256")
new = blocks("main.tex", "lines", "manuscript_sha256")
assert old == new and len(new) == 6
assert sha256(b"".join(new)).hexdigest() == record["statement_blocks_sha256"]
print(record["statement_blocks_sha256"])
PYTHON
```

The hypotheses in the surrounding text matter. In particular, Lemma 1 concerns the run induced by a guide. See `bundle/SCOPE.md` for the formal assumptions and `bundle/README.md` for replay instructions.

## Finite checks and typesetting

The standard-library program runs with Python 3.8 or later and assertions enabled.

```sh
OMP_NUM_THREADS=1 python3 -B -W error verify.py
```

It exercises the monitor on small graphs and paired cycles, checks the two- and three-segment transfers under their local rank assumptions, and exhibits the failure of minimum-count projection. The profile tests check stabilization on small matrices without priorities and legal emissions in generated monoids with priorities. The program does not implement the decision procedure or prove its general bounds.

The bibliography is embedded in the source. To build the PDF with Tectonic, use

```sh
SOURCE_DATE_EPOCH=1798502400 tectonic -X compile main.tex
```

## Citation

Qian Peng and Peiwei Wu. *Uniform Decidability of the Nondeterministic Rabin–Mostowski Parity Index Problem for Regular Languages of Infinite Trees*. Preprint, 2026. [Zenodo](https://doi.org/10.5281/zenodo.25755157) · [Project repository](https://github.com/zxcipo753/uniform-decidability-nondeterministic-rabin-mostowski-parity-index)
