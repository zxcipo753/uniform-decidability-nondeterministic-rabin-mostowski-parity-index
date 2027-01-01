# The Nondeterministic Rabin–Mostowski Index Problem on Infinite Trees Is Decidable

Qian Peng and Peiwei Wu  
December 29, 2026

Corresponding author — Qian Peng, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff) · [Zenodo record](https://doi.org/10.5281/zenodo.25755157)

## Decision and construction

For a finite nondeterministic parity or Rabin automaton on full infinite trees and natural numbers i ≤ j, one algorithm decides whether an equivalent nondeterministic parity automaton exists with priorities in [i,j]. It constructs one on every positive instance. The direction set is finite, nonempty and part of the input. A transition selects one tuple for all children. Rows may be repeated or missing. The largest recurrent priority on each branch must be even. No bound on the number of target states is given.

Theorem 4 compresses refutations of acceptance on a fixed tree. For a prescribed cap, one graph suffices simultaneously at all positions that admit a fresh winning defense at the larger cap. The number of copies per position is computable independently of both caps. Lemma 5 decides whether a single strategy and cost bound suffice in a finite word game. Each outcome may have its own accepting run. This decision statement specializes Colcombet’s Proposition 7.42. Section 7 gives a direct proof and extracts a bound from finite strategy memory.

The time bounds below include the explicit output. Both inputs to separation use the same alphabet and direction set.

| Explicit tables | Index | Separation |
| --- | --- | --- |
| Parity | Fourfold exponential | Threefold exponential |
| Rabin | Fivefold exponential | Fourfold exponential |

For separation the parity bound still applies if only the positive input is Rabin. With a promised guidable parity presentation the index bound is threefold exponential, or doubly exponential for a fixed bound on the number of distinct source priorities. For every fixed interval containing an even priority, the index problem is EXPTIME-hard already on full binary trees. Binary refers to the two directions. The nonempty alphabet is listed explicitly in the input. The optimal decision complexity remains open in general.

On binary trees the Büchi test for a language and its complement decides weak monadic second-order definability. The complement presentation from the first test can be reused. If one of two languages is given by a nondeterministic Büchi automaton, weak separation reduces to a Büchi separation test with that language on the negative side. For two disjoint Büchi automata a positional direction strategy gives a weak alternating separator with at most the product of their completed state counts.

## Quantitative refinements

The proof of Lemma 5 tests for a return to a previous product without guessing the cut. For a winning strategy with $q_{\mathrm{str}}$ reachable configurations at round boundaries, the bound is $2(c_m q_{\mathrm{str}}-1)$. The factor $c_m$ depends only on the stable classes of the matrix monoid. Bounding increments before the first reset separately gives a multiplier of at most 1 + r(r + 1)/2 for a stable class of size r. For z monoid elements and V public round-boundary vertices, 2(V·6ᶻ − 1) suffices in the word game. Splitting the play into intervals of rounds avoids multiplying the strategy size once per unstable class.

Two special cases of separation make the cost of the positive input more explicit.

* For a fixed regular negative language, including its alphabet and directions, separation for a varying positive parity table reduces in polynomial time to a finite parity game. On positive instances the separator has polynomial size. A fixed bound on the number of positive priorities gives polynomial decision time. For each fixed interval containing an even priority there is a fixed negative language for which the converse reduction holds, even with disjoint inputs.
* Given a nondeterministic positive automaton $B$ and a total deterministic parity automaton $D$ for the **allowed** language, Section 10 decides separation for every interval by a parity game for pruning followed by polynomial graph searches. After pruning, writing a separator takes polynomial time for fixed interval length and at most singly exponential time in general. If the positive language lies in the allowed language and the product has $n$ reachable vertices, $n+1$ priorities suffice. A diagonal family shows why $n$ can fail.

  Write $u$ for the priority map of $D$, $O_D$ for its set of odd priorities and $k=|O_D|$ for their number. The Büchi construction uses thresholds in $O_D\cup\{\infty\}$. At every level of the recursion, $b(e)$ is the least $h\in O_D$ for which the endpoints of $e$ lie in one strongly connected component of the current subgraph restricted to $u\le h$. If no such $h$ exists, $b(e)=\infty$.

  The Büchi construction needs at most $(k+1)|Q_B||Q_D|$ states. Doubling this bound allows at most two choices per state and underlying product row, even when the number of directions varies. For fixed $D$ a linear number of states can be necessary. The co-Büchi construction needs at most $2|Q_B||Q_D|$ states.

Our [companion paper on independent counters](https://doi.org/10.5281/zenodo.25777255) builds on the response and word-game arguments. Its Theorem 1 also yields the decision tests via the Colcombet–Löding reduction and, for more directions, a binary coding. Section 7 adapts the interval argument from the [companion source](https://github.com/zxcipo753/uniform-decidability-multicounter-distance-parity-tree-automata) to the deletions allowed here. Section 9 uses a related guarded word game. All of these arguments are given in the manuscript.

## Formalization

The [Lean 4 development](https://zenodo.org/records/25762744) formalizes the main theorem, including witness construction, and the five numbered statements. The repository includes the archive in `formalization/`. In `Parity/Uniform.lean`, the theorem `finite_input` takes a finite table, a positive number of directions, either state priorities or a family of Rabin pairs, and ordered natural endpoints. Both a positive decision and success of the constructor are equivalent to feasibility. Every returned table recognizes the original language and uses only priorities in the interval. The development also constructs the guidable presentation.

The archived proof of Lemma 2 uses the stated cap $3s+2$. Section 3 gives the smaller cap $s-1$. The archived proof of Theorem 4 uses different copy counts and three segments per width increment. Section 5 of this manuscript uses two segments. A single smaller graph serves both waiting nodes and the active set Z. An old secondary body can continue into waiting.

For Lemma 5 the archive recognizes explicit factorizations and uses a parity test on recurrent returns. An invalid candidate row goes to a rejecting sink.

After a positive decision, the formal constructor searches encodings of finite tables. Their type enforces the upper endpoint. The search checks the lower endpoint and both language inclusions. Section 6 searches through increasing approximants. Section 7 computes a sufficient cap directly. Both constructions satisfy the same output specification.

The paper proves the sharper estimates, including the cap linear in $q_{\mathrm{str}}$, the simplified monitor and word-game tests, separation and its graph criteria, weak definability and the time bounds. These arguments lie outside the archived Lean proofs. We claim no running-time bound for the formal search. The general procedures have not been benchmarked.

### Source correspondence

[The statement map](formalization/verification.json) lists the historical and current line ranges separately, along with digests of the two sources, the six statement blocks, the programs and the unchanged archive. The original Lean kernel records concern the archived proof. The archive’s own verifier checks historical source digests and will reject the revised manuscript as a whole. Identical statements do not certify revised arguments. The hypotheses in the surrounding text matter, in particular the use of a guided pair in Lemma 1.

From the repository root, the following Python code checks the [source digest](formalization/manuscript.sha256), archive, program and six statement ranges. For a direct comparison, first save the [historical manuscript](https://zenodo.org/records/25762744/files/main.tex?download=1) as `history/archived.tex` in a fresh subdirectory. The archive verifier checks the historical digest of any `verify.py` beside that file.

```sh
python3 -B -W error - <<'PYTHON'
from hashlib import sha256
from pathlib import Path
import json

root = Path("formalization")
record = json.loads((root / "verification.json").read_text(encoding="utf-8"))

def checked(path, key):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == record[key]
    return data

def statements(data, key):
    lines = data.splitlines(keepends=True)
    blocks = []
    for entry in record["statements"]:
        a, b = entry[key]
        block = b"".join(lines[a - 1:b])
        assert sha256(block).hexdigest() == entry["sha256"]
        blocks.append(block)
    return blocks

assert (root / "manuscript.sha256").read_text().strip() == record["manuscript_sha256"] + "  main.tex"
checked(root / record["archive_filename"], "archive_sha256")
checked(Path(record["verifier_filename"]), "verifier_sha256")
new = statements(checked(Path("main.tex"), "manuscript_sha256"), "lines")
assert len(new) == 6
assert sha256(b"".join(new)).hexdigest() == record["statement_blocks_sha256"]
print("Current statement digest", record["statement_blocks_sha256"])
history = Path("history/archived.tex")
if history.exists():
    old = statements(checked(history, "archived_manuscript_sha256"), "archived_lines")
    assert old == new
    print("All six statements match the historical source byte for byte.")
PYTHON
```

To inspect the original records, extract the checked archive into an empty `bundle` directory. The extraction command requires Python with LZMA support and the `tarfile` data filter.

```sh
python3 -m tarfile --filter data -e formalization/*.tar.gz bundle
python3 -B -W error bundle/verify_artifact.py
```

If the historical source is present, `python3 -B -W error bundle/verify_artifact.py history/archived.tex` checks it against the recorded signatures. See `bundle/SCOPE.md` for the theorem hypotheses and `bundle/README.md` for kernel replay instructions.

## Finite checks

The program uses only the Python standard library and requires assertions to be enabled.

```sh
OMP_NUM_THREADS=1 python3 -B -W error verify.py
```

The tests cover marked events, monitor graphs, paired cycles and adjacent indices. At caps 1 through 64 they check the voluntary-tick example in Section 5, including the infinite restart cycle introduced by borrowing replies at the smallest count. Assuming the local rank inequalities, they compare the shared smaller graph with a two-segment variant using a fresh waiting body and the archived three-segment construction.

The exhaustive two-state matrix tests omit priorities. Separate tests on generated monoids with priorities check permitted emissions, uniqueness of return products and absorption at interior cuts. Extremal one-coordinate examples exercise the two simultaneous cost estimates.

Other tests compare priority bands with the guarded condition on periodic streams, compare the two-priority graph criteria with closed walks and check transmission of bounds on three-child rows. In the four-state example of Section 10.2, a Büchi fixed-point calculation checks both children. All eight configurations win with the minimum restricted to the odd priorities of the deterministic automaton. None wins if the minimum ranges over all odd integers while the available thresholds stay fixed.

The interval tests compare the component recursion with enumeration of cyclic vertex sets in small graphs and test nested alternating priorities on a chain. The program neither implements the decision procedure nor proves the general bounds.

The bibliography is embedded in [main.tex](main.tex).

## Citation

Qian Peng and Peiwei Wu. *The Nondeterministic Rabin–Mostowski Index Problem on Infinite Trees Is Decidable*. Preprint, 2026. [Zenodo](https://doi.org/10.5281/zenodo.25755157) · [Project repository](https://github.com/zxcipo753/uniform-decidability-nondeterministic-rabin-mostowski-parity-index)
