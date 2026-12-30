# Uniform Decidability of the Nondeterministic Rabin–Mostowski Parity Index Problem for Regular Languages of Infinite Trees

Qian Peng and Peiwei Wu  
December 29, 2026

Corresponding author — Qian Peng, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff) · [Archived preprint](https://doi.org/10.5281/zenodo.25755157)

## Decision and construction

For a finite nondeterministic parity or Rabin automaton on full infinite trees and natural numbers i ≤ j, one algorithm decides whether an equivalent nondeterministic parity automaton exists with priorities in [i,j]. It constructs one on every positive instance. The direction set is finite, nonempty and part of the input. A transition selects one tuple for all children. Rows may be repeated or missing. The largest recurrent priority on each branch must be even. No bound on the number of target states is given.

Theorem 4 compresses refutations of acceptance. For any prescribed cap, a refutation at a sufficiently large cap yields one at the prescribed cap with a computable number of copies per position independent of both caps. Lemma 5 decides whether a single strategy and cost bound suffice in a finite word game. Each outcome may have its own accepting run. This decision statement specializes Colcombet’s Proposition 7.42. Section 6 gives a direct proof and extracts a bound from finite strategy memory.

The [archived manuscript](https://zenodo.org/records/25762744) contains the uniform decision and construction theorem. This text sharpens the estimates in its proofs and develops separation and running time in Sections 7.3 and 7.4. On explicit parity tables the time upper bounds are fourfold exponential for the index problem and threefold for separation, including construction. Rabin tables add one exponential in each case. With a promised guidable parity input the index bound is threefold exponential, or doubly exponential for a fixed bound on the number of distinct source priorities. A gap remains to EXPTIME-hardness of the general index problem on binary trees for fixed intervals containing an even priority. Our [companion paper on independent counters](https://doi.org/10.5281/zenodo.25757615) builds on the response and word-game arguments. The proof here is independent of that extension.

## Formalization

The [archived Lean 4 development](formalization/Parity-lean4-e2e-v103.tar.gz) proves the five numbered statements and the unnumbered main theorem. In `Parity/Uniform.lean`, `Parity.Pipeline.finite_input` takes a finite table, a positive number of directions, either state priorities or a family of Rabin pairs, and ordered natural endpoints. Both a positive decision and success of the constructor are equivalent to feasibility. Every returned table recognizes the original language and uses only priorities in the interval. The construction of the guidable presentation is included.

Lemma 2 is proved at the stated cap 3s + 2. Theorem 4 uses different copy counts and three segments per width increment. Lemma 5 uses a parity test on recurrent returns. An invalid candidate row goes to a rejecting sink. After a positive decision, the formal constructor searches encodings of finite tables. Their type enforces the upper endpoint. The search checks the lower endpoint and both language inclusions. Section 7 instead tests increasing approximants or computes a sufficient cap directly. Both constructions satisfy the same output specification.

The sharper estimates, monitor simplifications, separation and elementary time analysis are mathematical arguments outside the recorded Lean proofs. No runtime bound for the formal search is claimed. The general procedures have not been benchmarked.

### Source correspondence

[Source correspondence](formalization/verification.json) records the digests of this source, the archived source, their six identical statement blocks and the original bundle. The bundle is unchanged. Its internal verifier accepts only the historical manuscript digests it lists. It will reject this source as a whole. The correspondence file documents a comparison of statements and does not extend the recorded kernel runs.

To inspect the bundle in a new directory with Python 3.12 or later and LZMA support, first check the distribution and then run

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -m tarfile --filter data -e formalization/Parity-lean4-e2e-v103.tar.gz bundle
python3 -B -W error bundle/verify_artifact.py
```

For the historical statement check, download [the archived source](https://zenodo.org/records/25762744/files/main.tex?download=1) as `archived.tex` beside this README. Supply that file to the archive verifier. The two lines printed by the loop should have the same digest.

```sh
python3 -B -W error bundle/verify_artifact.py archived.tex
for source in archived.tex main.tex
do
  sed -n '44,46p;97,99p;150,152p;183,190p;208,210p;433,442p' "$source" | shasum -a 256
done
```

The hypotheses in the surrounding text matter. In particular, Lemma 1 concerns the run induced by a guide. See `bundle/SCOPE.md` for the formal assumptions and `bundle/README.md` for replay instructions.

## Finite checks and typesetting

The standard-library program runs with Python 3.8 or later and assertions enabled.

```sh
python3 -B -W error verify.py
```

It checks small instances of the monitor, paired cycles, the original rank transfers, counter profiles and the failure of a minimum-count projection. It assumes the local rank guarantees and uses the three-segment construction. The matrix checks omit priorities. The program does not implement the decision procedure or certify the new estimates.

The bibliography is embedded in the source. To build the PDF with Tectonic, use

```sh
SOURCE_DATE_EPOCH=1798502400 tectonic -X compile main.tex
```

## Citation

Qian Peng and Peiwei Wu. *Uniform Decidability of the Nondeterministic Rabin–Mostowski Parity Index Problem for Regular Languages of Infinite Trees*. Preprint, 2026. [Zenodo](https://doi.org/10.5281/zenodo.25755157) · [Project repository](https://github.com/zxcipo753/uniform-decidability-nondeterministic-rabin-mostowski-parity-index)
