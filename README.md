# The Nondeterministic Rabin–Mostowski Index Problem on Infinite Trees Is Decidable

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25755157
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25795657 (v1.2.1, 29 December 2026)
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/uniform-decidability-nondeterministic-rabin-mostowski-parity-index

## Mathematical Scope Summary

Decides whether the tree language recognized by an arbitrary nondeterministic parity or Rabin automaton over a finite nonempty direction set admits an equivalent nondeterministic parity automaton using priorities in any valid natural interval `[b, d]` with `b <= d` (`∀ (bd : b <= d), decision b d A = true <-> Feasible (language A) b d`), together with simultaneous pumping, monitor correctness, and response-width bounds.

## Structure

- `Parity/` and `Parity.lean`: Lean 4 proof development in this repository (`Lean 4.35.0`, pinned `mathlib4`).
- `ParityChallenge.lean`: standalone theorem/definition interface importing Mathlib only and declaring `ParityChallenge` targets (`sorry`-stubbed for `lake comparator`).
- `ParitySolution.lean`: solution module re-exporting `Parity`.
- `comparator.json`: machine comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: structured metadata, scope boundaries, and known gaps (Palomar schema v0.4 profile preserving author ORCID fields and `background` source relations).

## Exported Challenge Targets (6)

- `Parity.Pipeline.uniform_decision`: Uniform Boolean decision equivalence for both parity and Rabin inputs over `[b, d]` (`b <= d`).
- `Parity.Pipeline.parity_decision`: Boolean decision equivalence specialized to parity inputs over valid `[b, d]` (`b <= d`).
- `Parity.simultaneous_pumping`: Lemma 1: branch pumping bound `k <= card Q * card R` for fixed whole-row guide.
- `Parity.monitor_sound`: Lemma 2 soundness: preserved winning condition at every cap along initialized runs.
- `Parity.monitor_complete`: Lemma 2 completeness: shared successor monitor run on accepted trees with priorities in `[0, 3s+2]`.
- `Parity.response_width`: Theorem 4: finite-table bounded invariant transfer from cap `N >= F(w, n)` down to `n`.

## Alignment & Exclusions

Every target explicitly enforces `b <= d` where `[b, d]` is used. Constructive witness extraction (`construct`, `uniform_index`, `finite_input` via `Encodable.choose`), Corollary 3, Lemma 5 (`turn_decision`, `word_decision`), unnumbered claims, and EXPTIME-hardness are outside Comparator targets (`Parity/` + `ParitySolution.lean` supply all formalized proofs in this repository).

## License

This Lean 4 repository branch is licensed under the [MIT License](LICENSE). The companion manuscript remains under CC BY 4.0 at Zenodo.
