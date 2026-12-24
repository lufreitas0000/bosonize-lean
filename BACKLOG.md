# Research idea backlog — bosonize-lean

**Scope:** uncommitted or explicitly deferred mathematical directions, not the version-1 execution milestones already contained in [adaptative_roadmap.md](adaptative_roadmap.md). [Current sprint brief](CURRENT_SPRINT.md) records only the reconciliation gate. All proof acceptance and frozen interfaces remain in their own Core/contracts/verification sources.

## IDEA-001 — Finite-dimensional source-coverage residual ledger
Status: audited (QMB-P1F-02 — CH19–CH21 4-carrier ledger published; out-of-V1 extensions preserved open)
Source: original cross-project backlog §5.1 CH19–CH21 manuscript and literature tasks; existing [book/source coverage plan](docs/BOOK_AND_SOURCE_COVERAGE_PLAN.md).
Question: which requested source claims have a proved finite-dimensional regulator interpretation with explicit residual, rather than only an analogy or inclusion in a manuscript draft?
Evidence: completed CH19–CH21 four-carrier (`[C1]`–`[C4]`) source-coverage & regulator-residual ledger across `miranda_2003`, `von_delft_schoeller_1998`, `senechal_1999`, and selected `giamarchi_2004` in [ch19_ch21_source_coverage_and_witness_audit.md](docs/plans/v1-s9/ch19_ch21_source_coverage_and_witness_audit.md) (`main @ 41ceedd4ea50`, flagging `21.3.tex:606` `thm:ch19-exponent-dictionary` as `[C4]` and keeping Miranda XV / vDS §10 / Sénéchal §2,§7,§8,App. A / Giamarchi non-selected sections explicitly outside V1).
First check: closed for CH19–CH21; any future extension outside V1 requires a separate reviewed extension card.

## IDEA-002 — Standalone version-2 comparison with finite-QMB
Status: deferred
Source: `adaptative_roadmap.md` version 2 and original §5.1 finite-QMB/CH21 linkage.
Question: which theorem carriers and finite regularizations can be translated to finite-QMB without breaking existing V1 theorem statements and publication?
Evidence: roadmap proposes a later version; no automatic dependency or accepted translation result.
First check: assemble a theorem/assumption/carrier map with no Lean refactor.
Trigger: separately accepted V1 exit and owner authorization.

## IDEA-003 — Locality, RG and functional-integral extensions
Status: deferred
Source: original §5.1 "(Deferred) Review paper and locality/RG/functional-integration project".
Question: define a meaningful finite-regulator theorem or controlled continuum hypothesis; avoid asserting CFT/RG validity from a formal bosonization dictionary alone.
Evidence: speculative separate research program, not V1 release gate.
First check: exact smallest finite model and a falsifiable finite-volume comparison before accepting a broader outline.
Trigger: owner chooses a new non-V1 scope.

## IDEA-004 — Concrete non-vacuity carrier witnesses
Status: resolved (QMB-P1F-02 — 12/12 `concrete_bogoliubov_witness` conjuncts verified in frozen Core)
Source: original §5.1 `concrete_bogoliubov_witness` pending conjunct; `docs/plans/` proof receipt history.
Question: is the exact original statement still open at the current branch, and would a finite explicit witness establish *nontriviality* without weakening theorem hypotheses?
Evidence: closed by live kernel inspection of frozen [Bosonize/Core/Ch18Bogoliubov.lean](Bosonize/Core/Ch18Bogoliubov.lean#L792-L925) (`h = 8, M = 2, K = 2, m = 2, (v1, v2, u, c, s) = (17, 15, 8, 5/4, 3/4)`): all `12/12` conjuncts (`part1`..`part12`, including Part 8 `dressedModeNumber ≠ 0`) are proved with `0` `sorry` and standard axioms only (`audit_axioms.py` `55/55` PASS), paired with the complete CH18–CH21 & `CoupledWire` non-vacuity witness table in [ch19_ch21_source_coverage_and_witness_audit.md](docs/plans/v1-s9/ch19_ch21_source_coverage_and_witness_audit.md) (zero `.lean` or lock edits).
First check: completed (`core_locks.json` `54/54` & `stub_locks.v2.json` `59/59` preserved byte-exact).
Trigger: closed by theorem-status reconciliation; no new Lean task needed.

## Planned milestones NOT copied as IDEA entries

The original §5.1 CH20b, CH21 S9, S7/S8 and editorial-review waves remain in the established adaptive roadmap and chapter plans; their status is branch-specific and separately review-gated. Do not preassign new T IDs or claim manuscript text equals a promoted kernel proof.

*(Wave-4A Track E linkage, `2026-12-24`: V1 S7/S8 editorial closure—including resolving the `[C4]` flag at `21.3.tex:606` `thm:ch19-exponent-dictionary`—is sequenced ahead of `NP-001` [`IDEA-002`] and `NP-002`.)*
