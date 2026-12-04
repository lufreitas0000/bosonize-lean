Owning milestone: V1-S9

# Current sprint — proof status reconciliation / scoped handoff

**No new proof implementation authorized by this document.** Existing `adaptative_roadmap.md` is the canonical **adaptive roadmap**, and its historical S1–S10 text contains dated snapshots. The workspace owner's 2026-11-14 maximalist backlog §5.1 (L456–468) is a *planning input*, not proof of an active S9 or a current head/compile receipt.

## Scope and status ambiguity

The checked default branch contains the S5 acceptance receipt in `docs/plans/v1-s5/` and later S6 planning and checkpoints, but the root roadmap still starts with a 2026-10-19 S5 summary. The hub cockpit proposes later S9/CH21 work. Neither a chapter manuscript draft nor an agent success message is a Lean-kernel proof; current frozen Core, explicit locks and named-module axiom audits must be inspected on the intended development branch before making the next sprint active.

## Current bounded administrative objective

- Reconcile current `main`/active worktree/branch evidence against S6/S7/S8/S9 claims without editing frozen Core, theorem statements, or source coverage contracts.
- Preserve the A–B–C Phase A theory / Phase B proof / Phase C independent review and promotion procedure; no future S number is activated here.
- Map the original §5.1 TODOs in [source crosswalk](docs/SOURCE_BACKLOG_RECONCILIATION.md) to the existing adaptive roadmap or [BACKLOG.md](BACKLOG.md) when exploratory.
- Preserve [LOG_DISCOVERY_AND_PIVOTS.md](LOG_DISCOVERY_AND_PIVOTS.md) exactly, including its historical mixed four-column and five-column table entries; use the governance helper for explicitly authored **new five-column rows** after structural review.

## Gates and next action

First read the actual relevant `docs/plans/` and Core interface locks for the selected CH21/CH20b task; obtain independent specification review and an exact frozen statement before code changes. A green generic build does not establish that a missing/unimported module compiled, and `sorry`/new axioms are not legitimate success substitutes. Return an evidence-backed status decision before any new proof sprint.

## Exact Next Step
- `QMB-P1B-04b` (`Bosonize/Core/CoupledWire/*` + `BosonizeLab/`, `54/54` `core_locks.json`), `QMB-P1C-02` (`docs/spec/stub_locks.v2.json` strict freeze across all `59` files / `1,845` headers / `1,837` commands; `make lock-check` and `./scripts/ci.sh` PASS with `BosonizeStubs/Ch21*.lean` frozen in-place), and `QMB-P1F-02` (`IDEA-001` CH19–CH21 4-carrier source-coverage residual ledger + `IDEA-004` `12/12` `concrete_bogoliubov_witness` verification & CH18–CH21 witness audit in [`docs/plans/v1-s9/ch19_ch21_source_coverage_and_witness_audit.md`](docs/plans/v1-s9/ch19_ch21_source_coverage_and_witness_audit.md), `0` `.lean` or lock edits) are complete.
- Pending `⭐ PI` human Phase C review: audit and promote `BosonizeStubs/Ch21*.lean` (`383` audited exported declarations) into `Bosonize/Core/`, refresh post-Phase-C pedagogy disclaimers (`notes/latex/chapters/sections/21.1`–`21.4.tex`, `notes/md/ch21_spinful_models.md`, clarifying `21.3.tex:606` `[C4]` citation of `thm:ch19-exponent-dictionary`), and close V1 release audits before transitioning to Version 2.
