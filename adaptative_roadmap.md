# Adaptive roadmap and Kanban pipeline

> **Live V1-S9 Reconciled Pointer (`2026-12-04`, `main @ 41ceedd4ea50`, `QMB-P1F-02`):** `Bosonize/Core/` now holds `54` frozen Core modules (`44` V1 + `10` pinned-Mathlib4 `CoupledWire` + `20` quarantined `BosonizeLab` witnesses), all `5` `BosonizeStubs/Ch21*.lean` Phase B modules (`383` exported decls) are frozen in-place in `59`-file [`docs/spec/stub_locks.v2.json`](docs/spec/stub_locks.v2.json) (`stub_lock.py --check --strict` PASS) awaiting human Phase C promotion, and [`docs/plans/v1-s9/ch19_ch21_source_coverage_and_witness_audit.md`](docs/plans/v1-s9/ch19_ch21_source_coverage_and_witness_audit.md) closes `IDEA-001` & `IDEA-004` (`12/12` `concrete_bogoliubov_witness` verified in frozen Core). See [`KNOWLEDGE_MAP.md`](KNOWLEDGE_MAP.md); historical S5/S6 sections below are preserved verbatim as dated checkpoints.

> **Current scoped S6 status — 2026-10-25: Phase C complete and locally accepted.**
> Both concrete lower bounds and all six S6 theorem contracts are proved. The
> reviewed source is promoted as `Bosonize/Core/V1S6PhysicalFields.lean` with
> zero placeholders/warnings; the complete 74-declaration dependency audit,
> independent proof/migration/pedagogical reviews, strict locks and full local
> CI pass. All 43 previous Core files are preserved (44 total). See the
> [S6 acceptance receipt](docs/plans/v1-s6/phase-c-acceptance-2026-10-25.md).
> Earlier S6-active/pending statements below are historical and superseded by
> this scoped update. Stop after S6: S7/S8, CH21, finiteQMB integration, push
> and release are outside this authorization.


Updated: 2026-10-19. **V1-S5 Phase C complete and accepted.** Four modules are promoted and frozen: 43 proved theorems, 65 directly audited declarations (including the Budget abbreviation), zero placeholders and warnings. Independent proof/migration/pedagogical reviews, strict locks and full local CI pass. All 39 prior Core sources are preserved (43 total). See [the S5 acceptance receipt](docs/plans/v1-s5/phase-c-acceptance-2026-10-19.md). S6 is the next planned sprint; stop after S5 and do not begin S6 under this authorization. Earlier status and stop snapshots below are historical.

This is the overall project pipeline; it does not replace the A–B–C process inside each chapter. Follow [the formalization strategy](docs/strategy.md), [project principles](.agents/rules/bosonize_principles.md), [chapter drafting](.agents/workflows/start_chapter.md), [interface lock](.agents/workflows/lock_stub.md), and [promotion](.agents/workflows/freeze_chapter.md) procedures. The requested execution policy for the next implementation is external-first (historical Jules retired Nov 2026; active batches route via `agentctl`/approved pools), with no default Antigravity author/reviewer or desktop-subagent fallback. Skills/rules and the direct judge entrypoints now enforce that default policy within the controller; the desktop account itself remains outside its control.

## Current focus and version boundary — 2026-10-17

The latest user instruction pauses new Lean implementation: reconcile current
status/Git records and prepare independent theoretical review prompts first.
The earlier sequential A–B–C authorization remains a future plan, not permission
to skip this theory gate. The [CH20 question register](docs/plans/ch20-theory/README.md)
defines the open questions; no web response is an accepted theorem or interface.

Version 1 remains completely standalone. Its exit is the agreed CH20 completion
scope, finite CH21 through Phase C, and R6–R9 closure checks. Finishing CH21 R&D
sets the final chapter scope; proof acceptance and the release audit still follow.
Resolve each CH20 question by an accepted construction, a reviewed obstruction,
or an explicit scope decision. Do not promise that every proposed equivalence is true.

Version 2 is a later complete refactor built on finiteQMB. Do not add a finiteQMB
dependency, reorganize frozen Core or design migration code during version 1.
Preserve a theorem/assumption/carrier map to support that future migration.

The current master includes CH01–21 and A04–A10 appendix files, with A01–A03
topics in the narrative. CH19's replacement and CH20–21 sections are included.
Manuscript inclusion, independent prose review, Lean promotion and publication
are distinct statuses; consult the source graph and import manifest separately.

## Baseline and mathematical scope

At reviewed commit `05c25e4`, CH01–CH18 and their implemented support were promoted into 31 frozen Core modules. On 2026-10-16, CH19/A08's 62 Phase B contracts passed fresh post-migration audits and were promoted as `Bosonize/Core/A08OscillatorStates.lean` and `Bosonize/Core/Ch19Correlations.lean`; the fresh evidence and review are in `note/ch19_phase_c_validation_2026-10-16.md`. CH20's 64 reviewed finite contracts are promoted and frozen in Core after local Phase C audits, full CI and independent pedagogical review. CH21 has an R&D proposal but no accepted Lean interface in the current checkout; the historical 47-contract count is not an acceptance count. CH20b remains a separately scoped dependent package. Thus 21 planned chapter notes do not mean 21 completed Lean chapters.

Current baseline: 34 frozen Core files, 1,079 theorem/lemma declarations and
1,093 frozen commands. On 2026-10-17 the strict interface guard, Core guard and
`lake build Bosonize BosonizeStubs` passed (3,421 jobs). Acceptance-time axiom
and independent review receipts remain in the CH19 and CH20 validation reports.
The [CH20 main-merge receipt](docs/verification/ch20-main-merge-20261016/receipt.json)
supersedes the earlier local-only/no-push checkpoint. Historical reports retain
their original counts and scope; they are not current global totals.

The 21 chapter notes, A01–A10, and proof suggestions have a historical reconciled source baseline described in [the completion ledger](note/notes_review_completion_2026-10-09.md). That checkpoint is not a section-by-section proof of coverage of Miranda, von Delft–Schoeller, Sénéchal, or Giamarchi. A current literature-to-result coverage ledger is a remaining release gate.

Use exact finite-dimensional, polynomial, and explicitly specified algebraic constructions. Keep the finite CAR model separate from the uncompressed CCR/charge model and its coefficientwise series vertices. No analytic limit or formal substitution t=1 is implicit. Numerical-margin-only finite Mattis–Mandelstam equality remains a research candidate; the approved Chapter 14 target is the conditional cyclic-span criterion. Compactification, thermodynamic gaps, and new non-Abelian or refermionization programs belong to an optional research backlog with their own reviewed scope.

The user's requested finite-dimensional regularized literature coverage is the completion objective. Existing polynomial CCR and formal-series helpers are not themselves finite-dimensional realizations of all those claims. Any source topic lacking a verified finite construction or a proved finite comparison/residual remains a coverage gap. In particular, the historical optional-backlog sentence above does not silently exclude source sections needed for the newly requested comprehensive coverage. Assess these gaps explicitly before deciding which need an extension to the canonical 21 chapters.

## Remaining work and release gates (2026-10-15)

The detailed [book and source-coverage plan](docs/BOOK_AND_SOURCE_COVERAGE_PLAN.md) defines the reader, appendix integration, finite-model distinctions, source inventory and separate AQFT decision. The shared infrastructure design and lessons are recorded in the workspace hub at `orchestrator/docs/EXTERNAL_PIPELINE_V4_PLAN.md`; the project index is [here](docs/EXTERNAL_PIPELINE_PLAN.md). I0–I2 is implemented and validated offline; the remaining milestones are pending. See [the sprint checkpoint](note/infrastructure_i0_i2_completion_2026-10-15.md).

| Milestone | Required work | Exit evidence / dependency |
| --- | --- | --- |
| R0 — Preserve and establish scope | Inventory/hash ignored drafts, review records and LaTeX; prepare a sanitized Git-visible checkpoint and reference coverage ledger; resolve notation policy. | No lost private drafts; every source section has a status; no automatic publication of transcripts. First implementation slice may be infrastructure-only. |
| I0–I2 — General external task infrastructure (offline complete) | Reconcile agent instructions; task identities, budgets, author ownership, Jules document patches, OpenAI review transport, isolated deterministic verification, complete receipts. | Offline browser/Jules/API and mutation tests passed; the bounded live trial remains I3. No Antigravity fallback, no paid OpenAI substitution. |
| R1 — CH18/documentation issue sprint | Correct cutoff positivity qualification, commutator transcription, vacuum scope, current signs/direction, Sugawara ordering and stale status/provenance. | Independent external review; exact before/after source references; unchanged frozen Core unless a separately reviewed issue demonstrates a defect. |
| R2 — CH19/A08 Phase C | Done 2026-10-16. Promoted 62 accepted contracts with pedagogical and migration review. | [Validation](note/ch19_phase_c_validation_2026-10-16.md); commit recorded after scoped integration. |
| R3 — CH20 finite order parameters and duality | Phase C complete; frozen Core and integrated into main history. | Byte-identical promotion; 159-declaration fresh source audit and 91-public-declaration Core aggregator audit, strict locks, 34 Core hashes, full CI and independent pedagogical review pass. See [validation](note/ch20_phase_c_validation_2026-10-16.md) and the subsequent [main-merge receipt](docs/verification/ch20-main-merge-20261016/receipt.json). |
| R4 — CH20b/A08–A09 dependent bridge | Assess missing Wick moments, formal vertices, algebra/state transport and finite compressed comparisons; freeze/prove only independently reviewed targets. | CH19 support; exact carriers, degree/budget hypotheses and residuals; no analytic evaluation or automatic finite-CAR equality. |
| R5 — CH21/A09–A10 | Design and independently review one current interface; derive its contract count from that artifact; prove spin/charge, parity, Cooper and Umklapp obligations; review deferrals. | A–B–C gates; actual leakage coefficient and witnesses; no inference of a thermodynamic Mott gap from a charge shift. |
| R6 — Canonical Lean closure | Whole-project placeholder, axiom, dependency, lock and source-adequacy audit; check all required support obligations, not just module counts. | CH01–21 and necessary subpackages accepted; reproducible local/CI checks and local/remote equality at the release commit. |
| R7 — Detailed book | Integrate supporting mathematics into the 21-chapter narrative; write all proofs, prerequisite explanations and finite constructions; revise existing drafts and complete later ones. | Per-batch external review, source-to-theorem map, full PDF, strict reference/notation checks, proof-preserving review. More than 200 pages is acceptable; no target maximum. |
| R8 — Literature coverage closure | Close or explicitly decide every Miranda/vDS/Sénéchal section and the selected Giamarchi sections; implement needed finite extensions under new reviewed scope. | Exact source/claim/finite-model/Lean/book ledger. R6 alone does not establish comprehensive literature coverage. |
| R9 — Release | Final consistency and PDF layout review, bibliography/source attribution, clean reproducible checkout, committed/bookmarked evidence and GitHub synchronization. | Book and formal scope agree; no hidden required drafts; release statement lists exact verified coverage and unresolved limits. |
| Backlog — Review paper | A separate concise academic review derived from the accepted book and result map. | Start after book/formal closure; no second exposition maintained during current completion. |
| Separate future project — Locality/RG/functional integration | Preserve private AQFT proposal; scope a standalone follow-up after canonical stabilization. | Not a dependency of this release. Any genuine upstream correctness finding is triaged now, without importing the whole research program. |

Order: establish scope and the minimal external workflow, use the CH18 repair as its first real document trial, then CH19 C → CH20 finite part → dependent bridge → CH21 → formal closure. Book batches may follow stable promoted material. Literature inventory starts early so missing coverage is found before the final book; extensions are explicitly scheduled, not hidden until release. One primary theorem package and at most one independent book batch are active after authorization.

## Kanban board and work in progress

The board is a Markdown status table, maintained in this file. A card is a chapter, a supporting lemma package, or a dedicated issue sprint. Record owner, dependencies, current phase, evidence/commit, next action, and blockers. A board is coordination documentation; it does not implement an autonomous scheduler or authorize agents to create tasks or contact other threads.

| Column | Entry and exit rule | Work-in-progress policy |
| --- | --- | --- |
| Backlog | Named goal, source references and dependencies; no promise that its original claim is true. | Ordered by dependency and impact. |
| Ready | Dependencies available; scope, carrier, target and acceptance criteria agreed. | Keep a small queue; start only authorized work. |
| Active A/B/C | Execute one chapter's current phase and record its exact gate. | One primary chapter at a time; independent read-only/helper subtasks may run within authorized scope. |
| Review | Concrete signatures/correction ready for independent agent review; unresolved ambiguity goes to the human. | Record reviewer identity, exact source hash, findings/resolution and pass/revise/escalate verdict. |
| Blocked / issue sprint | Explain the exact obstruction, affected files, checkpoint and resume condition. | Halt affected implementation; continue independent authorized work. |
| Done | Completed artifact and passing evidence committed; phase completion is distinguished from chapter completion. | A chapter is Done only after Phase C. |

Current board snapshot (counts within older completed cards are historical evidence, not current global totals; the remaining-work table above owns the next actions):

| Card | State | Phase | Dependencies / evidence | Next action |
| --- | --- | --- | --- | --- |
| CH01 — Lattice/band | Done | C complete | Frozen Core; direct compile and 20-lemma axiom audit passed. | Reuse positive Nyquist and existing band projection. |
| CH02 — Umbral operators | Done | C complete | Frozen Core; direct compile and 32-lemma axiom audit passed. | Reuse bundled periodic shifts/differences. |
| DOC — Source/suggestion reconciliation | Done | Documentation checkpoint | [Completion ledger](note/notes_review_completion_2026-10-09.md). | Reopen a specific card if compiler or proof evidence reveals an error. |
| CH03/A01 — Fourier | Done | C complete | Approved interface `73add90`; Phase B `40ff996`; 61 lemmas promoted into Core, fresh warning-free compile, 113-lemma Core axiom audit, native MCP diagnostics/goals, 69 guard tests and both builds passed; [A01 notebook](docs/companion/Bosonize/Core/A01FourierCharacters.md), [CH03 notebook](docs/companion/Bosonize/Core/Ch03Fourier.md). | Reuse frozen characters, normalization and Fourier transport; use the promotion commit as the next lock baseline. |
| CH04/A02 — Finite CAR and Fock carrier | Done | C complete | Initial interface `7a2da78`; reviewed cleanup `ddf9548`; 69 lemmas promoted into Core; fresh warning-free compile, 182-lemma Core axiom audit, native MCP diagnostics/goals, 69 guard tests, both guards and both builds passed. [A02 notebook](docs/companion/Bosonize/Core/A02CARHilbert.md), [CH04 notebook](docs/companion/Bosonize/Core/Ch04CARFock.md). | Reuse frozen basis/CAR/adjoints, number/parity and bilinears; use the promotion checkpoint as the current lock baseline. |
| CH05 — Lattice fermions | Done | C complete | Phase B `0abdb37`; 35 proved lemmas promoted and completely frozen; unchanged source bytes, fresh warning-free compilation, Core axiom audit and CI passed; [CH05 notebook](docs/companion/Bosonize/Core/Ch05Fermions.md). | Reuse Fourier CAR/inversion, parity, integer energies and sea witnesses; use the promotion checkpoint as the baseline. |
| CH06 — Local CAR net | Done | C complete | 54 proved lemmas promoted and completely frozen; only CH05 dependency import/context changed; locality and ordered matrix-unit/fullness proofs, native MCP checks and 271-lemma Core audit passed; [CH06 notebook](docs/companion/Bosonize/Core/Ch06LocalNet.md). | Reuse finite graded local net and global endomorphism algebra; review the new CH07/A03 Phase A interface. |
| CH06Ext — Boundary holonomy and transport | Done | C complete; frozen | 72 theorem proofs and 29 data declarations; corrected interface at `1a562b7`, Core source hash and [notebook](docs/companion/Bosonize/Core/Ch06Ext.md). | Reuse twisted fields/transport and the same-sea energy bridge in later chapters; review A03/CH07 next. |
| CH07/A03 — Sea and budgets | Done | C complete; frozen | 114 theorem proofs and 45 data declarations promoted to Core; interface `20ed09b`, Phase B `2b3186f`, imported through Bosonize. [A03 notebook](docs/companion/Bosonize/Core/A03EnergyBudgets.md), [CH07 notebook](docs/companion/Bosonize/Core/Ch07VacuumBudget.md). | Review CH08 Phase A: weighted oscillator constructions, grading and explicit finite-slice projection remainders; defer A04 to CH09–CH12. |
| CH08 — Algebraic boson Fock layer | Done | C complete; frozen | 62 proved theorem targets/43 data declarations; fresh standard-axiom audits, zero warnings/placeholders, 69 guard tests and both builds passed. Core now has 519 proved theorems in twelve modules. [Formal notebook](docs/companion/Bosonize/Core/Ch08Boson.md), [constructive lecture](notes/md/ch08_boson.md); independent pedagogical review passes. | Next scoped sprint: CH09 and the relevant A04 density support; prove the actual twisted-fermion density dictionary and admissible current margins before comparison with CH08. |
| CH09/A04 — Density kinematics | Done | C complete; frozen | 60 theorem proofs/21 data declarations; interface `e78c2d9`, proofs `918d145`; complete standard-axiom audits, zero warnings/placeholders, native MCP, 69 guard tests and both builds pass. [CH09 companion](docs/companion/Bosonize/Core/Ch09DensityModes.md), [A04 companion](docs/companion/Bosonize/Core/A04DensityKinematics.md); both complementary lecture updates independently reviewed. Core has 579 proved theorems in fourteen modules. | Next: CH10 restricted current relations with A04 edge action and verified right-suffix margins; then CH11 partitions/Gram/completeness and CH12 Sugawara. |
| CH10/A04 — Restricted current action | Done | C complete; frozen | 37 complete theorem proofs and six definitions; fresh standard-axiom Core audit, warning-free builds, 69 guard tests and independent pedagogical review PASS. Core now has 616 proved theorems in sixteen modules. [Review](note/ch10_phase_a_review_2026-10-10.md). | Reuse frozen restricted current action and right-suffix margins in CH11/CH12. |
| CH11/A04 — Partition counting and Haldane completeness | Done | C complete; frozen | 61 proved targets/15 complete data; interfaces `c788bb3`, proofs `0ae13df`, reviewed recurrence cleanup `ed3ad48`. Fresh 76-declaration standard-axiom audit, zero warnings/placeholders, both builds, 69 guard tests and independent lecture review PASS. [Validation](note/ch11_phase_c_validation_2026-10-11.md). | Reuse the explicit inverse and actual-density partition/budget bases. |
| CH12/A04 — Sugawara energy equivalence | Done | C complete; frozen | 26 complete proofs/5 data declarations, interface `f631d5b`, proofs `3019689`; fresh standard-axiom audits, warning-free builds and independent lecture review. Core now has 703 proved statements in nineteen modules. [Companion](docs/companion/Bosonize/Core/Ch12Sugawara.md). | Next: CH13 with relevant A05 typed Klein/sector support, preserving species twists and exact source/target budgets. |
| CH13/A05 — Joint species and Klein maps | Done | C complete; frozen | 53 complete theorem proofs,42 data constants; fresh standard-axiom audits, warning-free CI and independently reviewed lectures;21 Core modules/756 proved statements. [Review](note/ch13_phase_a_review_2026-10-11.md). | Next CH14/A05 conditional field support; preserve explicit twists, source/target budgets and residuals. |
| CH14/A05 — Conditional field criterion and finite exponentials | Done | C complete; frozen | 37 proofs and 20 data declarations; actual phase nilpotency, typed adjoints, holonomy, full ground expansion and cyclic comparison criterion. Independent lecture review passes. | Keep unconditional physical field–vertex comparison outside the verified claim. |
| CH15/A06 — Dual fields and lattice kernels | Done | C complete; frozen | 23 proved contracts and 15 data declarations; exact source/import migration, independent pedagogical review, fresh standard-axiom audits and CI pass. All 23 prior Core sources remain unchanged; Core now has 25 modules and 816 statements. [Validation](note/ch15_phase_c_validation_2026-10-13.md). | Reuse the frozen finite kernels and qualified actions; CH16/A07 completed its separately authorized A–B–C cycle; see the next card. |
| CH16/A07 — Normal ordering and field energy | Done | C complete; frozen | 19 proofs and 29 data declarations; exact symbol/Fourier collapse, factor-four energy, qualified errors and nonzero single-excitation witnesses. Independent reviews, fresh standard-axiom audits and CI pass; prior 25 Core sources unchanged. [Validation](note/ch16_phase_c_validation_2026-10-13.md). | Reuse the frozen finite results; CH17 is also promoted; reuse the accepted chain without reopening frozen sources. |
| CH17 — Luttinger models | Done | C complete; frozen | 37 proved contracts; finite g2/g4 Luttinger Hamiltonians on budget vectors, concrete witness; 107 standard-axiom audits, 30 Core hashes and CI pass. | Reuse in CH18 (dressed oscillators, Hamiltonian on budget). |
| CH18 — Bogoliubov transformation | Formal scope done; prose issues open | C complete | 34 proved contracts; promoted Core; 55 declarations freshly audited. [Audit](note/ch18_and_orchestration_audit_2026-10-15.md). | R1 issue sprint after authorization; preserve frozen contracts. |
| CH19/A08 — Correlations, states | Done | C complete; frozen | 62 contracts; fresh 90-declaration axiom audit, 62-declaration Bosonize aggregator audit, `make ci`, strict locks and independent pedagogy/migration review pass. [Validation](note/ch19_phase_c_validation_2026-10-16.md). | CH20b retains the general-orientation Wick and finite-comparison obligations; CH19 proves only the stated zero-squeeze scalar comparison. |
| CH20 — Finite order parameters and duality | Done | C complete; frozen | 64 original contracts; 159-declaration source and 91-declaration Core aggregator audits, strict locks, 34 Core hashes, full CI and independent pedagogical review pass. [Validation](note/ch20_phase_c_validation_2026-10-16.md). | CH20b formal-vertex/state transport remains separate. |
| CH20b — Formal vertices and comparison | Coverage gap | Not accepted | Dependent work explicitly deferred in CH20 source guidance. | R4; design finite comparisons without claiming uncompressed CCR is a finite model. |
| CH21/A09–A10 — Spin, leakage, SW | R&D proposal; no accepted Lean interface | Before accepted Phase A | [Current plan](docs/plans/CH21_PARALLEL_WEB_RND.md); historical stub counts are not current contracts. | R5 after the theory gate; retain actual finite witnesses and source-coverage obligations. |

A support appendix is read and implemented as needed alongside its dependent chapter; implementing every appendix before Fourier is unnecessary. Dates are review points, not promises about proof-search duration. Limit a sprint by an explicit goal and stopping condition; reassess at each completed chapter or issue resolution.

Revisiting unusual or redundant assumptions is a healthy, expected part of proof development. Check necessity, satisfiability and downstream use; propose concrete corrections when evidence supports them. Independently review exact active-staging interface corrections, preserve unrelated lock records, and repeat compiler and axiom checks. Ask the human for substantive ambiguity; existing Core remains immutable.

## The chapter A–B–C cycle

The user adopted the [automatic pipeline](docs/strategy.md) on 2026-10-09. Chapter development advances through A–B–C without routine confirmation. Another agent reviews Phase A and staging-interface amendments; the human decides only substantive ambiguity. Explicit phase-only/stop requests override the default. This changes the review/transition policy, not the mathematical validation criteria or chapter scope, and does not implement a background scheduler.

**Phase A — Draft, document and independently review.** Construct complete data and one-sorry theorem stubs, reconcile current sources/APIs, mirror the exact notebook, and validate elaboration/data axioms/preservation. A different agent reviews carriers, hypotheses, signs, margins, witnesses, compression and downstream contracts. Resolve deterministic findings, re-review changes, and record the final source hash, reviewer and verdict.

**Gate A→B.** A passing independent review plus Phase A evidence authorizes a scoped lock and committed baseline under the user's standing policy. Verify guards against that commit and proceed to proof work. A guard match is syntax preservation, not a mathematical review. Do not lock unrelated drafts or overwrite unexplained drift.

**Phase B — Prove and troubleshoot.** Replace reviewed proof bodies and preserve the locked interface. New helpers or unambiguous interface corrections need an exact diff and independent review before scoped baseline amendment. After three failures on an unchanged goal, get another agent's decomposition/diagnosis before trying a materially different approach. Ask the human only when a mathematical or scope choice remains ambiguous; report technical blockers without pretending completion.

**Gate B→C and Phase C — Audit, promote and freeze.** Require complete proofs, zero warnings/placeholders, fresh axiom audits and passing guards/builds, then promote and freeze in Core. Proceed automatically within authorized scope, with source/notebook coherence and standard-axiom evidence. Migrate reviewed sources/notebooks/aggregators, preserve old Core hashes, run CI and audit through Core. Update the corresponding pedagogical chapter/appendix note following [project principles](.agents/rules/bosonize_principles.md), retaining reference theory and adding the actual verified constructive explanation in natural mathematical language. Require independent review of the note, then commit and verify the code, companion and pedagogical checkpoint. Never silently rewrite existing Core or start an unauthorized next chapter.

## Discovery triage: local repair or dedicated issue sprint

A local tactic/API mistake, small proof decomposition, or clarification confined to one unlocked chapter stays on that chapter's card. Fix it, verify it, and update its notebook. If a local correction changes a locked interface, halt the dependent proof and use the existing interface-review gate even if it does not need a sprint.

Open a **dedicated issue sprint** when evidence shows a shared mathematical or interface issue affecting multiple notes/files or downstream contracts: a counterexample to a reused theorem, incompatible carrier/adjoint conventions, insufficient shared margin, missing state existence, or a main statement whose strategy fails because essential mathematics is absent. Routine tactic failures and timeouts do not demonstrate such an issue.

1. **Halt affected work and checkpoint.** Preserve completed proofs, capture the failing goal/counterexample, source versions, current locks and Git status. Do not keep proving downstream statements that rely on the disputed result or repair Core by weakening it.
2. **Create an issue card and note.** Use `note/issue_<id>_<topic>.md` with the suspected false/missing contract, exact evidence, affected chapters/appendices/suggestions/companions, dependency impact, alternative repairs, proposed lemmas and resume conditions. No issue file is created for a merely hypothetical problem.
3. **Run the focused sprint.** Validate the smallest witness or obstruction and prepare exact correction alternatives with explicit hypotheses and downstream impact. Apply source-determined, unambiguous corrections within authorized scope and independently review them. If the correction requires choosing between mathematical/physical interpretations, keep alternatives in the issue proposal and ask the user before adopting either as the source baseline. Independent authorized work may continue outside the affected dependency closure.
4. **Review interface impact.** A note correction does not by itself authorize changing a locked Lean statement. Record the exact proposed interface migration and obtain independent review under the pipeline; unresolved mathematical/scope ambiguity requires the user's decision. Preserve old evidence. A correction involving immutable Core needs a separately reviewed superseding/versioned design, never an overwritten hash.
5. **Verify and close.** Check links and source consistency, elaborate revised definitions, check nonvacuity and the relevant witnesses, run affected builds/guards, and commit the correction. Resolve any changed frozen interface through its approved baseline procedure. Mark the issue resolved with evidence and record which downstream cards are ready again.
6. **Resume the right phase.** Resume B if statements stayed identical; return the affected chapter to A review if interfaces changed. Do not promote an incomplete chapter just to close the sprint.

If no supported repair exists, retain a research/blocked card, remove the unsupported claim from the unconditional implementation queue, and propose the precise narrower result. Clearly distinguish a changed theorem/model from a proof of the original target.

Issue/card template:

```text
ID / owner / status / chapter phase:
Target and current source references:
Dependencies and affected files:
Evidence / counterexample / compiler goal:
Local or cross-chapter classification and reason:
Proposed correction and helper lemmas:
Review or lock impact:
Acceptance checks and resume condition:
Checkpoint / resolution commit:
Next action:
```

## Fourier completion checkpoint

The user approved Phase C for both A01 and CH03 on 2026-10-09. Their 61 lemmas are now in Core, exposed through `import Bosonize`. All 113 Core lemmas pass a fresh standard-axiom audit; the two promoted sources compile with warnings treated as errors. Both guards, 69 regression tests and both library builds pass. CH01/CH02 complete-source hashes are unchanged. A01's lock entry moves unchanged; CH03's only command change is its A01 import path, with the dependent context hashes updated. Use the committed promotion checkpoint for subsequent committed-baseline checks; retain `73add90` as historical interface evidence.

## Completed sprint: CH04 and finite-CAR A02 support

**Status:** Phase A was reviewed and the user authorized Phase B on 2026-10-09. Initial locking committed the exact two interfaces at `7a2da78`, preserving every previous lock entry. All 69 lemmas are now proved and standard-axiom audited; strict guards and CI pass. Both modules compile without warnings. The user approved removing redundant `[Fintype ι]` instances from 14 count/sign theorem headers; that exact cleanup and only its affected lock records are now applied and revalidated. This local cleanup leaves definitions, proof bodies and mathematical conclusions unchanged. The user subsequently authorized Phase C. Both modules are now promoted and frozen in Core; the fresh audit covers all 182 Core lemmas, and warning-as-error compilation, native MCP diagnostics/goals, guards, 69 tests and both builds pass. A02 moves unchanged; CH04 changes only its A02 import path and dependent lock context hashes. Use the committed promotion checkpoint for current baseline checks. One formalizer performed the proof work; no additional agents were used. The numbered plan below records the original design and implemented proof order.

**Read and reconcile:** [CH04](notes/md/ch04_CAR_Fock_space.md), [A02](notes/appendices/a02_car_hilbert_and_normal_ordering.md), the [source audit](docs/audit/reference_notes_lean_audit.md), and the source completion ledger. Check actual installed Mathlib signatures before freezing anything. The numbered plan below is the historical design; the linked notebooks contain the current proved and frozen sources.

1. **A02 finite Hilbert infrastructure.** Draft `BosonizeStubs/A02CARHilbert.lean` with a finite linearly ordered mode type `ι`, occupation configurations `Finset ι`, `EuclideanSpace ℂ (Finset ι)`, and its canonical orthonormal basis. Provide coordinate/basis transport and extensionality contracts. Use one Euclidean inner product and actual finite-dimensional Hilbert adjoints throughout. Check the empty mode set: its Fock space still has the empty occupation basis vector.
2. **CH04 signs and operators.** Draft `BosonizeStubs/Ch04CARFock.lean`. Define preceding count `(S.filter (· < i)).card`, sign `(-1 : ℂ)^count`, and creation/annihilation by occupation-basis extension. Use `Module.Basis.constr` to construct maps. Draft exact basis action, nonzero-action witnesses, insertion count, additive erasure count, sign square, and distinct-mode sign identities. Fixed ordering is explicit; no truncated natural subtraction is assumed reversible.
3. **Concrete CAR and adjoints.** Draft all three anticommutator identities and actual adjoint compatibility. Package the representation only after these proofs are available in Phase B. Prove map identities by occupation-basis extensionality; split coincident/distinct modes and occupied/empty cases. Establish adjointness on basis pairs and extend via finite sums.
4. **Number, parity and bilinears.** Define mode number, total number and parity as an explicitly ordered product. Draft diagonal occupation action, idempotency, self-adjointness, number commutativity, parity basis action/square/adjoint, and reusable bilinear and number commutators. Keep noncommutative factor order explicit; do not use symmetric swap rules as unconditional simp rewrites.
5. **Phase A acceptance and review.** All definitions and instances must elaborate without placeholders; each proposed theorem has exactly one `:= by sorry`. Create mirrored notebooks with exact sources, assumptions, helper dependencies, witnesses, adopted/rejected suggestions and proof order. Run both existing Core/interface guards and the appropriate staging builds, reporting expected stub warnings separately. Present concrete signatures for approval; establish and commit the reviewed baseline before Phase B. If the current strict guard flags the new unlocked files, record those expected additions rather than weakening the guard or updating the manifest before approval.
6. **Later Phase B/C.** Prove basis actions and sign arithmetic first, then CAR/adjoints, number/parity and bilinears. Require nonvacuous witnesses (e.g. creation on the empty occupation), fresh standard-axiom audit, zero placeholders/warnings and strict lock checks before separately authorized promotion.

**Scope boundary:** A02's polynomial Hermitian forms, normal-symbol carriers, Wick reduction and sea-Wick quartic correction are deferred to their dependent chapters. Do not force the full appendix into this finite-CAR sprint. The drafted file split and names are now concrete in the two notebooks; they are now proved and frozen in Core.

## Current review: parallel CH05 and CH06 Phase A

The user authorized CH05 Phase A and parallel CH06 Phase A on 2026-10-09. One primary formalizer drafted CH05; one delegated formalizer drafted CH06; both used the repository formalizer skill. Drafting in parallel is feasible because CH06's algebra, grading and word definitions can use the proposed position-generator interface without assuming its theorem stubs as definition fields. This does not make future proof work independent: CH05 inverse Fourier, adjoints, CAR and parity contracts must be proved before their CH06 uses.

CH05 proposes a positive-size Fourier layer, with physical half-filling statements explicitly restricted to `L=2*h`, `h>0`. It separates integer bare energy, its sea constant and the shifted Hamiltonian, including the `h=1` zero constant and `h≥2` nonzero witness. CH06 generates local algebras from both creators and annihilators, models parity eigenspaces as submodules, and drafts even-subalgebra/automorphism existence obligations. Graded-word spans support locality. Global fullness explicitly recovers momentum generators before constructing sign-corrected ordered matrix units in the momentum occupation basis.

Both source files and exact notebooks are ready for review; every theorem remains one `:= by sorry`. Fresh builds and native diagnostics show only the 35/54 expected stub warnings; definition axiom audits exclude `sorryAx`. The six Core sources, historical and active manifests, dependency manifest and toolchain are unchanged. Non-strict verification passes all 182 approved statements and 152 commands while identifying the drafts; strict verification rejects exactly these two unlocked files. Full CI is therefore not reported as passing for this Phase A state. Review and approval precede interface locking and Phase B; no proof work or promotion has begun.

## Following dependency order

| Sprint | Implementation direction | Acceptance focus |
| --- | --- | --- |
| CH05 after CH04/A02 | Instantiate modes as `Band (2*h)` with `h > 0`; define position operators using frozen A01 characters/normalization. Expand finite double sums for position CAR, adjointness, inverse transform and total-number invariance. Define bare `H₀`, its sea constant, and the shifted energy separately. | No factor-of-L/sign drift; actual adjoints; occupation-basis spectrum and nonzero vacuum shift preserved. |
| CH06 after CH05 | Generate local star-closed CAR algebras; use `(a ± α(a))/2` for parity projections. Prove isotony/additivity, graded locality by homogeneous words, and global matrix units with fixed operator order and sign correction. | Odd part is a subspace; matrix-unit signs and star closure proved; empty-region algebra identified with scalars. |
| CH07/A03 after energy infrastructure | Completed: integer sector energy, coordinate projections, signed filtered maps and word excursions are proved and frozen. | Ground uniqueness, nonzero ground/one-step witnesses, frozen margins and total-species budgets proved; twist bridge documented. |

Each authorized chapter sprint has its own independent Phase A review and lock, Phase B proofs, and validated automatic Phase C transition. If a shared mathematical contract fails, follow the issue-sprint procedure above before dependent implementation resumes.

## Boundary extension completion and downstream plan

Ch06Ext Phase C is complete after the approved twelve-lemma cleanup. The module is frozen in Core; every earlier Core file remains unchanged. Its chosen twist is retained by fields, transport and zero modes, while proved density/local-algebra and same-sea excitation identities permit specific cancellations. The [boundary issue](note/issue_twisted_boundary_conditions_2026-10-09.md) remains open for source reconciliation and spin-model/vertex obligations.

A03/CH07 Phase C is complete, including signed coordinate budgets, rank/ground witnesses, sector-dependent particle action and word excursions. The checked twist bridge identifies the same-sea linear excitation with CH07’s integer reference energy. The earlier Phase A request produced the CH08 draft, with 43 complete data declarations and 62 unproved theorem signatures. A04 supports CH09–CH12 and is deferred to those chapters. CH08 has now passed independent review. The next chapter-development execution can lock CH08, prove it in Phase B and audit/promote it in Phase C under the standing policy. CH09 with relevant A04 density support is the subsequent roadmap item, requiring scope authorization; the workflow-update task does not launch those proofs or another chapter. CH09–CH12 must prove cancellation for their actual bilinears and margins; CH13/CH14/A05 must retain species twists and explicitly typed source/target sector maps. Later physical observables retain parameters unless a cancellation theorem applies. The A03/CH07 interfaces are now approved and committed at `20ed09b`.

## Current review: CH08 Phase A

The abstract weighted polynomial oscillator target is drafted in [Ch08Boson.lean](Bosonize/Core/Ch08Boson.lean), with expanded comments and an [exact companion notebook](docs/companion/Bosonize/Core/Ch08Boson.md). Native MCP diagnostics/goals work; all data exclude sorryAx and every theorem remains a single sorry. Both libraries and all 69 guard tests pass. Existing locks/Core are unchanged; strict verification intentionally rejects the new unlocked draft. The independent agent review gate precedes locking or proof work; subsequent transitions are automatic for authorized chapter development. See the notebook for carriers, proof order, witnesses, source reconciliation and the later twist-dependent current dictionary.

## Automatic pipeline adoption — 2026-10-09

The user replaced routine human A/B/C confirmations with independent agent review and automatic phase progression for authorized chapter development. The repository skill/workflows/conventions/MCP reference and README now use this policy. Human involvement is reserved for substantive ambiguity; explicit stop/phase-only requests remain binding. The separate CH08 reviewer passed the unchanged draft (source hash and findings in its notebook). This workflow-update task changes no Lean source, chapter lock or Core file. The policy is a procedure for agent execution, not a scheduler.

Validation of this policy update: the skill-creator validator passed. Agent `/root/pipeline_policy_review` forward-tested chapter authorization, explicit Phase A-only stops, failed guards/unrelated drafts, equivalent staging corrections versus ambiguous replacements, repeated tactic failure, and workflow-only requests. It initially requested three corrections (promotion import/context migration, downstream scope, ambiguity-first source adoption); the primary applied them and the reviewer reread the final files with verdict PASS. Agent `/root/ch08_interface_review` separately passed the exact existing CH08 draft. These reviews are procedural/interface evidence, not chapter proofs.

## Phase C pedagogical synchronization — 2026-10-10

The user extended Phase C to update the pedagogical chapter note as well as its companion. The repository-local `pedagogical-sync` skill preserves the original reference material, explains the actual verified mathematical construction and its relation to the abstract theory, retains exact assumptions/parameters and accurately labels unformalized scope. Appendix implementation updates its corresponding appendix section. The companion focuses on the formal Lean document and its evidence; the pedagogical Markdown is a complementary lecture note explaining the Lean file and the mathematics of its constructive approach. A separate agent reviews the pedagogical diff before Phase C is complete. This policy update does not retrospectively rewrite earlier notes or mark CH08 proofs complete.

Validation (2026-10-10): both skill validators pass. Agent `/root/pedagogical_skill_check` forward-tested the new skill on an isolated CH07 copy and returned PASS for skill behavior/integration. The test retained all 8,756 original worktree bytes as an exact prefix, added one mathematical lecture section, kept technical mappings in a companion packet, and checked source/snapshot and links. It covered ambiguous corrections, partial appendices, unproved staging, prior edits and stale indexes. Its candidate pedagogical diff remains a temporary review artifact, not an applied note update or fresh Phase C audit; historical compiler/axiom evidence is labeled accordingly. The primary also verified preservation and links; all eleven existing Core hashes pass. Original note and lock-manifest edits are preserved outside this workflow change.

## CH08 completion — 2026-10-10

The automatic A–B–C sprint is complete. Reviewed interface `8d38c21` and scoped
Mathlib import amendment `b229bbf` preceded proof batches; `0a2cb2a` saved the
61-proof intermediate checkpoint. All 62 theorem targets are now proved and
promoted to Core without changed mathematical interfaces. Fresh audits through
`import Bosonize` cover all 519 Core theorem targets and 43 CH08 data declarations,
using only permitted standard axioms or none. Both guards, 69 regression tests
and both builds pass with zero warnings/placeholders. The exact formal companion
and appended constructive lecture are complementary; independent pedagogical
review confirms original reference preservation and accurate proof scope.

CH09 with the relevant A04 density portion is next. It must define the actual
fermionic density/current operators, retain the chosen twist family, and prove
any cancellation and budget margins used by the comparison. CH08 alone proves no
physical twist independence, analytic completion, or unrestricted bosonization
identity. This sprint does not begin that subsequent chapter.

## CH10/A04 completed continuation — 2026-10-10

Reviewed interface `e2074b4`, complete proofs `7b0f1c1`; [Phase C evidence](note/ch10_phase_c_validation_2026-10-10.md). Thirty-seven new theorem proofs and six data definitions are complete and frozen in Core, with both complementary lectures updated and independently reviewed. Existing fourteen Core modules are unchanged. The one-time continuation automation was deleted after handling its wakeup. CH11/A04 is the exact next item; no work on that chapter has started. Current weekly allowance is 4%, below the adopted 5% threshold; development is paused after this completed checkpoint. No automatic resumption or quota reset is scheduled.

## CH11/A04 active sprint — 2026-10-11

Fresh usage permits development again. Phase A independently approved 61 targets (25 A04 partition combinatorics and 36 CH11 density-state completeness) and 15 complete data declarations. The explicit occupation/partition inverse, R1 count and actual right-remainder R2 Gram contracts are locked. See [independent review](note/ch11_phase_a_review_2026-10-11.md). Phase B supplies proofs next; none of these targets is yet promoted or proved. CH12 remains outside this sprint. Existing sixteen Core modules are unchanged.

## CH11/A04 completion — 2026-10-11

The automatic A–B–C sprint is complete. All 61 theorem targets and 15 data declarations are proved/audited; the two modules are frozen in Core. The independently reviewed geometric and Hall-recurrence cleanups remove redundant premises. Fresh Core-aggregator audits, both warning-free builds, both guards, 69 guard tests and native MCP diagnostics pass. All 34 pedagogical notes pass strict KaTeX parsing (3,137 math fragments). Both complementary lectures preserve the reference theory and pass independent review. Existing sixteen Core sources remain byte-identical; Core now contains 677 proved targets across eighteen modules. See [validation](note/ch11_phase_c_validation_2026-10-11.md).

Next is CH12 with the remaining A04 Sugawara support: define the finite normal-ordered energy sum, prove its action on the actual partition basis, use lowering annihilation to remove modes above the budget cutoff, and extend equality to the whole budget. Preserve R2 and the existing same-sea ground-energy shift; absolute twist-dependent sector energies require their own dictionary. No CH12 source has been drafted in this sprint. Earlier allowance/pending-development paragraphs are historical checkpoints superseded by this completion.

## Whole-project continuation authorization — 2026-10-11

The user's active goal now authorizes sequential A–B–C development of the remaining chapters and supporting appendices, with quality and complete proof verification taking precedence over speed. A chapter completion is an intermediate checkpoint. CH12 is now in Phase A drafting after completed CH11. Every next item retains independent interface/pedagogical review and all freeze, axiom, guard and warning-free build requirements. Substantive mathematical ambiguity still requires the human decision.

The user also explicitly authorizes sleep/scheduled quota resumption. The formalizer usage policy now permits a supported thread wakeup after the limiting reported reset, followed by fresh usage and authoritative checkout/checkpoint verification. Thresholds remain less than 10% five-hour or less than 5% weekly; reset/paid credits are never spent automatically. Agent `/root/ch11_gram_probe` independently reviewed the exact policy diff with PASS, and the skill validator passes. Existing eighteen Core modules and frozen interfaces remain unchanged. Latest quota snapshot at this policy checkpoint: 16% five-hour and 87% weekly remaining; no wakeup has yet been arranged. Earlier no-automatic-resumption checkpoints are superseded by this explicit goal authorization.

## CH12 quota checkpoint — 2026-10-11

CH12 Phase A is drafted and independently reviewed. The live five-hour remainder reached 9% (weekly 86%), so the pipeline stops before locking/Phase B. Preserve the reviewed source hash and all 26 unproved obligations; no CH12 theorem is promoted. [Exact checkpoint and resume action](note/quota_checkpoint_2026-10-11_ch12.md). The supported thread wakeup `resume-bosonize-after-quota-reset` is ACTIVE for 15:14 Fortaleza, guarded against resuming before 18:14 UTC and against unrecovered usage. The full project goal remains active; no reset credits are spent.

## CH12 reset resumption — 2026-10-11

Fresh usage after 18:14 UTC permits development (98% five-hour, 85% weekly remaining). The exact reviewed Phase A source and all five complete data declarations pass fresh checks. Only CH12 is added to the reviewed interface manifest; all eighteen Core modules remain unchanged. The consumed wakeup is deleted. Phase B supplies the 26 proofs next; historical quota paragraphs above record the earlier wait.

## CH12 Phase C completion — 2026-10-11

The finite Sugawara sum, stable budget cutoff, multiplicity/partition action, whole-budget energy equivalence, signed two-budget commutators, same-sea physical energy dictionary and actual nonzero witnesses are proved. All 31 declarations have fresh standard-axiom Core audits. Nineteen Core modules retain complete-source hashes; old eighteen are unchanged. Both companion and complementary CH12/A04 lecture updates pass independent review. Full CI passes 69 tests and both libraries without warnings. Next authorized item is CH13/A05; no infinite-band vertex identity is inferred.

## CH13/A05 reviewed Phase A — 2026-10-11

Independent review passes the exact actual multispecies draft: A05 28 and CH13 25 unproved contracts, 42 complete audited data constants. Local explicit lexical-order projections preserve the ordinary CH07 carrier. Total excitation, actual CAR product/Gram/basis obligations, finite normalized kernels, typed inverse/isometry/four-budget squares and nonzero single/double paths are explicit. Same-species zero-transfer is the number-shift law rather than current intertwining; physical field ground coefficients retain species twists. Only these reviewed staging entries are locked. Existing nineteen Core files stay frozen. Phase B is complete: all 53 proofs and42 data declarations pass fresh standard-axiom closure; zero warnings/placeholders. The four unused-instance omissions have separate independent review; no new Core promotion.

## CH13 Phase B quota boundary — 2026-10-11

16/53 proofs complete and standard-axiom audited;37 remain in staging. Usage9% five-hour/71% weekly; development pauses. [Exact checkpoint](note/quota_checkpoint_2026-10-11_ch13.md). Supported one-time heartbeat resumes after20:15 Fortaleza with fresh usage verification. No reset credits used or incomplete Core promotion.

## CH13/A05 complete Phase B — 2026-10-11

53 complete proofs and42 data declarations pass fresh standard-axiom audits, warning-as-error compilation, native diagnostics and strict guards. Independent proof review and scoped migration plan are recorded. Phase C promotion/companion migration/complementary CH13 andA05 lecture synchronization remain next; no incomplete Core promotion. Historical quota checkpoints above are superseded by this resumed proof completion.

## CH13/A05 Phase C completion and quota checkpoint — 2026-10-11

All53proofs/42data pass fresh standard-axiom closure; Core migration freezes21modules/756proved statements, old19unchanged. Both complementary lectures preserve reference content and pass independent review. Full CI/KaTeX checks pass. [Validation](note/ch13_phase_c_validation_2026-10-11.md). Usage9%five-hour/56%weekly: pause beforeCH14/A05 PhaseA. Supported continuation01:16FortalezaOctober12 after04:15:20UTCreset requires freshquota. Whole-project goal remainsunfinished; noreset creditsused.

## CH14/A05 reviewed Phase A — 2026-10-12

Fresh quota permits resumption at the clean CH13 checkpoint. Independently reviewed 37 theorem obligations (A05 13, CH14 24) and 20 complete data declarations are frozen. The interface covers generic finite Taylor algebra and bounded filtration nilpotency, actual compressed/subtype phase nilpotency, typed adjoints, explicit source holonomy, full projected CAR ground expansion, exact projection residuals and the conditional cyclic comparison criterion. No unconditional numerical-margin field–vertex identity is included. Phase B is next. Existing 21 Core modules remain immutable.

## CH14/A05 complete Phase B — 2026-10-12

All 37 proofs and 20 data declarations pass fresh standard-axiom audits and warning-free compilation. Actual ambient and subtype phase nilpotency is proved, alongside true adjoint reversal, holonomy, complete retained ground-vector expansion, exact projection excursions and conditional cyclic uniqueness. No unconditional field dictionary is asserted. Independent final review and exact migration plan are recorded; Phase C is next.

## CH13/A05 verification and CH14 checkpoint synchronization — 2026-10-13

CH13 and multispecies A05 remain fully completed and frozen: 53 theorem proofs and 42 data declarations, independent final proof and lecture reviews. Their original Core hashes are unchanged. The later CH14/finite-exponential A05 checkpoint now completes Phase C with 37 proofs and 20 data declarations, the reviewed migration and unchanged independently reviewed lectures. Fresh current-checkout builds, Core-aggregator axiom audit and full CI are recorded in note/ch14_phase_c_validation_2026-10-13.md. The project now freezes 23 Core modules and 793 proved statements. CH15/A06 is the next development item; no new chapter implementation is part of this synchronization check.

<!-- lean-cycle CH15 -->
## Automated CH15 checkpoint

CH15: **C_complete**. 23 contracts; 0 pending proof modules. Current machine record: `docs/webllm/chapters/ch15.json`.

<!-- /lean-cycle CH15 -->

<!-- lean-cycle CH16 -->
## Automated CH16 checkpoint

CH16: **C_complete**. 19 contracts; 0 pending proof modules. Current machine record: `docs/webllm/chapters/ch16.json`.

<!-- /lean-cycle CH16 -->


## Historical CH16 local checkpoint — 2026-10-13

Phase A independently reviewed and accepted (19 contracts,29 data); ten local
proofs compiled with standard axioms, three further bodies dependency-blocked.
No Phase B batch accepted or Phase C promotion. Quota guard stopped new work
below10% remaining; [resumption record](note/ch16_quota_checkpoint_2026-10-13.md).
CH17 remains outside the authorized scope.


The historical quota checkpoint is superseded by completed CH16/A07 Phase C. All 19 contracts are proved and frozen; Core now has 27 modules and 835 statements. See the final validation above.

<!-- lean-cycle CH17 -->
## Automated CH17 checkpoint

CH17: **C_complete**. 37 contracts; 0 pending proof modules. Current machine record: `docs/webllm/chapters/ch17.json`.

<!-- /lean-cycle CH17 -->

<!-- lean-cycle CH18 -->
## Automated CH18 checkpoint

CH18: **C_complete**. 34 contracts; 0 pending proof modules. Current machine record: `docs/webllm/chapters/ch18.json`.

<!-- /lean-cycle CH18 -->

<!-- lean-cycle CH19 -->
## Automated CH19 checkpoint

CH19/A08: **C_complete**. 62 contracts promoted and audited; 0 pending proof modules. Current machine record: `docs/webllm/chapters/ch19.json`; see `note/ch19_phase_c_validation_2026-10-16.md`.

<!-- /lean-cycle CH19 -->

<!-- lean-cycle CH20 -->
## Automated CH20 checkpoint

CH20: **C_complete**. 64 contracts promoted and frozen; see `note/ch20_phase_c_validation_2026-10-16.md`.

<!-- /lean-cycle CH20 -->


## Manuscript import checkpoint — October 15, 2026

The four earlier numbered CH19 sections are superseded by the complete
`notes/latex/chapters/ch19_states_correlations.tex` source, included after
Chapter 18. It has a successful full-book build and remains pending independent
editorial review. The 20.1–20.3 and 21.1–21.4 section sources remain staged and
are not yet in `main.tex`. The source manifest is
`notes/latex/plan/imported_sections.json`; publication checks validate sources
that are actually listed as integrated. CH19/A08 and CH20 Lean Phase C are
complete; chapter phase status remains separate from manuscript integration.

Next revision round is **planned only** in `docs/webllm/JULES_REVISION_PLAN.md`:
pilot CH01–03 as a bundle, CH07–08 as a pair, and use one chapter per task for the
more technical chapters, with only relevant appendix context and explicit owners
for material moved into the main text. No Jules/API tasks have been dispatched.


## V1-S1 accepted checkpoint — 2026-10-17

S1 completed its independently reviewed A–B–C cycle. Two additive Core modules
prove ordered bilinear contractions, pull-through, explicit all-pairings Wick
factorization, odd vanishing and factorial moments for the existing uncompressed
oscillator functional. All 57 new declarations and 14 relevant A08 dependencies
audit with permitted standard axioms only. Local CI passes, strict locks verify
1114 statements/1126 commands, and all 34 earlier Core sources are preserved
within the 36-source freeze. The independent pedagogical review passes.
See [the accepted companion](docs/companion/Bosonize/Core/V1S1OrderedWick.md).
This completes S1 only; S2 and the broader Chapter 20 bridge remain separate.


## V1-S2 accepted checkpoint — 2026-10-18

**Done — Phase C complete.** This acceptance supersedes earlier S2 progress
counts in the working sprint queue. All 39 locked theorem contracts are proved:
charge/gauge/adjoint laws, same-channel commutation and variance, the exact
coefficientwise Weyl correlator, and both defined normal-prefactor contracts.
The source is promoted and frozen at SHA-256
`17cab3f91f38bc218b18cd7a2fe9e2ec8abf13d487096c3c2fca3fdd5c107020`.
All 119 declarations have standard axioms only; no placeholders or compiler
warnings. Independent proof, migration and pedagogical reviews PASS; local CI
passes 69 guard tests, both builds and 18 verifier tests. Strict locks verify
1153 statements/1211 commands and 37 Core sources, preserving all prior36 hashes.
See [accepted validation](docs/plans/v1-s2/validation.md) and
[Core companion](docs/companion/Bosonize/Core/V1S2FormalVertices.md).
The authorized sprint ends here: **do not begin S3**. Duality/state transport,
finite-CAR comparisons and analytic limits remain separate obligations. No push,
GitHub CI or publication is included in this local acceptance.


## V1-S3 accepted — 2026-10-18

S3 is promoted as `Bosonize/Core/V1S3FormalDuality.lean`, SHA-256
`236e5ca07184e63a29ded6b028008cca7543d3ae5e5ef1bb849b72cb06f83694`.
All 62 contracts are proved; all 87 declarations have permitted standard axioms
or none, with zero placeholders and warnings. The authorized four-header
coefficientwise-phase correction is recorded at `4726c62`; Phase B acceptance
is `0e9f506`. Strict scoped locks and all previous 37 Core records are preserved.
Independent native proof, migration and pedagogy reviews passed; local `make ci`
passed 69 guard tests and 18 verifier tests with both aggregator builds.
See [Phase C acceptance](docs/plans/v1-s3/phase-c-acceptance-2026-10-18.md) and
[the companion](docs/companion/Bosonize/Core/V1S3FormalDuality.md).

This acceptance concerns the formal charge/polynomial model. Hamiltonian
transport, finite-CAR equivalence and physical interacting-state duality remain
unproved. No push or remote CI is claimed. S4 has not been started.

## V1-S4 accepted — 2026-10-19

S4 is Phase C complete: the exact finite current-word comparison is promoted
as `Bosonize/Core/V1S4FiniteCurrentComparison.lean`, SHA-256
`3f436b970c78bb5126a18ab0ffc4a523bea61dd855f60b491baf410f96770b3e`.
All eight original contracts and the added helper/corollary proofs are complete;
all 53 named proof declarations and all 92 named declarations have fresh clean
axiom audits. The module has zero placeholders and warnings. The prior 38 Core
sources and their freeze records are unchanged; 39 Core sources are now frozen.

The current dictionary sends creation to positive transfer and weighted
annihilation to negative transfer. Explicit rightmost-first species-energy
paths give exact ordinary and inverse-Bogoliubov-dressed moments in the actual
free finite sea. The derived numerical wrapper is `2*d*M + |Nν| ≤ h` for all
species and words of length at most `d`; every expanded branch is covered.
The polynomial map has its weighted Gram identity, restricted zero kernel,
fixed-charge budget inclusion and cutoff-current range inclusion. No whole
budget surjectivity is asserted when required partition parts exceed M.

Independent mathematical/proof and additive pedagogical reviews PASS.
Sandboxed local CI, complete aggregator axiom audits and strict statement/Core
locks pass. See [acceptance evidence](docs/plans/v1-s4/phase-c-acceptance-2026-10-19.md)
and [the companion](docs/companion/Bosonize/Core/V1S4FiniteCurrentComparison.md).
The scope is transformed-observable comparison in a free sea; interacting
finite states and physical-field/norm comparisons remain separate.
**Stop after S4. S5 has not started.** No push or release is authorized here.
Earlier sprint stop/status statements in this document are historical.


## Historical V1-S5 implementation checkpoint — 2026-10-19

**Current authorized sprint: S5; Phase A reviewed/locked, Phase B partial.**
The finite-state construction, actual compressed Chapter 17 Hamiltonian and
parameterized raw moment obstruction are implemented in staging. The four-module
build passes with **10 remaining staging placeholders**: the concrete obstruction
witness and nine full small-model contracts. S5 is not accepted or promoted.
See [the resumable checkpoint](docs/plans/v1-s5/checkpoint-2026-10-19.md) and
[independent review record](docs/plans/v1-s5/independent-review-2026-10-19.md).

The next action is to finish those proofs, complete fresh dependency/axiom and
integration audits, obtain independent final proof/pedagogical reviews, and
promote through Phase C. The source split preserves all earlier definitions and
conclusions; all 39 frozen Core files remain unchanged. Development stopped at
the required usage guard (9% five-hour allowance remaining); no automatic restart
or reset credit was used.

After S5 acceptance, S6 remains the next planned physical-field/residual sprint;
S0 scope decisions, conditional S7/S8, finite CH21 and book/coverage/release gates
remain as listed above. **Do not begin S6 in this authorization.** This checkpoint
supersedes earlier statements that S5 has not started, without marking it done.


## Historical V1-S5 proof-complete checkpoint and remaining queue — 2026-10-19

This supersedes the earlier S5 counts of 10 or seven placeholders. All 43
mathematical theorem bodies are now proved in staging, including the complete
8-dimensional matrix/spectrum, whole-budget ground minimum and both selected
moment discrepancies. All 64 declarations have fresh standard-only axiom
outputs; the current four-source hashes and complete-build receipt are saved
in [the checkpoint](docs/plans/v1-s5/checkpoint-2026-10-19.md).

S5 is **not accepted or promoted**. Immediate remaining work is narrowly scoped:
resolve two pair-moment linter warnings and rerun the clean build/audit gate;
then complete reviewed Core promotion, companion migration, actual additive
pedagogical integration/preservation review, committed strict locks and local
CI. The final linter cleanup failed and was rolled back to the exact successful
build snapshot. The independently approved pedagogical draft is saved for the
next run. All 39 prior Core sources remain unchanged.

After S5 acceptance, the remaining queue is S6 physical-field/residual norm
comparisons, unresolved S0 scope decisions, conditional S7/S8, finite CH21,
and whole-book/coverage/closure/release gates. S5's raw-current obstruction
must constrain subsequent claims: S4 transformed-observable moments do not
identify a finite interacting state with the squeezed oscillator functional.
No S6, particle-hole, A10, finiteQMB, push or release work is authorized here.

Execution stopped at the repository usage guard with 9% of the five-hour
allowance remaining. Resume from the exact saved proof snapshot after checking
allowance; do not redo completed proofs or dispatch another reviewer in parallel.


## V1-S5 accepted; adaptive remaining queue — 2026-10-19

**S5 is Phase C complete.** This supersedes all earlier S5 placeholder,
warning-cleanup and quota checkpoints. The actual fixed-charge total-budget
Hamiltonian/state construction, general raw-moment obstruction, full
8-dimensional small-model matrix/spectrum/minimum, selected moments and both
oscillator discrepancies are proved and promoted. The 65-name final audit adds
an explicit check of the Budget type abbreviation to the earlier 64-name
inventory. Complete proof, migration, chapter-preservation, review and CI
receipts are in [the acceptance record](docs/plans/v1-s5/phase-c-acceptance-2026-10-19.md).

What remains, with dependencies and acceptance boundaries:

1. **S0 scope closure:** independently review the exact reconciliation artifacts
   and resolve which remaining theory/application targets are required for V1.
   S1–S5 acceptance does not silently resolve those choices.
2. **S6 physical fields and residuals — next planned implementation:** settle the
   field dictionary, then separate intermediate projection, mode truncation,
   normal-ordering normalization, state comparison and dispersion. Give each
   term an explicit zero, quantitative bound or reviewed obstruction. S5 rules
   out unrestricted all-moment matching under the raw dictionary at a fixed
   budget; S4 supplies selected transformed-observable moments in a free sea.
   Neither result proves physical-field equality or an interacting-state limit.
3. **Conditional S7:** finite particle-hole signs, twists, charge/budget transport,
   Hamiltonian corrections and finite-state covariance, if S0 includes it.
   Keep this map separate from the accepted formal S3 duality.
4. **Conditional S8:** the actual A10/CH21 restricted-carrier application,
   projector/buffer/nonresonance hypotheses and exterior residuals, if selected.
   This is not authorization for a general RG framework or finiteQMB migration.
5. **S9 finite CH21 A–B–C:** independently review the four-species carrier and
   current/parity/Cooper/Umklapp interface; derive the nonzero outward leakage
   coefficient and witnesses. Resolve scope deferrals explicitly. A finite
   charge shift is not a thermodynamic Mott-gap or KT theorem.
6. **S10 closure, book, coverage and release:** whole-project proof/axiom/lock
   audit, literature-to-result coverage, reviewed book and reproducible build,
   then separately authorized GitHub/release checks. CH21 completion alone is
   not release acceptance.

S6 has not started. No push or release was performed. The user's S5
implementation authorization ends at this accepted sprint.
