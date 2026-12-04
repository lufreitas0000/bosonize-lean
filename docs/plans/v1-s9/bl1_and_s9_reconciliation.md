---
title: "V1-S9 & BL-1 Finite-Regulator Residual Reconciliation"
phase: Phase B -> Phase C Gate
milestone: V1-S9
status: active
owner: lufreitas0000
last_updated: "2026-12-04"
tags: [bosonize-lean, v1-s9, bl-1, hc-qmb-09a, reconciliation]
depends_on:
  - CURRENT_SPRINT.md
  - BACKLOG.md
  - Bosonize/Core/V1S6PhysicalFields.lean
  - BosonizeStubs/Ch21SpinfulModels.lean
  - docs/companion/BosonizeStubs/Ch21SpinfulModels.md
  - docs/plans/v1-s9/ch21_phase_b_referee.md
  - docs/plans/v1-s9/ch19_ch21_source_coverage_and_witness_audit.md
---

# V1-S9 & BL-1 Finite-Regulator Residual Reconciliation

This note reconciles the live `main` baseline (`41ceedd4ea50`, superseding the `2026-11-19` `1997ac5` snapshot) in `bosonize-lean` against [`CURRENT_SPRINT.md`](../../../CURRENT_SPRINT.md), [`BACKLOG.md`](../../../BACKLOG.md) (`IDEA-001` & `IDEA-004`, audited in [`ch19_ch21_source_coverage_and_witness_audit.md`](./ch19_ch21_source_coverage_and_witness_audit.md)), and the cross-repo `BL-1` / `HC-QMB-09` finite-regulator residual ledger (`HC-QMB-01..10.yaml` PI-locked `2026-12-02` with `pre_registered: true` and `0` `TODO(owner)`). No `.lean` source, `core_locks.json`, or [`docs/spec/stub_locks.v2.json`](../../spec/stub_locks.v2.json) is modified by this reconciliation.

---

## 1. Verified Baseline on `main` (`41ceedd4ea50`)

All checks below were executed directly on `main` (`41ceedd4ea50`, incorporating `QMB-P1B-04b` `CoupledWire` Core consolidation and `QMB-P1C-02` `59`-file strict stub-lock baselining):

| Check / Gate | Command | Observed Result | Notes |
| :--- | :--- | :--- | :--- |
| Core lock integrity | `python3 -B scripts/guards/core_lock.py` | **PASS** (exit `0`) | Verified `54/54` complete Core source files untouched (`44` V1 + `10` `CoupledWire`; SHA-256 `6421cf1a...`). |
| Strict stub-lock gate | `python3 -B scripts/guards/stub_lock.py --check --strict` | **PASS** (exit `0`) | Verified `59/59` files (`1,845` locked headers, `1,837` frozen commands; SHA-256 `70996885...`), including all `5` `BosonizeStubs/Ch21*.lean` staging modules frozen in-place under `QMB-P1C-02`. |
| Guard unit suite | `python3 -m unittest discover -s scripts/guards -p 'test_*.py'` | **PASS** (exit `0`) | `69/69` tests passed. |
| Lean builds (Core + Stubs + Lab) | `lake build Bosonize && lake build BosonizeStubs && lake build BosonizeLab` | **PASS** (exit `0`) | `0` `sorry`/warnings across `54` Core files, all `5` `BosonizeStubs/Ch21*.lean` staging modules (`383` exported decls on standard axioms), and `20` `BosonizeLab` witnesses. |
| WebLLM verification suite | `python3 -m unittest discover -s scripts/webllm -p 'test_*.py'` | **PASS** (exit `0`) | `20/20` tests passed (with `elan` / `lake` on `PATH`). |

### Remaining Phase C Gate

- All `5` `BosonizeStubs/Ch21*.lean` modules (`383` exported declarations with `5/5` mirrored companions) are statement- and command-frozen in-place inside [`docs/spec/stub_locks.v2.json`](../../spec/stub_locks.v2.json) (`QMB-P1C-02`), and remain in Phase B staging awaiting human Phase C review, promotion to `Bosonize/Core/`, and human-reviewed update of `docs/spec/core_locks.json` + `docs/spec/stub_locks.v2.json`.

---

## 2. `BL-1` Finite-Regulator Residual Ledger (`HC-QMB-09a` / `IDEA-001`)

This ledger maps proved finite-carrier residual and counterexample theorems in `bosonize-lean` to downstream numerical falsification/verification in `xxz-benchmark` ([`HC-QMB-09.yaml`](../../../../xxz-benchmark/doc/hypotheses/HC-QMB-09.yaml)) and pedagogical derivations in `qed3-duality/workplace` ([`ch01_m02_current_algebra_klein.tex`](../../../../qed3-duality/workplace/src/ch01/ch01_m02_current_algebra_klein.tex), [`ch01_m03_mattis_mandelstam.tex`](../../../../qed3-duality/workplace/src/ch01/ch01_m03_mattis_mandelstam.tex)).

| Lean Module & Symbol | Proved Finite-Carrier Content (Core vs. Phase B Staging) | `xxz-benchmark` (`HC-QMB-09a`) Target | `qed3-duality/workplace` Target |
| :--- | :--- | :--- | :--- |
| [`V1S6PhysicalFields.lean`](../../../Bosonize/Core/V1S6PhysicalFields.lean#L108-L120) `quantitative_product_comparison` (Core) | Operator-norm bound decomposing projected product error into `intermediateResidual`, `omittedRangeResidual`, and `finiteDictionaryError` terms on fixed finite carriers. | Deterministic diagnostic baseline (`hc_qmb_09_bl1_wires.dat`): verified against PI-locked `HC-QMB-09.yaml` (`pre_registered: true`, `2026-12-02`). | [`ch01_m03_mattis_mandelstam.tex`](../../../../qed3-duality/workplace/src/ch01/ch01_m03_mattis_mandelstam.tex) (§4.2): explicit separation of truncated Fock-budget remainder from formal continuum identities. |
| [`V1S6PhysicalFields.lean`](../../../Bosonize/Core/V1S6PhysicalFields.lean#L47-L59) `intermediateResidual`, `omittedRangeResidual` (Core) | Exact ambient discarded-channel (`(I - P) B`) and omitted embedded-range (`(P - U U†) B`) operators. | Tracks discarded intermediate-budget weight in `bosonize_v1s6_cdw_residual_bound`. | [`ch01_m03_mattis_mandelstam.tex`](../../../../qed3-duality/workplace/src/ch01/ch01_m03_mattis_mandelstam.tex) (§4.3): formalizes why finite-cutoff bilinear compositions carry explicit intermediate-projection residuals. |
| [`V1S6PhysicalFields.lean`](../../../Bosonize/Core/V1S6PhysicalFields.lean#L354-L360) `cdw_discarded_channel_norm_lower_bound` (Core) | Proves `‖projectedMap 2 ... cdwResidualOp ... (groundVector 2 ...)‖ ≥ 1 / 4` at `h = 2` (`L = 4, x = 1`), establishing non-vanishing CDW discarded-channel residual. | `bosonize_v1s6_cdw_residual_bound(h=2, x=1) == 0.25`: verifies nonzero discarded-channel norm (`≥ 1/4`) at `L = 4`. | [`ch01_m03_mattis_mandelstam.tex`](../../../../qed3-duality/workplace/src/ch01/ch01_m03_mattis_mandelstam.tex) (§4.3): illustrates finite-lattice Mattis-Mandelstam CDW projection leakage. |
| [`Ch21SpinfulModels.lean`](../../../BosonizeStubs/Ch21SpinfulModels.lean#L1202) `umklapp_zero_charge_witness_coeff`, `umklapp_witness_h2_coeff` (Phase B staging; `stub_lock` frozen in-place) | Exact CAR matrix element `⟨Ψ_target \| H_U(g_U) \| Ω₀⟩ = -g_U / (2h)²`, specialized to `-g_U / 16` at `h = 2` (`L = 4`) via band-bottom hole `1 - h`. | `bosonize_ch21_umklapp_witness_amplitude`: independent sparse-Fock diagnostic (`-g_U / (2h)²`, `-g_U / 16` at `L = 4`) beyond `K ≤ 1` cutoffs. | [`ch01_m03_mattis_mandelstam.tex`](../../../../qed3-duality/workplace/src/ch01/ch01_m03_mattis_mandelstam.tex) (§4.4): finite-regulator band-bottom excitation cost `2(h - 1)` in bosonized Umklapp terms. |
| [`Ch21SpinfulModels.lean`](../../../BosonizeStubs/Ch21SpinfulModels.lean#L1539) `umklapp_zero_budget_not_invariant` (Phase B staging; `stub_lock` frozen in-place) | Proves `periodicUmklappOp h g_U (groundKet h 0) ∉ jointBudget h 0 K` for all `0 < h, K : ℕ` and `g_U ≠ 0`. | Diagnostic anchor falsifying fixed-budget invariance under Umklapp perturbation (`hc_qmb_09_bl1_wires.dat`). | [`ch01_m03_mattis_mandelstam.tex`](../../../../qed3-duality/workplace/src/ch01/ch01_m03_mattis_mandelstam.tex) (§4.4): documents why fixed-energy Fock budgets are not invariant under real-space Umklapp. |
| [`Ch21SpinfulModels.lean`](../../../BosonizeStubs/Ch21SpinfulModels.lean#L518) `singlet_channel_targets_orthogonal` (Phase B staging; `stub_lock` frozen in-place) | Proves the two spin-singlet pairing channels `A = (R↓, L↑)` and `B = (R↑, L↓)` map into orthogonal `SpinBranch → ℤ` charge sectors. | Guides future sector-resolved singlet pairing correlator decomposition in spinful XXZ/Hubbard benchmarks. | Deferred to spinful [`ch02_m04_spinful_luttinger_sine_gordon.tex`](../../../../qed3-duality/workplace/src/ch02/ch02_m04_spinful_luttinger_sine_gordon.tex) (`ch01_m02..03` remain spinless/single-species). |
