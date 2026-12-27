# Verification of claimed Tau Ceti work — 27 Dec 2026

This public branch is for verification only. It does not update existing pull requests or close intentions, and includes only the proposed Tau Ceti code and the build probes.

- PR [#70360](https://github.com/TauCetiProject/TauCeti/pull/70360), intention [#9027](https://github.com/TauCetiProject/TauCetiRoadmap/issues/9027): kernel equivalence, pinned base f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b.
- PR [#70370](https://github.com/TauCetiProject/TauCeti/pull/70370), intention [#8022](https://github.com/TauCetiProject/TauCetiRoadmap/issues/8022): Hopf connection, same pinned base.
- PR [#70691](https://github.com/TauCetiProject/TauCeti/pull/70691), intention #8022: Pauli eigenline repair against public head 906cd0de6debe9446112257a48aecd7e20c50055, base a31b7cbf0fdf6b09aec33aa02e503d4375e3b711.

The three jobs replay independently. Candidate patches are unverified until CI reaches their actual Lean build and gates. No private research archive or credentials are included. No public PR actions or merges are automated.

Mathematical direction: Jeromie Beasley. Lean development and review repairs assisted by SAIR Open Math, Claude, and Codex; use the attribution in the existing submission.

## Verification history

- Run [52139694788](https://github.com/dicipler-pixel/TauCeti/actions/runs/52139694788): initial candidate compiler diagnostics in all three jobs.
- Run [52142529462](https://github.com/dicipler-pixel/TauCeti/actions/runs/52142529462), commit `8d4c7061c79bcaac71f197379c9647ffb5db9feb`: #70360 selected Lean modules built and five named axiom checks passed (standard axioms); native source-scope gate stopped with exit 75 due to shallow repository history. #70370 stopped at unnecessarySeqFocus linter at Connection.lean line 113. #70691 stopped at four exact compiler diagnostics in HermitianLine.lean line 153 and covariant-derivative IdempotentRange.lean lines 90, 107, 145. No gate pass is claimed for skipped tests.
- Next verification iteration removes shallow fetches, verifies the exact base exists and is an ancestor, pins native tooling to the previously observed revision, and updates only the proof candidates addressed by those diagnostics. Full Lean builds and native gates remain required.
- Run [52147555273](https://github.com/dicipler-pixel/TauCeti/actions/runs/52147555273), commit `bdefd4050813a241337fd9e6bf4548016ff3c49d`: #70360 and #70370 built (7994 and 13014 jobs), named axiom probes and all seven native gates passed, 31 and 68 declarations respectively with zero native axiom violations. #70691 compiled preceding repairs but stopped at PauliLine/Basic.lean:369 metric-compatibility type mismatch; no downstream pass claimed. Next iteration runs only #70691 to avoid duplicating the successful builds, retaining exact earlier overlay hashes. Round 4 changes only the proof of `isMetricCompatible_pauliConnection` to use the public summand identities to reconcile indexed C¹ and C∞ connection presentations. No theorem statement or scope is changed. All builds and gates still required for that candidate.
