# Verification of claimed Tau Ceti work — 27 Dec 2026

This public branch is for verification only. It does not update existing pull requests or close intentions, and includes only the proposed Tau Ceti code and the build probes.

- PR [#70360](https://github.com/TauCetiProject/TauCeti/pull/70360), intention [#9027](https://github.com/TauCetiProject/TauCetiRoadmap/issues/9027): kernel equivalence, pinned base f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b.
- PR [#70370](https://github.com/TauCetiProject/TauCeti/pull/70370), intention [#8022](https://github.com/TauCetiProject/TauCetiRoadmap/issues/8022): Hopf connection, same pinned base.
- PR [#70691](https://github.com/TauCetiProject/TauCeti/pull/70691), intention #8022: Pauli eigenline repair against public head 906cd0de6debe9446112257a48aecd7e20c50055, base a31b7cbf0fdf6b09aec33aa02e503d4375e3b711.

The three jobs replay independently. Candidate patches are unverified until CI reaches their actual Lean build and gates. No private research archive or credentials are included. No public PR actions or merges are automated.

Mathematical direction: Jeromie Beasley. Lean development and review repairs assisted by SAIR Open Math, Claude, and Codex; use the attribution in the existing submission.
