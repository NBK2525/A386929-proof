# A386929 — Lean verification materials

Human contributor: TETSUYA UEDA

Document revision: 2026-12-03 (publication date not yet set).

Sequence reference: https://oeis.org/A386929

These materials document AI-assisted mathematical work. The Lean source and supporting notes were prepared with AI assistance (ChatGPT and Claude). The human contributor must review and understand the mathematics and approve publication; that personal review has not yet been confirmed. No claim of OEIS acceptance or exhaustive novelty is made.

## Files

- `A386929_Integrated.lean`: unified formal definitions and proofs.
- `A386929_Lean_Verification.txt`: excerpt from the successful repeat Lean run in a separately prepared publication folder on the same Windows PC, including the axiom dependencies.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: project and dependency settings.
- `environment.txt`: locally recorded toolchain and Mathlib commit.
- `PROOF.md`: AI-assisted Japanese explanatory proof, pending confirmation of the human contributor’s own review.

## Reproduce the Lean check

Install Git and Lean via Elan. From the repository directory, use:

```sh
lake exe cache get
lake env lean A386929_Integrated.lean
```

Keep the supplied manifest and toolchain file unchanged; do not run `lake update` merely to reproduce the proof. Both commands were successfully run in a separate publication folder on the same Windows PC, including preparation of the pinned dependencies. A fresh clone on a different PC has not been tested. The source also ran successfully in the original project. The opening comment in the Lean file stating that fresh verification is required dates from integration; that verification has since been completed. The Lean source is unchanged to preserve its recorded SHA256. The source prints the statements and axiom dependencies of eight declarations. Deprecation and linter warnings appeared, but no errors or `sorryAx` dependencies were reported. The Lake configuration also specifies the integrated file as a library root; `lake build` is an optional additional check that has not been tested in the supplied logs.

- Lean: `leanprover/lean4:v4.37.0-rc1`
- Mathlib commit: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- SHA256 of `A386929_Integrated.lean` (original bytes): `5f0eb00e7fdffe36d77546df22b18ce1ac237974019cdc1bddeb9e4035398dfe`

The periodic condition is sufficient, not a characterization of all zeros. The density of that condition is derived in ordinary mathematics; the limit is not formalized in the Lean file.

## Licensing

- Lean proof source (`A386929_Integrated.lean`): MIT License; see `LICENSE`.
- Explanatory documentation (`README.md` and `PROOF.md`): Creative Commons Attribution 4.0 International (CC BY 4.0); see `LICENSE-DOCS.md`.
- These grants apply only to rights held by the contributor. Third-party dependencies and material retain their original terms.

## Publication status

The contributor name and licenses have been selected. The human contributor’s own review and approval of the explanatory proof remain to be confirmed before publication. The revision date above is not a claim that these materials have already been published.

OEIS AI policy: https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions
