# Reproducibility and release checklist

This checklist is for the self-contained Lean project distributed in this directory.

## Pinned environment

- Lean: `leanprover/lean4:v4.30.0` (`lean-toolchain`)
- Mathlib: `v4.30.0` (`lakefile.toml`, resolved by `lake-manifest.json`)
- Public root: `Wallace.lean`
- Project option: `relaxedAutoImplicit = false`

Do not update the toolchain, manifest, or dependency revision while reproducing a release.

## Clean verification

Run from the project root:

```text
lake env lean --version
lake exe cache get
lake --rehash --wfail build
lake env lean Wallace/StatementAudit.lean
lake env lean Wallace/Audit.lean
```

Acceptance criteria:

1. the version command reports Lean `4.30.0`;
2. the strict full build exits successfully with no warning;
3. `StatementAudit.lean` prints the expected universal theorem types and exits successfully;
4. every declaration in `Audit.lean` prints `AUDIT OK`;
5. every printed public axiom list is exactly
   `[propext, Classical.choice, Quot.sound]` (ordering may vary);
6. a source scan finds no executable `sorry`, `admit`, `axiom`, or `unsafe` declaration.

The dependency cache is optional.  It accelerates compilation but does not replace checking the
local modules, whose content is rehashed by the full-build command.

## Statement review

Before publication, compare the types in `Wallace/StatementAudit.lean` with the current paper:

- universal quantification over `G : Type` with `AddCommGroup`, `IsAddTorsionFree`, and
  `#G = 𝔠`;
- one topology witnessing topological-group, Hausdorff, countably compact, and eventual
  constancy properties;
- both `ℚ^(𝔠)` and `(ℝ,+)` in the rational proposition;
- `AddCommMonoid` and `T35Space` in the Wallace existential;
- the named Baer--Specker and free-Abelian specializations;
- the large-closures theorem for the named constructed topology;
- the suitable-sets existence proposition, including infinitude and monotheticity.

If the paper changes, update `AUDIT.md` and the independent restatements before declaring the
formal companion synchronized.
