# TITLE code supplement

[![Lean](https://github.com/OWNER/REPO/actions/workflows/lean.yml/badge.svg)](https://github.com/OWNER/REPO/actions/workflows/lean.yml)

Code and Lean sources for the manuscript

**TITLE**
*AUTHORS* (preprint; the link will be added when it is posted).

## Lean layer

```sh
lake exe cache get && lake build
bash <(curl -sL https://raw.githubusercontent.com/SZabolotnii/lean-ci/v1/scripts/audit-axioms.sh) Supplement
```

Lean 4 `v4.26.0` with Mathlib `v4.26.0` (see `lean-toolchain`, `lake-manifest.json`).
CI ([lean-ci](https://github.com/SZabolotnii/lean-ci)) runs the build and an axiom audit
on every push and pull request. The audit fails on any axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, so a `sorry`, a `native_decide` or a declared
`axiom` fails it. A passing run shows the code compiles on the standard axioms; it
does not show that the Lean statements match the theorems in the paper.

## Licence

MIT, see `LICENSE`.

---

## After "Use this template" (delete this section when done)

1. Replace `OWNER/REPO` in the badge, `TITLE`, `AUTHORS`, and the year and name in `LICENSE`.
2. Optionally rename the library `Supplement`: in `lakefile.lean`, the `Lean/` folder and
   file names, the `namespace`, `roots:` in `.github/workflows/lean.yml`, and the audit
   command above. All declarations must stay inside that namespace.
3. To change the Lean version, edit `lean-toolchain` and the Mathlib tag in
   `lakefile.lean` together, then run `lake update` and commit `lake-manifest.json`.
