import Lake
open Lake DSL

package Supplement where
  srcDir := "Lean"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.26.0"

-- Rename `Supplement` here, in Lean/, and in `roots:` of .github/workflows/lean.yml.
@[default_target]
lean_lib Supplement where
  roots := #[`Supplement]
  leanOptions := #[⟨`autoImplicit, false⟩]
