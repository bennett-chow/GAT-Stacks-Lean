import Lake
open Lake DSL

package Lean4RicciFlow

-- Pin mathlib to the same Lean series. Keep the versions in sync.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.23.0"

@[default_target]
lean_lib Lean4RicciFlow
