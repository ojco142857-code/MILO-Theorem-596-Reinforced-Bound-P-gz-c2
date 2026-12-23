import Lake
open Lake DSL

package «Teorema596CotaReforzadaPGzC2» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema596CotaReforzadaPGzC2» where
  roots := #[`Teorema596CotaReforzadaPGzC2, `Teorema596CotaReforzadaPGzC2Verificado]
