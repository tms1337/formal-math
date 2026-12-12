import Lake
open Lake DSL

package «shtuka-height» where
  -- no custom options

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.1"

@[default_target]
lean_lib «ShtukaHeight» where
  -- the proof-and-statement library
