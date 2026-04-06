import Lake
open Lake DSL

package «multifractal» where
  -- 软件包配置项

@[default_target]
lean_lib «Multifractal» where
  -- 库配置项

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"
