import Lean

/-! Standalone audit utility, outside the proof import graph.

Start with Init and Std. Replay project modules in import order. Between
modules keep the kernel environment and discard elaborator bookkeeping,
so that private auxiliary names remain local to their defining modules. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `Thompson}] {}
  let mut base ← importModules #[{module := `Init}, {module := `Std}] {}
  let mut passed : NameSet := {}
  let mut count := 0
  let mut modules := 0
  for m in full.header.modules, d in full.header.moduleData do
    if !(`Thompson).isPrefixOf m.module then continue
    let mut extra : Std.HashMap Name ConstantInfo := {}
    for ci in d.constants do
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Additional axiom {ci.name}"
      -- Independent modules can generate the same equation theorem.
      -- Replay each public name once and insist on identical statements.
      if let some old := base.constants.find? ci.name then
        unless old.type == ci.type do
          throw <| IO.userError s!"Inconsistent duplicate declaration {ci.name}"
        continue
      if !ci.isUnsafe && !ci.isPartial then count := count + 1
      extra := extra.insert ci.name ci
    for i in d.imports do
      if i.module != `Init && i.module != `Std && !passed.contains i.module then
        throw <| IO.userError s!"Unchecked import {i.module} in {m.module}"
    let checked ← base.replay extra
    for ci in d.constants do
      if !ci.isUnsafe && !ci.isPartial && !checked.constants.contains ci.name then
        throw <| IO.userError s!"Missing replayed declaration {ci.name}"
    base := Environment.ofKernelEnv checked.toKernelEnv
    passed := passed.insert m.module
    modules := modules + 1
    IO.println s!"Replayed {m.module}"
    (← IO.getStdout).flush
  for n in [`Thompson, `Thompson.Main, `Thompson.Class, `Thompson.Unique] do
    unless passed.contains n do
      throw <| IO.userError s!"Missing module {n}"
  for n in [`Thompson.theorem1, `Thompson.theorem1_explicit, `Thompson.classSquare_205,
      `Thompson.conjugacyClassSquare, `Thompson.HasType.unique] do
    unless base.constants.contains n do
      throw <| IO.userError s!"Missing theorem {n}"
  IO.println s!"Kernel replay passed for {count} safe, total declarations in {modules} modules."
