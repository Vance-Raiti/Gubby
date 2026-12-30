import Gubby
/-! `lake exe gubby OUT.tex MODULE…` writes the displayed blocks of the modules, which are built first, to a file. -/
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let out :: mods := args | IO.eprintln "usage: gubby OUT.tex MODULE…"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  match Gubby.document env with
  | .ok s => IO.FS.writeFile out s; return 0
  | .error e => IO.eprintln e; return 1
