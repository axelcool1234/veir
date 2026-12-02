import Lean.Fmt
import Lean.Language.Lean

open Lean

def main (args : List String) : IO UInt32 := do
  let [file] := args
    | IO.eprintln "usage: lean --run CheckFormat.lean FILE < SETUP_JSON"
      return 2
  let setupJson ← (← IO.getStdin).readToEnd
  let setup : ModuleSetup ← IO.ofExcept (Json.parse setupJson >>= fromJson?)
  let source ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext source.crlfToLf file
  unsafe enableInitializersExecution
  setup.dynlibs.forM loadDynlib
  -- Use Lake's import artifacts and plugins to parse the project's custom syntax.
  let snapshot ←
    Language.Lean.process
      (fun header =>
        pure <| .ok {
          mainModuleName := setup.name
          package? := setup.package?
          isModule := setup.isModule || header.isModule
          imports := setup.imports?.getD header.imports
          importArts := setup.importArts
          plugins := setup.plugins
          opts := Elab.inServer.set setup.options.toOptions true
        })
      none { inputCtx with }
  match ← Fmt.fileMain snapshot with
  | .error err =>
    IO.eprintln s!"{file}: {err}"
    return 2
  | .ok formatted =>
    if formatted == source then return 0
    return 3
