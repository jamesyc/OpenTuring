module
public import Lean

open Lean

elab "ownershipSourceFile" : term => return mkStrLit (← getFileName)

private def libraryModules : IO (Array Name) := do
  let mut modules := #[]
  for path in ← System.FilePath.walkDir "OpenTuring" do
    if path.extension == some "lean" then
      modules := modules.push (← moduleNameOfFileName path none)
  if modules.isEmpty then throw <| IO.userError "No OpenTuring modules found"
  return modules.qsort (fun a b => a.toString < b.toString)

private def dependencyParent? (env : Environment) (name : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? name.getPrefix
  let owner := env.header.moduleNames[idx.toNat]!
  guard (!(`OpenTuring).isPrefixOf owner)
  return owner

private structure Candidate where
  sourceModule : Name
  name : Name
  levelParams : List Name
  type : Expr

private structure Scan where
  errors : Array String
  candidates : Array Candidate
  owners : Array Name

/-- Check the signature against a helper Lean can produce from the dependency alone.
The public olean may erase theorem bodies. Its universe parameters and type survive. -/
private def isDependencyHelper (decl : Candidate) : CoreM Bool := do
  let name := decl.name
  unless isReservedName (← getEnv) name do return false
  unless (← getEnv).contains name do
    try executeReservedNameAction name catch _ => return false
  let some original := (← getEnv).find? name | return false
  return original.levelParams == decl.levelParams && original.type == decl.type

/-- Audit only the public olean of each selected module, including its export aliases. -/
private unsafe def scanBatch (path : System.FilePath) (modules : Array Name) : IO UInt32 := do
  -- `getModuleEntries` reads the serialized aliases directly. Interpreted extension
  -- state is needed only in the reference environment that realizes reserved names.
  let env ← importModules (modules.map ({ module := · })) {} (level := .exported)
  let mut errors := #[]
  let mut candidates := #[]
  let mut owners := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throw <| IO.userError s!"Missing module {mod}"
    for (alias, target) in aliasExtension.getModuleEntries env idx do
      if !(`OpenTuring).isPrefixOf alias then
        errors := errors.push s!"{mod} exports {alias} as an alias of {target}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      let ownPrivate := decl.name.toString.startsWith s!"_private.{mod}."
      if !(`OpenTuring).isPrefixOf decl.name && !ownPrivate then
        if let some owner := dependencyParent? env decl.name then
          if !owners.contains owner then owners := owners.push owner
          candidates := candidates.push ⟨mod, decl.name, decl.levelParams, decl.type⟩
        else
          errors := errors.push s!"{mod} declares {decl.name}"
  -- Copy only the signatures needed for the reserved-name check. Passing no
  -- dependency regions makes the snapshot independent of the exported environment.
  let scan : Scan := ⟨errors, candidates, owners⟩
  discard <| CompactedRegion.save path `NamespaceOwnership.scan scan #[] none
  return 0

private unsafe def checkBatch (path : System.FilePath) : IO UInt32 := do
  let (scan, _) ← CompactedRegion.read (α := Scan) path #[]
  let mut errors := scan.errors
  if !scan.candidates.isEmpty then
    enableInitializersExecution
    let reference ← importModules (scan.owners.map ({ module := · })) {} (loadExts := true)
    let check := do
      let mut failures := #[]
      for decl in scan.candidates do
        unless ← isDependencyHelper decl do
          failures := failures.push s!"{decl.sourceModule} declares {decl.name}"
      return failures
    errors := errors ++ (← check.toIO' { fileName := "<ownership>", fileMap := default } { env := reference })
  for msg in errors.qsort (· < ·) do IO.eprintln msg
  if !errors.isEmpty then return 1
  return 0

private def auditBatch (lean : System.FilePath) (modules : Array Name) : IO Bool :=
  IO.FS.withTempFile fun _ path => do
    let run (args : Array String) := IO.Process.output {
      cmd := lean.toString
      args := #["-j1", "--run", ownershipSourceFile] ++ args
    }
    let scanned ← run <| #["--scan", path.toString] ++ modules.map Name.toString
    let result ← if scanned.exitCode != 0 then pure scanned else run #["--check", path.toString]
    if result.exitCode != 0 then
      IO.eprint result.stderr
      IO.eprintln s!"Namespace ownership batch beginning with {modules[0]!} exited with code {result.exitCode}."
      return false
    return true

/-- With no arguments, audit every OpenTuring module. Each scan process releases its
exported environment before the corresponding reference check starts. -/
public unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | "--scan" :: path :: modules => return ← scanBatch ⟨path⟩ (modules.toArray.map String.toName)
  | ["--check", path] => return ← checkBatch ⟨path⟩
  | _ => pure ()
  let modules ← if args.isEmpty then libraryModules else pure (args.toArray.map String.toName)
  let batchSize := 48
  let lean ← IO.appPath
  let mut failed := false
  for i in [:((modules.size + batchSize - 1) / batchSize)] do
    let batch := modules.extract (i * batchSize) ((i + 1) * batchSize)
    unless ← auditBatch lean batch do failed := true
  if failed then return 1
  IO.println s!"Checked public declarations and export aliases of {modules.size} modules."
  return 0
