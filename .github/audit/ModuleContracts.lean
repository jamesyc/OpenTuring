module
import Lean

open Lean

/-! Inspect every exported declaration of the requested components. There is no
curated facade: a consumer may import any component. Lean 4.36 records transitive
axioms in exportedAxiomsExt before erasing theorem bodies; loadExts is essential. -/

private def strings (xs : Array String) : Json := .arr (xs.map Json.str)

/-- Emit structurally equal subexpressions once. Children are encoded before their
parents and the root is last. The table does not depend on pointer sharing. -/
private structure TypeEncoding where
  seen : ExprStructMap Nat := {}
  nodes : Array Json := #[]

private partial def encodeExpr (expr : Expr) : StateM TypeEncoding Nat := do
  let key : ExprStructEq := ⟨expr⟩
  if let some index := (← get).seen[key]? then
    return index
  let child : Expr → StateM TypeEncoding Json := fun e => return toJson (← encodeExpr e)
  let reprJson := fun {α} [Repr α] (value : α) => Json.str (reprStr value)
  let node : Array Json ← match expr with
    | .bvar i => pure #["bvar", toJson i]
    | .fvar id => pure #["fvar", reprJson id.name]
    | .mvar id => pure #["mvar", reprJson id.name]
    | .sort level => pure #["sort", reprJson level]
    | .const name levels => pure #["const", reprJson name, reprJson levels]
    | .app fn arg => pure #["app", ← child fn, ← child arg]
    | .lam name domain body binder =>
      pure #["lam", reprJson name, ← child domain, ← child body, reprJson binder]
    | .forallE name domain body binder =>
      pure #["forall", reprJson name, ← child domain, ← child body, reprJson binder]
    | .letE name type value body nonDep =>
      pure #["let", reprJson name, ← child type, ← child value, ← child body, toJson nonDep]
    | .lit literal => pure #["literal", reprJson literal]
    | .mdata metadata body => pure #["metadata", reprJson metadata, ← child body]
    | .proj name index target => pure #["projection", reprJson name, toJson index, ← child target]
  let index := (← get).nodes.size
  modify fun state => { nodes := state.nodes.push (.arr node), seen := state.seen.insert key index }
  return index


/-- Environment entries are read from their defining module, never from the
combined active state of a batch of unrelated components. -/
private def scopedEntry {α : Type} (encode : α → Json)
    (entry : ScopedEnvExtension.Entry α) : Json :=
  match entry with
  | .global value => Json.mkObj [("scope", .null), ("value", encode value)]
  | .scoped ns value => Json.mkObj [("scope", .str ns.toString), ("value", encode value)]

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def instanceEntry (entry : Meta.InstanceEntry) : Json :=
  Json.mkObj [("name", toJson (entry.globalName?.map Name.toString)),
    ("priority", toJson entry.priority), ("argument_order", toJson entry.synthOrder),
    ("attribute_kind", .str (match entry.attrKind with | .global => "global" | .local => "local" | .scoped => "scoped"))]

private def simpEntry : Meta.SimpEntry → Json
  | .thm thm => Json.mkObj [
      ("kind", .str "theorem"), ("origin", .str (reprStr thm.origin)),
      ("priority", toJson thm.priority), ("post", toJson thm.post),
      ("permutation", toJson thm.perm), ("reflexive", toJson thm.rfl),
      ("backward_reflexive", toJson thm.backwardRfl)]
  | .toUnfold name => Json.mkObj [("kind", .str "unfold"), ("name", .str name.toString)]
  | .toUnfoldThms name equations => Json.mkObj [
      ("kind", .str "equations"), ("name", .str name.toString),
      ("equations", strings (equations.map Name.toString))]

private def reducibilityEntry (entry : Name × ReducibilityStatus) : Json :=
  Json.mkObj [("name", .str entry.1.toString), ("status", .str entry.2.toAttrString)]

private def parserEntry : Parser.ParserExtension.OLeanEntry → Json
  | .token token => Json.mkObj [("kind", .str "token"), ("token", .str token)]
  | .kind name => Json.mkObj [("kind", .str "syntax"), ("name", .str name.toString)]
  | .category name decl behavior => Json.mkObj [("kind", .str "category"),
      ("name", .str name.toString), ("declaration", .str decl.toString),
      ("leading_identifiers", .str (reprStr behavior))]
  | .parser category decl priority => Json.mkObj [("kind", .str "parser"),
      ("category", .str category.toString), ("declaration", .str decl.toString),
      ("priority", toJson priority)]

private def contract (mod : Name) (env : Environment) : CoreM Json := do
  let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
  let mut declarations := #[]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for info in env.header.moduleData[idx.toNat]!.constants do
    if (`OpenTuring).isPrefixOf info.name then
      let axioms ← collectAxioms info.name
      let unexpected := axioms.filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "{mod}: {info.name} uses forbidden axioms {unexpected}"
      let privateDependencies := info.type.getUsedConstants.filter fun name =>
        name.toString.startsWith "_private."
      let readableType ← (Meta.ppExpr info.type).run'
      declarations := declarations.push <| Json.mkObj [
        ("name", .str info.name.toString),
        ("type_text", .str readableType.pretty),
        ("kind", .str (declarationKind info)),
        ("unsafe", toJson info.isUnsafe), ("partial", toJson info.isPartial),
        ("exposed_body", toJson (env.hasExposedBody info.name)),
        ("universes", strings (info.levelParams.toArray.map Name.toString)),
        ("type", .arr ((encodeExpr info.type).run {}).2.nodes),
        ("exposed_definition", if env.hasExposedBody info.name && info.isDefinition then
          match info.value? with
          | some value => .arr ((encodeExpr value).run {}).2.nodes
          | none => .null
          else .null),
        ("axioms", strings (axioms.map Name.toString)),
        ("private_type_dependencies", strings (privateDependencies.map Name.toString))]
  let aliases := (aliasExtension.getModuleEntries env idx).map fun (alias, target) =>
    Json.mkObj [("name", .str alias.toString), ("target", .str target.toString)]
  let instances := (Meta.instanceExtension.ext.getModuleEntries env idx).map (scopedEntry instanceEntry)
  let mut simpSets := #[]
  for (name, extension) in (← Meta.simpExtensionMapRef.get).toArray do
    let entries := extension.ext.getModuleEntries env idx
    unless entries.isEmpty do
      simpSets := simpSets.push <| Json.mkObj [("attribute", .str name.toString),
        ("entries", .arr (entries.map (scopedEntry simpEntry)))]
  let reducibility := (reducibilityCoreExt.getModuleEntries env idx).map reducibilityEntry
  let reducibilityOverrides := (reducibilityExtraExt.ext.getModuleEntries env idx).map
    (scopedEntry reducibilityEntry)
  let parsers := (Parser.parserExtension.ext.getModuleEntries env idx).map
    (scopedEntry parserEntry)
  return Json.mkObj [("module", .str mod.toString),
    ("imports", toJson env.header.moduleData[idx.toNat]!.imports),
    ("declarations", .arr declarations), ("aliases", .arr aliases),
    ("instances", .arr instances), ("simp_sets", .arr simpSets),
    ("reducibility", .arr reducibility), ("reducibility_overrides", .arr reducibilityOverrides),
    ("syntax", .arr parsers)]

public unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "Usage: lake env lean --run .github/audit/ModuleContracts.lean MODULE ..."
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let modules := args.toArray.map String.toName
  let env ← importModules (modules.map ({ module := · })) {} (loadExts := true) (level := .exported)
  for mod in modules do
    let record ← (contract mod env).toIO' { fileName := "<module-contracts>", fileMap := default } { env }
    IO.println record.compress
  return 0
