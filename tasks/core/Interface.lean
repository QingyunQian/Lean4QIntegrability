import Lean

open Lean Meta Elab Command

namespace CoreCheck

/-- Binder names are cosmetic. Bound occurrences keep their de Bruijn indices. -/
private partial def neutralBinders (e : Expr) (depth : Nat := 0) : Expr := Id.run do
  let next := Name.mkSimple s!"v{depth}"
  let here := fun x => neutralBinders x depth
  let body := fun x => neutralBinders x (depth + 1)
  match e with
  | .forallE _ t b bi => return .forallE next (here t) (body b) bi
  | .lam _ t b bi => return .lam next (here t) (body b) bi
  | .letE _ t v b nd => return .letE next (here t) (here v) (body b) nd
  | .app f a => return .app (here f) (here a)
  | .proj n i a => return .proj n i (here a)
  | .mdata _ a => return here a
  | _ => return e

private def display (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun o => (((((o.setBool `pp.fullNames true)
    |>.setBool `pp.fieldNotation false) |>.setBool `pp.structureInstances false)
    |>.setBool `pp.funBinderTypes true) |>.set `pp.maxSteps (1000000 : Nat)))
    (ppExpr (neutralBinders e))
  return fmt.pretty 120

private def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Companions that Lean derives for every inductive type. -/
private def generated : List String :=
  ["ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "noConfusionType", "ofNat",
    "ofNat_ctorIdx"]

/-- Declarations a reader of the source file sees. Compiler-generated companions change
only together with the declaration they belong to. -/
private def written (env : Environment) (n : Name) : Bool :=
  !(n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || isReservedName env n
    || env.isProjectionFn n || Meta.isMatcherCore env n
    || (match n with
      | .str p s => (env.find? p matches some (.ctorInfo _)) ||
        ((env.find? p matches some (.inductInfo _)) && generated.contains s)
      | _ => false))

/-- Every written declaration of the modules below `root`, with its kind, its statement and,
for a definition, its body. A proof is not part of the meaning of a theorem. -/
elab "#core_interface " root:ident : command => liftTermElabM do
  let env ← getEnv
  let mut rows := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some mod := moduleOf env n | continue
    unless root.getId.isPrefixOf mod do continue
    let hidden := isPrivateName n
    let shown := (privateToUserName? n).getD n
    unless written env shown do continue
    let entry ← match ci with
      | .defnInfo d => pure (some ("def", ← display d.value))
      | .thmInfo _ => pure (if hidden then none else some ("theorem", ""))
      | .opaqueInfo _ => pure (some ("opaque", ""))
      | .axiomInfo _ => pure (some ("axiom", ""))
      | .inductInfo i => do
        let ctors ← i.ctors.mapM fun c => do
          return s!"{c} : {← display (← getConstInfo c).type}"
        pure (some (if isStructure env n then "structure" else "inductive",
          "\n".intercalate ctors))
      | _ => pure none
    let some (kind, body) := entry | continue
    rows := rows.push (Json.mkObj [("name", toJson shown.toString),
      ("module", toJson mod.toString), ("kind", toJson kind),
      ("private", toJson hidden), ("type", toJson (← display ci.type)), ("body", toJson body)])
  IO.println (Json.arr rows).compress

/-- Enumerate exported theorems by defining module, independently of the display
filters and statement digests of the interface snapshot. Include empty modules. -/
elab "#core_axioms " root:ident : command => liftTermElabM do
  let env ← getEnv
  let mut modules := #[]
  let mut axioms := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless root.getId.isPrefixOf mod do continue
    modules := modules.push mod.toString
    for ci in data.constants do
      let .thmInfo t := ci | continue
      if isPrivateName t.name then continue
      axioms := axioms.push (t.name.toString, toJson ((← collectAxioms t.name).map Name.toString))
  IO.println (Json.mkObj [("modules", toJson modules), ("axioms", Json.mkObj axioms.toList)]).compress

/-- For each root, the library declarations its meaning depends on. A theorem contributes
its statement only. -/
private partial def reach (env : Environment) (todo : List Name) (seen : NameSet := {}) :
    NameSet := Id.run do
  let n :: rest := todo | return seen
  if seen.contains n || !(`Lean4QIntegrability).isPrefixOf n then return reach env rest seen
  let some ci := env.find? n | return reach env rest seen
  let used := match ci with
    | .thmInfo t => t.type.getUsedConstantsAsSet
    | _ => ci.getUsedConstantsAsSet
  let fields := if isStructure env n then (getStructureFields env n).toList.map (n ++ ·) else []
  reach env (rest ++ used.toList ++ fields) (seen.insert n)

elab "#core_reach " ids:ident,+ : command => liftTermElabM do
  let env ← getEnv
  let mut rows := #[]
  for id in ids.getElems do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let names := (reach env [n]).toList.map fun m => ((privateToUserName? m).getD m).toString
    rows := rows.push (Json.mkObj [("root", toJson n.toString), ("uses", toJson names)])
  IO.println (Json.arr rows).compress

/-- Which of the given names are declarations or namespaces. -/
elab "#core_resolve " names:str,* : command => liftTermElabM do
  let env ← getEnv
  let found := names.getElems.filterMap fun s =>
    let n := s.getString.toName
    if env.contains n || env.isNamespace n then some s.getString else none
  IO.println (toJson found).compress

end CoreCheck
