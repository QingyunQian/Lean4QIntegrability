import Lean

open Lean Meta Elab Command

namespace LeanReview

/-- Binder hints are cosmetic. Bound occurrences keep their original de Bruijn indices. -/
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
  let clean := neutralBinders e
  unless e.consumeMData == clean || (← isDefEq e clean) do
    throwError "neutralizing binders changed a term"
  let fmt ← withOptions (fun o => (((((o.setBool `pp.fullNames true)
    |>.setBool `pp.fieldNotation false) |>.setBool `pp.structureInstances false)
    |>.setBool `pp.funBinderTypes true) |>.set `pp.maxSteps (1000000 : Nat))) (ppExpr clean)
  return fmt.pretty 120

private partial def graph (env : Environment) (todo : List Name)
    (seen : NameSet := {}) (rows : Array Json := #[]) : MetaM (Array Json) := do
  let n :: rest := todo | return rows
  if seen.contains n || !(`Lean4QIntegrability).isPrefixOf n then
    return ← graph env rest seen rows
  let ci ← getConstInfo n
  let mod := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
  let fields := if isStructure env n then getStructureFields env n else #[]
  let deps := ci.getUsedConstantsAsSet.toList ++ fields.toList.map (n ++ ·)
  let val ← match ci with
    | .defnInfo d => display d.value
    | _ => pure ""
  let row := Json.mkObj [("name", toJson n.toString), ("module", toJson mod.toString),
    ("type", toJson (← display ci.type)), ("body", toJson val),
    ("proof", toJson (← isProp ci.type)),
    ("fields", toJson (fields.map (fun f => (n ++ f).toString)))]
  graph env (rest ++ deps) (seen.insert n) (rows.push row)

elab "#review_graph " ids:ident,+ : command => liftTermElabM do
  let names ← ids.getElems.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
  let rows ← graph (← getEnv) names.toList
  let mut axs := #[]
  for n in names do
    axs := axs.push (Json.mkObj [("name", toJson n.toString),
      ("axioms", toJson ((← collectAxioms n).map Name.toString))])
  IO.println (Json.mkObj [("declarations", toJson rows), ("roots", toJson axs)]).compress

end LeanReview
