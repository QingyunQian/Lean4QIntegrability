import Lake.Check.Axioms
import Lake.Check.Compare

open Lean Lake.Check

/-- Kernel-sensitive constants pinned by the v4.36.0 Lake comparator. -/
def primitives : Array Name :=
  #[`Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod, `Nat.beq, `Nat.ble,
    `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight, `String.ofList, `Char.ofNat,
    `List, `eagerReduce, `Nat, `String, `String.mk, `Char, `optParam, `autoParam, `semiOutParam,
    `outParam]

def allowed : Array Name := #[`propext, `Quot.sound, `Classical.choice]

def readExport (path : String) : IO LeanExport.ExportedEnv := do
  LeanExport.parseStream (.ofHandle (← IO.FS.Handle.mk path .read))

def main (args : List String) : IO Unit := do
  match args with
  | ["targets"] =>
    let targets := #[`submission] ++ allowed ++ #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind] ++ primitives
    for target in targets do IO.println target
  | [challengeFile, solutionFile] =>
    let challenge ← readExport challengeFile
    let solution ← readExport solutionFile
    IO.ofExcept (compareAt challenge solution (#[`submission] ++ allowed) #[] primitives)
    IO.ofExcept (checkAxioms solution #[`submission] #[] allowed)
  | _ => throw (IO.userError "expected 'targets' or two Lean environment exports")
