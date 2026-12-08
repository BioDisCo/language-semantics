import PythonFragment

open Lean PythonFragment

structure Trial where
  function : Function
  operands : List Json
  deriving FromJson

private abbrev V := Value String
private abbrev Logged := OptionT (StateM (List Nat))

private instance : MonadLift Option Logged where
  monadLift x := OptionT.mk (pure x)

/-- JSON objects and arrays in these fixtures have integer elements. -/
private def decode : Json → Option V
  | .null => some .noneValue
  | .bool b => some (.boolean b)
  | .str s => some (.string s)
  | .num n => if n.exponent = 0 then some (.integer n.mantissa)
      else some (.finiteFloat (n.mantissa / ((10 : Rat) ^ n.exponent)))
  | .arr xs => do return .list (← xs.toList.mapM fun j => return .integer (← j.getInt?.toOption))
  | .obj kv => do
    if kv.get? "opaque" == some (.bool true) then return .object "Opaque" (fun _ => none)
    return .table (← kv.toList.mapM fun (k, j) => return (k, .integer (← j.getInt?.toOption)))

private partial def encode : V → Json
  | .noneValue => .null
  | .boolean b => .bool b
  | .string s => .str s
  | .integer i => toJson i
  | .finiteFloat x => Json.mkObj [("ratio", toJson [x.num, (x.den : Int)])]
  | .list xs => toJson (xs.map encode)
  | .object "Opaque" _ => Json.mkObj [("opaque", .bool true)]
  | .table rows => Json.mkObj (rows.map fun (k,v) => (k, encode v))
  | _ => .str "<unsupported result>"

private def operand (trial : Trial) : V → List V → Option V
  | .callable "tap", [.integer i] => trial.operands[i.toNat]? >>= decode
  | _, _ => none

private def runTrial (trial : Trial) : Json := Id.run do
  let dispatch : V → List V → Logged V := fun callee args => do
    let [.integer i] := args | failure
    modify (· ++ [i.toNat])
    liftM (operand trial callee args)
  let env : Globals String := {
    fromText := some, toText := some,
    functionCall := fun name args => operand trial (.callable name) args }
  let f := initial trial.function [.callable "tap"] env
  let (result, trace) := ((Calls.expr f dispatch trial.function.result).run).run []
  let pureResult := (call trial.function [.callable "tap"] env).map Prod.fst
  let observed := fun (x : Option V) => toJson ((x.map encode).toList)
  return Json.mkObj [("result", observed result), ("pure", observed pureResult), ("trace", toJson trace)]

def main : IO Unit := do
  let input ← (← IO.getStdin).getLine
  let cases ← IO.ofExcept (Json.parse input >>= fromJson? (α := List Trial))
  IO.println (toJson (cases.map runTrial)).compress
