import PythonFragment.Calls

/-! Calls in this fragment can mutate one shared set of object identities.
Frames contain references to the set; the store travels across recursive calls
and back to the caller. A local callback captures its enclosing frame. -/
namespace PythonFragment.SharedSet

abbrev Members := Nat → Prop
abbrev V := Value String
abbrev Action := StateT Members Option
abbrev Dispatch := V → List V → Action V

export PythonFragment.Calls (expr readOnly)

def stmt (f : Frame String) (dispatch : Dispatch) : Stmt → Action Unit
  | .skip => pure ()
  | .seq first rest => do stmt f dispatch first; stmt f dispatch rest
  | .branch t yes no => do
    let cond ← StateT.lift (truthValue f (← expr f dispatch t))
    if cond then stmt f dispatch yes else stmt f dispatch no
  | .setAdd owner value => do
    let .setRef ← expr f dispatch owner | failure
    let .identity id ← expr f dispatch value | failure
    modify fun members x => members x ∨ x = id
  | _ => failure

def invoke (fn : Function) (args : List V) (enclosing : Frame String)
    (dispatch : Dispatch) : Action V := do
  guard (args.length = fn.params.length && fn.table.isNone)
  let frame := (fn.params.zip args).foldl (fun f (n,v) => f.bind n v) enclosing
  stmt frame dispatch fn.body
  expr frame dispatch fn.result

/-- Create the local function, capture its outer bindings, and use that same
closure for every callback invocation during the enclosing return expression. -/
def withClosure (fn : ClosureFunction) (args : List V) (base : Frame String)
    (body : Dispatch → Dispatch) : Action V := do
  guard (args.length = fn.outer.params.length && fn.outer.table.isNone)
  let frame := (fn.outer.params.zip args).foldl (fun f (n,v) => f.bind n v) base
  let captured := frame.bind fn.localName .closureRef
  let localCall : Dispatch := fun callee vs => match callee with
    | .closureRef => invoke fn.inner vs captured (fun _ _ => failure)
    | _ => failure
  let dispatch := body localCall
  stmt captured dispatch fn.outer.body
  expr captured dispatch fn.outer.result

end PythonFragment.SharedSet
