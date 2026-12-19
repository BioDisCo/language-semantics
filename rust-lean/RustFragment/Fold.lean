import Lean

/-! Source-derived folds over borrowed, ordered key/value maps. The map API
observes key order, updating an existing key in place and appending new keys.
Rust's IndexMap guarantees a unique occurrence of each key. -/
namespace RustFragment.Fold

/-- The rational number represented by a finite IEEE binary64 encoding.
Nonfinite encodings have no rational value. Either zero has rational value zero. -/
def finiteBinary64 (word : UInt64) : Option Rat :=
  let bits := word.toNat
  let exponent : Nat := bits / 2^52 % 2048
  let fraction : Nat := bits % 2^52
  if exponent = 2047 then none else
    let mantissa : Nat := if exponent = 0 then fraction else 2^52 + fraction
    let signed : Int := if bits ≥ 2^63 then -(mantissa : Int) else mantissa
    let power : Int := if exponent = 0 then -1074 else (exponent : Int) - 1075
    match power with
    | .ofNat n => some ((signed * (2: Int)^n : Int) : Rat)
    | .negSucc n => some (mkRat signed (2^(n+1)))

structure SingletonTuple (α : Type) where
  value : α

abbrev Entries (α : Type) := List (String × α)

def mapValues (f : α → β) (xs : Entries α) : Entries β :=
  xs.map fun item => (item.1, f item.2)

def lookup : Entries α → String → Option α
  | [], _ => none
  | (j, v) :: rest, key => if key = j then some v else lookup rest key

def insert (xs : Entries α) (key : String) (value : α) : Entries α :=
  match xs with
  | [] => [(key, value)]
  | (k, v) :: rest =>
    if k = key then (k, value) :: rest else (k, v) :: insert rest key value

def erase (xs : Entries α) (key : String) : Entries α :=
  match xs with
  | [] => []
  | (j, v) :: rest => if j = key then erase rest key else (j, v) :: erase rest key

def getD (xs : Entries α) (key : String) (fallback : α) :=
  (lookup xs key).getD fallback

def ensure (xs : Entries α) (key : String) (fallback : α) :=
  if (lookup xs key).isSome then xs else insert xs key fallback

@[simp] theorem lookup_insert (xs : Entries α) (key q : String) (v : α) :
    lookup (insert xs key v) q = if q = key then some v else lookup xs q := by
  induction xs with
  | nil => simp [insert, lookup]
  | cons p rest ih =>
    obtain ⟨j, x⟩ := p
    by_cases hj : j = key <;> by_cases hq : q = j <;> by_cases hk : q = key <;>
      simp_all [insert, lookup]

@[simp] theorem lookup_erase (xs : Entries α) (key q : String) :
    lookup (erase xs key) q = if q = key then none else lookup xs q := by
  induction xs with
  | nil => simp [erase, lookup]
  | cons p rest ih =>
    obtain ⟨j, x⟩ := p
    by_cases hj : j = key <;> by_cases hq : q = j <;> by_cases hk : q = key <;>
      simp_all [erase, lookup]

@[simp] theorem getD_insert (xs : Entries α) (key q : String) (d v : α) :
    getD (insert xs key v) q d = if q = key then v else getD xs q d := by
  by_cases h : q = key <;> simp [getD, h]

@[simp] theorem getD_erase (xs : Entries α) (key q : String) (d : α) :
    getD (erase xs key) q d = if q = key then d else getD xs q d := by
  by_cases h : q = key <;> simp [getD, h]

@[simp] theorem getD_ensure (xs : Entries α) (key q : String) (d : α) :
    getD (ensure xs key d) q d = getD xs q d := by
  cases h : lookup xs key with
  | none => by_cases hq : q = key <;> simp [ensure, getD, hq, h]
  | some v => simp [ensure, h]

theorem lookup_absent (xs : Entries α) (key : String) (h : key ∉ xs.map Prod.fst) :
    lookup xs key = none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨j,v⟩ := p
    have hh : key ≠ j ∧ key ∉ rest.map Prod.fst := by simpa using h
    simp [lookup, hh.1, ih hh.2]

@[simp] theorem mem_keys_insert (xs : Entries α) (key q : String) (v : α) :
    q ∈ (insert xs key v).map Prod.fst ↔ q = key ∨ q ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [insert]
  | cons p rest ih =>
    obtain ⟨j, x⟩ := p
    by_cases hj : j = key <;> simp [insert, hj, ih, or_left_comm]

@[simp] theorem mem_keys_erase (xs : Entries α) (key q : String) :
    q ∈ (erase xs key).map Prod.fst ↔ q ≠ key ∧ q ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [erase]
  | cons p rest ih =>
    obtain ⟨j,x⟩ := p
    by_cases hj : j = key <;> by_cases hq : q = key <;> by_cases h : q = j <;>
      simp_all [erase]

def UniqueKeys (xs : Entries α) := (xs.map Prod.fst).Nodup

theorem unique_insert (xs : Entries α) (key : String) (v : α) (hu : UniqueKeys xs) :
    UniqueKeys (insert xs key v) := by
  induction xs with
  | nil => simp [UniqueKeys, insert]
  | cons p rest ih =>
    obtain ⟨j,x⟩ := p
    have hh := List.nodup_cons.mp hu
    by_cases hj : j = key <;> simp_all [UniqueKeys, insert, List.nodup_cons]

theorem unique_erase (xs : Entries α) (key : String) (hu : UniqueKeys xs) :
    UniqueKeys (erase xs key) := by
  induction xs with
  | nil => simp [UniqueKeys, erase]
  | cons p rest ih =>
    obtain ⟨j,x⟩ := p
    have hh := List.nodup_cons.mp hu
    by_cases hj : j = key <;> simp_all [UniqueKeys, erase, List.nodup_cons]

theorem unique_ensure (xs : Entries α) (key : String) (v : α) (hu : UniqueKeys xs) :
    UniqueKeys (ensure xs key v) := by
  unfold ensure
  split
  · exact hu
  · exact unique_insert xs key v hu

/-- An iteration writes at most once to the observed key of a valid IndexMap. -/
theorem observe_writes (observe : σ → Option β) (write : α → Option β)
    (step : σ → String × α → σ) (key : String)
    (effect : ∀ s j v, observe (step s (j,v)) =
      if j = key then (write v).or (observe s) else observe s)
    (xs : Entries α) (hu : UniqueKeys xs) (s : σ) :
    observe (xs.foldl step s) = ((lookup xs key).bind write).or (observe s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨j,v⟩ := p
    have hh := List.nodup_cons.mp hu
    by_cases hj : j = key
    · subst j
      simp [ih hh.2, effect, lookup_absent rest key hh.1, lookup]
    · simp [ih hh.2, effect, hj, Ne.symm hj, lookup]

/-- The semantics of the selected Rust PartialEq implementation on represented
values. Primitive mathematical scalars use ordinary equality by default. -/
class PartialEq (α : Type) where
  equal : α → α → Prop

@[reducible] instance (priority := low) structural (α : Type) : PartialEq α := ⟨Eq⟩

abbrev equal {α : Type} [PartialEq α] (x y : α) := PartialEq.equal x y
abbrev unequal {α : Type} [PartialEq α] (x y : α) := ¬ equal x y

@[simp] theorem equal_structural (x y : α) : @equal α (structural α) x y ↔ x = y := Iff.rfl
@[simp] theorem unequal_structural (x y : α) : @unequal α (structural α) x y ↔ x ≠ y := Iff.rfl

instance [DecidableEq α] (x y : α) : Decidable (@equal α (structural α) x y) :=
  inferInstanceAs (Decidable (x = y))

/-- Rust may update a receiver before returning an error. Thread the state
through both branches of the question-mark operator. -/
def bindStateResult (x : Except ε α × σ) (f : α → σ → Except ε β × σ) : Except ε β × σ :=
  match x.1 with
  | .error e => (.error e, x.2)
  | .ok v => f v x.2

/-- Execute a finite iterator in order. A break retains all updates made before it. -/
def foldUntil (step : σ → α → ForInStep σ) : σ → List α → σ
  | s, [] => s
  | s, x :: xs => match step s x with
    | .done t => t
    | .yield t => foldUntil step t xs

theorem foldUntil_preserves {σ α : Type} (P : σ → Prop) (f : σ → α → ForInStep σ)
    (step : ∀ s a, P s → match f s a with | .done t | .yield t => P t)
    (xs : List α) (s : σ) (hs : P s) : P (foldUntil f s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons a xs ih =>
    have h := step s a hs
    simp only [foldUntil]
    cases he : f s a <;> simp only [he] at h <;> first | exact h | exact ih _ h

def foldUntilM [Monad m] (step : σ → α → m (ForInStep σ)) : σ → List α → m σ
  | s, [] => pure s
  | s, x :: xs => do
    match ← step s x with
    | .done t => return t
    | .yield t => foldUntilM step t xs

/-- Least fixed point of an option-valued loop. Use a finite Run witness to
distinguish a propagated failure from nontermination. -/
def whileOption (step : σ → Option (ForInStep σ)) (s : σ) : Option σ :=
  match step s with
  | none => none
  | some (.done t) => some t
  | some (.yield t) => whileOption step t
partial_fixpoint

inductive Run (step : σ → Option (ForInStep σ)) : σ → Option σ → Prop where
  | fail {s} : step s = none → Run step s none
  | stop {s t} : step s = some (.done t) → Run step s (some t)
  | next {s t v} : step s = some (.yield t) → Run step t v → Run step s v

theorem Run.value {step : σ → Option (ForInStep σ)} {s v}
    (h : Run step s v) : whileOption step s = v := by
  induction h with
  | fail h | stop h => rw [whileOption, h]
  | next h _ ih => rw [whileOption, h]; exact ih

private def liftStep (step : σ → Except ε (ForInStep σ)) :
    Except ε σ → Option (ForInStep (Except ε σ))
  | .error e => some (.done (.error e))
  | .ok s => match step s with
    | .error e => some (.done (.error e))
    | .ok (.done t) => some (.done (.ok t))
    | .ok (.yield t) => some (.yield (.ok t))

/-- The caller reserves a distinct error for divergence. Finite derivations
are independent of this marker. -/
def whileResult (diverged : ε) (step : σ → Except ε (ForInStep σ)) (s : σ) : Except ε σ :=
  (whileOption (liftStep step) (.ok s)).getD (.error diverged)

inductive ResultRun (step : σ → Except ε (ForInStep σ)) : σ → Except ε σ → Prop where
  | fail {s e} : step s = .error e → ResultRun step s (.error e)
  | stop {s t} : step s = .ok (.done t) → ResultRun step s (.ok t)
  | next {s t v} : step s = .ok (.yield t) → ResultRun step t v → ResultRun step s v

theorem ResultRun.value {step : σ → Except ε (ForInStep σ)} {s v}
    (h : ResultRun step s v) (diverged : ε) : whileResult diverged step s = v := by
  have lift : Run (liftStep step) (.ok s) (some v) := by
    induction h with
    | fail h | stop h => exact .stop (by simp [liftStep,h])
    | next h _ ih => exact .next (by simp [liftStep,h]) ih
  unfold whileResult
  rw [lift.value]
  rfl

/-- A typed lambda term generated from the Rust syntax. All free symbols
either have fixed semantics below or are resolved in an explicit interface. -/
inductive Term where
  | number (value : Nat)
  | scalarInteger (value : Nat)
  | wildcard
  | caseE (value : Term) (arms : List (Term × Term))
  | text (value : String)
  | character (code : Nat)
  | var (name : String)
  | builtin (name : String)
  | external (name : String)
  | app (f x : Term)
  | letE (name : String) (value body : Term)
  | lam (name : String) (body : Term)
  | ite (test yes no : Term)
  deriving Lean.FromJson, Inhabited

open Lean in
private def localId (name : String) := mkIdent (Name.mkSimple ("rustLocal_" ++ name))

private def applicationParts : Term → List Term → Term × List Term
  | .app f x, args => applicationParts f (x :: args)
  | head, args => (head, args)

open Lean Elab Term Parser.Term in
partial def Term.syntax (model : Name) : Fold.Term → TermElabM (TSyntax `term)
  | .number n => do `(($(Syntax.mkNumLit (toString n)) : Nat))
  | .scalarInteger n => do `(($(Syntax.mkNumLit (toString n)) : $(mkIdent (model ++ `Scalar))))
  | .wildcard => `(_)
  | .caseE value arms => do
    let alternatives ← arms.toArray.mapM fun (pat, body) => do
      `(matchAltExpr| | $(← pat.syntax model) => $(← body.syntax model))
    let discr ← value.syntax model
    `(match ($discr:term) with $alternatives:matchAlt*)
  | .text t => pure (Syntax.mkStrLit t)
  | .character n => `(Char.ofNat $(Syntax.mkNumLit (toString n)))
  | .var n => pure (localId n)
  | .external n => pure (mkIdent (model ++ Name.mkSimple n))
  | .letE n value body => do
    `(let $(localId n) := $(← value.syntax model); $(← body.syntax model))
  | .lam n body => do `(fun $(localId n) => $(← body.syntax model))
  | e@(.app _ _) => do
    let (f, xs) := applicationParts e []
    let head ← f.syntax model
    let args ← xs.toArray.mapM (·.syntax model)
    `(($head $args*))
  | .ite t y n => do
    let test ← t.syntax model
    let yes ← y.syntax model
    let no ← n.syntax model
    `(if $test then $yes else $no)
  | .builtin n => do
    match n with
    | "emptyMap" => `(List.nil)
    | "ensure" => `(Fold.ensure)
    | "getD" => `(Fold.getD)
    | "erase" => `(Fold.erase)
    | "insert" => `(Fold.insert)
    | "mapValues" => `(Fold.mapValues)
    | "fold" => `(List.foldl)
    | "foldUntil" => `(Fold.foldUntil)
    | "foldUntilM" => `(Fold.foldUntilM)
    | "whileOption" => `(Fold.whileOption)
    | "whileResult" => `(Fold.whileResult)
    | "loopDone" => `(ForInStep.done)
    | "loopYield" => `(ForInStep.yield)
    | "foldM" => `(List.foldlM)
    | "bindStateResult" => `(Fold.bindStateResult)
    | "bindResult" => `(Except.bind)
    | "nil" => `(List.nil)
    | "cons" => `(List.cons)
    | "none" => `(Option.none)
    | "some" => `(Option.some)
    | "bindOption" => `(Option.bind)
    | "optionCase" => `(fun x f d => Option.elim x d f)
    | "not" => `(Not)
    | "ok" => `(Except.ok)
    | "err" => `(Except.error)
    | "lt" => `(LT.lt)
    | "gt" => `(GT.gt)
    | "le" => `(LE.le)
    | "ge" => `(GE.ge)
    | "range" => `(List.range)
    | "head?" => `(List.head?)
    | "tail" => `(List.tail)
    | "singletonTuple" => `(Fold.SingletonTuple.mk)
    | "vecLast?" => `(List.getLast?)
    | "vecInit" => `(List.dropLast)
    | "truncate" => `(fun xs n => List.take n xs)
    | "append" => `(List.append)
    | "push" => `(fun xs x => xs ++ [x])
    | "truth" => `(True)
    | "falsehood" => `(False)
    | "pair" => `(Prod.mk)
    | "fst" => `(Prod.fst)
    | "snd" => `(Prod.snd)
    | "unit" => `(Unit.unit)
    | "add" => `(HAdd.hAdd)
    | "sub" => `(HSub.hSub)
    | "mul" => `(HMul.hMul)
    | "div" => `(HDiv.hDiv)
    | "neg" => `(Neg.neg)
    | "eq" => `(Fold.equal)
    | "ne" => `(Fold.unequal)
    | "zero" => `((0 : $(mkIdent (model ++ `Scalar))))
    | "one" => `((1 : $(mkIdent (model ++ `Scalar))))
    | _ => throwError "unsupported fold primitive {n}"

end RustFragment.Fold
