import PyO3.Control

/-! Value and effect postconditions for source-selected Python bodies. -/
namespace PyO3.Post
open Expression Control

/-- An outcome records only the operations producing the value. Branch
tests, code locations and unexecuted alternatives are absent. -/
inductive Origin where
  | empty
  | pair (left right : Origin)
  | operation (name : String) (args : Origin)
  | invocation (callee args : Origin)
  | closure (kind : String) (args : Origin)
  deriving Inhabited, Lean.ToExpr, DecidableEq

private def pairs (join : Origin → Origin → Origin) (l r : List Origin) :=
  l.flatMap fun x => r.map (join x)

def origins : Plan → List Origin
  | .empty => [.empty]
  | .seq x y => pairs .pair (origins x) (origins y)
  | .op k x => (origins x).map (.operation k)
  | .call _ f args => pairs .invocation (origins f) (origins args)
  | .choose _ x y | .logical _ x y => origins x ++ origins y
  | .scope k x _ => (origins x).map (.closure k)

variable {S V : Type}

/-- The witnesses include the actual values accepted by every operand
and the primitive that produced each result. A runtime may be partial,
stateful, or nondeterministic. -/
inductive Produces (m : Model S V) : Origin → List V → Prop where
  | empty : Produces m .empty []
  | pair : Produces m x vs → Produces m y ws → Produces m (.pair x y) (vs ++ ws)
  | op : Produces m x vs → m.perform (.op k) vs s (.ok v) t →
      Produces m (.operation k x) [v]
  | call : Produces m f [g] → Produces m x vs → m.perform (.invoke site g) vs s (.ok v) t →
      Produces m (.invocation f x) [v]
  | closure : Produces m x vs → m.perform (.closure k body) vs s (.ok v) t →
      Produces m (.closure k x) [v]

private theorem pair_mem {x y : Origin} {l r : List Origin} (join : Origin → Origin → Origin)
    (hx : x ∈ l) (hy : y ∈ r) : join x y ∈ pairs join l r :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private theorem single_ok {r : Except V V} {vs} (h : single r = .ok vs) :
    ∃ v, r = .ok v ∧ vs = [v] := by
  cases r <;> simp [single] at *
  exact h.symm

theorem origin {m : Model S V} {p s r t xs} (run : Eval m p s r t xs) :
    ∀ vs, r = .ok vs → ∃ x ∈ origins p, Produces m x vs := by
  induction run <;> rintro vs success <;> try contradiction
  case empty => cases success; exact ⟨_,List.mem_singleton_self _,.empty⟩
  case seq ih jh =>
    cases success
    obtain ⟨_,hx,a⟩ := ih _ rfl
    obtain ⟨_,hy,b⟩ := jh _ rfl
    exact ⟨_,pair_mem .pair hx hy,.pair a b⟩
  case op effect ih =>
    obtain ⟨v,rfl,rfl⟩ := single_ok success
    obtain ⟨x,hx,a⟩ := ih _ rfl
    exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,.op a effect⟩
  case scope effect ih =>
    obtain ⟨v,rfl,rfl⟩ := single_ok success
    obtain ⟨x,hx,a⟩ := ih _ rfl
    exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,.closure a effect⟩
  case invoke effect ih jh =>
    obtain ⟨v,rfl,rfl⟩ := single_ok success
    obtain ⟨_,hf,a⟩ := ih _ rfl
    obtain ⟨_,hx,b⟩ := jh _ rfl
    exact ⟨_,pair_mem .invocation hf hx,.call a b effect⟩
  case choose ih jh =>
    obtain ⟨x,hx,a⟩ := jh _ success
    refine ⟨x,?_,a⟩
    simp only [origins, List.mem_append]
    split at hx <;> grind
  case done ih =>
    obtain ⟨x,hx,a⟩ := ih _ success
    exact ⟨x,List.mem_append_left _ hx,a⟩
  case more ih jh =>
    obtain ⟨x,hx,a⟩ := jh _ success
    exact ⟨x,List.mem_append_right _ hx,a⟩

abbrev Test := Origin → Bool

/-- One observed input corresponds to one positional argument, keyword,
unpacking operation or target address. -/
def Origin.values : Origin → List Origin
  | .empty => []
  | .pair x y => x.values ++ y.values
  | x => [x]

def Origin.inputs : Origin → List Origin
  | .operation _ xs | .invocation _ xs | .closure _ xs => xs.values
  | _ => []

def atIndex (i : Nat) (test : Test) (args : List Origin) :=
  (args[i]?).any test

def argument (i : Nat) (test : Test) : Test := fun x => atIndex i test x.inputs
def component (i : Nat) (test : Test) : Test := fun x => atIndex i test x.values

def operator (label : String) : Test
  | .operation op _ => op == label
  | _ => false

def invocation (callee : Test) : Test
  | .invocation f _ => callee f
  | _ => false

def either (p q : Test) : Test := fun x => p x || q x
def both (p q : Test) : Test := fun x => p x && q x

def accepted (m : Model S V) (p : Test) (vs : List V) :=
  ∃ x, p x ∧ Produces m x vs

theorem evaluated {m : Model S V} {p s t xs vs} (run : Eval m p s (.ok vs) t xs)
    (test : Test) (h : (origins p).all test) : accepted m test vs := by
  obtain ⟨x,mem,a⟩ := origin run _ rfl
  exact ⟨x,List.all_eq_true.mp h x mem,a⟩

variable {m : Machine S V} {s t : S} {out : Exit V} {e : Option V} {c : Code}
  {trace : List Action}

def Success (m : Machine S V) (a : Action) (v : V) : Prop :=
  ∃ e s b t, m a e s (.ok (v,b)) t

def Hit (m : Machine S V) (select : Action → Bool) (trace : List Action) :=
  ∃ a ∈ trace, select a ∧ ∃ v, Success m a v

private theorem hit_append (k : Action → Bool) (x y : List Action) :
    Hit m k (x ++ y) ↔ Hit m k x ∨ Hit m k y := by
  simp only [Hit,List.mem_append]
  grind

private theorem hit_cons (k : Action → Bool) (a : Action) (xs : List Action) :
    Hit m k (a::xs) ↔ (k a ∧ ∃ v, Success m a v) ∨ Hit m k xs := by
  simp only [Hit,List.mem_cons]
  grind

private theorem success_of {a : Action} {v b} (step : m a e s (.ok (v,b)) t) :
    Success m a v := ⟨_,_,_,_,step⟩

/-- Can the suite finish normally or return without completing a
selected action? Overapproximate arbitrary loop counts and exceptions. -/
def misses (select : Action → Bool) : Code → Bool × Bool
  | .skip => (true,false)
  | .stop | .again | .rethrow => (false,false)
  | .atom a => match a.kind with
    | .returnValue => (false,!select a)
    | .raiseError => (false,false)
    | _ => (!select a,false)
  | .seq x y =>
    let a := misses select x
    let b := misses select y
    (a.1 && b.1,a.2 || (a.1 && b.2))
  | .branch k x y =>
    let a := misses select x
    let b := misses select y
    (!select k && (a.1 || b.1), !select k && (a.2 || b.2))
  | .loop k x y =>
    (!select k,!select k && ((misses select x).2 || (misses select y).2))
  | .protect x h y =>
    let a := misses select x
    let b := misses select h
    let d := misses select y
    ((a.1 && d.1) || b.1,a.2 || b.2 || (a.1 && d.2))
  | .cleanup x y =>
    let a := misses select x
    let b := misses select y
    (a.1 && b.1,b.2 || (a.2 && b.1))
  | .managed x k => (!select k,!select k && (misses select x).2)

def Clean (o : Exit V) := o = .next ∨ ∃ v, o = .returned v

set_option maxHeartbeats 2400000
private theorem avoided (select : Action → Bool) (run : Run m e c s out t trace) :
    ¬ Hit m select trace →
    (out = .next → (misses select c).1) ∧
    (∀ v, out = .returned v → (misses select c).2) := by
  induction run <;> simp only [hit_append,hit_cons, misses] at *
  case atom =>
    rename_i r _ _ _ _ step
    unfold finish
    split <;> try grind
    have succeeded := success_of step
    split <;> grind
  case branch step _ _ =>
    have succeeded := success_of step
    split at * <;> grind
  case managed _ step _ =>
    unfold leaveResult
    split <;> try grind
    have succeeded := success_of step
    grind
  case halt step _ _ _ _ =>
    have succeeded := success_of step
    split <;> grind
  case endLoop step _ _ =>
    have succeeded := success_of step
    grind
  case cleanup => unfold restore; split <;> grind
  all_goals grind

theorem must {select : Action → Bool} (run : Run m e c s out t trace)
    (normal : Clean out) (cert : misses select c = (false,false)) : Hit m select trace := by
  have h := avoided select run
  rw [cert] at h
  unfold Clean at normal
  grind

theorem returned (run : Run m e c s out t trace) :
    ∀ v, out = .returned v →
      ∃ a ∈ trace, a.kind = .returnValue ∧ Success m a v := by
  induction run <;>
    try simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
  case atom => unfold finish; split <;> first | grind | split <;> grind [Success]
  case halt => split <;> grind
  case cleanup => unfold restore; split <;> grind
  case managed => unfold leaveResult; split <;> grind
  all_goals grind

structure Clause where
  select : Action → Bool
  accepts : Test
  required : Bool := true

def Clause.check (p : Clause) (c : Code) :=
  !c.all (fun a => !p.select a) &&
    (!p.required || misses p.select c == (false,false)) &&
    c.all (fun a => !p.select a || (origins a.inputs).all p.accepts)

inductive Result where
  | value (test : Test)
  | unit
  | fails

def empty : Test
  | .empty => true
  | _ => false

def Result.accepts : Result → Test
  | .value p => p
  | .unit => empty
  | .fails => fun _ => false

def Result.check (p : Result) (c : Code) :=
  let paths := misses (fun _ => false) c
  (match p with
    | .unit => true
    | .value _ => !paths.1 && paths.2
    | .fails => !paths.1 && !paths.2) &&
  c.all fun a => a.kind != .returnValue || (origins a.inputs).all p.accepts

structure Contract where
  name : String
  result : Result
  effects : List Clause := []

def Contract.check (spec : Contract) (b : Body) :=
  spec.name == b.name && spec.result.check b.code && spec.effects.all (·.check b.code)

/-- In an ordinary Python frame a return with an expression delivers
its value. A bare return delivers the distinguished None value. -/
def Returns (rt : Runtime S V) (null : V) :=
  ∀ a e vs u v b t, rt.complete a e vs u (.ok (v,b)) t → a.kind = .returnValue →
    v = vs.headD null

def Delivered (rt : Runtime S V) (a : Action) (test : Test) (v : V) :=
  ∃ e vs u b t, accepted (rt.model a e) test vs ∧ rt.complete a e vs u (.ok (v,b)) t

def Conforms (rt : Runtime S V) (null : V) (spec : Contract) (out : Exit V)
    (trace : List Action) : Prop :=
  (out = .next → spec.result = .unit) ∧
  (∀ v, out = .returned v → ∃ a ∈ trace, a.kind = .returnValue ∧
    ∃ e vs, accepted (rt.model a e) spec.result.accepts vs ∧ v = vs.headD null) ∧
  (∀ p ∈ spec.effects, (p.required → Clean out → Hit rt.machine p.select trace) ∧
    ∀ a ∈ trace, p.select a → ∀ e s vs u sites z t,
      Eval (rt.model a e) a.inputs s (.ok vs) u sites →
      rt.complete a e vs u z t → accepted (rt.model a e) p.accepts vs)

theorem sound {rt : Runtime S V} {null : V} {b : Body} {p : Contract}
    (law : Returns rt null) (checked : p.check b)
    (run : Run rt.machine e b.code s out t trace) : Conforms rt null p out trace := by
  simp only [Contract.check, Result.check, Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨_,paths,values⟩,effects⟩ := checked
  refine ⟨?_,?_,?_⟩
  · intro hn
    have skip := (avoided (fun _ => false) run (by simp [Hit])).1 hn
    split at paths <;> simp_all
  · intro v hv
    obtain ⟨a,mem,kind,ev,pre,bv,post,sites,act⟩ := returned run v hv
    have ok := List.all_eq_true.mp (run.checked _ values) _ mem
    simp only [kind,bne_self_eq_false,Bool.false_or] at ok
    cases act with
    | completed input done =>
      exact ⟨a,mem,kind,_,_,evaluated input _ ok,law _ _ _ _ _ _ _ done kind⟩
  · intro cl included
    have ok := effects cl included
    simp only [Clause.check, Bool.and_eq_true] at ok
    refine ⟨fun req normal => must run normal (by simpa [req] using ok.1.2),?_⟩
    intro a mem selected _ _ _ _ _ _ _ input _
    have localCheck := List.all_eq_true.mp (run.checked _ ok.2) a mem
    exact evaluated input _ (by simpa [selected] using localCheck)

theorem required {rt : Runtime S V} {null : V} {p : Contract} {cl : Clause}
    (post : Conforms rt null p out trace) (normal : Clean out)
    (mem : cl ∈ p.effects) (obligation : cl.required) :
    ∃ a ∈ trace, cl.select a ∧ ∃ v, Delivered rt a cl.accepts v := by
  obtain ⟨need,valid⟩ := post.2.2 cl mem
  obtain ⟨a,inside,selected,v,e,s,b,t,xs,act⟩ := need obligation normal
  cases act with
  | completed input done =>
    exact ⟨a,inside,selected,v,_,_,_,_,_,valid a inside selected _ _ _ _ _ _ _ input done,done⟩

/-- A deterministic interpretation permits ordinary value equations.
It is enough that each successful primitive agree with the algebra. -/
structure Algebra (V : Type) where
  op : String → List V → V
  call : V → List V → V
  close : String → List V → V

def Algebra.interpret (d : Algebra V) (null : V) : Origin → List V
  | .empty => []
  | .pair x y => d.interpret null x ++ d.interpret null y
  | .operation k x => [d.op k (d.interpret null x)]
  | .invocation f x => [d.call ((d.interpret null f).headD null) (d.interpret null x)]
  | .closure k x => [d.close k (d.interpret null x)]

def Agrees (d : Algebra V) (m : Model S V) :=
  ∀ k args s v t, m.perform k args s (.ok v) t →
    v = match k with
      | .op n => d.op n args
      | .invoke _ f => d.call f args
      | .closure n _ => d.close n args

theorem Produces.value {d : Algebra V} {model : Model S V} {x vs}
    (h : Produces model x vs) (law : Agrees d model) (null : V) :
    d.interpret null x = vs := by
  induction h with
  | empty => rfl
  | pair _ _ i j => simp only [Algebra.interpret,i,j]
  | op _ op i | closure _ op i =>
    simp only [Algebra.interpret,i]
    exact congrArg (fun v => [v]) (law _ _ _ _ _ op).symm
  | call _ _ op i j =>
    simp only [Algebra.interpret,i,j]
    exact congrArg (fun v => [v]) (law _ _ _ _ _ op).symm

theorem equations {rt : Runtime S V} {null : V} {p : Contract}
    (post : Conforms rt null p out trace) {v : V} (returnedValue : out = .returned v)
    (d : Algebra V) (laws : ∀ a ∈ trace, ∀ e, Agrees d (rt.model a e)) :
    ∃ x, p.result.accepts x ∧ v = (d.interpret null x).headD null := by
  obtain ⟨a,mem,_,e,vs,⟨x,ok,h⟩,eq⟩ := post.2.1 v returnedValue
  exact ⟨x,ok,by rw [h.value (laws a mem e) null,eq]⟩

/-- A separate name check keeps a missing body or a second definition
with the same lexical name from satisfying a specification by accident. -/
def verify (claims : List Contract) (file : List Body) :=
  claims.all fun p =>
    match file.filter (·.name == p.name) with
    | [b] => p.check b
    | _ => false

def Verified (claims : List Contract) (file : List Body) : Prop :=
  ∀ p ∈ claims, ∃ b, file.filter (·.name == p.name) = [b] ∧
    ∀ {S V : Type} {rt : Runtime S V} {null : V} {e s out t trace},
    Returns rt null → Run rt.machine e b.code s out t trace → Conforms rt null p out trace

theorem verify_sound {claims : List Contract} {file : List Body} (checked : verify claims file) :
    Verified claims file := by
  intro p hp
  have found := List.all_eq_true.mp checked p hp
  split at found
  · exact ⟨_,by assumption,fun law run => sound law found run⟩
  · contradiction


/-- Extract the origins of selected instructions without relying on
line numbers. The expression model remains responsible for lookup,
evaluation order and errors. -/
def collect (select : Action → Bool) : Code → List Origin
  | .skip | .stop | .again | .rethrow => []
  | .atom a => if select a then origins a.inputs else []
  | .seq x y | .cleanup x y => collect select x ++ collect select y
  | .branch a x y | .loop a x y =>
    (if select a then origins a.inputs else []) ++ collect select x ++ collect select y
  | .protect x h y => collect select x ++ collect select h ++ collect select y
  | .managed x a => collect select x ++ if select a then origins a.inputs else []

/-- A single source expression for one or more matching operations.
The check rejects a missing instruction or a second distinct origin. -/
def unique (select : Action → Bool) (code : Code) (x : Origin) : Bool :=
  !code.all (fun a => !select a) &&
    code.all (fun a => !select a || decide (origins a.inputs = [x]))

theorem inputs_eq {rt : Runtime S V} {select : Action → Bool} {x : Origin}
    (checked : unique select c x) (run : Run rt.machine e c s out t trace)
    {a : Action} (mem : a ∈ trace) (selected : select a)
    {ex i vs j xs} (ev : Eval (rt.model a ex) a.inputs i (.ok vs) j xs)
    (d : Algebra V) (laws : Agrees d (rt.model a ex)) (null : V) :
    vs = d.interpret null x := by
  have ok := List.all_eq_true.mp (run.checked _ (Bool.and_eq_true_iff.mp checked).2) _ mem
  simp [selected] at ok
  obtain ⟨y,hy,h⟩ := origin ev _ rfl
  rw [ok,List.mem_singleton] at hy
  subst y
  exact (h.value laws null).symm

theorem normal {rt : Runtime S V} {null : V} {p : Contract}
    (post : Conforms rt null p out trace) (succeeds : Clean out)
    {test : Test} (kind : p.result = .value test) :
    ∃ v, out = .returned v ∧ ∃ a ∈ trace, a.kind = .returnValue ∧
      ∃ e vs, accepted (rt.model a e) test vs ∧ v = vs.headD null := by
  rcases succeeds with hn | ⟨v,hv⟩
  · have := post.1 hn
    rw [kind] at this
    contradiction
  · exact ⟨v,hv,by simpa only [kind,Result.accepts] using post.2.1 v hv⟩

theorem no_success {rt : Runtime S V} {null : V} {p : Contract}
    (post : Conforms rt null p out trace) (kind : p.result = .fails) : ¬Clean out := by
  rintro (hn | ⟨v,hv⟩)
  · have := post.1 hn
    rw [kind] at this
    contradiction
  · obtain ⟨_,_,_,_,_,⟨_,impossible,_⟩,_⟩ := post.2.1 v hv
    simp [kind,Result.accepts] at impossible


/-- A check that a producer has completed successfully before a consumer
can run. Loops, exception handlers and context managers are opaque here.
They can still establish a prerequisite via `misses`. -/
def guarded (producer consumer : Action → Bool) : Code → Bool
  | .seq x y => guarded producer consumer x &&
      (!(misses producer x).1 || guarded producer consumer y)
  | .branch a x y => !consumer a && (producer a ||
      (guarded producer consumer x && guarded producer consumer y))
  | c => c.all (fun a => !consumer a)

def Earlier (m : Machine S V) (producer consumer : Action → Bool) (xs : List Action) :=
  ∀ a ∈ xs, consumer a → ∃ l r, xs = l ++ a :: r ∧ Hit m producer l

private theorem joined {producer consumer : Action → Bool} {xs ys : List Action}
    (h : Earlier m producer consumer xs)
    (k : Hit m producer xs ∨ Earlier m producer consumer ys) :
    Earlier m producer consumer (xs ++ ys) := by
  intro a ha chosen
  rcases List.mem_append.mp ha with left | right
  · obtain ⟨l,r,eq,hit⟩ := h a left chosen
    exact ⟨l,r ++ ys,by simp [eq],hit⟩
  rcases k with hit | rest
  · obtain ⟨l,r,eq⟩ := List.append_of_mem right
    exact ⟨xs ++ l,r,by simp [eq],(hit_append _ _ _).mpr (.inl hit)⟩
  · obtain ⟨l,r,eq,hit⟩ := rest a right chosen
    exact ⟨xs ++ l,r,by simp [eq],(hit_append _ _ _).mpr (.inr hit)⟩

theorem earlier {producer consumer : Action → Bool}
    (run : Run m e c s out t trace) (cert : guarded producer consumer c) :
    Earlier m producer consumer trace := by
  induction c generalizing e s out t trace with
  | seq x y ih jh =>
    simp only [guarded,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at cert
    cases run with
    | short first _ => exact ih first cert.1
    | seq first next =>
      apply joined (ih first cert.1)
      rcases cert.2 with impossible | ok
      · left
        apply Classical.byContradiction
        intro miss
        have := (avoided producer first miss).1 rfl
        simp [impossible] at this
      · exact .inr (jh next ok)
  | branch a x y ih jh =>
    simp only [guarded,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at cert
    have single : Earlier m producer consumer [a] := by
      intro b hb selected
      rw [List.mem_singleton] at hb
      exact False.elim (by grind)
    cases run with
    | branchError => exact single
    | branch step rest =>
      apply joined single
      rcases cert.2 with gate | ⟨left,right⟩
      · exact .inl ⟨a,List.mem_singleton_self _,gate,_,success_of step⟩
      · right
        split at rest
        · exact ih rest left
        · exact jh rest right
  | _ =>
    intro a ha selected
    have h := List.all_eq_true.mp (run.checked (fun a => !consumer a) cert) a ha
    simp [selected] at h

end PyO3.Post
