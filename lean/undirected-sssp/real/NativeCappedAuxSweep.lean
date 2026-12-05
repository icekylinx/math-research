import NativeCappedKeyDrops

/-! A persistent auxiliary state is threaded through the actual selected
children in rank order. Correctness of an auxiliary callback can use
a property of the reference history at its return. The proof propagates
that property backwards from the whole enclosing sweep, and propagates
the heap invariant forwards from the initial state. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCappedAuxSweep
open NativeColdIntervals (Range)
open NativeColdOrder (Acc Service Item)
open NativeColdPhysical (State)
open NativeColdPivot (Directory)
open NativeCappedSweep (Step)

structure Context (K U : Type) where
  allowed : K → Prop
  ready : K → U → Prop

structure Action (ctx : Context K U) (start : K) (observe : X → K) (reference : X) where
  eval : U → X × U
  prior : ctx.allowed (observe reference) → ctx.allowed start
  correct : ∀u,ctx.ready start u → ctx.allowed (observe reference) →
    (eval u).1=reference ∧ ctx.ready (observe reference) (eval u).2

variable {ctx : Context K U}
def pure (observe : X → K) (x : X) : Action ctx (observe x) observe x :=
  ⟨fun u => (x,u),id,fun _ ready _ => ⟨rfl,ready⟩⟩

def bind {start : K} {first : X → K} {x : X} (op : Action ctx start first x)
    {last : Y → K} {ref : X → Y} (next : ∀v,Action ctx (first v) last (ref v)) : Action ctx start last (ref x) :=
  ⟨fun u => let got := op.eval u; (next got.1).eval got.2,
   fun allowed => op.prior ((next x).prior allowed), by
    intro u ready allowed
    obtain ⟨eq,good⟩ := op.correct u ready ((next x).prior allowed)
    dsimp only
    rw [eq]
    exact (next x).correct _ good allowed⟩

def rebase {a b : K} {observe : X → K} {x : X} (same : a=b) (op : Action ctx a observe x) :
    Action ctx b observe x := same ▸ op

def map {start : K} {first : X → K} {x : X} (op : Action ctx start first x)
    (last : Y → K) (f : X → Y) (same : ∀v,last (f v)=first v) : Action ctx start last (f x) :=
  bind op (fun v => (same v) ▸ pure last (f v))

abbrev Log (A T : Type) (tree : MarkTree.Tree ℝ) :=
  List (NativePhysicalCalendar.Sample A T tree) × ClosedPhysicalRoot.Book A T

def log (s : State A T g h) : Log A T g := (s.samples,s.store.machine.body)

abbrev snapshot (s : Acc A T g h m M) := log s.state
abbrev issued (s : State A T g h × Option M) := log s.1
variable {A T M U : Type} {ctx : Context (Log A T g) U}
variable (step : Step A T g h m) (unchanged : ∀ r bits s,log (step r bits s).physical=log s)
variable (d : Directory h m) (serve : Service A T g h m M)
variable (visit : ∀ i memo s,Action ctx (log s) issued (serve.visit i memo s))

def hot (i : Fin (m+1)) (memo : M) (a : Acc A T g h m M) :
    Action ctx (snapshot a) snapshot (NativeColdOrder.hot serve i memo a) :=
  map (visit i memo a.state) snapshot (fun got =>
    let save := match got.2 with | none => a.reverse | some v => .hot i v::a.reverse
    {a with state:=got.1,reverse:=save,served:=a.served+1}) (fun _ => rfl)

/-- Retarget a verified action without changing its evaluation function. -/
def retarget {ctx : Context K U} {k : K} {see : X→K} {x y : X}
    (op : Action ctx k see x) (eq : x=y) : Action ctx k see y :=
  ⟨op.eval,fun ok => op.prior (eq.symm ▸ ok),fun u ready allow =>
    let checked := op.correct u ready (eq.symm ▸ allow)
    ⟨checked.1.trans eq,eq ▸ checked.2⟩⟩

def dispatch {I B : Type*} (p : Option I) : (p=none→B)→(∀i,p=some i→B)→B :=
  match p with
  | none => fun empty _ => empty rfl
  | some i => fun _ present => present i rfl

theorem dispatch_none {I B : Type*} {p : Option I} (h : p=none) (empty : p=none→B) (present : ∀i,p=some i→B) :
    dispatch p empty present=empty h := by
  subst p
  rfl

theorem dispatch_some {I B : Type*} {p : Option I} {i : I} (h : p=some i) (empty : p=none→B) (present : ∀i,p=some i→B) :
    dispatch p empty present=present i h := by
  subst p
  rfl

def scan : (n : Nat) → (r : Range h) → (a : Acc A T g h m M) →
    Action ctx (snapshot a) snapshot (NativeCappedSweep.scan step d serve n r a)
  | 0,r,a => pure snapshot {a with reverse:=.cold r::a.reverse,exhausted:=a.exhausted+1}
  | n+1,r,a => by
    let out := step r a.opened a.state
    let next := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1}
    have same := unchanged r a.opened a.state
    refine dispatch out.pivot (fun selected => ?_) (fun pivot selected => ?_)
    · refine retarget (rebase same (pure snapshot {next with reverse:=.cold r::a.reverse})) ?_
      simp only [NativeCappedSweep.scan,show (step r a.opened a.state).pivot=none from selected] <;> rfl
    · let child := d.bounds.get pivot.index
      let opened := {next with starts:=a.starts+1}
      let left := if e : r.first.val<child.first.val then NativeCappedSweep.scan step d serve n (NativeColdIntervals.left r child e) opened else opened
      let middle := NativeColdOrder.hot serve pivot.index (serve.first pivot) left
      let head : Action ctx (snapshot opened) snapshot left :=
        if e : r.first.val<child.first.val then retarget (scan n (NativeColdIntervals.left r child e) opened) (by simp only [left,dite_eq_left e])
        else retarget (pure snapshot opened) (by simp only [left,dite_eq_right e])
      let rest (v : Acc A T g h m M) : Action ctx (snapshot v) snapshot
          (if e : child.last.val<r.last.val then NativeCappedSweep.scan step d serve n (NativeColdIntervals.right r child e) v else v) :=
        if e : child.last.val<r.last.val then retarget (scan n (NativeColdIntervals.right r child e) v) (by rw [dite_eq_left e])
        else retarget (pure snapshot v) (by rw [dite_eq_right e])
      refine retarget (rebase same (bind (bind head (hot serve visit pivot.index (serve.first pivot))) rest)) ?_
      simp only [NativeCappedSweep.scan,show (step r a.opened a.state).pivot=some pivot from selected] <;> rfl

def sweep : (items : List (Item M h m)) → (a : Acc A T g h m M) →
    Action ctx (snapshot a) snapshot (NativeCappedSweep.sweep step d serve items a)
  | [],a => pure snapshot a
  | .cold r::xs,a => bind (scan step unchanged d serve visit (NativeColdOrder.length r) r a) (sweep xs)
  | .hot i memo::xs,a => bind (hot serve visit i memo a) (sweep xs)

end UndirectedSSSP.NativeCappedAuxSweep
