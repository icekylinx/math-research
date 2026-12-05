import NativeSoftBodyChildExpiry
import NativeSoftBodyChildItinerary

/-! Distinguish two visits to the same hanging group when its physical
parent face has changed. The old top session closes before the pending raw
offers and before installing its successor. Comparing all light ancestors
uses at most one comparison per shared stack position. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyChildStack
open NativeCutTable (Face)
open NativeSoftBodyChildItinerary (Visit)
open NativeSoftBodyGrowingInput (State)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyGrowingService (Good)
open NativeSoftBodyChildExpiry (Context)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)

abbrev Stamp := Nat × Face

def equal (cmp : DecidableLE ℝ) (a b : ℝ) :=
  @decide (a≤b) (cmp a b) && @decide (b≤a) (cmp b a)

def same (cmp : DecidableLE ℝ) (a b : Stamp) :=
  decide (a.1=b.1) && equal cmp a.2.nominal b.2.nominal &&
  equal cmp a.2.earlier.endpoint b.2.earlier.endpoint && decide (a.2.earlier.closed=b.2.earlier.closed) &&
  equal cmp a.2.later.endpoint b.2.later.endpoint && decide (a.2.later.closed=b.2.later.closed)

private theorem equal_iff (cmp : DecidableLE ℝ) (a b : ℝ) : equal cmp a b=true ↔ a=b := by
  simp only [equal,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h=>le_antisymm h.1 h.2,fun eq=>⟨eq.le,eq.ge⟩⟩

theorem same_iff (cmp : DecidableLE ℝ) (a b : Stamp) : same cmp a b=true ↔ a=b := by
  rcases a with ⟨i,⟨⟨u,k⟩,⟨v,l⟩,w⟩⟩
  rcases b with ⟨j,⟨⟨u',k'⟩,⟨v',l'⟩,w'⟩⟩
  simp only [same,Bool.and_eq_true,decide_eq_true_eq,equal_iff,Prod.mk.injEq,Face.mk.injEq,NativeCuts.Cut.mk.injEq]
  tauto

structure Delta where
  common : Nat
  tests : Nat
  ended : List Stamp

def compareStacks (cmp : DecidableLE ℝ) : List Stamp→List Stamp→Delta
  | [],_ => ⟨0,0,[]⟩
  | x::xs,[] => ⟨0,0,x::xs⟩
  | x::xs,y::ys =>
    if same cmp x y then
      let rest := compareStacks cmp xs ys
      ⟨rest.common+1,rest.tests+1,rest.ended⟩
    else ⟨0,1,x::xs⟩

theorem compared (cmp : DecidableLE ℝ) (before next : List Stamp) :
    let out := compareStacks cmp before next
    out.ended=before.drop out.common ∧ before.take out.common=next.take out.common ∧
      out.tests≤before.length ∧ out.tests≤next.length ∧ out.common≤out.tests := by
  induction before generalizing next with
  | nil => simp [compareStacks]
  | cons x xs ih =>
    cases next with
    | nil => simp [compareStacks]
    | cons y ys =>
      by_cases eq : same cmp x y=true
      · have values := (same_iff cmp x y).mp eq
        obtain ⟨ended,taken,a,b,c⟩ := ih ys
        simp only [compareStacks,eq,if_true,List.drop_succ_cons,List.take_succ_cons,List.length_cons]
        exact ⟨ended,congrArg₂ List.cons values taken,by omega,by omega,by omega⟩
      · simp [compareStacks,eq]

def marks (visits : List Visit) : List Stamp := visits.filterMap fun v=>v.face.map (fun f=>(v.edge.separator,f))

variable (owner : Fin n→Option (Fin b)) (owners : Array Nat) (page : NativeSoftBodyWarmProgram.Page room)
variable (dir : Directory n m) (cursor : WarmCursor.Cursor) (cmp : DecidableLE ℝ)

def observe (visits : List Visit) (current : Option (Fin m)) (s : State n m b) : State n m b :=
  let stack := marks visits
  let old := s.bank.shared.children
  let delta := compareStacks cmp old.stamps stack
  let retired := if delta.common=0 then old.exitDepth.bind (NativeSoftBodyCursorInstall.group m) else none
  let out := retired.elim s (NativeSoftBodyChildExpiry.close owner owners page dir cursor s)
  let shared := out.bank.shared
  let children := {shared.children with stamps:=stack,exitDepth:=current.map (fun i=>i.val+1),
      stampReads:=shared.children.stampReads+visits.length+delta.tests,changed:=shared.children.changed+retired.isSome.toNat}
  {out with bank:={out.bank with shared:={shared with children:=children}}}

variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (home : Fin n→Nat) (degree : T→Nat)
variable (book : Book A T) (extra : Context owner)

theorem observed (visits : List Visit) (current : Option (Fin m)) (s : State n m b)
    (good : Good addr owner home degree book s.bank) (old : extra.accept s.bank.shared.carry) :
    let out := observe owner owners page dir cursor cmp visits current s
    Good addr owner home degree book out.bank ∧ extra.accept out.bank.shared.carry := by
  let delta := compareStacks cmp s.bank.shared.children.stamps (marks visits)
  let retired := if delta.common=0 then s.bank.shared.children.exitDepth.bind (NativeSoftBodyCursorInstall.group m) else none
  let after_ := retired.elim s (NativeSoftBodyChildExpiry.close owner owners page dir cursor s)
  have live : Good addr owner home degree book after_.bank ∧ extra.accept after_.bank.shared.carry := by
    cases eq : retired with
    | none => simpa only [after_,eq,Option.elim_none] using And.intro good old
    | some i =>
      simpa only [after_,eq,Option.elim_some,NativeSoftBodyChildExpiry.closeList,List.foldl_cons,List.foldl_nil] using
        NativeSoftBodyChildExpiry.closed owner owners page dir cursor addr home degree book extra s [i] good old
  exact ⟨⟨live.1.locals,live.1.held,live.1.carry⟩,live.2⟩

end UndirectedSSSP.NativeSoftBodyChildStack
