import NativeSoftBodyNestedMoves
import NativeSoftBodyChildStack

/-! On a matching light itinerary, read the donor cell owned by the actual
parent occurrence. Retain an unchanged active stamp, finish a vanished one
once, and open a fresh two-batch cursor only if the true stored minimum
passes the frame's fixed right cut. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyNestedOpen
open NativeSoftBodyGrowingDelivery (Shared)
open NativeSoftBodyChildCells (Cell Rack Held)
open NativeSoftBodyChildItinerary (Visit)
open NativeSoftBodyNestedMoves (rack)
open NativeSoftBodyOnlineOwner (Target)
open NativeCutTable (Face)
open NativeDonorBank (Bin)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable (owner : Fin n→Option (Fin b)) (fine : Fin n→ℝ→Bool) (compare : DecidableLE ℝ)

def store (s : Shared n m b) (i : Nat) (c : Cell n) : Shared n m b :=
  let r := s.children.rack
  rack s {r with cells:=r.cells.setIfInBounds i (some c),visits:=r.visits+1}

def finish (s : Shared n m b) (i : Nat) (c : Cell n) (a : Held n) : Bin n ℝ × Shared n m b :=
  let old := NativeSoftBodyGrowingLifecycle.finish c.base a.cursor
  let cleaned := NativeSoftBodyChildExpiry.deep owner s a.target.child
  let bank := cleaned.children.rack
  (old.1,store (rack cleaned {bank with work:=bank.work+old.2}) i ⟨old.1,none⟩)

def positive (s : Shared n m b) (i : Nat) (bin : Bin n ℝ) (face : Face) (region : NativeOwnerLedger.Interval) :
    Shared n m b × Option Nat :=
  let r := s.children.rack
  let checked := rack s {r with visits:=r.visits+1}
  match NativeWarmInstall.minimum bin with
  | none => (checked,none)
  | some z =>
    if NativeSoftBodyLiveTransfer.rule face.earlier z then
      let born := NativeSoftBodyGrowingDelivery.opening owner checked bin face.earlier region fine
      let held : Held n := ⟨born.2.1,born.1,face⟩
      let edited := store born.2.2 i ⟨bin,some held⟩
      (NativeSoftBodyNestedMoves.drain owner fine edited,some born.2.1.child)
    else (checked,none)

def inspect (s : Shared n m b) (id : Nat) (v : Visit) : Shared n m b × Option Nat :=
  let i := 2*v.edge.separator
  let r := s.children.rack
  let read := rack s {r with visits:=r.visits+1}
  match v.face,r.cells[i]?.join with
  | some face,some c =>
    if c.base.parent=id then
      match c.held with
      | none => positive owner fine read i c.base face v.edge.region
      | some a =>
        if NativeSoftBodyChildStack.same compare (i,a.face) (i,face) then (read,some a.target.child)
        else
          let old := finish owner read i c a
          positive owner fine old.2 i old.1 face v.edge.region
    else (read,none)
  | _,_ => (read,none)

def walk (s : Shared n m b) (id : Nat) : List Visit→Shared n m b
  | [] => s
  | v::vs =>
    let next := inspect owner fine compare s id v
    match next.2 with
    | none => next.1
    | some child => walk next.1 child vs

def run (bank : NativeSoftBodyGrowingAt.Bank n m b) (exit : Option (Fin m)) (visits : List Visit) :=
  let sent := NativeSoftBodyNestedMoves.drain owner fine bank.shared
  match visits,exit.bind bank.active.get with
  | _::rest,some a =>
    {bank with shared:=walk owner fine compare sent a.target.child rest}
  | _,_ => {bank with shared:=sent}

theorem matching (s : Shared n m b) (id : Nat) (v : Visit) (c : Cell n) (a : Held n) (f : Face)
    (seen : v.face=some f) (slot : s.children.rack.cells[2*v.edge.separator]?.join=some c)
    (which : c.base.parent=id) (held : c.held=some a) (same : a.face=f) :
    let out := inspect owner fine compare s id v
    out.2=some a.target.child ∧ out.1.children.rack.cells=s.children.rack.cells := by
  have match_ := (NativeSoftBodyChildStack.same_iff compare (2*v.edge.separator,a.face) (2*v.edge.separator,f)).mpr
    (congrArg (fun z => (2*v.edge.separator,z)) same)
  simp [inspect,seen,slot,which,held,match_,rack]

end UndirectedSSSP.NativeSoftBodyNestedOpen
