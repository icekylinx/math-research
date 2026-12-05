import NativeSoftBodyChildCells

/-! Clear the sparse cell list owned by an expiring occurrence. Each
released cursor supplies the identifier of its actual child. A reverse
accumulator records exactly the owners whose pending queues must be
flushed. No scan of an unrelated owner or static separator is performed. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyChildPrune
open NativeSoftBodyChildCells (Cell Held Rack)
open NativeSoftBodyGrowingLifecycle (finish)

structure Scan (n : Nat) where
  rack : Rack n
  children : List Nat

def cell (id : Nat) (s : Scan n) (i : Nat) : Scan n :=
  let r := s.rack
  let visited := {r with visits:=r.visits+1}
  match r.cells[i]?.join with
  | none => {s with rack:=visited}
  | some c =>
    if c.base.parent=id then
      let cleared := {visited with cells:=r.cells.setIfInBounds i none}
      match c.held with
      | none => {s with rack:=cleared}
      | some a =>
        let done_ := finish c.base a.cursor
        ⟨{cleared with work:=cleared.work+done_.2},a.target.child::s.children⟩
    else {s with rack:=visited}

def release (r : Rack n) (id : Nat) : Scan n :=
  let visited := {r with visits:=r.visits+1}
  match r.groups[id]? with
  | none => ⟨visited,[]⟩
  | some slots =>
    let clear := {visited with groups:=visited.groups.setIfInBounds id []}
    slots.foldl (cell id) ⟨clear,[]⟩

structure Sweep (n : Nat) where
  rack : Rack n
  owners : List Nat

def visit (limit : Nat) : Nat→Nat→Sweep n→Sweep n
  | 0,id,s => {s with rack:={s.rack with badOwners:=id::s.rack.badOwners,visits:=s.rack.visits+1}}
  | fuel+1,id,s =>
    let step := release s.rack id
    let start : Sweep n := ⟨step.rack,id::s.owners⟩
    step.children.foldl (fun acc child =>
      if id<child ∧ child<limit then visit limit fuel child acc
      else {acc with rack:={acc.rack with badOwners:=child::acc.rack.badOwners,visits:=acc.rack.visits+1}}) start

def prune (r : Rack n) (id : Nat) := visit r.groups.size (r.groups.size+1-id) id ⟨r,[]⟩

theorem completed_one (r : Rack n) (id : Nat) (children : (release r id).children=[]) (inside : id≤r.groups.size) :
    (prune r id).owners=[id] := by
  obtain ⟨fuel,eq⟩ : ∃k,r.groups.size+1-id=k+1 := ⟨r.groups.size-id,by omega⟩
  simp only [prune,eq,visit,children,List.foldl_nil]

theorem decrease (id child limit fuel : Nat) (later : id<child) (valid : child<limit)
    (enough : limit≤id+fuel+1) : limit≤child+fuel ∧ 0<fuel := by omega

end UndirectedSSSP.NativeSoftBodyChildPrune
