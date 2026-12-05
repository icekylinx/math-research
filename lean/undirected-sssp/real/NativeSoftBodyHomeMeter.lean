import NativeSoftBodyGrowingAccounts

/-! Retain the final measured native work of every real body before
discarding its root-local heaps. Each projection reads the resident on the
same stopped physical pool that supplies the price archive. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHomeMeter
open NativeSoftBodyGrowingPool (Pool)
open NativeSoftBodyGrowingCallback (Resident)

structure Meter where
  heapWork : Nat
  suffixWork : Nat
  routeChecks : Nat
  rawReads : Nat
  polls : Nat
  seeks : Nat
  crossings : Nat
  installs : Nat
  bodyReads : Nat
  bodyWrites : Nat
  costReads : Nat
  childChecks : Nat
  childWrites : Nat
  frameReads : Nat
  frameChanges : Nat
  childHeapWork : Nat
  childInspections : Nat

def zero : Meter := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def record (m : Meter) (r : Resident n w b) : Meter :=
  {m with heapWork:=m.heapWork+r.state.bank.work,suffixWork:=m.suffixWork+r.state.coldWork,
    routeChecks:=m.routeChecks+r.state.bank.shared.checks,rawReads:=m.rawReads+r.rawReads,polls:=m.polls+r.polls,
    seeks:=m.seeks+r.seeks,crossings:=m.crossings+r.crossings,installs:=m.installs+r.state.bank.installs,
    costReads:=m.costReads+1,childChecks:=m.childChecks+r.state.bank.shared.children.checks,
    childWrites:=m.childWrites+r.state.bank.shared.children.written,
    frameReads:=m.frameReads+r.state.bank.shared.children.stampReads,frameChanges:=m.frameChanges+r.state.bank.shared.children.changed,
    childHeapWork:=m.childHeapWork+r.state.bank.shared.children.rack.work,childInspections:=m.childInspections+r.state.bank.shared.children.rack.visits}

def observe (before : Meter) (pool : Pool n (width : Fin b→Nat)) : Meter :=
  let base := {before with bodyReads:=before.bodyReads+pool.lookups,bodyWrites:=before.bodyWrites+pool.writes}
  (List.finRange b).foldl (fun s j => record s (pool.rows.get j)) base

theorem exact_ (before : Meter) (pool : Pool n (width : Fin b→Nat)) :
    let after_ := observe before pool
    after_.costReads=before.costReads+b ∧ after_.bodyReads=before.bodyReads+pool.lookups ∧
      after_.bodyWrites=before.bodyWrites+pool.writes ∧
      after_.heapWork=before.heapWork+((List.finRange b).map (fun j => (pool.rows.get j).state.bank.work)).sum ∧
      after_.suffixWork=before.suffixWork+((List.finRange b).map (fun j => (pool.rows.get j).state.coldWork)).sum := by
  let read := fun s j => record s (pool.rows.get j)
  have fold (xs : List (Fin b)) (s : Meter) :
      let final := xs.foldl read s
      final.costReads=s.costReads+xs.length ∧ final.bodyReads=s.bodyReads ∧ final.bodyWrites=s.bodyWrites ∧
        final.heapWork=s.heapWork+(xs.map (fun j => (pool.rows.get j).state.bank.work)).sum ∧
        final.suffixWork=s.suffixWork+(xs.map (fun j => (pool.rows.get j).state.coldWork)).sum := by
    induction xs generalizing s with
    | nil => simp
    | cons j xs ih =>
      obtain ⟨a,b,c,d,e⟩ := ih (read s j)
      simp only [List.foldl_cons,List.length_cons,List.map_cons,List.sum_cons]
      refine ⟨?_,b,c,?_,?_⟩
      · change (xs.foldl read (read s j)).costReads=s.costReads+(xs.length+1)
        change (xs.foldl read (read s j)).costReads=s.costReads+1+xs.length at a
        omega
      · simpa only [read,record,Nat.add_assoc] using d
      · simpa only [read,record,Nat.add_assoc] using e
  simpa only [observe,List.length_finRange] using fold (List.finRange b)
    {before with bodyReads:=before.bodyReads+pool.lookups,bodyWrites:=before.bodyWrites+pool.writes}

end UndirectedSSSP.NativeSoftBodyHomeMeter
