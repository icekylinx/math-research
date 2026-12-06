import NativeSoftBodyLiveTransfer

/-! Owner, donor-position and population words shared by all paused children.
Reserving an occurrence appends one zero; a real descent increments the same
slot immediately, including while other siblings have outstanding work. -/

namespace UndirectedSSSP.NativeSoftBodyInterleavedOwners
open NativeOwnerLedger (Route Interval)
open NativeSoftBodyOnlineOwner (Target Vote)
open NativeDonorBank (set read_set)
open HandledHeap (Site)

structure State (n m : Nat) where
  routes : Vector Route n
  position : Vector (Option (Site m)) n
  counts : Array Nat

def initial (w : NativeBodyDonors.World n m W) : State n m := ⟨w.routes,w.donors.position,w.counts⟩

def reserve (s : State n m) (parent : Nat) (region : Interval) : Target × State n m :=
  (⟨parent,s.counts.size,region⟩,{s with counts:=s.counts.push 0})

def move (s : State n m) (t : Target) (v : Vote n) : State n m :=
  let h := t.hook (fun _ => v.2) []
  let count := NativeDonorLedger.descends h (s.routes.get v.1) v.1
  let updated := if count then s.counts.setIfInBounds t.child (NativeOwnerCounts.lookup s.counts t.child+1) else s.counts
  ⟨NativeOwnerLedger.write h s.routes v.1,set s.position v.1 none,updated⟩

def send (s : State n m) (t : Target) (votes : List (Vote n)) :=
  votes.foldl (fun w v => move w t v) s

theorem born (s : State n m) (parent : Nat) (region : Interval) :
    let out := reserve s parent region
    out.1.child=s.counts.size ∧ out.2.counts.size=s.counts.size+1 ∧
    out.2.counts[out.1.child]?=some 0 ∧
    (∀ j,j<s.counts.size → out.2.counts[j]?=s.counts[j]?) := by
  refine ⟨rfl,Array.size_push _,?_,?_⟩
  · simp [reserve,Array.getElem?_push]
  · intro j past
    simp [reserve,Array.getElem?_push,past.ne]

theorem moved (s : State n m) (t : Target) (v : Vote n) :
    let out := move s t v
    out.counts.size=s.counts.size ∧
    out.routes.get v.1=NativeOwnerLedger.dispatch (t.hook (fun _ => v.2) []) v.1 (s.routes.get v.1) ∧
    out.position.get v.1=none ∧
    (∀ y,y≠v.1 → out.routes.get y=s.routes.get y ∧ out.position.get y=s.position.get y) := by
  refine ⟨?_,Vector.getElem_set_self _,(read_set s.position v.1 v.1 none).trans (if_pos rfl),?_⟩
  · cases d : NativeDonorLedger.descends (t.hook (fun _ => v.2) []) (s.routes.get v.1) v.1 <;>
      simp [move,d]
  · intro y ne
    exact ⟨Vector.getElem_set_ne v.1.isLt y.isLt (fun eq => ne (Fin.ext eq.symm)),
      (read_set s.position v.1 y none).trans (if_neg ne)⟩

theorem population (s : State n m) (t : Target) (v : Vote n) (room : t.child<s.counts.size) :
    NativeOwnerCounts.lookup (move s t v).counts t.child =
      NativeOwnerCounts.lookup s.counts t.child+
        (NativeDonorLedger.descends (t.hook (fun _ => v.2) []) (s.routes.get v.1) v.1).toNat := by
  cases d : NativeDonorLedger.descends (t.hook (fun _ => v.2) []) (s.routes.get v.1) v.1 <;>
    simp [move,d,NativeOwnerCounts.lookup,Array.getElem?_setIfInBounds_self_of_lt room]

theorem other (s : State n m) (t : Target) (v : Vote n) (j : Nat) (away : j≠t.child) :
    (move s t v).counts[j]?=s.counts[j]? := by
  cases d : NativeDonorLedger.descends (t.hook (fun _ => v.2) []) (s.routes.get v.1) v.1 <;>
    simp [move,d,Array.getElem?_setIfInBounds_ne,away,Ne.symm away]

theorem pause (s : State n m) (t : Target) (a b : List (Vote n)) :
    send s t (a++b)=send (send s t a) t b := List.foldl_append

theorem sent_size (s : State n m) (t : Target) (xs : List (Vote n)) :
    (send s t xs).counts.size=s.counts.size := by
  induction xs generalizing s with
  | nil => rfl
  | cons v vs ih => exact (ih (move s t v)).trans (moved s t v).1

end UndirectedSSSP.NativeSoftBodyInterleavedOwners
