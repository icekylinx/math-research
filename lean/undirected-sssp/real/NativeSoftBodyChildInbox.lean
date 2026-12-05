import NativeSoftBodyLightAddresses
import NativeSoftBodyInterleavedOwners

/-! Per-occurrence physical child inboxes in the shared donor world.
Precomputed light prefixes select the next separator. Both a queued item
and an unresolved item retain the price observed at this release. -/

namespace UndirectedSSSP.NativeSoftBodyChildInbox
open NativeSoftBodyLightDirectory (Edge)
open NativeDonorBank (set read_set)
open NativeSoftBodyOnlineOwner (Target)
open MarkTree (Site)

structure Item (n : Nat) where
  ticket : Fin n
  price : ℝ
  spine : Nat
  next : Option Nat

structure State (n : Nat) where
  paths : Vector (List Edge) n
  queues : Array (List (Item n))
  residual : List (Fin n × ℝ)
  checks : Nat
  written : Nat
  stamps : List (Nat × NativeCutTable.Face)
  exitDepth : Option Nat
  stampReads : Nat
  changed : Nat

def initial (idx : NativeCutPatches.Index g) (ticket : Fin n→Site g) (base : Nat) : State n :=
  let table := NativeSoftBodyLightAddresses.prepare idx base
  ⟨Vector.ofFn (fun x=>table[NativePassiveDeltas.ordinal (ticket x)]?.getD []),#[[]],[],0,0,[],none,0,0⟩

def reserve (s : State n) : State n := {s with queues:=s.queues.push []}

def reject (s : State n) (x : Fin n) (z : ℝ) : State n :=
  {s with residual:=(x,z)::s.residual,checks:=s.checks+1}

def place (s : State n) (t : Target) (x : Fin n) (z : ℝ) : State n :=
  match s.paths.get x,s.queues[t.child]? with
  | e::tail,some batch =>
    if e.region=t.region then
      let item : Item n := ⟨x,z,e.child,tail.head?.map Edge.separator⟩
      {s with paths:=set s.paths x tail,queues:=s.queues.setIfInBounds t.child (item::batch),
        checks:=s.checks+1,written:=s.written+1}
    else reject s x z
  | _,_ => reject s x z

def take (s : State n) (id : Nat) : List (Item n) × State n :=
  match s.queues[id]? with
  | none => ([],{s with checks:=s.checks+1})
  | some items => (items,{s with queues:=s.queues.setIfInBounds id [],checks:=s.checks+1})

theorem starts (idx : NativeCutPatches.Index g) (ticket : Fin n→Site g) (base : Nat) (x : Fin n) :
    ((initial idx ticket base).paths.get x).map Edge.region=NativeWarmPaths.lightChildren idx (ticket x) base := by
  rw [show (initial idx ticket base).paths.get x=
    (NativeSoftBodyLightAddresses.prepare idx base)[NativePassiveDeltas.ordinal (ticket x)]?.getD [] from Vector.getElem_ofFn x.isLt,
    NativeSoftBodyLightAddresses.prepared]
  exact NativeSoftBodyLightDirectory.regions _ _ _ 0

theorem inserted (s : State n) (t : Target) (x : Fin n) (z : ℝ) (e : Edge) (tail : List Edge)
    (path : s.paths.get x=e::tail) (same : e.region=t.region) (batch : List (Item n)) (open_ : s.queues[t.child]?=some batch) :
    let out := place s t x z
    out.queues[t.child]?=some (⟨x,z,e.child,tail.head?.map Edge.separator⟩::batch) ∧
      out.paths.get x=tail ∧ out.written=s.written+1 ∧ out.checks=s.checks+1 := by
  have inside : t.child<s.queues.size := by
    by_contra h
    simp [getElem?_neg h] at open_
  simp only [place,path,open_,same,if_true]
  exact ⟨Array.getElem?_setIfInBounds_self_of_lt inside,(read_set s.paths x x tail).trans (if_pos rfl),rfl,rfl⟩

theorem consumed (s : State n) (id : Nat) (items : List (Item n)) (found : s.queues[id]?=some items) :
    let out := take s id
    out.1=items ∧ (take out.2 id).1=[] ∧ out.2.checks=s.checks+1 ∧
      ∀j,j≠id → out.2.queues[j]?=s.queues[j]? := by
  have inside : id<s.queues.size := by
    by_contra h
    simp [getElem?_neg h] at found
  have clear : (s.queues.setIfInBounds id [])[id]?=some [] := Array.getElem?_setIfInBounds_self_of_lt inside
  simp only [take,found,clear]
  exact ⟨rfl,rfl,rfl,fun j ne => Array.getElem?_setIfInBounds_ne ne.symm⟩

end UndirectedSSSP.NativeSoftBodyChildInbox
