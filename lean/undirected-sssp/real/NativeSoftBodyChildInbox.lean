import NativeSoftBodyChildCells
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
  rack : NativeSoftBodyChildCells.Rack n
  position : Vector (Option Nat) n
  rootTip : Nat

def initial (idx : NativeCutPatches.Index g) (ticket : Fin n→Site g) (base : Nat) : State n :=
  let layout := NativeSoftBodyLightDirectory.build idx base
  let table := (NativeSoftBodyLightAddresses.emit layout ⟨base,0,[]⟩ []).toArray
  ⟨Vector.ofFn (fun x=>table[NativePassiveDeltas.ordinal (ticket x)]?.getD []),#[[]],[],0,0,[],none,0,0,NativeSoftBodyChildCells.initial n (NativePassiveDeltas.leaves g) base,
    Vector.replicate n none,NativeSoftBodyLightDirectory.tip layout⟩

def reserve (s : State n) : State n := {s with queues:=s.queues.push [],rack:=NativeSoftBodyChildCells.reserve s.rack}

def reject (s : State n) (x : Fin n) (z : ℝ) : State n :=
  {s with residual:=(x,z)::s.residual,checks:=s.checks+1}

def place (s : State n) (t : Target) (x : Fin n) (z : ℝ) : State n :=
  match s.paths.get x,s.queues[t.child]? with
  | e::tail,some batch =>
    if e.region=t.region then
      let item : Item n := ⟨x,z,e.child,tail.head?.map Edge.separator⟩
      {s with
        paths := set s.paths x tail
        position := set s.position x (some (NativeSoftBodyChildCells.slot item.spine item.next))
        queues := s.queues.setIfInBounds t.child (item::batch)
        checks := s.checks+1
        written := s.written+1
        rack := NativeSoftBodyChildCells.put s.rack t.child (NativeSoftBodyChildCells.slot item.spine item.next) x z}
    else reject s x z
  | _,_ => reject s x z

def unclaimed (s : State n) :=
  s.residual++s.rack.rejected.map (fun p => (p.2.1,p.2.2))++s.rack.moves.map (fun m => (m.2.1,m.2.2))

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
  have inside := (Array.getElem?_eq_some_iff.mp open_).choose
  simp [place,path,open_,same,Array.getElem?_setIfInBounds_self_of_lt inside,read_set]

theorem consumed (s : State n) (id : Nat) (items : List (Item n)) (found : s.queues[id]?=some items) :
    let out := take s id
    out.1=items ∧ (take out.2 id).1=[] ∧ out.2.checks=s.checks+1 ∧
      ∀j,j≠id → out.2.queues[j]?=s.queues[j]? := by
  have inside := (Array.getElem?_eq_some_iff.mp found).choose
  have clear : (s.queues.setIfInBounds id [])[id]?=some [] := Array.getElem?_setIfInBounds_self_of_lt inside
  refine ⟨by simp [take,found],by simp [take,found,clear],by simp [take,found],?_⟩
  intro j ne
  simpa only [take,found] using (Array.getElem?_setIfInBounds_ne (xs:=s.queues) (a:=[]) ne.symm)

end UndirectedSSSP.NativeSoftBodyChildInbox
