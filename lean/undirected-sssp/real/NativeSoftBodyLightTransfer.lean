import NativeSoftBodyLightDirectory
import NativeSoftBodyGrowingDelivery

/-! Move the priced output of a real growing donor into its actual child
occurrence's queue. One cursor per original ticket consumes only true light
edges. Sibling callbacks share the owner and position words. A stale receipt
keeps its price and cannot alter another occurrence's registration. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLightTransfer
open NativeSoftBodyLightDirectory (Edge Table route)
open NativeSoftBodyGrowingDelivery (Shared deliver note)
open NativeSoftBodyOnlineOwner (Target)
open NativeSoftBodyInterleavedOwners (move)
open NativeDonorBank (set read_set)
open NativeOwnerLedger (dispatch)
open MarkTree (Site)

structure Receipt (n : Nat) where
  ticket : Fin n
  price : ℝ
  spine : Nat
  next : Option Nat

structure State (n m b : Nat) where
  shared : Shared n m b
  paths : Vector (List Edge) n
  waiting : Array (List (Receipt n))
  residual : List (Fin n × ℝ)
  reads : Nat
  queued : Nat

def initial {idx : NativeCutPatches.Index g} (t : Table idx) (xs : Vector (Site g) n) (lo : Nat)
    (s : Shared n m b) : State n m b :=
  ⟨s,xs.map (fun x => route t x lo 0),Array.replicate s.owners.counts.size [],[],0,0⟩

def reserve (s : State n m b) (parent : Nat) (region : NativeOwnerLedger.Interval) : Target × State n m b :=
  let out := NativeSoftBodyInterleavedOwners.reserve s.shared.owners parent region
  (out.1,{s with shared:={s.shared with owners:=out.2},waiting:=s.waiting.push []})

variable (body : Fin n→Option (Fin b))

def offer (s : State n m b) (t : Target) (x : Fin n) (price : ℝ) (vote : Bool) : State n m b :=
  let checked := {s with reads:=s.reads+1}
  let old := s.shared.owners.routes.get x
  if old.ready || old.owner != t.parent then {checked with residual:=(x,price)::s.residual}
  else
    let out := deliver body s.shared t (x,vote)
    if (out.owners.routes.get x).ready then {checked with shared:=out}
    else match s.paths.get x,s.waiting[t.child]? with
    | e::tail,some prior =>
      if e.region=t.region then
        let item : Receipt n := ⟨x,price,e.child,tail.head?.map Edge.separator⟩
        {checked with shared:={out with forward:=s.shared.forward},paths:=set s.paths x tail,
          waiting:=s.waiting.setIfInBounds t.child (item::prior),queued:=s.queued+1}
      else {checked with shared:=out,residual:=(x,price)::s.residual}
    | _,_ => {checked with shared:=out,residual:=(x,price)::s.residual}

theorem stale (s : State n m b) (t : Target) (x : Fin n) (price : ℝ) (vote : Bool)
    (inactive : (s.shared.owners.routes.get x).ready=true ∨ (s.shared.owners.routes.get x).owner≠t.parent) :
    let out := offer body s t x price vote
    out.shared=s.shared ∧ out.residual=(x,price)::s.residual ∧ out.waiting=s.waiting := by
  rcases inactive with ready | away
  · simp [offer,ready]
  · simp [offer,away]

theorem descend (s : State n m b) (t : Target) (x : Fin n) (price : ℝ) (e : Edge) (tail : List Edge)
    (old : (s.shared.owners.routes.get x).ready=false) (owned : (s.shared.owners.routes.get x).owner=t.parent)
    (path : s.paths.get x=e::tail) (exact_ : (s.shared.owners.routes.get x).remaining=e.region::tail.map Edge.region)
    (select : e.region=t.region) (prior : List (Receipt n)) (atChild : s.waiting[t.child]?=some prior) :
    let out := offer body s t x price false
    out.waiting[t.child]?=some (⟨x,price,e.child,tail.head?.map Edge.separator⟩::prior) ∧
    out.paths.get x=tail ∧ (out.shared.owners.routes.get x).remaining=tail.map Edge.region ∧
    (out.shared.owners.routes.get x).owner=t.child ∧ (out.shared.owners.routes.get x).ready=false ∧
    out.shared.owners.position.get x=none ∧ out.shared.forward=s.shared.forward ∧
    out.shared.carry=s.shared.carry ∧ out.queued=s.queued+1 := by
  let next := move s.shared.owners t (x,false)
  have alignment := (NativeSoftBodyInterleavedOwners.moved s.shared.owners t (x,false)).2.1
  have row : next.routes.get x=⟨tail.map Edge.region,.child t.child::(s.shared.owners.routes.get x).history,t.child,false⟩ := by
    rw [show next.routes.get x=_ from alignment]
    simp [dispatch,Target.hook,old,owned,exact_,select]
  have store := NativeSoftBodyGrowingDelivery.delivered body s.shared t (x,false)
  let sent := deliver body s.shared t (x,false)
  have owner : sent.owners=next := store.1
  have routed : sent.owners.routes.get x=next.routes.get x := congrArg (fun a=>a.routes.get x) owner
  have closed : (sent.owners.routes.get x).ready=false := by rw [routed,row]
  have keep : sent.carry=s.shared.carry := by
    have read := store.2.2
    change (if (sent.owners.routes.get x).ready then _ else _) at read
    rw [closed] at read
    exact read.2
  have inside : t.child<s.waiting.size := by
    by_contra bad
    simp [getElem?_neg bad] at atChild
  have saved : (set s.paths x tail).get x=tail := (read_set s.paths x x tail).trans (if_pos rfl)
  have placed : (s.waiting.setIfInBounds t.child
      ((⟨x,price,e.child,tail.head?.map Edge.separator⟩ : Receipt n)::prior))[t.child]?=
      some (⟨x,price,e.child,tail.head?.map Edge.separator⟩::prior) :=
    Array.getElem?_setIfInBounds_self_of_lt inside
  have post : (offer body s t x price false)={s with shared:={sent with forward:=s.shared.forward},
        paths:=set s.paths x tail,waiting:=s.waiting.setIfInBounds t.child
          (⟨x,price,e.child,tail.head?.map Edge.separator⟩::prior),reads:=s.reads+1,queued:=s.queued+1} := by
    simp [offer,old,owned,show (deliver body s.shared t (x,false)).owners.routes.get x=next.routes.get x from routed,
      row,path,atChild,select,sent]
  dsimp only
  rw [post]
  have where_ : sent.owners.position.get x=none := by
    rw [owner];exact (NativeSoftBodyInterleavedOwners.moved s.shared.owners t (x,false)).2.2.1
  have actual := routed.trans row
  exact ⟨placed,saved,congrArg NativeOwnerLedger.Route.remaining actual,congrArg NativeOwnerLedger.Route.owner actual,
    congrArg NativeOwnerLedger.Route.ready actual,where_,rfl,keep,rfl⟩

theorem depth {idx : NativeCutPatches.Index g} (t : Table idx) (xs : Vector (Site g) n) (lo : Nat)
    (s : Shared n m b) (x : Fin n) :
    ((initial t xs lo s).paths.get x).length≤(NativePassiveDeltas.leaves g).log2 := by
  change ((xs.map _).get x).length≤_
  rw [show (xs.map (fun y=>route t y lo 0)).get x=route t (xs.get x) lo 0 from Vector.getElem_map ..]
  exact NativeSoftBodyLightDirectory.levels t _ lo 0

end UndirectedSSSP.NativeSoftBodyLightTransfer
