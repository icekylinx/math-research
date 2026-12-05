import NativeSoftBodyChildPotential

/-! The per-occurrence child queues and the shared native owner bank grow
together. Every live ticket's unconsumed physical separators agree with
its owner cursor, initially and through interleaved priced donor writes. -/

namespace UndirectedSSSP.NativeSoftBodyChildCoherence
open NativeSoftBodyGrowingDelivery (Shared dispatch deliver receive)
open NativeSoftBodyLightDirectory (Edge)
open NativeSoftBodyOnlineOwner (Target)
open NativeSoftBodyInterleavedOwners (move)
open NativeDonorBank (set read_set)
open NativeOwnerLedger (Route)
open MarkTree (Site)

structure Good (s : Shared n m b) : Prop where
  size : s.children.queues.size=s.owners.counts.size
  route : ∀x,(s.owners.routes.get x).ready=false →
    (s.children.paths.get x).map Edge.region=(s.owners.routes.get x).remaining

theorem initial (g : MarkTree.Tree ℝ) (addr : Fin n→Site g) (base m : Nat) (carry : NativeSoftBodyFrontierTransaction.Carry n b) :
    Good (NativeSoftBodyGrowingAt.start g addr base m carry).shared := by
  refine ⟨rfl,?_⟩
  intro x _
  have here : (NativeOwnerLedger.seed (NativeCutPatches.index g) addr 0 base).get x=
      ⟨NativeWarmPaths.lightChildren (NativeCutPatches.index g) (addr x) base,[],0,false⟩ :=
    Vector.getElem_ofFn x.isLt
  change ((NativeSoftBodyChildInbox.initial (NativeCutPatches.index g) addr base).paths.get x).map Edge.region=
    ((NativeOwnerLedger.seed (NativeCutPatches.index g) addr 0 base).get x).remaining
  rw [here]
  exact NativeSoftBodyChildInbox.starts _ _ _ _

private theorem taken (s : Route) (t : Target) (x : Fin n) (vote : Bool) (path : List Edge)
    (live : s.ready=false) (owned : s.owner=t.parent) (eq : path.map Edge.region=s.remaining)
    (still : (NativeOwnerLedger.dispatch (t.hook (fun _=>vote) []) x s).ready=false) :
    ∃e tail,path=e::tail ∧ e.region=t.region ∧
      NativeOwnerLedger.dispatch (t.hook (fun _=>vote) []) x s=
        ⟨tail.map Edge.region,.child t.child::s.history,t.child,false⟩ := by
  cases path with
  | nil => simp [NativeOwnerLedger.dispatch,Target.hook,live,owned,←eq] at still
  | cons e tail =>
    by_cases pass : e.region=t.region ∧ vote=false
    · exact ⟨e,tail,rfl,pass.1,by simp [NativeOwnerLedger.dispatch,Target.hook,live,owned,←eq,pass]⟩
    · simp [NativeOwnerLedger.dispatch,Target.hook,live,owned,←eq,pass] at still

variable (body : Fin n→Option (Fin b))

theorem changed (s : Shared n m b) (ok : Good s) (t : Target) (room : t.child<s.owners.counts.size)
    (x : Fin n) (z : ℝ) (vote : Bool) :
    Good (dispatch body s t x z vote) ∧
      (dispatch body s t x z vote).owners.counts.size=s.owners.counts.size := by
  let next := move s.owners t (x,vote)
  let out := deliver body s t (x,vote)
  have moved := NativeSoftBodyInterleavedOwners.moved s.owners t (x,vote)
  have owner : out.owners=next := (NativeSoftBodyGrowingDelivery.delivered body s t (x,vote)).1
  have same : out.children=s.children := by unfold out deliver;dsimp only;split <;> rfl
  have route : next.routes.get x=NativeOwnerLedger.dispatch (t.hook (fun _=>vote) []) x (s.owners.routes.get x) := moved.2.1
  by_cases stale : ((s.owners.routes.get x).ready || (s.owners.routes.get x).owner != t.parent)=true
  · simp only [dispatch,stale,if_true]
    exact ⟨⟨ok.size,ok.route⟩,rfl⟩
  · have owned : (s.owners.routes.get x).owner=t.parent := by
      by_contra bad
      simp [bad] at stale
    have live : (s.owners.routes.get x).ready=false := by
      cases hit : (s.owners.routes.get x).ready <;> simp_all
    have len : out.owners.counts.size=s.owners.counts.size := (congrArg (fun a=>a.counts.size) owner).trans moved.1
    have newRow : out.owners.routes.get x=NativeOwnerLedger.dispatch (t.hook (fun _=>vote) []) x (s.owners.routes.get x) :=
      (congrArg (fun a=>a.routes.get x) owner).trans route
    have away (y : Fin n) (ne : y≠x) : out.owners.routes.get y=s.owners.routes.get y :=
      (congrArg (fun a=>a.routes.get y) owner).trans (moved.2.2.2 y ne).1
    cases ready : (out.owners.routes.get x).ready with
    | true =>
      simp only [dispatch,if_neg stale,show ((deliver body s t (x,vote)).owners.routes.get x).ready=true from ready,if_true]
      refine ⟨⟨?_,?_⟩,len⟩
      · rw [same,len];exact ok.size
      · intro y h
        by_cases eq : y=x
        · subst y;rw [ready] at h;contradiction
        · rw [same,away y eq]
          exact ok.route y ((congrArg Route.ready (away y eq)).symm.trans h)
    | false =>
      obtain ⟨edge,tail,path,region,step⟩ := taken (s.owners.routes.get x) t x vote (s.children.paths.get x) live owned
        (ok.route x live) ((congrArg Route.ready newRow).symm.trans ready)
      have inside : t.child<s.children.queues.size := by rw [ok.size];exact room
      let batch := s.children.queues[t.child]
      have has : s.children.queues[t.child]?=some batch := getElem?_pos _ _ inside
      have physical := NativeSoftBodyChildInbox.inserted s.children t x z edge tail path region batch has
      let pushed := NativeSoftBodyChildInbox.place s.children t x z
      have slots : pushed.queues.size=s.children.queues.size := by
        simp [pushed,NativeSoftBodyChildInbox.place,path,has,region]
      have other (y : Fin n) (ne : y≠x) : pushed.paths.get y=s.children.paths.get y := by
        simp [pushed,NativeSoftBodyChildInbox.place,path,has,region,read_set,ne]
      simp only [dispatch,if_neg stale,show ((deliver body s t (x,vote)).owners.routes.get x).ready=false from ready,Bool.false_eq_true,if_false]
      refine ⟨⟨slots.trans (ok.size.trans len.symm),?_⟩,len⟩
      intro y h
      by_cases eq : y=x
      · subst y
        change (pushed.paths.get x).map Edge.region=(out.owners.routes.get x).remaining
        rw [physical.2.1,newRow,step]
      · change (pushed.paths.get y).map Edge.region=(out.owners.routes.get y).remaining
        rw [other y eq,away y eq]
        exact ok.route y ((congrArg Route.ready (away y eq)).symm.trans h)

theorem reserved (s : Shared n m b) (ok : Good s) (parent : Nat) (region : NativeOwnerLedger.Interval) :
    let born := NativeSoftBodyInterleavedOwners.reserve s.owners parent region
    let out := {s with owners:=born.2,children:=NativeSoftBodyChildInbox.reserve s.children}
    Good out ∧ born.1.child<out.owners.counts.size := by
  refine ⟨⟨?_,ok.route⟩,?_⟩
  · simp [NativeSoftBodyChildInbox.reserve,NativeSoftBodyInterleavedOwners.reserve,ok.size]
  · simp [NativeSoftBodyInterleavedOwners.reserve]

end UndirectedSSSP.NativeSoftBodyChildCoherence
