import NativeSoftBodyOwnerMasterBound
import NativeDonorBank

/-! The degree bucket for a physical correction is sized by the master’s
current number of live handles. One old/new slot comparison maintains this
word; counting the forest occurs only in the proof. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyCountedMaster
open NativeWarmCharges (Store Good Action choose balance energy unit)
open NativeWarmResidency (Entry)
open HandledHeap (liveSet)

def occupied : Option Entry → Nat
  | none => 0
  | some _ => 1

def mass (slots : Vector (Option Entry) m) := ∑i : Fin m, occupied (slots.get i)

theorem counts (s : Store m) (ok : Good s) : (liveSet s.master.forest).card=mass s.slots := by
  classical
  change (Finset.univ.filter (fun x => s.master.forest.live.get x=true)).card=_
  calc
    _ = ∑ x∈Finset.univ.filter (fun x => s.master.forest.live.get x=true), (1 : Nat) := by simp
    _ = mass s.slots := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      have live := ok.valid.heap.keyLive i
      rw [ok.agrees] at live
      cases hs : s.slots.get i with
      | none =>
        have off : s.master.forest.live.get i≠true := by
          intro yes
          obtain ⟨k,present⟩ := live.mp yes
          simp [hs] at present
        simp [off,occupied]
      | some e =>
        have on := live.mpr ⟨e.key,by simp [hs]⟩
        simp [on,occupied]

structure Counted (m : Nat) where
  store : Store m
  live : Nat

def empty (m : Nat) : Counted m := ⟨NativeWarmCharges.empty m,0⟩

structure Ready (c : Counted m) : Prop where
  good : Good c.store
  agrees : mass c.store.slots=c.live

theorem initial (m : Nat) : Ready (empty m) :=
  ⟨NativeWarmCharges.empty_good _,by simp [mass,empty,NativeWarmCharges.empty,occupied,Vector.get]⟩

structure Edit (m : Nat) where
  state : Counted m
  work : Nat
  installs : Nat

def step (c : Counted m) (a : Action m) : Edit m :=
  let old := c.store.slots.get a.group
  let out := NativeWarmCharges.step c.live c.store a
  let now := out.state.slots.get a.group
  ⟨⟨out.state,c.live+occupied now-occupied old⟩,out.work+2,out.installs⟩

theorem paid (c : Counted m) (ok : Ready c) (a : Action m)
    (legal : NativeWarmCharges.Admissible (c.store.slots.get a.group) a.op)
    (P : Nat) (room : c.live≤P) :
    let out := step c a
    Ready out.state ∧ out.work+energy P out.state.store≤energy P c.store+33+unit P*(3*out.installs) := by
  let physical := NativeWarmCharges.step c.live c.store a
  let update := (choose (c.store.slots.get a.group) a.op).1
  have size := (counts c.store ok.good).trans ok.agrees
  obtain ⟨next,paid⟩ := NativeSoftBodyOwnerMasterBound.uniform ok.good a c.live P size.le room legal
  have after_ : physical.state.slots.get a.group=update := Vector.getElem_set_self _
  have replace := NativeDonorBank.sum_set c.store.slots occupied a.group update
  change mass physical.state.slots+occupied (c.store.slots.get a.group)=
    mass c.store.slots+occupied update at replace
  rw [ok.agrees] at replace
  refine ⟨⟨next,?_⟩,?_⟩
  · change mass physical.state.slots=c.live+occupied (physical.state.slots.get a.group)-occupied (c.store.slots.get a.group)
    rw [after_]
    omega
  · change physical.work+2+energy P physical.state≤energy P c.store+33+unit P*(3*physical.installs)
    change physical.work+energy P physical.state≤energy P c.store+31+unit P*(3*physical.installs) at paid
    omega

end UndirectedSSSP.NativeSoftBodyCountedMaster
