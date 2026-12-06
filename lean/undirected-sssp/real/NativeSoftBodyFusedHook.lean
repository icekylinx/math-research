import NativeSoftBodyFusedMaster

/-! The fused leaf's own positioning proof supplies an observed compressed
plan. The master reads only the original packed registers. Its correcting
update is executed with the handled heap's actual budget and preserves
every resident donor's minimum. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedHook
open NativeWarmPaths (Spine)
open NativeGroupCuts (Group hanging)
open NativeSoftBodyFusedMaster (hook inspect)
open NativeSoftBodyFusedRegions (describe)
open NativeVirtualTree (View)
open NativeCutPatches (Path Visit index)
open NativeCutTable (Face)
open NativeClockLCA (offset size)
open NativeSoftBodyFusedTraversal (Cursor terminal)
open NativeSoftBodyObservedPath (Packed Occurs)
open NativeWarmCharges (Store Action Good)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Target (p : Spine g) where
  site : Site g
  group : Group g
  assigned : hanging p site=some group

def descriptors (v : View g) (p : Spine v.tree) (targets : Vector (Target p) n) :=
  targets.map fun t => describe v (index g) t.group t.site

private def native (p : Spine g) (targets : Vector (Target p) n) :=
  targets.map fun t => (⟨NativeGroupLookup.box t.group (index g) 0,offset t.site⟩ : NativeWarmHook.Descriptor)

private theorem exists_left {R : X→Y→Prop} {xs ys} (paired : List.Forall₂ R xs ys) (y : Y) (mem : y∈ys) :
    ∃x,R x y := by
  induction paired with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨_,head⟩
    · exact ih tail

private theorem witnessed {g : MarkTree.Tree ℝ} {lo hi} {v : Visit g} (seen : Occurs (index g) lo hi v) :
    ∃prior snap,NativeFrameRun.Located 0 prior snap v := by
  obtain ⟨plan,occurs⟩ := seen
  let prior := Array.replicate (size g) (⟨⟨0,false⟩,⟨0,false⟩,0⟩ : Face)
  obtain ⟨_,_,_,paired⟩ := NativeFrameRun.correct id plan (index g) 0 prior v.event.serial () (by simp [prior])
  obtain ⟨_,snap,_,fit⟩ := exists_left paired v occurs
  exact ⟨prior,snap,fit⟩

/-- The reference snapshot is used only in the proof. Neither it nor the
compressed observation history is an input to the physical master probe. -/
theorem correction (v : View g) (src : NativeSoftBodyActiveFrames.Source g) (p : Spine v.tree)
    (physical : NativeColdGeometry.View A none g) {leaf : NativeColdGeometry.View A tag (.vertex bit)}
    {id parent room} (c : Cursor physical leaf id parent room)
    (fit : NativeSoftBodyFusedProgram.TerminalAt (.leaf bit) leaf id) (space : id<room)
    {w : NativeClockMachine.Parent k} (within : Packed c.pos w)
    (ask : ℝ) (event : ProxyCalendar.Fire) (paid : NativeColdObservation.selected w ask=some event.key)
    (x : Site v.tree) (belongs : v.site x=c.pos.native.embed (.vertex bit))
    (targets : Vector (Target p) n) (s : Store n) (good : Good s)
    (shape : ∀i e,s.slots.get i=some e → e.left=NativeWarmHook.side (targets.get i).group ∧
      e.width=NativeWarmHook.pitch (targets.get i).group)
    (act : Action n)
    (selected : inspect src.index (NativeCappedFrameOwners.build physical (index g)) (terminal c w.hi).frames
      (offset (v.site x)) event.key (hook v p x) s (descriptors v p targets)=.update act) :
    NativeWarmCharges.Admissible (s.slots.get act.group) act.op := by
  let path := NativeCappedPatchedPaths.leaf c.pos w.hi
  have named : v.site x=path.site := belongs.trans (NativeCappedPatchedPaths.leaf_site c.pos w.hi).symm
  obtain ⟨lo,hi,plan,fired⟩ := NativeSoftBodyObservedPath.packed_observed c.pos within event
    (NativeColdObservation.positioned w ask paid)
  let rootVisit : Visit g := ⟨event,path⟩
  obtain ⟨short,tracks,occur⟩ := NativeSoftBodyRestrictedObservation.restrict plan (index g) event.serial () v rootVisit fired ⟨x,named⟩
  have pathSite : x=short.site := by
    have lifted := named.trans tracks.actual.1.symm
    exact v.injective lifted
  let visit : Visit v.tree := ⟨event,short⟩
  obtain ⟨prior,snap,located⟩ := witnessed occur
  have dirs (i : Fin n) (entry : NativeWarmResidency.Entry) (_ : s.slots.get i=some entry) :
      ∃(a : Group v.tree) (y : Site v.tree), hanging p y=some a ∧
        (descriptors v p targets).get i=describe v (index g) a y ∧
        (native p targets).get i=⟨NativeGroupLookup.box a (index v.tree) 0,offset y⟩ :=
    ⟨_,_,(targets.get i).assigned,Vector.getElem_map ..,Vector.getElem_map ..⟩
  have answer := NativeSoftBodyFusedMaster.inspect_exact v src p physical path visit tracks (terminal c w.hi).frames
    (NativeSoftBodyFusedTraversal.observed c fit space _) (index v.tree) snap located s _ _ dirs
  have win : NativeWarmHook.test (NativeClockLCA.prepare v.tree) snap (NativeWarmProjection.projected p visit) s (native p targets)=.update act := by
    rw [←answer]
    simpa only [visit,pathSite,tracks.actual.1] using selected
  have regs (i : Fin n) (e : NativeWarmResidency.Entry) (atI : s.slots.get i=some e) :
      NativeWarmHook.Describes p (index v.tree) ((native p targets).get i) e := by
    have record : (native p targets).get i=⟨NativeGroupLookup.box (targets.get i).group (index v.tree) 0,offset (targets.get i).site⟩ := Vector.getElem_map ..
    rw [record]
    exact ⟨_,_,(targets.get i).assigned,rfl,rfl,shape i e atI⟩
  obtain ⟨typed,fires⟩ := occur
  exact NativeWarmHook.update_legal typed (index v.tree) p event.serial () fires located s good _ regs act win

end UndirectedSSSP.NativeSoftBodyFusedHook
