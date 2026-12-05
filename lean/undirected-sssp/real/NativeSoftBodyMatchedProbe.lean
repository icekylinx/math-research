import NativeSoftBodyMatchedDonor

/-! Only a winning donor at the observer's own compiled hanging exit
enters a matched session. A transfer consults that callback's physical
frame bank at the finer true LCA of the ticket. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMatchedProbe
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedRoster (Directory prepare)
open NativeSoftBodyFusedDonor (State)
open NativeSoftBodyFusedLedger (Receipt Sound)
open NativeSoftBodyLiveTransfer (Offer Test)
open NativeSoftBodyMatchedDonor (Pending)
open NativeWarmPaths (Spine)
open NativeColdGeometry (View)
open NativeCutPatches (index)
open NativeClockBlueprint (size)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {g : MarkTree.Tree ℝ} (v : NativeVirtualTree.View g) (p : Spine v.tree)
variable (physical : View A none g) (src : NativeSoftBodyActiveFrames.Source g) (compare : DecidableLE ℝ)

def data (owners : Array Nat) (a : At v p physical) : Test :=
  ⟨owners,(NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames,a.address.ordinal⟩

def fine (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) (i : Fin n) (raw : ℝ) :=
  (data v p physical owners a).admits compare src.index d.donor.slots i raw

def choose (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) (s : State n p.width) :
    Option (Fin p.width × Cut ℝ) :=
  let probe := data v p physical owners a
  match NativeSoftBodyFusedMaster.inspect src.index owners probe.frames probe.whereAt a.event.key a.address.hook s.master d.groups with
  | .release i cut => if a.address.exit=some i then some (i,cut) else none
  | _ => none

theorem fine_at (tickets : Vector (Site v.tree) n) (base : Nat) (a : At v p physical) (i : Fin n) (price : ℝ) :
    fine v p physical src compare (NativeCappedFrameOwners.build physical (index g)) (prepare v p tickets base) a i price=true ↔
      ((NativeCappedPatchedPaths.leaf a.slot.pos a.window.hi).cuts (v.site (tickets.get i))).Admits price := by
  let path := NativeCappedPatchedPaths.leaf a.slot.pos a.window.hi
  have pos : a.address.ordinal=NativeClockLCA.offset path.site := by
    rw [a.address.located,a.belongs,NativeCappedPatchedPaths.leaf_site]
  let slots := (prepare v p tickets base).donor.slots
  have stored : slots.get i=NativeClockLCA.offset (v.site (tickets.get i)) := Vector.getElem_map ..
  change NativeSoftBodyFusedDonor.fine compare src.index _ _ a.address.ordinal (slots.get i) price=true ↔ _
  rw [pos,stored]
  exact NativeSoftBodyFusedDonor.fine_exact compare src physical path _ (NativeSoftBodyFusedTraversal.observed a.slot a.fit a.space a.window.hi) _ price

structure Opened (n m : Nat) where
  group : Fin m
  cut : Cut ℝ
  session : Pending n m

def begin_ (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) (s : State n p.width) : Option (Opened n p.width) :=
  (choose v p physical src owners d a s).map fun (j,cut) =>
    ⟨j,cut,NativeSoftBodyMatchedDonor.open_ s j cut (d.donor.ranges.get j) (fine v p physical src compare owners d a)⟩

theorem productive (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) (s : State n p.width)
    (sound : Sound d.rows s) (opened : Opened n p.width) (hit : begin_ v p physical src compare owners d a s=some opened) :
    0<opened.session.donor.local_.first.length ∧ a.address.exit=some opened.group ∧
      opened.session.detached.state.slots.get opened.group=none := by
  obtain ⟨⟨i,cut⟩,selected,rfl⟩ := Option.map_eq_some_iff.mp hit
  let box := data v p physical owners a
  let choice := NativeSoftBodyFusedMaster.inspect src.index owners box.frames box.whereAt a.event.key a.address.hook s.master d.groups
  change (match choice with | .release j c => if a.address.exit=some j then some (j,c) else none | _ => none)=some (i,cut) at selected
  cases actual : choice with
  | stop => simp [actual] at selected
  | update cmd => simp [actual] at selected
  | release j c =>
    rw [actual] at selected
    change (if a.address.exit=some j then some (j,c) else none)=some (i,cut) at selected
    by_cases same : a.address.exit=some j
    · rw [ite_eq_left same] at selected
      obtain ⟨eqI,eqCut⟩ := Prod.mk.inj (Option.some.inj selected)
      subst i
      subst cut
      have release := NativeSoftBodyFusedDonor.productive compare src.index owners box.frames box.whereAt a.event.key a.address.hook
        d.donor d.groups s sound.good sound.synced j c actual
      unfold NativeSoftBodyFusedDonor.step at release
      change 0<(NativeSoftBodyFusedDonor.apply compare src.index owners box.frames box.whereAt d.donor s choice).released at release
      rw [actual] at release
      refine ⟨?_,same,?_⟩
      · simpa only [NativeSoftBodyFusedDonor.apply,NativeSoftBodyFusedDonor.sweep,NativeBodyDonors.step,NativeDonorBank.batch,
          NativeBodyDonors.request,NativeSoftBodyMatchedDonor.open_,NativeSoftBodyLiveTransfer.start,NativeSoftBodyOpenOccurrence.begin_,NativeSoftBodyLiveTransfer.rule,NativeDonorCharges.Batch.result,HeapDonorOccurrence.Run.released,HeapDonorOccurrence.run,HeapDonorOccurrence.updates,
          List.map_nil,List.append_nil] using release
      · change (NativeDonorBank.set s.master.slots j (NativeWarmCharges.choose (s.master.slots.get j) .detach).1).get j=none
        rw [NativeDonorBank.read_set,ite_eq_left rfl]
        cases s.master.slots.get j <;> rfl
    · simp [same] at selected

def lowered (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) (x : Fin n) (z : ℝ) : Offer n :=
  ⟨x,z,fine v p physical src compare owners d a⟩

end UndirectedSSSP.NativeSoftBodyMatchedProbe
