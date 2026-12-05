import NativeSoftBodyObservedGrid

/-! All observations in the actual recursive visit tape share one
packet directory and carry their original registered path's grid data.
The proof follows the selected child calls and their returned memos. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGridTraversal
open scoped NNReal
open NativeClockGaps (Anchors)
open NativeColdProgram (Program Window Saved Terminal)
open NativeColdBuild (Packet)
open NativeSoftBodyPacketDescent (Call Stream children visit)
open NativeSoftBodyPacketLifetime (stamp)
open NativeSoftBodyPacketAtlas (Row Report)
open NativeSoftBodyFusedProgram (Matches TerminalAt childId)
open NativeSoftBodyObservedGrid (Seen)
open NativeSoftBodyGridStream (Incoming)
open NativeColdGeometry (View)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable {h : Nat} {full : MarkTree.Tree ℝ}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (family : Site full → GraphRows G point)
variable (table : Array (Option (Packet G pts))) (lookup : Nat → Option Row)
local notation "business" => NativeObservedWaitingExecution.visitor slots loc family

omit [DecidableEq A] [DecidableEq T] in
private theorem terminal (term : Terminal t) (win : Window) (path : NativeClockPhysical.Path full t)
    (s : State A T full h) {v : View A ctx t} {id : Nat} (ok : TerminalAt term v id)
    (n : Nat) (x : NativeCutPatches.Visit t) (member : x∈NativeSoftBodyActualTimeline.leaf loc term win path s n) :
    Seen lookup base id v win.2.lo win.2.hi x.reading := by
  cases term with
  | quiet => contradiction
  | leaf b =>
    obtain ⟨i,name,rfl⟩ := ok
    cases found : loc.handle (path.embed (.vertex b)) with
    | none => simp [NativeSoftBodyActualTimeline.leaf,found,NativeSoftBodyClockTimeline.silent] at member
    | some a =>
      cases done_ : s.store.machine.finished a with
      | true => simp [NativeSoftBodyActualTimeline.leaf,found,done_,NativeSoftBodyClockTimeline.silent] at member
      | false =>
        cases picked : NativeColdObservation.selected win.2 (s.store.machine.key a) with
        | none => simp [NativeSoftBodyActualTimeline.leaf,found,done_,picked,NativeSoftBodyClockTimeline.silent] at member
        | some z =>
          simp only [NativeSoftBodyActualTimeline.leaf,found,done_,Bool.false_eq_true,ite_false,picked,List.mem_singleton] at member
          subst x
          exact ⟨NativeColdObservation.positioned win.2 _ picked,rfl,.nil _,by simp [NativeSoftBodyPacketAncestry.signs],
            fun y => by cases y;exact .inr (.inl rfl)⟩

theorem run (k : Nat) {t : MarkTree.Tree ℝ} (p : Program G pts h k t) {v : View A ctx t} {id parent room : Nat}
    (ok : Matches table room k p v id parent) (normal : NativeSoftBodySpacedTree.Normal k p tag)
    (base : Option Row) (xs : List (Call k p T full)) (chronology : Stream slots leaders business k p xs)
    (incoming : Incoming base tag xs) (posted : ∀j row,Report slots leaders business table k p id xs j row → lookup j=some row)
    (a : Call k p T full) (issued : a∈xs) (n : Nat) (x : NativeCutPatches.Visit t)
    (present : x∈NativeSoftBodyActualTimeline.run slots leaders loc family k p a.call.window a.call.path a.input a.call.before n) :
    Seen lookup base id v a.call.window.2.lo a.call.window.2.hi x.reading := by
  induction k generalizing t tag ctx id parent base n with
  | zero => exact terminal loc lookup p _ _ _ ok.2 n x present
  | succ k ih =>
    cases p with
    | inl t => exact terminal loc lookup t _ _ _ ok.2 n x present
    | inr g =>
      obtain ⟨f,emitted,e,called,j,inner,nested,rfl⟩ := NativeSoftBodyGridCalls.selected slots leaders loc family g a n x present
      let i := e.memo.1
      obtain ⟨_,b,out,cin⟩ := NativeSoftBodyPacketEvidence.atChild slots leaders business g xs chronology a.fresh a.output issued f e called
      obtain ⟨head,num,past,bridge,sub⟩ := ok.children i
      have frames := NativeSoftBodyGridStream.checked slots leaders business g base tag xs chronology normal.1 incoming
      have down := NativeSoftBodyGridStream.descend slots leaders business g table lookup base xs frames i posted
      have saved := frames a issued
      obtain ⟨m,pub,on,cap⟩ := saved.emitted f emitted
      have row := posted id (g.width,stamp m) (.inl ⟨rfl,rfl,a,issued,congrArg (Option.map stamp) pub⟩)
      let data : Call k (g.child i) T full := ⟨b,e.memo.2,out,⟨⟨_,.localCell f⟩,NativeColdTerminal.descend f (g.route i) a.call.path,e.before⟩⟩
      have paid : ∀j r,Report slots leaders business table k (g.child i) head.id (xs.flatMap (children slots leaders business g i)) j r → lookup j=some r := by
        rw [←num];exact fun j r sub => posted j r (.inr ⟨i,sub⟩)
      have entry := ih (g.child i) sub (normal.2 i) (lookup id) _ (NativeSoftBodyPacketDescent.project slots leaders business g i xs chronology)
        down paid data cin j inner nested
      have grown := NativeSoftBodyObservedGrid.combine bridge ok.head past f row (saved.saved m pub).1 on cap entry
      rw [NativeSoftBodyObservedGrid.lifted]
      let price := NativeCappedProgram.refresh g.range a.input.cursor a.input.first a.call.window.2.lo a.call.before
      obtain ⟨lo,hi⟩ := NativeSoftBodyObservedGrid.frame g.width g.positive g.reserve a.call.window.2 a.input.cursor (fun _ => some price.1) f emitted
      rwa [←lo,←hi]

theorem root (k : Nat) (p : Program G pts h k full) {v : View A none full}
    (ok : Matches table room k p v 0 0) (normal : NativeSoftBodySpacedTree.Normal k p none)
    (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) :
    ∃lookup : Nat → Option Row,∀n x,x∈NativeSoftBodyActualTimeline.run slots leaders loc family k p ⟨none,.root lo hi⟩ ⟨id,id⟩
      (NativeColdProgram.fresh k p lo) s n → Seen lookup none 0 v lo hi x.reading := by
  let a := NativeSoftBodyPacketDescent.root slots leaders business k p lo hi s
  let rows := Report slots leaders business table k p 0 [a]
  have tr := NativeSoftBodyPacketDescent.initial slots leaders business k p lo hi s
  have checked := NativeSoftBodyPacketAtlas.checked slots leaders business table k p ok [a] tr
  refine ⟨NativeSoftBodyPacketAtlas.bank rows,?_⟩
  intro n x mem
  exact run slots leaders loc family table _ k p ok normal none [a] tr (by
    intro b seen;obtain rfl := List.mem_singleton.mp seen;exact ⟨rfl,rfl⟩)
    (fun j r found => NativeSoftBodyPacketAtlas.read checked found) a List.mem_cons_self n x mem

theorem readSamples (k : Nat) (p : Program G pts h k full) (v : View A none full)
    (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (empty_ : s.samples=[])
    (published : ∀n x,x∈NativeSoftBodyActualTimeline.run slots leaders loc family k p ⟨none,.root lo hi⟩ ⟨id,id⟩
      (NativeColdProgram.fresh k p lo) s n → Seen lookup none 0 v lo hi x.reading) :
    ∀x∈(NativeCappedKernel.begin slots leaders business p lo hi s).1.samples,
      Seen lookup none 0 v lo hi x.reading := by
  let seed := NativeColdProgram.fresh k p lo
  let window : Window := ⟨none,.root lo hi⟩
  let origin : NativeClockPhysical.Path full full := ⟨id,id⟩
  let tape := NativeSoftBodyActualTimeline.run slots leaders loc family k p window origin seed s
  let out := NativeCappedKernel.begin slots leaders business p lo hi s
  have recorded := (NativeSoftBodyTimelineReceipts.run slots leaders loc family k p window origin seed s).2
  change out.1.samples.map NativePhysicalCalendar.Sample.reading=((tape s.store.machine.body.next).map
    (NativeSoftBodyTimelineReceipts.reading origin)).reverse++s.samples.map NativePhysicalCalendar.Sample.reading at recorded
  rw [empty_,List.map_nil,List.append_nil] at recorded
  intro x seen
  have occurs : x.reading∈out.1.samples.map NativePhysicalCalendar.Sample.reading := List.mem_map_of_mem seen
  rw [recorded,List.mem_reverse] at occurs
  obtain ⟨visit,member,equal⟩ := List.mem_map.mp occurs
  exact equal ▸ published _ visit member

theorem samples (k : Nat) (p : Program G pts h k full) {v : View A none full}
    (ok : Matches table room k p v 0 0) (normal : NativeSoftBodySpacedTree.Normal k p none)
    (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (empty_ : s.samples=[]) :
    ∃lookup : Nat → Option Row,∀x∈(NativeCappedKernel.begin slots leaders business p lo hi s).1.samples,
      Seen lookup none 0 v lo hi x.reading := by
  obtain ⟨directory,published⟩ := root slots leaders loc family table k p ok normal lo hi s
  exact ⟨directory,readSamples slots leaders loc family directory k p v lo hi s empty_ published⟩

end UndirectedSSSP.NativeSoftBodyGridTraversal
