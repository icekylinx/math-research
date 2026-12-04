import NativeCappedTemporalLayout
import NativeCappedPrepared

/-! Successful execution of the actual recursive constructor produces
the full spatial certificate required by the capped interpreter. Its
recursive calls use the true physical start and the one global index. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2700000
namespace UndirectedSSSP.NativeCappedCompiledNode

open scoped NNReal
open NativeColdGeometry (View Tree Fits)
open NativeColdFrontier (Head Child children)
open NativeClockGaps (Anchors Leg)
open NativeColdBuild (Packet Edge)
open NativeColdIntervals (Range)
open NativeColdAtlas (Holds)
open NativeColdRegistration (Valid)
open NativePacketReady (Ready)
open NativeClockBlueprint (size)
open NativeColdAuxiliary (Aux)
open NativeCappedAuxRoster (cell In)
open NativeCappedAuxNames (labels)
open NativeColdOffers (Handles)
open NativeCappedOwnedRanks (Numbered)
open NativeCappedShape (Shape Own embed)
open NativeColdProgram (Program Group)
open OriginalOutput (Graph)
open OrderedCuts (rank)
open MarkTree (Site)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

private theorem room {read : Nat → Option A} {seg : B → NativeColdGeometry.Segment} {nodes : List B} {lo hi : Nat}
    (roster : NativeColdRanks.Roster seg read lo hi nodes) {span : NativeColdGeometry.Segment}
    (fit : Fits read lo hi (some span)) (scope : Range h) (bounds : Holds scope span) {child : B} (has : child∈nodes) :
    Holds scope (seg child) := by
  obtain ⟨l,o,r,f,e⟩ := roster.each child has
  exact ⟨bounds.1.trans (fit.2.2.2.2.2 _ l (o.trans_lt r) f).1,
    (fit.2.2.2.2.2 _ (l.trans o) r e).2.trans bounds.2⟩

variable {h : Nat} (slots : Handles A h) (fallback : A) (spare : Nat → ℝ≥0) (paths : ∀a b,Leg G pts a b)
variable (table : Array (Option (Packet G pts))) (reserve : Nat → ℝ) (positive : ∀i,0≤reserve i)
variable (whole : Aux) (uniq : (labels whole).Nodup) (n : Nat)
local notation "lookup" => NativeColdGeometry.read slots.names
local notation "bank" => NativeColdOffsets.build h n whole

include uniq positive in
theorem built (k : Nat) {t : Tree} (head : Head A t) (scope : Range h) {p : Option ℝ} {id lo : Nat}
    (valid : Valid lookup reserve id lo (head.view (p:=p))) (ok : Ready lookup fallback spare paths table (head.view (p:=p)))
    (place : In whole (cell head)) (depth : size t≤k) (ids : id+size t≤n) (bounds : Holds scope head.segment)
    (name : Site t → Option A) (num : Numbered lookup lo name) :
    ∃code,NativeColdBuild.node table bank k head scope=some code ∧ Nonempty (Shape slots (bank).leaders k code name) ∧
      (NativeCappedScopedRanks.Scoped slots scope head.segment → NativeCappedTemporalLayout.Layout slots k code name) := by
  classical
  induction k generalizing t p id lo scope with
  | zero =>
    cases head with
    | real => exact ⟨_,rfl,⟨⟨trivial⟩⟩,fun _ => trivial⟩
    | clock => simp [size] at depth
  | succ k ih =>
    cases head with
    | real => exact ⟨_,rfl,⟨⟨trivial⟩⟩,fun _ => trivial⟩
    | @clock l r w pos rad j band left right =>
      have form : j=id := valid.1
      have good := NativeColdRanks.direct left right valid.2.2.2.2.1 valid.2.2.2.2.2
      have fit := valid.2.2.2.1
      have has := good.cover band.first fit.1 (fit.2.1.trans_lt fit.2.2.1) fit.2.2.2.1
      cases cs : children left right with
      | nil => rw [cs] at has;simp at has
      | cons hd tail =>
        let t := MarkTree.Tree.join l w r
        let xs : Vector (Child A w t) (tail.length+1) := ⟨(hd::tail).toArray,by simp⟩
        let seg := NativeColdRanks.segment (A:=A) (w:=w) (t:=t)
        have listed : xs.toList=children left right := by simp [xs,cs]
        have roster : NativeColdRanks.Roster seg lookup lo (lo+rank.lpack t) xs.toList := listed ▸ good
        have members (i : Fin (tail.length+1)) : xs.get i∈children left right :=
          listed ▸ Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)
        have fits (i : Fin (tail.length+1)) : Holds scope (seg (xs.get i)) :=
          room good fit scope bounds (members i)
        let bands := NativeColdAtlas.bands seg xs roster scope fits
        let sites := NativeCappedDirectorySites.sites w pos rad j band left right xs listed whole place
        let stop := NativeClockLCA.offset sites.stop
        have readStop : (bank).stops[j]?.join=some stop :=
          NativeCappedBankReads.sentinel whole uniq h n ⟨j,by simp only [size] at ids;omega⟩ band.first sites.stop sites.key
        let first := fun i => (xs.get i).head.segment.first
        have locations : first=fun i => (bands.first.get i).val :=
          funext fun i => (NativeColdAtlas.position seg xs roster scope fits i).symm
        have ranges (i : Fin (tail.length+1)) : NativeColdBuild.range? scope first i=some (bands.row i) :=
          locations.symm ▸ NativeColdBuild.range_exact scope bands i
        have origin (i : Fin (tail.length+1)) := NativeCappedPhysicalOrigins.direct left right
          valid.2.2.2.2.1 valid.2.2.2.2.2 (xs.get i) (members i)
        have child (i : Fin (tail.length+1)) :
            ∃code,NativeColdBuild.node table bank k (xs.get i).head (bands.row i)=some code ∧
              Nonempty (Shape slots (bank).leaders k code (name ∘ embed (xs.get i).route)) ∧
              (NativeCappedScopedRanks.Scoped slots (bands.row i) (xs.get i).head.segment →
                NativeCappedTemporalLayout.Layout slots k code (name ∘ embed (xs.get i).route)) := by
          obtain ⟨u,v,high⟩ := origin i
          obtain ⟨sub,smaller⟩ := NativeCappedSubtrees.direct lookup fallback spare paths table reserve pos rad j band left right
            (parent:=p) valid ok (xs.get i) (members i)
          obtain ⟨_,_,_,allowed,_⟩ := sub.data
          apply ih (xs.get i).head (bands.row i) v allowed (sites.place i) (by omega) (high.trans ids)
            (NativeColdAtlas.covers seg xs roster scope fits i) _ (NativeCappedOwnedRanks.descend num _)
        let codes := fun i => Classical.choose (child i)
        let edge (i : Fin (tail.length+1)) : Edge G pts h k w t := ⟨(xs.get i).tree,(xs.get i).route,codes i,bands.row i⟩
        let ordinals : Vector (Fin (tail.length+1)) (tail.length+1) := Vector.ofFn fun j => j
        let edges := ordinals.map edge
        let f (i : Fin (tail.length+1)) : Option (Edge G pts h k w t) := do
          let sub := xs.get i
          let part ← NativeColdBuild.range? scope first i
          let nested ← NativeColdBuild.node table bank k sub.head part
          pure ⟨sub.tree,sub.route,nested,part⟩
        have step (i : Fin (tail.length+1)) : f i=pure (edge i) := by
          have found := (Classical.choose_spec (child i)).1
          unfold f
          rw [ranges]
          change (NativeColdBuild.node table bank k (xs.get i).head (bands.row i)).bind _=pure (edge i)
          rw [found];rfl
        have all : ordinals.mapM f=some edges := by
          rw [funext step,Vector.mapM_pure];rfl
        have one : edges.get=edge := by
          funext i
          change (ordinals.map edge)[i.val]=edge i
          rw [Vector.getElem_map];congr 1;exact Vector.getElem_ofFn i.isLt
        let bounds_ := edges.map Edge.interval
        have indexed (i : Fin (tail.length+1)) : bounds_.get i=bands.row i := by
          change (edges.map Edge.interval)[i.val]=_
          rw [Vector.getElem_map];change (edges.get i).interval=_;rw [one]
        let paths_ := NativePhysicalPackets.packet lookup fallback spare paths hd tail
        have checked : Packet.get table j (xs.map fun x => x.head.id)=some paths_.paths := by
          have found := ok.2.2
          rw [cs] at found
          exact found
        let directory := NativeCappedCompiledDirectory.directory whole xs sites n bounds_
        let group : Group G pts h (Program G pts h k) t := ⟨w,pos,rad,tail.length,scope,paths_.paths,directory,
          fun i => (xs.get i).tree,fun i => (xs.get i).route,codes⟩
        refine ⟨Sum.inr group,?_,?_,?_⟩
        · simp only [NativeColdBuild.node,readStop,cs]
          change (do
            let gaps ← Packet.get table j (xs.map (fun x => x.head.id))
            let rows ← ordinals.mapM f
            pure (Sum.inr (⟨w,pos,rad,tail.length,scope,gaps,⟨(bank).index,(bank).leaves,stop,rows.map Edge.interval⟩,
              fun i => (rows.get i).target,fun i => (rows.get i).route,fun i => (rows.get i).cell⟩ :
              Group G pts h (Program G pts h k) t)) : Option (Program G pts h (k+1) t))=some (.inr group)
          simp only [checked,all,bind,Option.bind_some];rw [one];rfl
        · let located := NativeCappedCompiledDirectory.places slots whole uniq xs sites origin roster scope fits fit n bounds_ indexed
          refine ⟨⟨⟨bands,located,(show 0≤rad by rw [valid.2.1];exact positive id),?_,?_,?_⟩,fun i => Classical.choice (Classical.choose_spec (child i)).2.1⟩⟩
          · exact NativeCappedCompiledDirectory.named slots whole uniq xs sites origin roster scope fits fit n bounds_ indexed name num
          · exact NativeCappedOwnedRanks.separate slots xs lo name num origin roster
          · exact NativeCappedOwnedRanks.cover slots xs lo name num origin roster
        · intro scopeOK
          have scopedChild (i : Fin (tail.length+1)) := NativeCappedScopedRanks.next slots xs roster fit scope fits scopeOK i
          refine ⟨⟨?_,?_,?_,?_⟩,fun i => (Classical.choose_spec (child i)).2.2 (scopedChild i)⟩
          · intro x a included named
            obtain ⟨i,selected,inside,_⟩ := NativeCappedScopedRanks.child slots xs roster fit scope fits scopeOK whole uniq sites n
              bounds_ indexed origin x a included named
            exact ⟨i,selected,inside⟩
          · intro i a
            change Own (name ∘ embed (xs.get i).route) a ↔ ∃x,NativeColdIntervals.Includes (bounds_.get i) x ∧ slots.names.get x=some a
            rw [indexed]
            exact NativeCappedTemporalLayout.member slots xs lo name num origin i (bands.row i) (scopedChild i) a
          · intro i
            have eq : paths_.paths.anchor.get i=NativePhysicalPackets.anchor lookup fallback (xs.get i).head :=
              NativePhysicalPackets.original lookup fallback spare paths hd tail i
            change Own (name ∘ embed (xs.get i).route) (paths_.paths.anchor.get i)
            rw [eq];exact NativeCappedTemporalLayout.anchor slots xs lo name num origin roster i fallback
          · exact NativeCappedTemporalLayout.ordered slots xs lo name num origin roster

include uniq positive in
theorem node (k : Nat) {t : Tree} (head : Head A t) (scope : Range h) {p : Option ℝ} {id lo : Nat}
    (valid : Valid lookup reserve id lo (head.view (p:=p))) (ok : Ready lookup fallback spare paths table (head.view (p:=p)))
    (place : In whole (cell head)) (depth : size t≤k) (ids : id+size t≤n) (bounds : Holds scope head.segment)
    (name : Site t → Option A) (num : Numbered lookup lo name) :
    ∃code,NativeColdBuild.node table bank k head scope=some code ∧ Nonempty (Shape slots (bank).leaders k code name) := by
  obtain ⟨code,compiled,shape,_⟩ := built slots fallback spare paths table reserve positive whole uniq n k head scope
    valid ok place depth ids bounds name num
  exact ⟨code,compiled,shape⟩

end UndirectedSSSP.NativeCappedCompiledNode
