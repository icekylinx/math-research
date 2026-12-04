import NativeCappedSubtrees

/-! The verified recursive compiler accepts the materialized packet table
of the actual physical view. Every named clock has nonempty children,
a direct sentinel slot, exactly matching child IDs, enough residual
depth, and a valid bounded interval for every actual physical child. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCappedBuildTotal

open scoped NNReal
open NativeColdGeometry (View Tree Fits)
open NativeColdFrontier (Head Child children)
open NativeClockGaps (Anchors Leg)
open NativeColdBuild (Packet Edge)
open NativeColdIntervals (Range)
open NativeColdAtlas (Holds)
open NativeColdRegistration (Valid)
open NativePacketReady (Ready)
open NativeCappedSentinels (Tagged)
open NativeClockBlueprint (size)
open NativeColdOffsets (Bank)
open OriginalOutput (Graph)
open OrderedCuts (rank)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

private theorem vectorMap (v : Vector X n) (f : X → Option Y) (each : ∀x,(f x).isSome) : (v.mapM f).isSome := by
  let out := fun x => (f x).get (each x)
  have same : f=fun x => pure (out x) := funext fun x => (Option.some_get (each x)).symm
  rw [same,Vector.mapM_pure];rfl

private theorem room {read : Nat → Option A} {seg : B → NativeColdGeometry.Segment} {nodes : List B} {lo hi : Nat}
    (roster : NativeColdRanks.Roster seg read lo hi nodes) {span : NativeColdGeometry.Segment}
    (fit : Fits read lo hi (some span)) (scope : Range h) (bounds : Holds scope span) {child : B} (has : child∈nodes) :
    Holds scope (seg child) := by
  obtain ⟨l,o,r,seen,seen'⟩ := roster.each child has
  have first := fit.2.2.2.2.2 _ l (o.trans_lt r) seen
  have last := fit.2.2.2.2.2 _ (l.trans o) r seen'
  exact ⟨bounds.1.trans first.1,last.2.trans bounds.2⟩

variable (read : Nat → Option A) (fallback : A) (spare : Nat → ℝ≥0) (paths : ∀a b,Leg G pts a b)
variable (table : Array (Option (Packet G pts))) (reserve : Nat → ℝ) (bank : Bank h)
variable (Top : NativeColdAuxiliary.Key → Prop) (n : Nat)
variable (sentinels : ∀i<n,∀j,Top (.sentinel i j) → (bank.stops[i]?.join).isSome)
include sentinels

theorem node (k : Nat) {t : Tree} (head : Head A t) (scope : Range h) {p : Option ℝ} {id lo : Nat}
    (valid : Valid read reserve id lo (head.view (p:=p))) (ok : Ready read fallback spare paths table (head.view (p:=p)))
    (global : ∀key,Tagged key (head.view (p:=p)) → Top key) (depth : size t≤k) (ids : id+size t≤n)
    (bounds : Holds scope head.segment) : (NativeColdBuild.node table bank k head scope).isSome := by
  induction k generalizing t p id lo scope with
  | zero =>
    cases head with
    | real => rfl
    | clock => simp [size] at depth
  | succ k ih =>
    cases head with
    | real => rfl
    | @clock l r w pos rad j band left right =>
      let top := Head.clock w pos rad j band left right
      have form : j=id := valid.1
      have good := NativeColdRanks.direct left right valid.2.2.2.2.1 valid.2.2.2.2.2
      have has := good.cover band.first valid.2.2.2.1.1 (valid.2.2.2.1.2.1.trans_lt valid.2.2.2.1.2.2.1) valid.2.2.2.1.2.2.2.1
      have st := sentinels j (by simp only [size] at ids;omega) band.first (global _ (.inl rfl))
      obtain ⟨stop,readStop⟩ := Option.isSome_iff_exists.mp st
      cases cs : children left right with
      | nil => rw [cs] at has;simp at has
      | cons hd tail =>
        let group : Vector (Child A w (.join l w r)) (tail.length+1) := ⟨(hd::tail).toArray,by simp⟩
        let seg := NativeColdRanks.segment (A:=A) (w:=w) (t:=.join l w r)
        have eq : group.toList=children left right := by simp [group,cs]
        have roster : NativeColdRanks.Roster seg read lo (lo+rank.lpack (.join l w r)) group.toList := eq ▸ good
        have members (i : Fin (tail.length+1)) : group.get i∈children left right :=
          eq ▸ Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)
        have fits (i : Fin (tail.length+1)) : Holds scope (seg (group.get i)) :=
          room good valid.2.2.2.1 scope bounds (members i)
        let bands := NativeColdAtlas.bands seg group roster scope fits
        let first := fun i => (group.get i).head.segment.first
        have locations : first=fun i => (bands.first.get i).val :=
          funext fun i => (NativeColdAtlas.position seg group roster scope fits i).symm
        have ranges (i : Fin (tail.length+1)) : NativeColdBuild.range? scope first i=some (bands.row i) :=
          locations.symm ▸ NativeColdBuild.range_exact scope bands i
        let g := MarkTree.Tree.join l w r
        let f (i : Fin (tail.length+1)) : Option (Edge G pts h k w g) := do
          let child := group.get i
          let part ← NativeColdBuild.range? scope first i
          let cell ← NativeColdBuild.node table bank k child.head part
          pure ⟨child.tree,child.route,cell,part⟩
        have edge (i : Fin (tail.length+1)) : (f i).isSome := by
          let child := group.get i
          obtain ⟨sub,smaller⟩ := NativeCappedSubtrees.direct read fallback spare paths table reserve pos rad j band left right
            (parent:=p) valid ok child (members i)
          obtain ⟨u,x,v,allowed,_,high⟩ := sub.data
          have fine := NativeColdAtlas.covers seg group roster scope fits i
          have run := ih child.head (bands.row i) v allowed (fun key hit => global key (sub.labels key hit)) (by omega) (high.trans ids) fine
          obtain ⟨code,found⟩ := Option.isSome_iff_exists.mp run
          simp [f,ranges,show NativeColdBuild.node table bank k (group.get i).head (bands.row i)=some code from found]
        let ordinals : Vector (Fin (tail.length+1)) (tail.length+1) := Vector.ofFn fun j => j
        obtain ⟨edges,all⟩ := Option.isSome_iff_exists.mp (vectorMap ordinals f edge)
        let packet := NativePhysicalPackets.packet read fallback spare paths hd tail
        have checked : Packet.get table j (group.map (fun x => x.head.id))=some packet.paths := by
          have found := ok.2.2
          rw [cs] at found
          exact found
        simp only [NativeColdBuild.node,readStop,cs]
        change (do
          let gaps ← Packet.get table j (group.map (fun x => x.head.id))
          let rows ← ordinals.mapM f
          pure (Sum.inr (⟨w,pos,rad,tail.length,scope,gaps,⟨bank.index,bank.leaves,stop,rows.map Edge.interval⟩,
            fun i => (rows.get i).target,fun i => (rows.get i).route,fun i => (rows.get i).cell⟩ :
            NativeColdProgram.Group G pts h (NativeColdProgram.Program G pts h k) g)) : Option (NativeColdProgram.Program G pts h (k+1) g)).isSome
        simp only [checked,all];rfl

end UndirectedSSSP.NativeCappedBuildTotal
