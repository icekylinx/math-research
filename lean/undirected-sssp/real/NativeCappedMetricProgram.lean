import NativeCappedBuilderReadback
import NativeCappedPrepared
import NativeCappedMetricPlaces
import NativeMemoryPhysicalProgram

/-! The concrete compiled memory hierarchy carries genuine graph paths
for its node diameter and for every eligible pivot's access to its
packet anchor. Both use the immutable postorder reserve table. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeCappedMetricProgram

open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child children)
open NativeClockGaps (Anchors Leg)
open NativeCappedMetricPlaces (Place)
open NativeCappedShape (Own embed)
open NativeColdRegistration (Valid)
open NativePacketReady (Ready)
open MarkTree (Site)
set_option quotPrecheck false
open NativeColdBuild (Packet Edge Prepared)
open NativeColdIntervals (Range)
open NativeColdProgram (Program Group)
open NativeColdOffsets (Bank)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def Licensed : (k : Nat) → {t : Tree} → Program G pts h k t → (Site t → Option A) → Prop
  | 0,_,_,_ => True
  | _+1,_,.inl _,_ => True
  | k+1,_,.inr g,name =>
    (∀a b,Own name a → Own name b → ∃road : Leg G pts a b,road.cost≤g.reserve) ∧
    (∀i a,Own (name ∘ embed (g.route i)) a → ∃road : Leg G pts a (g.gaps.anchor.get i),road.cost≤g.gaps.reserve.get i) ∧
    ∀i,Licensed k (g.child i) (name ∘ embed (g.route i))

variable {full : Tree} (real : Site full → Option A) (roads : ∀a b,Leg G pts a b) (read : Nat → Option A)
variable (numbered : ∀x,read (OrderedCuts.rank x)=real x) (fallback : A)
variable (table : Array (Option (Packet G pts))) (bank : Bank h)
local notation "reserve" => NativePhysicalReserveTable.reserve roads full real
local notation "spare" => NativePhysicalReserveTable.spare roads full real

include numbered in
theorem node (k : Nat) {t : Tree} (head : Head A t) (scope : Range h) {code : Program G pts h k t}
    (name : Site t → Option A) {id lo : Nat} {par : Option ℝ} (place : Place real t name id lo)
    (valid : Valid read reserve id lo (head.view (p:=par))) (ready : Ready read fallback spare roads table (head.view (p:=par)))
    (compiled : NativeColdBuild.node table bank k head scope=some code) : Licensed k code name := by
  induction k generalizing t scope id lo par with
  | zero => trivial
  | succ k ih =>
    cases head with
    | real b j idx a => rw [NativeColdBuild.node] at compiled;obtain rfl := Option.some.inj compiled;trivial
    | @clock l r w pos rad j band left right =>
      cases stop : bank.stops[j]?.join with
      | none => simp [NativeColdBuild.node,stop] at compiled
      | some sentinel =>
        cases child : children left right with
        | nil => simp [NativeColdBuild.node,stop,child] at compiled
        | cons hd tail =>
          let t := MarkTree.Tree.join l w r
          let xs : Vector (Child A w t) (tail.length+1) := ⟨(hd::tail).toArray,by simp⟩
          let ord : Vector (Fin (tail.length+1)) (tail.length+1) := Vector.ofFn fun i => i
          let first := fun i => (xs.get i).head.segment.first
          let f (i : Fin (tail.length+1)) : Option (Edge G pts h k w t) := do
            let sub := xs.get i
            let part ← NativeColdBuild.range? scope first i
            let nested ← NativeColdBuild.node table bank k sub.head part
            pure ⟨sub.tree,sub.route,nested,part⟩
          simp only [NativeColdBuild.node,stop,child] at compiled
          change (do
            let gaps ← Packet.get table j (xs.map (fun x => x.head.id))
            let edges ← ord.mapM f
            pure (Sum.inr (⟨w,pos,rad,tail.length,scope,gaps,⟨bank.index,bank.leaves,sentinel,edges.map Edge.interval⟩,
              fun i => (edges.get i).target,fun i => (edges.get i).route,fun i => (edges.get i).cell⟩ :
              Group G pts h (Program G pts h k) t)) : Option (Program G pts h (k+1) t))=some code at compiled
          cases gaps : Packet.get table j (xs.map (fun x => x.head.id)) with
          | none => simp [gaps] at compiled
          | some paths =>
            cases done_ : ord.mapM f with
            | none => simp [gaps,done_] at compiled
            | some edges =>
              rw [gaps,done_] at compiled
              obtain rfl := Option.some.inj compiled
              have picked : Packet.get table j (xs.map fun v => v.head.id)=some (NativePhysicalPackets.packet read fallback spare roads hd tail).paths := by
                have get := ready.2.2;rw [child] at get;exact get
              obtain rfl := Option.some.inj (gaps.symm.trans picked)
              have info (i : Fin (tail.length+1)) :
                  let sub := xs.get i
                  Place real sub.tree (name ∘ embed sub.route) (id+NativePhysicalReserveRoutes.nodes sub.route) (lo+NativeCappedPhysicalOrigins.offset sub.route) ∧
                  Valid read reserve (id+NativePhysicalReserveRoutes.nodes sub.route) (lo+NativeCappedPhysicalOrigins.offset sub.route) (sub.head.view (p:=some w)) ∧
                  Ready read fallback spare roads table (sub.head.view (p:=some w)) := by
                intro sub
                have member : sub∈children left right := by
                  rw [child,←show xs.toList=hd::tail from by simp [xs]]
                  exact Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)
                obtain ⟨u,good,_⟩ := NativeCappedPhysicalOrigins.direct left right valid.2.2.2.2.1 valid.2.2.2.2.2 sub member
                have id_ := NativePhysicalReserveRoutes.direct left right valid.2.2.2.2.1 valid.2.2.2.2.2 sub member
                have exact_ := (NativeCappedPhysicalOrigins.id_eq sub.head good).symm.trans id_
                obtain ⟨orig,_⟩ := NativeCappedSubtrees.direct read fallback spare roads table reserve pos rad j band left right valid ready sub member
                obtain ⟨_,_,_,prepared,_,_⟩ := orig.data
                exact ⟨NativeCappedMetricPlaces.child real place sub.route,exact_ ▸ good,prepared⟩
              have edge (i : Fin (tail.length+1)) :
                  ∃part below,NativeColdBuild.node table bank k (xs.get i).head part=some below ∧
                    (⟨(xs.get i).tree,(xs.get i).route,below,part⟩ : Edge G pts h k w t)=edges.get i := by
                have found := NativeCappedBuilderReadback.get f ord edges done_ i
                rw [show ord.get i=i from Vector.getElem_ofFn i.isLt] at found
                cases sub : NativeColdBuild.range? scope first i with
                | none => simp [f,sub] at found
                | some part =>
                  cases partOK : NativeColdBuild.node table bank k (xs.get i).head part with
                  | none => simp [f,sub,partOK] at found
                  | some below => exact ⟨part,below,partOK,by simpa [f,sub,partOK] using found⟩
              refine ⟨?_,?_,?_⟩
              · intro a b own here;rw [show rad=reserve id from valid.2.1]
                exact NativeCappedMetricPlaces.pairs real roads place own here
              · intro i a own
                obtain ⟨part,below,run,eq⟩ := edge i
                change Own (name ∘ embed (edges.get i).route) a at own
                rw [←eq] at own
                obtain ⟨site,geometry,_⟩ := info i
                have cheap := NativeCappedMetricPlaces.radius real roads site read numbered (xs.get i).head fallback geometry own
                change ∃road : Leg G pts a ((xs.map (fun x => NativePhysicalPackets.anchor read fallback x.head)).get i),
                  road.cost≤(xs.map (fun x => (spare x.head.id:ℝ))).get i
                rw [show (xs.map (fun x => NativePhysicalPackets.anchor read fallback x.head)).get i=NativePhysicalPackets.anchor read fallback (xs.get i).head from Vector.getElem_map _ i.isLt,
                  show (xs.map (fun x => (spare x.head.id:ℝ))).get i=(spare (xs.get i).head.id:ℝ) from Vector.getElem_map _ i.isLt]
                exact cheap
              · intro i
                obtain ⟨part,below,run,eq⟩ := edge i
                change Licensed k (edges.get i).cell (name ∘ embed (edges.get i).route)
                rw [←eq]
                obtain ⟨place_,good,prepared⟩ := info i
                exact ih (xs.get i).head part _ place_ good prepared run

include numbered in
theorem fromView (k : Nat) (v : View A none full) {p : Program G pts h k full}
    (valid : Valid read reserve 0 0 v) (ready : Ready read fallback spare roads table v)
    (run : NativeColdBuild.fromView table bank k v=some p) : Licensed k p real := by
  cases v with
  | quiet t => cases k with
    | zero => trivial
    | succ k => unfold NativeColdBuild.fromView at run;obtain rfl := Option.some.inj run;trivial
  | real b j idx a => exact node real roads read numbered fallback table bank k (.real b j idx a) _ real (NativeCappedMetricPlaces.root real) valid ready run
  | clock w pos rad id span left right => exact node real roads read numbered fallback table bank k (.clock w pos rad id span left right) _ real (NativeCappedMetricPlaces.root real) valid ready run

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "streets" => NativeMemoryPhysicalRoutes.roads q p D

theorem actual (j : J) (listed : j∈(L).jobs) :
    let program := NativeMemoryPhysicalProgram.compile q p D δ ε slot j listed
    Licensed program.code.depth program.code.program j.original.location.handle := by
  intro program
  let tree := j.original.tree
  let real := j.original.location.handle
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  let lookup := NativeColdGeometry.read slots.names
  let view := NativeColdGeometry.build program.geometry.reserve lookup none 0 0 tree widths
  let bank := NativeColdOffsets.build (NativeColdLeaves.width tree) view.nextNode (NativeColdAuxiliary.root view.view)
  have found := NativeMemoryPhysicalProgram.compiled q p D δ ε slot j listed
  change (do let p ← NativeColdBuild.fromView program.geometry.packets bank view.nextNode view.view
             pure (⟨view.nextNode,bank.leaders,p⟩ : Prepared _ _ _ tree))=some program.code at found
  cases seen : NativeColdBuild.fromView program.geometry.packets bank view.nextNode view.view with
  | none => simp [seen] at found
  | some pr =>
    rw [seen] at found
    rw [←Option.some.inj found]
    have valid := NativeColdRegistration.registered program.geometry.reserve lookup none 0 0 tree widths
    have measure := (NativeColdGeometry.measured program.geometry.reserve lookup none 0 0 tree widths).1
    have ready := NativePacketReady.materialized lookup (L).source program.geometry.spare streets view.view valid (n:=view.nextNode) (by simpa using measure.ge)
    have reserveEq : program.geometry.reserve=NativePhysicalReserveTable.reserve streets tree real := by
      change (NativeMemoryPhysicalPlan.build q p D δ ε slot j listed).reserve=_
      rw [NativeMemoryPhysicalPlan.build_eq]
      rfl
    have physical : Valid lookup (NativePhysicalReserveTable.reserve streets tree real) 0 0 view.view := by
      rw [←reserveEq]
      exact valid
    have spareEq : program.geometry.spare=NativePhysicalReserveTable.spare streets tree real := by
      change (NativeMemoryPhysicalPlan.build q p D δ ε slot j listed).spare=_
      rw [NativeMemoryPhysicalPlan.build_eq]
      rfl
    have physicalReady : Ready lookup (L).source (NativePhysicalReserveTable.spare streets tree real)
        streets program.geometry.packets view.view := by
      rw [←spareEq]
      exact ready
    exact fromView real streets lookup (fun x => NativeColdGeometry.physical tree real x) (L).source program.geometry.packets bank view.nextNode view.view physical physicalReady seen

end UndirectedSSSP.NativeCappedMetricProgram
