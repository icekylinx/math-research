import NativeSoftBodySlotProgram
import NativeQuotedMemoryService

/-! One cursor pass builds the adjacent metric and physical reserve rows
from the numerical callback names. Preorder node numbers and DFS leaf
ordinals are advanced independently; neither requires a dependent site. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodySlotPreparation
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativePhysicalReserveTree (Cell Pass)
open NativeClockGaps (Leg Anchors)
open NativeScaleRoots (Metric)
open MarkTree (Site)
open OrderedCuts (rank)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (quotes : A→A→ℝ≥0) (roads : ∀a b,Leg G pts a b) (read : Nat→Option A)

structure Scan (A : Type) where
  leaf : Nat
  reserve : Pass A
  adjacent : NativeAdjacentRetime.Data A
  reads : Nat
  joins : Nat

def scan : (t : ClockTree)→CompleteNativeGrid.PositiveWidths t→Nat→Nat→List (Nat×Cell A)→Scan A
  | .vertex b,_,base,i,tail =>
    let a := read i
    let cell : Cell A := ⟨a,0⟩
    ⟨i+1,⟨base+1,cell,(base,cell)::tail⟩,⟨a,a,.leaf (NativePhysicalRetime.leaf b)⟩,1,0⟩
  | .join l w r,pos,base,i,tail =>
    let a := scan l pos.2.1 (base+1) i tail
    let b := scan r pos.2.2 a.reserve.next a.leaf a.reserve.rows
    let cell := NativePhysicalReserveTree.merge roads a.reserve.value b.reserve.value
    let link : Metric := ⟨w,pos.1,NativeAdjacentRetime.gap quotes a.adjacent.last b.adjacent.first⟩
    let tape := a.adjacent.first.orElse (fun _ => b.adjacent.first)
    let last := b.adjacent.last.orElse (fun _ => a.adjacent.last)
    ⟨b.leaf,⟨b.reserve.next,cell,(base,cell)::b.reserve.rows⟩,
      ⟨tape,last,.join a.adjacent.metric ⟨0,0,(),link⟩ b.adjacent.metric⟩,a.reads+b.reads,1+a.joins+b.joins⟩

theorem actual (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A)
    (base i : Nat) (tail : List (Nat×Cell A)) (numbered : ∀x,read (i+rank x)=name x) :
    let out := scan quotes roads read t pos base i tail
    out.leaf=i+rank.lpack t ∧ out.reserve=NativePhysicalReserveTree.run roads t name base tail ∧
      out.adjacent=NativeAdjacentRetime.run quotes t pos name ∧ out.reads=rank.lpack t ∧
      out.joins+1=rank.lpack t := by
  induction t generalizing base i tail with
  | vertex b =>
    have read_ : read i=name (.vertex b) := by simpa [rank] using numbered (.vertex b)
    simp [scan,NativePhysicalReserveTree.run,NativeAdjacentRetime.run,rank.lpack,read_]
  | join l w r il ir =>
    let left := scan quotes roads read l pos.2.1 (base+1) i tail
    obtain ⟨lLeaf,lPass,lMetric,lReads,lJoins⟩ := il pos.2.1 (name ∘ Site.left) (base+1) i tail
      (fun x => numbered (.left x))
    have next (x : Site r) : read (left.leaf+rank x)=(name ∘ Site.right) x := by
      change read ((scan quotes roads read l pos.2.1 (base+1) i tail).leaf+rank x)=name (.right x)
      rw [lLeaf,Nat.add_assoc]
      exact numbered (.right x)
    obtain ⟨rLeaf,rPass,rMetric,rReads,rJoins⟩ := ir pos.2.2 (name ∘ Site.right) left.reserve.next left.leaf left.reserve.rows next
    dsimp only [left] at rLeaf rPass rMetric rReads rJoins
    simp only [lLeaf,lPass] at rLeaf rPass rMetric rReads rJoins
    simp only [scan,NativePhysicalReserveTree.run,NativeAdjacentRetime.run,lLeaf,lPass,lMetric,lReads,
      rLeaf,rPass,rMetric,rReads,rank.lpack]
    refine ⟨Nat.add_assoc ..,trivial,trivial,trivial,?_⟩
    omega

structure Data (A : Type) (n : Nat) where
  metric : NativePhysicalRetime.T
  cells : Vector (Option (Cell A)) n
  reads : Nat
  joins : Nat

def build (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) : Data A (NativeClockBlueprint.size t) :=
  let run := scan quotes roads read t pos 0 0 []
  ⟨run.adjacent.metric,NativeMergePointers.scatter
    (run.reserve.rows.filterMap (NativePhysicalReserveTable.encode (NativeClockBlueprint.size t))),run.reads,run.joins⟩

theorem built (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (names : Vector (Option A) capacity)
    (ref : Site t→Option A) (correct : ∀x,NativeColdGeometry.read names (rank x)=ref x) :
    let out := build quotes roads (NativeColdGeometry.read names) t pos
    out.metric=NativeAdjacentRetime.metric quotes t pos ref ∧ out.cells=NativePhysicalReserveTable.table roads t ref ∧
    out.reads=rank.lpack t ∧ out.joins+1=rank.lpack t := by
  obtain ⟨_,rows,metric,visits,joins⟩ := actual quotes roads (NativeColdGeometry.read names) t pos ref 0 0 []
    (fun x => (Nat.zero_add _).symm ▸ correct x)
  exact ⟨congrArg NativeAdjacentRetime.Data.metric metric,
    congrArg (fun r : Pass A => NativeMergePointers.scatter (r.rows.filterMap
      (NativePhysicalReserveTable.encode (NativeClockBlueprint.size t)))) rows,visits,joins⟩


structure Machine (G : Graph V ℝ≥0 I) (pts : Anchors A V) (h : Nat) (t : ClockTree) where
  table : Array (Option (NativeColdBuild.Packet G pts))
  view : NativeColdGeometry.View A none t
  code : NativeColdBuild.Prepared G pts h t
  source : NativeSoftBodyActiveFrames.Source t
  numbered : ∃read reserve, NativeColdRegistration.Valid read reserve 0 0 view
  consistent : NativeSoftBodyFusedProgram.Matches table (NativeClockBlueprint.size t) code.depth code.program view 0 0

def machine (fallback : A) (roads : ∀a b,Leg G pts a b) (spare : Nat→ℝ≥0) (reserve : Nat→ℝ)
    (names : Vector (Option A) (2^h)) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t)
    (size_ : rank.lpack t≤2^h) : Machine G pts h t := by
  let lookup := NativeColdGeometry.read names
  let geom := NativeColdGeometry.build reserve lookup none 0 0 t pos
  let table := (NativePhysicalPacketTable.build lookup fallback spare roads geom.nextNode geom.view).toArray
  let bank := NativeColdOffsets.build h geom.nextNode (NativeColdAuxiliary.root geom.view)
  let result := NativeColdBuild.fromView table bank geom.nextNode geom.view
  have built := NativeCappedPrepared.built fallback spare roads reserve names t pos size_
  have present : result.isSome := by
    change (do let p ← result; pure (⟨geom.nextNode,bank.leaders,p⟩ : NativeColdBuild.Prepared G pts h t)).isSome at built
    cases found : result <;> simp [found] at built ⊢
  let code : NativeColdBuild.Prepared G pts h t := ⟨geom.nextNode,bank.leaders,result.get present⟩
  have stored : NativeColdBuild.build table reserve names t pos=some code := by
    change (do let p ← result; pure (⟨geom.nextNode,bank.leaders,p⟩ : NativeColdBuild.Prepared G pts h t))=some code
    rw [←Option.some_get present]
    rfl
  exact ⟨table,geom.view,code,NativeSoftBodyActiveFrames.source t,⟨lookup,reserve,NativeColdRegistration.registered ..⟩,NativeSoftBodyFusedProgram.build table reserve names t pos stored⟩

theorem machine_code (fallback : A) (roads : ∀a b,Leg G pts a b) (spare : Nat→ℝ≥0) (reserve : Nat→ℝ)
    (names : Vector (Option A) (2^h)) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t)
    (size_ : rank.lpack t≤2^h) :
    NativeColdBuild.build (NativeCappedPrepared.packets fallback spare roads reserve names t pos)
      reserve names t pos=some (machine fallback roads spare reserve names t pos size_).code := by
  let table := NativeCappedPrepared.packets fallback spare roads reserve names t pos
  let geom := NativeColdGeometry.build reserve (NativeColdGeometry.read names) none 0 0 t pos
  let bank := NativeColdOffsets.build h geom.nextNode (NativeColdAuxiliary.root geom.view)
  let result := NativeColdBuild.fromView table bank geom.nextNode geom.view
  have present : result.isSome := by
    have built := NativeCappedPrepared.built fallback spare roads reserve names t pos size_
    change (do let p ← result; pure (⟨geom.nextNode,bank.leaders,p⟩ : NativeColdBuild.Prepared G pts h t)).isSome at built
    cases found : result <;> simp [found] at built ⊢
  change (do let p ← result; pure (⟨geom.nextNode,bank.leaders,p⟩ : NativeColdBuild.Prepared G pts h t))=
    some ⟨geom.nextNode,bank.leaders,result.get present⟩
  conv_lhs => rw [←Option.some_get present]
  rfl

open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest capacity Handle)
open NativeGroupedSolve (Parameters)
variable {n m : Nat} {src : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es src}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "input" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "graph" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "anchors" => NativeCappedMemory.anchors q p D
variable (quoted : ∀a b : Handle q D, NativeCertificateRouter.Quote
  (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
variable (listed : j∈(NativeMemoryRegistration.raw q p D δ ε slot).jobs)
local notation "old" => NativeColdMount.slots q p D δ ε slot j listed
local notation "widths" => NativeClockMemory.positive q p D δ ε slot j listed
local notation "height" => NativeColdLeaves.width j.original.tree
local notation "ref" => NativeQuotedMemoryService.tree q p D δ ε slot quoted j listed
local notation "code" => NativeQuotedMemoryService.compile q p D δ ε slot quoted j listed

def atJob (names : Vector (Option H) (2^(height))) (valid : names=(old).names) :
    {m : Machine (graph) (anchors) (height) (ref) // m.code=(code)} := by
  let prices := fun a b => (quoted a b).amount
  let routes := fun a b => (quoted a b).leg
  let measured := build prices routes (NativeColdGeometry.read names) j.original.tree (widths)
  let tree := NativeRetimePayment.tree 2 (by decide) measured.metric
  let cell := NativePhysicalReserveTable.get measured.cells
  let spare := fun i => (cell i).radius
  let reserve := fun i => 2*(spare i : ℝ)
  have known : ∀x,NativeColdGeometry.read names (rank x)=j.original.location.handle x :=
    valid ▸ NativeColdGeometry.physical j.original.tree j.original.location.handle
  have checked := built prices routes j.original.tree (widths) names j.original.location.handle known
  have matchTree : tree=(ref) := congrArg (NativeRetimePayment.tree 2 (by decide)) checked.1
  have matchSpare : spare=NativePhysicalReserveTable.spare routes j.original.tree j.original.location.handle := by
    funext i
    change (NativePhysicalReserveTable.get measured.cells i).radius=_
    rw [show measured.cells=_ from checked.2.1]
    rfl
  have matchReserve : reserve=NativePhysicalReserveTable.reserve routes j.original.tree j.original.location.handle :=
    congrArg (fun fn : Nat→ℝ≥0 => fun i => 2*(fn i : ℝ)) matchSpare
  have pos : CompleteNativeGrid.PositiveWidths tree := matchTree ▸ NativeQuotedMemoryService.widths q p D δ ε slot quoted j listed
  have room : rank.lpack tree≤2^(height) := by
    rw [matchTree,NativeRetimePayment.size (NativeQuotedMemoryService.payment q p D δ ε slot quoted j listed)]
    exact (Nat.le_of_lt Nat.lt_log2_self)
  let ready := machine (input).source routes spare reserve names tree pos room
  refine ⟨matchTree ▸ ready,?_⟩
  have eq := machine_code (input).source routes spare reserve names tree pos room
  have castCode {a b : ClockTree} (h : a=b) (z : Machine (graph) (anchors) (height) a) :
      (h ▸ z : Machine (graph) (anchors) (height) b).code = (h ▸ z.code) := by cases h;rfl
  rw [castCode]
  apply Option.some.inj
  apply Eq.trans _ (Option.some_get (NativeQuotedMemoryService.prepares q p D δ ε slot quoted j listed)).symm
  have convert (t : ClockTree) (h : t=(ref)) (p0 : CompleteNativeGrid.PositiveWidths t)
      (compiled : NativeColdBuild.Prepared (graph) (anchors) (height) t)
      (ok : NativeColdBuild.build (NativeCappedPrepared.packets (input).source spare routes reserve names t p0)
        reserve names t p0=some compiled) :
      some (h ▸ compiled)=NativeQuotedMemoryService.prepare q p D δ ε slot quoted j listed := by
    subst t
    rw [matchSpare,matchReserve,valid] at ok
    exact ok.symm
  exact convert tree matchTree pos ready.code eq

end UndirectedSSSP.NativeSoftBodySlotPreparation
