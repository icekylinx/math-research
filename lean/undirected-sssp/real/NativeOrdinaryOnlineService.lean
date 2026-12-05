import NativeOrdinaryPacketAccount
import NativeOrdinarySparseCalls

/-! Install the actual ordinary programs in an exterior packet's heterogeneous
service table. One split-bank pivot opens the selected child. Subsequent
visits use that same child's returned writer state and cursor. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOnlineService
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryService (Receipt Seed)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option pp.maxSteps 3000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "Child" => Fin (r.2.tail.length+1)
variable (i : Fin (r.2.tail.length+1))
local notation "rep" => (NativeBranchPieceChildren.anchors P r).get i
local notation "child" => atom P rep
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn src 0
local notation "point" => NativeBranchAtomPrograms.site P child ∘ (pts).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn src 0) (NativeSubatomZeroNames.zero local_ conn src 0)).1
local notation "wires" => NativeSubatomBusinessRows.wires local_ conn src 0
local notation "graph" => OriginalSSSP.Graph local_
local notation "tree" => NativeClippedDiscovery.tree local_ q conn src 0 4 (by decide) pos
local notation "all_" => NativeClippedDiscovery.complete local_ q conn src 0 4 (by decide) pos
local notation "clock" => (tree).erase mark
local notation "slot" => NativeOrdinaryAddresses.slots tree all_
local notation "size" => NativeOrdinaryAddresses.h K
local notation "addr" => NativeOrdinaryAddresses.address tree all_
local notation "source_" => NativeSubatomBusinessRows.handle local_ conn src 0 (LocalCopies.native src .inward)
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "names" => some ∘ (tree).name mark
local notation "ports" => NativeOrdinaryWriters.ports root 0 source_
local notation "loc" => (⟨ports,names,addr⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch graph (pts).site wires root 0 source_
local notation "directory" => NativeOrdinaryMeteredJob.prepare graph (pts).site wires root 0 source_
local notation "visitor" => NativeCappedIndexedJob.visitor slot loc writer
local notation "code" => NativeOrdinaryService.compile local_ conn src 0 4 (by decide) q pos span
local notation "Rec" => Receipt G P.source point
local notation "S" => NativeColdPhysical.State (Fin K) (Fin K) clock size
local notation "Session" => NativeOrdinaryService.Session local_ conn src 0 4 (by decide) q pos span
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "begin_" => NativeOrdinaryService.begin local_ conn src 0 4 (by decide) q pos span
local notation "step_" => NativeOrdinaryService.step local_ conn src 0 4 (by decide) q pos span
local notation "ready" => NativeOrdinaryService.Ready local_ conn src 0 4 (by decide) q pos span

abbrev Incoming := Rec
abbrev Resident := Session

structure Engine (Z R : Type) (w : ℝ) where
  initial : ℝ→Z
  next : Z→NativeClockMachine.Frame w→List R→Z

abbrev ChildProgram := Engine (Resident P r saved i) (Incoming P r i) (plan).width

/-- Compile the clipped tree, its split-bank handles and its numbered writer once.
Both closures share the resulting directory and program. -/
def compile : ChildProgram P r saved i :=
  let g := graph
  let sites := (pts).site
  let rows := wires
  let head := source_
  let tape := slot
  let named := names
  let address := addr
  let dir := NativeOrdinaryMeteredJob.prepare g sites rows root 0 head
  let algorithm := code
  let initial := fun lo => (⟨NativeOrdinaryService.enter local_ conn src 0 4 (by decide) q pos lo (plan).cap,
    some (NativeColdProgram.fresh algorithm.depth algorithm.program lo),⟨0,0⟩⟩ : Resident P r saved i)
  let step := fun st f (rs : List (Incoming P r i)) =>
    NativeOrdinaryService.advance g sites rows root 0 head named address tape dir algorithm q st f (rs.map Receipt.toSeed)
  ⟨initial,step⟩

def direct {n : Nat} {F : Fin n→Type} (build : (i : Fin n)→F i) : (i : Fin n)→F i :=
  let vec := Vector.ofFn (fun i : Fin n => (⟨i,build i⟩ : (j : Fin n) × F j))
  fun i =>
    let row := vec.get i
    have equal : row.1=i := congrArg Sigma.fst (Vector.getElem_ofFn (f:=fun j : Fin n =>
      (⟨j,build j⟩ : (j : Fin n) × F j)) i.isLt)
    equal ▸ row.2

theorem direct_at {n : Nat} {F : Fin n→Type} (build : (i : Fin n)→F i) (i : Fin n) : direct build i=build i := by
  let info := fun j : Fin n => (⟨j,build j⟩ : (l : Fin n) × F l)
  have equal : (Vector.ofFn info).get i=info i := Vector.getElem_ofFn i.isLt
  unfold direct
  generalize_proofs e
  exact eq_of_heq ((eqRec_heq e _).trans ((Sigma.mk.inj equal).2))

def load : (i : Child) → ChildProgram P r saved i := direct (compile P r saved)

private theorem initial_at (lo : ℝ) : (load P r saved i).initial lo=begin_ lo (plan).cap := by
  rw [load,direct_at];rfl

private theorem next_at (st : Session) (f : NativeClockMachine.Frame (plan).width) (ds : List (Incoming P r i)) :
    (load P r saved i).next st f ds=step_ st f (ds.map Receipt.toSeed) := by
  rw [load,direct_at];rfl

/-- A warm memo retains the same heterogeneous child and its original opening. -/
structure Activation {k : Nat} (F : Fin k→Type) where
  index : Fin k
  opening : ℝ
  resident : F index

abbrev Memo := Activation (Resident P r saved)

variable {T : Type} {t : MarkTree.Tree ℝ}
local notation "Outer" => NativeColdPhysical.State (Fin n) T t (NativeBranchPieceAccess.height P r.1)
local notation "M" => Memo P r saved
variable (mail : (i : Fin (r.2.tail.length+1)) → NativeColdPhysical.State (Fin n) T t (NativeBranchPieceAccess.height P r.1) → List (Incoming P r i))
variable (commit : (i : Fin (r.2.tail.length+1)) → Resident P r saved i → Resident P r saved i → NativeColdPhysical.State (Fin n) T t (NativeBranchPieceAccess.height P r.1) → NativeColdPhysical.State (Fin n) T t (NativeBranchPieceAccess.height P r.1))
local notation "program" => load P r saved

def invoke (f : NativeClockMachine.Frame (plan).width) (mem : M) (outer : Outer) : Resident P r saved mem.index :=
  (program mem.index).next mem.resident f (mail mem.index outer)

def service : NativeClockMachine.Frame (plan).width →
    NativeColdOrder.Service (Fin n) T t (NativeBranchPieceAccess.height P r.1) r.2.tail.length M :=
  let resident := program
  fun f => ⟨fun p => ⟨p.index,p.key,(resident p.index).initial p.key⟩,
   fun _ mem outer =>
     let next := (resident mem.index).next mem.resident f (mail mem.index outer)
     (commit mem.index mem.resident next outer,
       if next.cache.isSome then some ⟨mem.index,mem.opening,next⟩ else none)⟩

local notation "Exec" => NativeOrdinaryPacketService.execute P r saved

theorem snoc (j : Nat) (lo : ℝ) (es : List (Nat×List (Incoming P r i))) (ds : List (Incoming P r i)) :
    Exec i lo (es++[(j,ds)])=step_ (Exec i lo es) (frame j) (ds.map Receipt.toSeed) := by
  let step := fun (st : Session) (e : NativeClockMachine.Frame (plan).width×List (Seed K)) => step_ st e.1 e.2
  let reads := fun (e : Nat×List (Incoming P r i)) => (frame e.1,e.2)
  let forget := fun (e : NativeClockMachine.Frame (plan).width×List (Incoming P r i)) => (e.1,e.2.map Receipt.toSeed)
  change (((es++[(j,ds)]).map reads).map forget).foldl step (begin_ lo (plan).cap)=_
  rw [List.map_append,List.map_append,List.foldl_append]
  rfl

def Backed (j : Nat) (i : Child) (mem : M) := mem.index=i ∧
  ∃es : List (Nat×List (Incoming P r mem.index)),(es.map Prod.fst).Sublist (List.range j) ∧
    mem.resident=Exec mem.index mem.opening es

local notation "Hit" => NativeCappedCallTrace.Call (Fin n) T M t (NativeBranchPieceAccess.height P r.1) r.2.tail.length

def Arrived (j : Nat) (e : Hit) :=
  e.memo.index=e.index ∧ ∃es : List (Nat×List (Incoming P r e.memo.index)),
    (es.map Prod.fst).Sublist (List.range (j+1)) ∧
    invoke P r saved mail (frame j) e.memo e.before=Exec e.memo.index e.memo.opening es

theorem licensed (j : Nat) :
    NativeOrdinarySparseCalls.Licensed (service P r saved mail commit (frame j))
      (Backed P r saved j) (Backed P r saved (j+1)) (Arrived P r saved mail j) := by
  constructor
  · intro p
    refine ⟨rfl,[],List.nil_sublist _,?_⟩
    exact initial_at P r saved p.index p.key
  · intro i mem outer old
    obtain ⟨aligned,es,sub,previous⟩ := old
    let ds := mail mem.index outer
    let f := frame j
    let result := invoke P r saved mail f mem outer
    have one : ((es++[(j,ds)]).map Prod.fst).Sublist (List.range (j+1)) := by
      rw [List.range_succ,List.map_append]
      exact List.Sublist.append sub (List.Sublist.refl [j])
    have ran : result=Exec mem.index mem.opening (es++[(j,ds)]) := by
      rw [snoc]
      exact (next_at P r saved mem.index mem.resident f ds).trans
        (congrArg (fun st => NativeOrdinaryService.step (input P (atom P ((NativeBranchPieceChildren.anchors P r).get mem.index)))
          _ _ 0 4 (by decide) q pos (NativeOrdinaryPacketService.spans P r saved mem.index) st f (ds.map Receipt.toSeed)) previous)
    refine ⟨⟨aligned,es++[(j,ds)],one,ran⟩,?_⟩
    intro ret held
    change (if result.cache.isSome then some (⟨mem.index,mem.opening,result⟩ : M) else none)=some ret at held
    split at held
    · obtain rfl := Option.some.inj held
      exact ⟨aligned,es++[(j,ds)],one,ran⟩
    · contradiction

end UndirectedSSSP.NativeOrdinaryOnlineService
