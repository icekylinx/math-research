import NativeOrdinaryPacketService

/-! Scatter genuine exterior numbered darts to every local tail copy. A
settling copy can relax an omitted heavy internal edge or a cross-atom
edge into the native inward entrance of the receiving child. The zero
fibre connectors transport the attained key without a scalar surcharge. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryExteriorRows
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom flags)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open LocalCopies (Copy)
open NativeOrdinaryService (Receipt)
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (i : Fin (r.2.tail.length+1))
local notation "rep" => (NativeBranchPieceChildren.anchors P r).get i
local notation "a" => atom P rep
local notation "V" => NativeBranchAtomPrograms.vertices P a
local notation "graph" => input P a
local notation "conn" => connected P a
local notation "src" => start P a
local notation "home" => NativeBranchAtomPrograms.site P a
local notation "G" => OriginalSSSP.Graph P.edges
local notation "K" => NativeSubatomZeroNames.Cell graph conn src 0
local notation "names" => NativeSubatomPositiveRoutes.anchors graph conn src 0
local notation "handle" => NativeSubatomBusinessRows.handle graph conn src 0
local notation "point" => home ∘ (names).site

structure Dart where
  tail : Copy V
  head : Fin n
  id : Fin m
  incidence : OriginalOutput.Incident G id (home tail.site) (P.edges.get id).weight head
  deferred : (flags P).get id=false

def fromSite (x : Fin V) : List (Dart P r i) :=
  let entries := (OriginalRows.build P.edges).get (home x)
  let active := flags P
  entries.attach.flatMap (fun z => if selected : active.get z.val.2=false then
    (LocalCopies.copies x).attach.map (fun c => ⟨c.val,z.val.1,z.val.2,by
      rw [(LocalCopies.copies_mem _ _).mp c.property]
      exact (OriginalRows.incidence P.edges _ _ _).mp z.property,selected⟩) else [])

def entries := (List.finRange V).flatMap (fromSite P r i)

def directory := BusinessIndex.bucketed (fun e : Dart P r i => some (handle e.tail)) (entries P r i)

theorem issued (c : Copy V) (y : Fin n) (j : Fin m)
    (edge : OriginalOutput.Incident G j (home c.site) (P.edges.get j).weight y) (outside : (flags P).get j=false) :
    ∃d∈(directory P r i).get (handle c),d.tail=c ∧ d.head=y ∧ d.id=j := by
  have original := (OriginalRows.incidence P.edges _ _ _).mpr edge
  let source : {z // z∈(OriginalRows.build P.edges).get (home c.site)} := ⟨(y,j),original⟩
  let cp : {v // v∈LocalCopies.copies c.site} := ⟨c,(LocalCopies.copies_mem _ _).mpr rfl⟩
  let d : Dart P r i := ⟨c,y,j,edge,outside⟩
  have atSite : d∈fromSite P r i c.site := by
    apply List.mem_flatMap.mpr
    refine ⟨source,List.mem_attach _ _,?_⟩
    change d∈(if allowed : (flags P).get j=false then _ else [])
    rw [dite_eq_left outside]
    exact List.mem_map.mpr ⟨cp,List.mem_attach _ _,rfl⟩
  refine ⟨d,?_,rfl,rfl,rfl⟩
  rw [directory,BusinessIndex.bucketed_at]
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨c.site,List.mem_finRange _,atSite⟩,by simp [d]⟩

structure Arrival (P : Input n m h) where
  head : Fin n
  id : Fin m
  price : ℝ≥0
  walk : OriginalOutput.OriginalWalk (OriginalSSSP.Graph P.edges) P.source head price

def relax (d : Dart P r i) (price : ℝ≥0) (attained : OriginalOutput.OriginalWalk G P.source (point (handle d.tail)) price) :
    Arrival P := by
  let path := (NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.approach graph conn src 0 d.tail)).walk
  have tail : OriginalOutput.OriginalWalk G P.source (home d.tail.site) price := by simpa only [add_zero] using attained.append path
  exact ⟨d.head,d.id,price+(P.edges.get d.id).weight,.snoc tail d.incidence trivial⟩

private theorem located (x : K) (d : Dart P r i) (seen : d∈(directory P r i).get x) : handle d.tail=x := by
  rw [directory,BusinessIndex.bucketed_at] at seen
  exact Option.some.inj (of_decide_eq_true (List.mem_filter.mp seen).2)

def outgoing (x : K) (price : ℝ≥0) (attained : OriginalOutput.OriginalWalk G P.source (point x) price) : List (Arrival P) :=
  ((directory P r i).get x).attach.map (fun (e : {z // z∈(directory P r i).get x}) =>
    let eq := located P r i x e.val e.property
    relax P r i e.val price (eq.symm ▸ attained))

theorem count (x : K) (price : ℝ≥0) (attained : OriginalOutput.OriginalWalk G P.source (point x) price) :
    (outgoing P r i x price attained).length=((directory P r i).get x).length := by simp [outgoing]

theorem delivered (c : Copy V) (y : Fin n) (j : Fin m) (edge : OriginalOutput.Incident G j (home c.site) (P.edges.get j).weight y)
    (outside : (flags P).get j=false) (price : ℝ≥0) (walk : OriginalOutput.OriginalWalk G P.source (point (handle c)) price) :
    ∃sent∈outgoing P r i (handle c) price walk,sent.head=y ∧ sent.id=j ∧ sent.price=price+(P.edges.get j).weight := by
  obtain ⟨d,kept,tail,hd,id⟩ := issued P r i c y j edge outside
  let hit : {d // d∈(directory P r i).get (handle c)} := ⟨d,kept⟩
  refine ⟨_,List.mem_map_of_mem (List.mem_attach _ hit),hd,id,?_⟩
  exact congrArg (fun j => price+(P.edges.get j).weight) id

variable (r' : Packet P) (k : Fin (r'.2.tail.length+1))
local notation "b" => atom P ((NativeBranchPieceChildren.anchors P r').get k)
local notation "site'" => NativeBranchAtomPrograms.site P b
local notation "net'" => input P b
local notation "con'" => connected P b
local notation "src'" => start P b
local notation "point'" => site' ∘ (NativeSubatomPositiveRoutes.anchors net' con' src' 0).site

def inward (e : Arrival P) (inside : atom P e.head=b) (floor : ℝ) : Receipt G P.source point' :=
  NativeOrdinaryPacketService.receipt P r' k inside e.walk floor

theorem inbound (e : Arrival P) (inside : atom P e.head=b) (floor : ℝ) :
    (inward P r' k e inside floor).price=e.price ∧ (inward P r' k e inside floor).target=
      NativeSubatomBusinessRows.handle net' con' src' 0 (LocalCopies.native (NativeBranchAtomPrograms.index P b e.head) .inward) :=
  ⟨rfl,rfl⟩

end UndirectedSSSP.NativeOrdinaryExteriorRows
