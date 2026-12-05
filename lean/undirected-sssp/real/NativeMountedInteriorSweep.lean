import NativeMountedInteriorRoads

/-! Emit the consecutive occupied-bin roads of each recursive pocket. A
single mounted-bin array feeds every pocket. Traversal passes a cumulative
leaf offset so an empty child requires no individual callback. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedInteriorSweep
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeVariableCenters (Prepared)
open NativeShadowSeeds (seed back)
open NativeAtomBank (Bank Entry)
open NativeWideDefining (Vertex)
open NativeGraftedClocks (Zone Root)
open NativeZeroGraft (Shell plain item)
open NativeOrdinaryGraftedService (field mounted)
open NativeOrdinaryGraftedMetric (points)
open NativeMountedInteriorRoads (offer tape)
open NativeClippedBoundaryTape (Row)
open MarkTree (Site)
open OrderedCuts (rank)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p idx ε}
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "Seat" => Vertex q × Fin 4
local notation "Order" => Row G (points q)
local notation "patch" => (fun z : Zone bank => (field z).tree)
variable (eps : 0<ε)
def heads {A : Type*} (bins : Array (List A)) (lo size : Nat) : List A :=
  (List.range size).filterMap (fun k => (bins[lo+k]?).bind List.head?)

def chunk (z : Zone bank) (xs : List (Vertex q × Fin 4)) : List Order :=
  match z.cell with
  | none => []
  | some e =>
    if cp : 0<e.out.value then
      if NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive then
        let t := tape e cp
        (xs.zip xs.tail).map fun pair => offer e eps t pair.1 pair.2
      else []
    else []

def scan (bins : Array (List (Vertex q × Fin 4))) : Shell (Zone bank)→Nat→List Order→Nat×List Order
  | .pocket z,start,rest =>
    let size := rank.lpack (field z).tree
    (start+size,chunk eps z (heads bins start size)++rest)
  | .branch l _ r,start,rest =>
    let left := scan bins l start rest
    scan bins r left.1 left.2

def inventory (r : Root bank) : List Order :=
  (scan eps (NativeOrdinaryGraftedMetric.table r).toArray r.shell 0 []).2

theorem extent (bins : Array (List Seat)) (sh : Shell (Zone bank)) (lo : Nat) (rest : List Order) :
    (scan eps bins sh lo rest).1=lo+NativeGraftRanks.size patch sh := by
  induction sh generalizing lo rest with
  | pocket => rfl
  | branch l w r left right => simp only [scan,right,left,NativeGraftRanks.size,Nat.add_assoc]

theorem retain (bins : Array (List Seat)) (sh : Shell (Zone bank)) (lo : Nat) (rest : List Order) :
    rest⊆(scan eps bins sh lo rest).2 := by
  induction sh generalizing lo rest with
  | pocket => exact List.subset_append_right _ _
  | branch l w r left right => exact List.Subset.trans (left lo rest) (right _ _)

theorem fromPocket (bins : Array (List Seat)) (sh : Shell (Zone bank)) (lo : Nat) (rest : List Order)
    (z : Site (plain sh)) :
    chunk eps (item sh z) (heads bins (lo+NativeGraftRanks.offset patch sh z) (rank.lpack (patch (item sh z))))⊆
      (scan eps bins sh lo rest).2 := by
  induction sh generalizing lo rest with
  | pocket a => cases z;simp only [NativeGraftRanks.offset,Nat.add_zero,scan];exact List.subset_append_left _ _
  | branch l w r il ir =>
    cases z with
    | left u => exact List.Subset.trans (il lo rest u) (retain eps bins r _ _)
    | right u =>
      change _⊆(scan eps bins r _ _).2
      rw [extent]
      simpa only [NativeGraftRanks.offset,item,Nat.add_assoc] using ir (lo+NativeGraftRanks.size patch l) _ u

theorem emits (r : Root bank) (z : Site (plain r.shell)) (e : Entry q limit p idx ε)
    (hit : (item r.shell z).cell=some e) (cp : 0<e.out.value)
    (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
    (v w : Seat) (adj : let xs := heads (NativeOrdinaryGraftedMetric.table r).toArray (NativeGraftRanks.offset patch r.shell z) (rank.lpack (patch (item r.shell z))); (v,w)∈xs.zip xs.tail) : offer e eps (tape e cp) v w∈inventory eps r := by
  apply fromPocket eps _ r.shell 0 [] z
  unfold chunk
  rw [hit]
  simp only [dite_eq_left cp,ite_eq_left mode,Nat.zero_add]
  exact List.mem_map.mpr ⟨(v,w),adj,rfl⟩

theorem chunk_size (z : Zone bank) (xs : List Seat) : (chunk eps z xs).length≤xs.length := by
  unfold chunk
  split
  · exact Nat.zero_le _
  · split
    · split
      · simp
      · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem volume (bins : Array (List Seat)) (sh : Shell (Zone bank)) (lo : Nat) (rest : List Order) :
    (scan eps bins sh lo rest).2.length≤NativeGraftRanks.size patch sh+rest.length := by
  induction sh generalizing lo rest with
  | pocket z =>
    simp only [scan,List.length_append,NativeGraftRanks.size]
    apply Nat.add_le_add_right
    exact (chunk_size eps z _).trans ((List.length_filterMap_le ..).trans_eq (List.length_range))
  | branch l w r il ir =>
    change (scan eps bins r _ _).2.length≤NativeGraftRanks.size patch l+NativeGraftRanks.size patch r+rest.length
    exact (ir _ _).trans (by have := il lo rest;omega)

theorem count (r : Root bank) : (inventory eps r).length≤rank.lpack (mounted r) := by
  have h := volume eps (NativeOrdinaryGraftedMetric.table r).toArray r.shell 0 []
  simpa only [inventory,List.length_nil,Nat.add_zero,mounted,NativeGraftRanks.count] using h

end UndirectedSSSP.NativeMountedInteriorSweep
