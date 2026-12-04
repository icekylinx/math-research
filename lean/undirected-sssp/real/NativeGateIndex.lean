import NativeGateHeight
import SSSP.LocalCosts

/-! Allocate the shared actual price table and locate every positive gate
and physical corridor. Inherited links copy their attaining demand's slot;
zero demands keep an explicit zero key. -/
noncomputable section
namespace UndirectedSSSP.NativeGateIndex
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeGateNames (names input)
open NativeGateCatalog (edgeSlots packets rows catalog)
open NativeGateRangeAssembly (Packet Shared Query queryStamp)
open ReferenceGateWindows (Windows Location GlobalPred)
open ReferenceShadows (Stamp GateLink CorridorLink TreeLink)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size

def table (limit : Nat) : Windows (names q+edgeSlots q) :=
  NativeGatePriceIndex.materialize (NativeGateHeight.height q) (catalog q limit)
    (NativeGateHeight.catalog_valid q limit)

def build (limit : Nat) : Shared (names q) (edgeSlots q) 1 V :=
  ⟨table q limit,Vector.ofFn (fun (_ : Fin 1) =>
    NativeGateRangeAssembly.gateLocations (table q limit) (packets q limit)),
    NativeGateRangeAssembly.cutLocations (table q limit) (NativeShadowForest.corridors q)⟩

def queryCost := Accounting.bits (2*NativeGateHeight.height q+1)+2

private theorem bits_le (a : Nat) : DyadicTable.bits a≤Accounting.bits a := by
  unfold DyadicTable.bits Accounting.bits
  split <;> omega

theorem query (limit : Nat) (w : NativeGateCatalog.Item q) (present : w∈rows q limit) :
    ∃ loc,ReferenceGateWindows.registered (table q limit) (queryStamp w)=some loc ∧
      GlobalPred (table q limit) loc.index w.price ∧
      w.price<2*(table q limit).value loc.index ∧ loc.comparisons≤queryCost q := by
  obtain ⟨family,found,low,high⟩ := NativeGateRangeAssembly.catalog_covers (rows q limit) w present
  have ordered := (NativeGateCatalog.row_positive q limit w present).2
  obtain ⟨band,loc,_,hit,previous,width,work⟩ := NativeGatePriceIndex.named_predecessor
    (NativeGateHeight.height q) (catalog q limit) (NativeGateHeight.catalog_valid q limit)
    found (queryStamp w) rfl (low.trans ordered) high
  have rounded := NativeGateFloor.predecessor_floor (NativeGateHeight.height q) (catalog q limit)
    (NativeGateHeight.catalog_valid q limit) found (low.trans ordered) high previous
  refine ⟨loc,hit,previous,rounded.2,?_⟩
  exact work.trans (Nat.add_le_add_right ((bits_le _).trans (LocalCosts.bits_mono width)) 2)

theorem packet (limit : Nat) (x : Vertex q) {p : Packet}
    (stored : (NativeGateRangeAssembly.Packets (input q limit)).get x=some p)
    (positive : 0<(ofLex p.gate).1) :
    ∃ loc,((build q limit).gates.get 0).get x=some loc ∧
      GlobalPred (table q limit) loc.index (ofLex p.gate).1 ∧
      (ofLex p.gate).1<2*(table q limit).value loc.index ∧ loc.comparisons≤queryCost q := by
  have saved := NativeGateCatalog.positive_complete q limit x stored positive
  have bounded := (NativeGateNames.packet_origin q limit x stored).2.1
  let w : Query (names q+edgeSlots q) :=
    ⟨(⟨(ofLex p.directional).2,bounded⟩ : Fin (names q)).castAdd (edgeSlots q),
      (ofLex p.directional).1,(ofLex p.gate).1⟩
  have got : NativeGateRangeAssembly.gateQuery (names q) (edgeSlots q) p=some w := dite_eq_left bounded
  have used : w∈rows q limit := NativeGateRangeAssembly.gate_query_mem (names q)
    (packets q limit) (NativeShadowForest.corridors q) x p saved got
  obtain ⟨loc,hit,previous,rounded,work⟩ := query q limit w used
  refine ⟨loc,?_,previous,rounded,work⟩
  change (NativeGateRangeAssembly.gateLocations (table q limit) (packets q limit)).get x=_
  rw [show (NativeGateRangeAssembly.gateLocations (table q limit) (packets q limit)).get x=
    ((packets q limit).get x).bind (NativeGateRangeAssembly.locateGate (table q limit)) from Vector.getElem_ofFn _]
  rw [saved]
  change (NativeGateRangeAssembly.gateQuery (names q) (edgeSlots q) p).bind _=_
  rw [got]
  exact hit

theorem finite_packet (limit : Nat) (x : Vertex q) (price : ℝ≥0)
    (finite : NativeShadowForest.gate q limit x=some price) :
    ∃ p,(NativeGateRangeAssembly.Packets (input q limit)).get x=some p ∧ (ofLex p.gate).1=price := by
  have exact := (NativeGateNames.price_exact q limit x).trans (NativeShadowForest.finite_iff.mp finite)
  generalize value : ShadowCompiler.price (input q limit) x=code at exact
  induction code using WithTop.recTopCoe with
  | top => simp [ReferenceGateWindows.erase] at exact
  | coe tag =>
    have real : (ofLex tag).1=price := WithTop.coe_inj.mp exact
    have named : (ReferenceGateWindows.names (input q limit)).get x=some tag := by
      rw [ReferenceGateWindows.names_read,value]
      rfl
    obtain ⟨p,stored,gate⟩ := NativeGateRangeAssembly.packet_gate_complete (input q limit) x tag named
    exact ⟨p,stored,gate ▸ real⟩

theorem finite_gate (limit : Nat) (x : Vertex q) (price : ℝ≥0)
    (finite : NativeShadowForest.gate q limit x=some price) (positive : 0<price) :
    ∃ loc,((build q limit).gates.get 0).get x=some loc ∧
      GlobalPred (table q limit) loc.index price ∧
      price<2*(table q limit).value loc.index ∧ loc.comparisons≤queryCost q := by
  obtain ⟨p,stored,actual⟩ := finite_packet q limit x price finite
  obtain ⟨loc,indexed,previous,rounded,work⟩ := packet q limit x stored (actual ▸ positive)
  exact ⟨loc,indexed,actual ▸ previous,actual ▸ rounded,work⟩

theorem gate (limit : Nat) (row : GateLink (H+V) V) (present : row∈NativeShadowForest.gates q limit)
    (positive : 0<row.price) :
    ∃ loc,((build q limit).gates.get 0).get row.state=some loc ∧
      GlobalPred (table q limit) loc.index row.price ∧
      row.price<2*(table q limit).value loc.index ∧ loc.comparisons≤queryCost q :=
  finite_gate q limit row.state row.price ((ReferenceShadows.gate_link_iff _ _ _).mp present).2 positive

theorem cut (limit : Nat) (row : CorridorLink (H+V) (edgeSlots q))
    (present : row∈NativeShadowForest.corridors q) :
    ∃ loc,(build q limit).cuts.get row.dart.1=some loc ∧
      GlobalPred (table q limit) loc.index row.price ∧
      row.price<2*(table q limit).value loc.index ∧ loc.comparisons≤queryCost q := by
  have used := NativeGateRangeAssembly.corridor_query_mem (names q) (packets q limit)
    (NativeShadowForest.corridors q) row present
  obtain ⟨loc,hit,previous,rounded,work⟩ := query q limit _ used
  exact ⟨loc,(NativeGateRangeAssembly.cuts_read (table q limit) (NativeShadowForest.corridors q)
    (fun _ ha _ hb same => NativeGateCatalog.cut_coherent q ha hb same) row present).trans hit,previous,rounded,work⟩

def copy (limit : Nat) (tag : Stamp) : Option Location :=
  NativeGateRangeAssembly.copyLocation (build q limit) 0 tag

theorem inherited (limit : Nat) (link : TreeLink (H+V) (edgeSlots q))
    (present : link∈NativeShadowForest.inherited q limit) (positive : 0<(ofLex link.stamp).1) :
    ∃ loc,copy q limit link.stamp=some loc ∧
      GlobalPred (table q limit) loc.index (ofLex link.stamp).1 ∧
      (ofLex link.stamp).1<2*(table q limit).value loc.index := by
  obtain ⟨d,mem,_,stamp⟩ := NativeShadowForest.inherited_origin q limit present
  rw [←stamp] at positive ⊢
  rcases List.mem_append.mp mem with atGate | atCut
  · obtain ⟨row,used,rfl⟩ := List.mem_map.mp atGate
    obtain ⟨loc,indexed,previous,rounded,_⟩ := gate q limit row used positive
    exact ⟨loc,(NativeGateRangeAssembly.copy_gate (build q limit) 0 row.state row.price).trans indexed,previous,rounded⟩
  · obtain ⟨row,used,isDemand⟩ := List.mem_flatMap.mp atCut
    obtain ⟨loc,indexed,previous,rounded,_⟩ := cut q limit row used
    simp only [CorridorLink.demands,List.mem_cons,List.mem_nil_iff,or_false] at isDemand
    rcases isDemand with rfl | rfl <;>
      exact ⟨loc,(NativeGateRangeAssembly.copy_corridor (build q limit) 0 row.dart.1 row.price).trans indexed,previous,rounded⟩

/-- Zero is a separate global bucket; all other inherited keys are copied
from actual finite demand slots, without another price search. -/
def key (limit : Nat) (tag : Stamp) : Option Nat :=
  if (ofLex tag).1=0 then some 0 else (copy q limit tag).map (fun loc => loc.index+1)

theorem zero_key (limit : Nat) (tag : Stamp) (zero : (ofLex tag).1=0) : key q limit tag=some 0 := by
  simp only [key,zero,ite_true]

theorem inherited_key (limit : Nat) (link : TreeLink (H+V) (edgeSlots q))
    (present : link∈NativeShadowForest.inherited q limit) : ∃ k,key q limit link.stamp=some k := by
  by_cases zero : (ofLex link.stamp).1=0
  · exact ⟨0,zero_key q limit _ zero⟩
  · obtain ⟨loc,indexed,_⟩ := inherited q limit link present (lt_of_le_of_ne zero_le (Ne.symm zero))
    refine ⟨loc.index+1,?_⟩
    simp only [key,zero,ite_false,indexed,Option.map_some]

end UndirectedSSSP.NativeGateIndex
