import NativeGateCoordinates
import NativeMacroFamilies
import NativeShadowForest

/-! Form the actual positive gate-and-corridor price catalog. Zero gates
retain their numerical value separately. Every occupied family envelope
is bounded using its two attained endpoint records. -/
noncomputable section
namespace UndirectedSSSP.NativeGateCatalog
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideRows (edges mesh entries macroRow classify outerPrice)
open NativeWideDefining (Vertex Row role)
open NativeShadowGeometry (Price blocks)
open NativeGateNames (Origin names family input)
open NativeGateRangeAssembly (Packet Query)
open ReferenceShadows (Stamp)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "out" => NativeRadialCompiler.referenceGraph q
local notation "E" => edges q 4

theorem reset_source (a : Row q) (enabled : NativeWideBlocks.reset (macroRow q) a=true) :
    ∃ i : NativeWideRows.Id q,a.id=some i ∧ classify q ((entries q).get i)≠.radial ∧
      NativeWideBlocks.price E a=outerPrice q 4 ((entries q).get i) ∧
      a.id.elim 0 (fun i => family q ((entries q).get i))=family q ((entries q).get i) ∧
      family q ((entries q).get i)<2*NativeGateNames.slots q := by
  cases id : a.id with
  | none => simp [NativeWideBlocks.reset,id] at enabled
  | some i =>
    have actual : classify q ((entries q).get i)≠.radial := by
      simpa only [NativeWideBlocks.reset,id,Option.elim_some,macroRow,decide_eq_true_eq] using enabled
    refine ⟨i,rfl,actual,?_,by simp,(NativeGateNames.macro_named q _ actual).choose_spec.choose_spec.choose_spec.2.2.2⟩
    change a.id.elim 0 (fun i => ((edges q 4).get i).weight)=_
    rw [id,Option.elim_some]
    exact congrArg OriginalOutput.Edge.weight (Vector.getElem_map _ i.isLt)

theorem source_spread (limit : Nat) {a b : Stamp} (left : Origin q limit a) (right : Origin q limit b)
    (same : (ofLex a).2=(ofLex b).2) : (ofLex a).1≤NativeMacroFamilies.spread q*(ofLex b).1 := by
  cases left with
  | large c x size member minimum name =>
    cases right with
    | large d y sizeY memberY minimumY nameY =>
      have ids : c=d := by rw [name,nameY] at same; exact Fin.ext (by simpa using same)
      have price : NativeGatePrices.star q (role q x).site=NativeGatePrices.star q (role q y).site := by
        rw [ids] at minimum
        exact WithTop.coe_inj.mp (minimum.symm.trans minimumY)
      rw [name,nameY]
      rw [price]
      exact le_mul_of_one_le_left zero_le (le_max_left _ _)
    | reset edge physical enabled named =>
      obtain ⟨i,_,_,_,code,bound⟩ := reset_source q edge enabled
      rw [name,named] at same
      change 2*NativeGateNames.slots q+c.val=edge.id.elim 0 (fun i => family q ((entries q).get i)) at same
      rw [code] at same
      omega
  | reset edge physical enabled named =>
    obtain ⟨i,_,cheap,price,code,bound⟩ := reset_source q edge enabled
    cases right with
    | large d y size member minimum name =>
      rw [named,name] at same
      change edge.id.elim 0 (fun i => family q ((entries q).get i))=2*NativeGateNames.slots q+d.val at same
      rw [code] at same
      omega
    | reset edgeY physicalY enabledY namedY =>
      obtain ⟨j,_,cheapY,priceY,codeY,_⟩ := reset_source q edgeY enabledY
      rw [named,namedY] at same ⊢
      change edge.id.elim 0 (fun i => family q ((entries q).get i))=
        edgeY.id.elim 0 (fun i => family q ((entries q).get i)) at same
      rw [code,codeY] at same
      change NativeWideBlocks.price E edge≤NativeMacroFamilies.spread q*NativeWideBlocks.price E edgeY
      rw [price,priceY]
      exact NativeMacroFamilies.support_spread q cheap cheapY same

def factor := NativeGateCoordinates.gateFactor q*NativeMacroFamilies.spread q
theorem factor_one : 1≤factor q := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)

theorem packet_spread (limit : Nat) {x y : Vertex q} {a b : Packet}
    (left : (NativeGateRangeAssembly.Packets (input q limit)).get x=some a)
    (right : (NativeGateRangeAssembly.Packets (input q limit)).get y=some b)
    (same : (ofLex a.directional).2=(ofLex b.directional).2) :
    (ofLex a.gate).1≤factor q*(ofLex b.directional).1 := by
  have sources := source_spread q limit (NativeGateNames.packet_origin q limit x left).1
    (NativeGateNames.packet_origin q limit y right).1 same
  exact (NativeGateCoordinates.packet_bound q limit x left).2.trans
    ((mul_le_mul_of_nonneg_left sources zero_le).trans_eq (mul_assoc ..).symm)

def packets (limit : Nat) := (NativeGateRangeAssembly.Packets (input q limit)).map
  (fun value => value.filter (fun p => decide (0<(ofLex p.directional).1)))

theorem packets_at (limit : Nat) (x : Vertex q) {p : Packet} :
    (packets q limit).get x=some p ↔
      (NativeGateRangeAssembly.Packets (input q limit)).get x=some p ∧ 0<(ofLex p.directional).1 := by
  rw [show (packets q limit).get x=_ from Vector.getElem_map _ x.isLt,Option.filter_eq_some_iff]
  simp only [decide_eq_true_eq]
  rfl

theorem positive_complete (limit : Nat) (x : Vertex q) {p : Packet}
    (found : (NativeGateRangeAssembly.Packets (input q limit)).get x=some p) (positive : 0<(ofLex p.gate).1) :
    (packets q limit).get x=some p := by
  apply (packets_at q limit x).mpr
  refine ⟨found,?_⟩
  have bound := (NativeGateCoordinates.packet_bound q limit x found).2
  by_contra! zero
  have eq := le_antisymm zero zero_le
  rw [eq,mul_zero] at bound
  exact (not_lt_of_ge bound) positive

def edgeSlots := (HostReferencePairs.representatives (out).reference.edges).length+4*(8*N)
abbrev Item := Query (names q+edgeSlots q)
def rows (limit : Nat) : List (Item q) :=
  NativeGateRangeAssembly.queries (names q) (packets q limit) (NativeShadowForest.corridors q)
def catalog (limit : Nat) := NativeGateRangeAssembly.catalog (rows q limit)

theorem row_origin (limit : Nat) (w : Item q) (found : w∈rows q limit) :
    (∃ x p,(NativeGateRangeAssembly.Packets (input q limit)).get x=some p ∧
      0<(ofLex p.directional).1 ∧ w.name.val=(ofLex p.directional).2 ∧
      w.lower=(ofLex p.directional).1 ∧ w.price=(ofLex p.gate).1) ∨
    ∃ c∈NativeShadowForest.corridors q,w=NativeGateRangeAssembly.corridorQuery (names q) c := by
  rcases List.mem_append.mp found with gate | cut
  · left
    obtain ⟨x,_,row⟩ := List.mem_filterMap.mp gate
    obtain ⟨p,saved,query⟩ := Option.bind_eq_some_iff.mp row
    obtain ⟨actual,positive⟩ := (packets_at q limit x).mp saved
    unfold NativeGateRangeAssembly.gateQuery at query
    split at query
    · cases Option.some.inj query
      exact ⟨x,p,actual,positive,rfl,rfl,rfl⟩
    · contradiction
  · obtain ⟨c,mem,eq⟩ := List.mem_map.mp cut
    exact .inr ⟨c,mem,eq.symm⟩

theorem cut_positive {c} (mem : c∈NativeShadowForest.corridors q) : 0<c.price := by
  obtain ⟨raw,atRaw,rfl⟩ := List.mem_map.mp mem
  obtain ⟨cut,_,rfl⟩ := List.mem_map.mp atRaw
  change 0<((HostReferencePairs.reduce (out).reference.edges).get cut.edge.1).weight
  rw [HostReferencePairs.reduced_row]
  exact (out).reference.positive (NativeGroupedSolve.positive q) _

theorem cut_coherent {a b} (left : a∈NativeShadowForest.corridors q) (right : b∈NativeShadowForest.corridors q)
    (same : a.dart.1=b.dart.1) : a.price=b.price := by
  obtain ⟨raw,mem,rfl⟩ := List.mem_map.mp left
  obtain ⟨cut,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨rawY,memY,rfl⟩ := List.mem_map.mp right
  obtain ⟨cutY,_,rfl⟩ := List.mem_map.mp memY
  have values := congrArg (fun i : NativeShadowForest.Edge q => i.val) same
  have key : cut.edge.1=cutY.edge.1 := Fin.ext values
  exact congrArg (fun i => ((HostReferencePairs.reduce (out).reference.edges).get i).weight) key

theorem row_positive (limit : Nat) (w : Item q) (found : w∈rows q limit) : 0<w.lower ∧ w.lower≤w.price := by
  rcases row_origin q limit w found with ⟨x,p,stored,pos,_,lower,price⟩ | ⟨c,mem,rfl⟩
  · rw [lower,price]
    exact ⟨pos,(NativeGateCoordinates.packet_bound q limit x stored).1⟩
  · exact ⟨cut_positive q mem,le_rfl⟩

theorem row_spread (limit : Nat) {a b : Item q} (left : a∈rows q limit) (right : b∈rows q limit)
    (same : a.name=b.name) : a.price≤factor q*b.lower := by
  have values := congrArg Fin.val same
  rcases row_origin q limit a left with ⟨x,p,stored,pos,name,lower,price⟩ | ⟨c,mem,rfl⟩
  · rcases row_origin q limit b right with ⟨y,r,saved,posY,nameY,lowerY,priceY⟩ | ⟨d,memY,rfl⟩
    · rw [name,nameY] at values
      rw [price,lowerY]
      exact packet_spread q limit stored saved values
    · have bound := (NativeGateNames.packet_origin q limit x stored).2.1
      change a.name.val=names q+d.dart.1.val at values
      rw [name] at values
      omega
  · rcases row_origin q limit b right with ⟨y,r,saved,posY,nameY,lowerY,priceY⟩ | ⟨d,memY,rfl⟩
    · have bound := (NativeGateNames.packet_origin q limit y saved).2.1
      change names q+c.dart.1.val=b.name.val at values
      rw [nameY] at values
      omega
    · have keys : c.dart.1=d.dart.1 := by
        apply Fin.ext
        change names q+c.dart.1.val=names q+d.dart.1.val at values
        omega
      change c.price≤factor q*d.price
      rw [cut_coherent q mem memY keys]
      exact le_mul_of_one_le_left zero_le (factor_one q)

theorem catalog_span (limit : Nat) (i : Fin (names q+edgeSlots q)) (f : NativeGatePriceIndex.Family ℝ≥0)
    (found : (catalog q limit).get i=some f) : 0<f.low ∧ f.low≤f.high ∧ f.high≤factor q*f.low := by
  obtain ⟨⟨a,memA,idA,low⟩,b,memB,idB,high⟩ := NativeGateRangeAssembly.catalog_attained _ i f found
  have positive := row_positive q limit a memA
  obtain ⟨range,atRange,_,above⟩ := NativeGateRangeAssembly.catalog_covers (rows q limit) a memA
  have eq : range=f := Option.some.inj ((idA ▸ atRange).symm.trans found)
  rw [eq] at above
  refine ⟨low ▸ positive.1,low ▸ positive.2.trans above,?_⟩
  rw [←high,←low]
  exact row_spread q limit memB memA (idB.trans idA.symm)

end UndirectedSSSP.NativeGateCatalog
