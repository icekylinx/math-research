import NativeGraftLocations

/-! Read the actual per-base slot of each wide-mode witness. The strictly
increasing physical keys of one named fiber turn a free administrative
move into a nondecreasing slot, including co-located copies. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftSlots
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex Row role)
open NativeWideBlocks (index)
open NativeWideRows (edges mesh macroRow)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeGraftMoves (place)
open NativeGraftLocations (location)
open NativeMemoryGraft (Output Fees)
open NativeOldRegistration (base test)
open NativeMarkedFiberJobs (marks table)
open NativeOldFibers (fiber)
open OrderedCuts (Location PairLe original)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {b : NativeAtomBank.Bank q limit p idx ε}
  {f : Forest b} {d : Directory b f} {fees : Fees q ε} (out : Output f d fees) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => out.forest eps
local notation "F" => table (D).count (D).names (D).fallback
local notation "xs" => fiber (D).count (marks (D).names)
local notation "loc" => fun v => location out eps (place f v)

theorem entry (v : Vertex q) : (loc) v∈(xs (base (role q v))).toList := by
  apply (NativeOldFibers.fiber_exact ..).mpr
  refine ⟨_,NativeGraftLocations.bounded out eps _,_,role q v,?_,rfl,rfl⟩
  change role q v∈((D).names ((loc) v).tree ((loc) v).site).toList
  rw [NativeGraftLocations.name out eps (place f v)]
  exact List.mem_singleton_self _

def slot (v : Vertex q) : Nat := (List.mem_iff_getElem.mp (entry out eps v)).choose

theorem fits (v : Vertex q) : slot out eps v<(xs (base (role q v))).size := by
  exact (List.mem_iff_getElem.mp (entry out eps v)).choose_spec.1

theorem read (v : Vertex q) : (xs (base (role q v)))[slot out eps v]'(fits out eps v)=(loc) v :=
  (List.mem_iff_getElem.mp (entry out eps v)).choose_spec.2

theorem address (v : Vertex q) : (F).old (base (role q v)) (slot out eps v)=(loc) v := by
  let arr := xs (base (role q v))
  let j := slot out eps v
  have bound : j<arr.size := fits out eps v
  have pick : min j (arr.size-1)=j := Nat.min_eq_left (by omega)
  change (if h : 0<arr.size then arr[min (min j (arr.size-1)) (arr.size-1)]'(by omega) else _)=_
  simpa only [dite_eq_left (by omega : 0<arr.size),pick] using read out eps v

theorem pair_antisymm {a z : Nat×Nat} (az : PairLe a z) (za : PairLe z a) : a=z := by
  rcases az with h|⟨ha,hb⟩ <;> rcases za with h'|⟨ha',hb'⟩ <;> first | omega | exact Prod.ext ha (le_antisymm hb hb')

theorem zero_order {k : Nat} (forest : NativeMemoryJobs.Forest k) (x y : Location forest.trees) (valid : x.tree<forest.count)
    (paid : test 0 x y=true) : PairLe (original x) (original y) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases eq : i=j
  · subst j
    change (if h : i=i then _ else _)=true at paid
    rw [dite_eq_left rfl] at paid
    exact .inr ⟨rfl,(NativeFiberRefinement.zero_iff _ (forest.positive ⟨i,valid⟩) x y).mp ((NativeOldRegistration.localTest_exact ..).mp paid)⟩
  · change (if h : i=j then _ else decide (i<j))=true at paid
    rw [dite_eq_right eq] at paid
    exact .inl (of_decide_eq_true paid)

theorem switch (x y : LocalCopies.Copy (8*N)) (listed : (⟨x,none,y⟩ : Row q)∈LocalCopies.switches (mesh q 4)) :
    slot out eps (index x)≤slot out eps (index y) := by
  let u := index x
  let v := index y
  have same : base (role q u)=base (role q v) := by
    simp only [u,v,role,NativeWideBlocks.decode_index]
    rw [(NativeSwitchBlocks.turn (mesh q 4) listed).2.2]
  have go := zero_order D ((loc) u) ((loc) v) (NativeGraftLocations.bounded out eps _) (NativeGraftLocations.switch out eps x y listed _ _)
  have boundU := fits out eps u
  rw [same] at boundU
  have atU : (xs (base (role q v)))[slot out eps u]'(boundU)=(loc) u := by
    simpa only [same] using read out eps u
  have boundV := fits out eps v
  have atV := read out eps v
  change slot out eps u≤slot out eps v
  by_contra! back
  have earlier := (NativeOldFibers.fiber_ordered (D).count (marks (D).names) (base (role q v))).rel_getElem_of_lt
    (by simpa only [Array.length_toList] using boundV) (by simpa only [Array.length_toList] using boundU) back
  have distinct := (NativeMarkedFiberJobs.leaf_keys (D).names (D).count (base (role q v))).rel_getElem_of_lt
    (by simpa only [Array.length_toList] using boundV) (by simpa only [Array.length_toList] using boundU) back
  simp only [Array.getElem_toList,atU,atV] at earlier distinct
  exact distinct (pair_antisymm earlier go)

theorem numbered (i : NativeWideRows.Id q) (x y : LocalCopies.Copy (8*N)) (e : NativeDemandWords.Request q.numerical)
    (listed : (⟨x,some i,y⟩ : Row q)∈LocalCopies.rows (edges q 4) (mesh q 4) (macroRow q))
    (label : NativeWideWordLifts.label q i x.site y.site e) :
    (e.row F ε (P).guard T).permits (slot out eps (index x)) (slot out eps (index y)) := by
  have left : base (role q (index x))=e.tail := by
    simp only [role,NativeWideBlocks.decode_index,label.2.1,NativeRoles.Address.decode_index,NativeGraftLocations.tail_base]
  have right : base (role q (index y))=e.head := by
    simp only [role,NativeWideBlocks.decode_index,label.2.2,NativeRoles.Address.decode_index,NativeGraftLocations.head_base]
  apply (NativeOldRegistration.test_exact (NativeGraftLocations.shapes out eps) ..).mp
  rw [←left,←right,address,address]
  exact NativeGraftLocations.numbered out eps i x y e listed label _ _

end UndirectedSSSP.NativeGraftSlots
