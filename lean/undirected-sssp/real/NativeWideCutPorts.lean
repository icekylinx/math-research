import NativeWideDefining
import NativeWideMerge

/-! Transfer the actual numbered MSF arcs into the private-center construction
for every ordinary threshold atom. Local stubs inherit their exact planning
prices, including price-zero turns. Each forward row with both endpoints
in this atom obtains a certified short permission or a cap reset. -/

noncomputable section
namespace UndirectedSSSP.NativeWideCutPorts

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters)
open NativeWideRows (Id edges mesh macroRow)
open NativeWideBlocks (index decode position)
open NativeWideDefining (Row Vertex role)
open NativeRoles (Address)
open NativeDemandWords (Request)
open NativeMergeHierarchy (Tree Link)
open NativeLocalCenters (Occurrence)
open NativeAtomPorts (Atom)
open OriginalOutput (OriginalWalk)
open NativeSelectedPaths (graph)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "E" => edges q 4
local notation "M" => mesh q 4
local notation "mac" => macroRow q
local notation "bank" => NativeWideBlocks.bank E M mac
abbrev Handle := NativeWideForest.Id E M mac
abbrev Node := Tree (4*(8*N)) (Handle q) ℝ≥0
variable (admit : ℝ≥0 → Bool)
local notation "keep" => (fun a => admit (NativeWideBlocks.price E a))
local notation "layer" => NativeWideMerge.cut E M mac admit

set_option maxHeartbeats 1600000 in
private theorem physical (t : Node q) (mem : t∈layer) (e : Link (4*(8*N)) (Handle q) ℝ≥0) (inside : e∈t.links) :
    ∃ w, OriginalWalk (graph q.numerical) ((NativeRoles.table G).get (role q e.tail).site).host
      ((NativeRoles.table G).get (role q e.head).site).host w ∧ w≤1*e.height := by
  obtain ⟨i,_,rfl⟩ := (NativeWideMerge.retained E M mac admit mem).2.2 e inside
  let a : Row q := (NativeWideForest.entries E M mac).get i
  have listed : a∈NativeWideForest.inner E M mac := List.get_mem _ i
  have ordinary := ((NativeWideForest.listed E M mac a).mp listed).1
  have stored : a∈bank := (List.mem_filter.mp ordinary).1
  obtain ⟨w,route,cost⟩ := NativeWideDefining.paid q a stored
  unfold NativeWideMerge.link
  rw [NativeWideForest.edge]
  refine ⟨w,route,?_⟩
  rw [one_mul]
  exact_mod_cast (le_add_of_nonneg_right (abs_nonneg _)).trans cost

def roster (t : Node q) (mem : t∈layer) (scratch : Vector Nat (4*(8*N))) :=
  NativeDefiningAtoms.roster t (NativeWideMerge.retained E M mac admit mem).2.1 scratch

def atom (t : Node q) (mem : t∈layer) (scratch : Vector Nat (4*(8*N))) :
    Atom G (role q ∘ (roster q admit t mem scratch).names.get) 1 (P).guard :=
  let valid := NativeWideMerge.retained E M mac admit mem
  let anchor := (roster q admit t mem scratch).first
  NativeDefiningAtoms.compile t valid.1 valid.2.1 scratch (·.height) (physical q admit t mem)
    ((NativeWideDefining.batches q keep).get (position E M mac keep (decode anchor)))

theorem classes (down : ∀ {a b},a≤b → admit b=true → admit a=true) (u v : Vertex q) :
    (∃ t∈layer,u∈t.leaves ∧ v∈t.leaves) ↔
      position E M mac keep (decode u) = position E M mac keep (decode v) := by
  have names : LocalPlacement.NamesNear E M mac := NativeWideRows.mesh_names q 4
  have exactCut := NativeWideMerge.exact_cut E M mac names
    (show 1<(M).factor by
      change 1<(2:ℝ)^NativeWideRows.exponent N
      exact one_lt_pow₀ (by norm_num) (by unfold NativeWideRows.exponent; omega))
    admit down (decode u) (decode v)
  simpa only [NativeWideBlocks.index_decode] using exactCut

theorem covered (down : ∀ {a b},a≤b → admit b=true → admit a=true) (t : Node q) (mem : t∈layer)
    (scratch : Vector Nat (4*(8*N))) {a : Row q} (registered : a∈bank) {o : Occurrence G (role q) (P).guard}
    (selected : NativeWideDefining.occurrence q a=some o) (inside : o.fromPort∈t.leaves ∧ o.toPort∈t.leaves) :
    let names := roster q admit t mem scratch
    ∃ f∈(atom q admit t mem scratch).rows,
      f.demand=o.demand ∧ names.names.get f.fromPort=o.fromPort ∧ names.names.get f.toPort=o.toPort := by
  let valid := NativeWideMerge.retained E M mac admit mem
  let names := roster q admit t mem scratch
  have insideFirst := NativeDefiningAtoms.first_mem t valid.2.1 scratch
  have same := (classes q admit down o.fromPort names.first).1 ⟨t,mem,inside.1,insideFirst⟩
  have key : (NativeSCCAtoms.positions E M mac keep).get o.fromPort=position E M mac keep (decode names.first) := by
    have atSource := NativeSCCAtoms.positions_read E M mac keep (decode o.fromPort)
    rw [NativeWideBlocks.index_decode] at atSource
    exact atSource.trans same
  apply NativeDefiningAtoms.covered t valid.1 valid.2.1 scratch (·.height) (physical q admit t mem) _ _ inside
  unfold NativeWideDefining.batches
  rw [BusinessIndex.bucketed_at,List.mem_filter]
  exact ⟨List.mem_filterMap.mpr ⟨a,registered,selected⟩,decide_eq_true (congrArg some key)⟩

theorem permits_or_reset (down : ∀ {a b},a≤b → admit b=true → admit a=true) (t : Node q) (mem : t∈layer)
    (scratch : Vector Nat (4*(8*N))) (ε cap : ℝ≥0) (x y : LocalCopies.Copy (8*N)) (i : Id q) (d : Request q.numerical)
    (registered : (⟨x,some i,y⟩ : Row q)∈bank) (id : (NativeWideRows.entries q).get i=d)
    (left : x.site=d.tail.index) (right : y.site=d.head.index) (inside : index x∈t.leaves ∧ index y∈t.leaves) :
    let sub := atom q admit t mem scratch
    let names := roster q admit t mem scratch
    OrderedCuts.permits (d.fee ε (P).guard (NativeRoles.table G)) (sub.address (by norm_num) ε cap (names.index (index x)))
      (sub.address (by norm_num) ε cap (names.index (index y))) ∨
      (cap:ℝ) ≤ d.fee ε (P).guard (NativeRoles.table G) := by
  let sub := atom q admit t mem scratch
  let names := roster q admit t mem scratch
  obtain ⟨o,slot,xp,yp,semantic⟩ := NativeWideDefining.numbered q x y i id left right
  obtain ⟨f,row,op,src,dst⟩ := covered q admit down t mem scratch registered slot ⟨xp ▸ inside.1,yp ▸ inside.2⟩
  have a : names.index (index x)=f.fromPort := by
    rw [←xp,←src]; exact names.index_name _
  have b : names.index (index y)=f.toPort := by
    rw [←yp,←dst]; exact names.index_name _
  have result := sub.classify (by norm_num) ε cap (by norm_num [parameters]) f row
  dsimp only
  rw [show d=f.demand from (op.trans semantic).symm,a,b]
  exact result

end UndirectedSSSP.NativeWideCutPorts
