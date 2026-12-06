import NativeWideCutPorts
import NativeShadowGeometry

/-! The variable-gate provisional atoms of the actual shadow planner.
One retained weighted forest suffices. At a vertex, take the strict cut
at its own gate, including an infinite gate with no finite seed. -/

noncomputable section
namespace UndirectedSSSP.NativeVariableAtoms

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideRows (edges mesh macroRow)
open NativeWideDefining (Row Vertex)
open NativeWideBlocks (index decode position)
open NativeShadowGeometry (Price projected blocks input)
open NativeWideForest (inner entries graph)
open Bottleneck (Path)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "E" => edges q 4
local notation "M" => mesh q 4
local notation "mac" => macroRow q
local notation "bank" => NativeWideBlocks.bank E M mac
local notation "net" => graph E M mac
local notation "ordered" => NativeWideMerge.order E M mac
variable (front back : Vector Price (blocks q))
local notation "p" => input q front back
local notation "geo" => NativeShadowGeometry.geometry q front back
local notation "gate" => ShadowCompiler.price p
abbrev Step (x y : Vertex q) := ThresholdComponents.arc (ShadowCompiler.atoms p) x y
abbrev Handle := NativeWideForest.Id E M mac
def below (g : Price) (w : ℝ≥0) := decide ((w:Price)<g)

private theorem sub {g : Price} {a b : ℝ≥0} (small : a≤b) (ok : below g b=true) : below g a=true :=
  decide_eq_true ((WithTop.coe_le_coe.mpr small).trans_lt (of_decide_eq_true ok))

private theorem shape (a : Row q) : a∈inner E M mac ↔ a∈bank ∧
    NativeWideBlocks.reset mac a=false ∧ (p).position (index a.tail)=(p).position (index a.head) := by
  rw [NativeWideForest.listed]
  simp only [NativeWideBlocks.ordinary,List.mem_filter,Bool.and_true,Bool.not_eq_true',NativeShadowGeometry.input,
    NativeWideBlocks.decode_index,and_assoc]
  rfl

private theorem incident (a : Row q) (found : a∈inner E M mac) :
    ∃ i : Handle q, LocalArms.Uses net (index a.tail) i (index a.head) ∧ (net).get i =
      ⟨index a.tail,index a.head,NativeWideBlocks.price E a⟩ := by
  obtain ⟨k,mem,read⟩ := List.mem_iff_getElem.mp found
  let i : Handle q := ⟨k,mem⟩
  have same : (entries E M mac).get i=a := read
  have eval := NativeWideForest.edge E M mac i
  rw [same] at eval
  exact ⟨i,⟨_,rfl,rfl,.inl ⟨by rw [eval],by rw [eval]⟩⟩,eval⟩

private theorem erase_atom {x y : Vertex q} (edge : Step q front back x y) :
    gate x=gate y ∧ ∃ i, LocalArms.Uses net x i y ∧ (((net).get i).weight:Price)<gate x := by
  obtain ⟨r,stored,same,ends⟩ := (ShadowCompiler.atom_iff p).mp edge
  obtain ⟨a,listed,rfl⟩ := List.mem_map.mp stored
  have cert := ShadowCompiler.atom_price p geo (List.mem_map.mpr ⟨a,listed,rfl⟩) same
  have yes := (shape q front back a).2 ⟨listed,same.1,same.2.1⟩
  obtain ⟨i,inc,val⟩ := incident q a yes
  change gate (index a.tail)=gate (index a.head) at cert
  have affordable : (NativeWideBlocks.price E a:Price)<gate (index a.tail) := by
    have fee := same.2.2
    change (NativeWideBlocks.price E a:Price)<max (gate (index a.tail)) (gate (index a.head)) at fee
    rwa [←cert,max_self] at fee
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨cert,i,inc,by rw [val]; exact affordable⟩
  · obtain ⟨t,hit,w,sides⟩ := inc
    exact ⟨cert.symm,i,⟨t,hit,w,sides.symm⟩,by rw [val]; exact cert ▸ affordable⟩

set_option maxHeartbeats 1600000 in
theorem restore {x y : Vertex q} {i : Handle q} (inc : LocalArms.Uses net x i y)
    (cheap : (((net).get i).weight:Price)<gate x) :
    Step q front back x y ∧ gate x=gate y := by
  let a := (entries E M mac).get i
  have listed : a∈inner E M mac := List.get_mem _ i
  obtain ⟨real,normal,block⟩ := (shape q front back a).1 listed
  have recd : projected q a ∈ (p).rows := List.mem_map.mpr ⟨a,real,rfl⟩
  have read := NativeWideForest.edge E M mac i
  obtain ⟨e,loc,_,ends⟩ := inc
  change some ((net).get i)=some e at loc
  obtain rfl := Option.some.inj loc
  rw [read] at ends cheap
  have bond {x y : Vertex q} (ends : ((index a.tail=x ∧ index a.head=y) ∨ (index a.tail=y ∧ index a.head=x)))
      (tiny : (NativeWideBlocks.price E a:Price)<max (gate (index a.tail)) (gate (index a.head))) :
      Step q front back x y ∧ gate x=gate y := by
    have defn : ShadowCompiler.sameRow p (projected q a) := ⟨normal,block,tiny⟩
    refine ⟨(ShadowCompiler.atom_iff p).2 ⟨projected q a,recd,defn,ends⟩,?_⟩
    have equal := ShadowCompiler.atom_price p geo recd defn
    change gate (index a.tail)=gate (index a.head) at equal
    exact ends.elim (fun ⟨l,r⟩ => l ▸ r ▸ equal) (fun ⟨l,r⟩ => r ▸ l ▸ equal.symm)
  change (index a.tail=x ∧ index a.head=y) ∨ (index a.tail=y ∧ index a.head=x) at ends
  change (NativeWideBlocks.price E a:Price)<gate x at cheap
  exact bond ends (ends.elim (fun ⟨l,_⟩ => (l ▸ cheap : (NativeWideBlocks.price E a:Price)<gate (index a.tail)).trans_le (le_max_left _ _))
    (fun ⟨_,r⟩ => (r ▸ cheap : (NativeWideBlocks.price E a:Price)<gate (index a.head)).trans_le (le_max_right _ _)))

theorem fixed (x y : Vertex q) :
    Path (Step q front back) x y ↔
    Path (HandledSpanningForest.Step net (fun w => (w:Price)<gate x)) x y := by
  rw [HandledSpanningForest.threshold _ _ (fun le low => (WithTop.coe_le_coe.mpr le).trans_lt low)]
  constructor
  · intro route
    induction route with
    | nil => exact .nil _
    | cons first _ ih =>
      obtain ⟨equal,step⟩ := erase_atom q front back first
      exact .cons step (equal ▸ ih)
  · intro path
    have translate {g : Price} {a b : Vertex q}
        (route : Path (fun u v => ∃ i,LocalArms.Uses net u i v ∧ (((net).get i).weight:Price)<g) a b) :
        gate a=g → Path (Step q front back) a b := by
      induction route with
      | nil => exact fun _ => .nil _
      | cons first _ ih =>
        intro eq
        obtain ⟨i,inc,cost⟩ := first
        obtain ⟨one,same⟩ := restore q front back inc (eq ▸ cost)
        exact .cons one (ih (same.symm.trans eq))
    exact translate path rfl

theorem cut_exact (x y : Vertex q) :
    Path (Step q front back) x y ↔ ∃ t ∈ NativeWideMerge.cut E M mac (below (gate x)),x∈t.leaves ∧ y∈t.leaves := by
  have down : ∀ {a b}, a≤b → below (gate x) b=true → below (gate x) a=true := fun h k => sub h k
  have phases := NativeWideForest.original_classes q _ down (decode x) (decode y)
  dsimp only at phases
  simp only [NativeWideBlocks.index_decode,below,decide_eq_true_eq] at phases
  exact (fixed q front back x y).trans (phases.symm.trans (NativeWideCutPorts.classes q _ down x y).symm)

/-- Drop only those globally selected handles which meet the strict
gate at neither allowed end. Each input handle is inspected once. -/
def retained :=
  (ordered).1.filter (fun e => decide ((e.height:Price)<gate e.tail))

def state := NativeMergeHierarchy.build (retained q front back)

theorem retained_count : (retained q front back).length ≤ 32*N := by
  have k := NativeWideMerge.sort_input E M mac
  have f := List.length_filter_le (l:=(ordered).1) (fun e => decide ((e.height:Price)<gate e.tail))
  change ((ordered).1.filter _).length≤32*N
  omega

private theorem sides {i : Handle q} {x y : Vertex q} (inc : LocalArms.Uses net x i y) :
    let e := NativeWideMerge.link E M mac i
    (e.tail=x ∧ e.head=y) ∨ (e.tail=y ∧ e.head=x) := by
  obtain ⟨t,h,_,endpoints⟩ := inc
  change some ((net).get i)=some t at h
  obtain rfl := Option.some.inj h
  exact endpoints

private theorem kept_step {x y : Vertex q} {i : Handle q} (selected : i∈HandledSpanningForest.selected net)
    (inc : LocalArms.Uses net x i y) (cheap : (((net).get i).weight:Price)<gate x) :
    NativeMergeHierarchy.Arc (retained q front back) (fun _ => True) x y ∧ gate x=gate y := by
  let e := NativeWideMerge.link E M mac i
  have eq := (restore q front back inc cheap).2
  have sides := sides q inc
  have ok : (e.height:Price)<gate e.tail := by
    rcases sides with ⟨l,r⟩ | ⟨l,r⟩
    · rwa [l]
    · rw [l,←eq]; exact cheap
  have stored : e∈(ordered).1 := (NativeWideMerge.sort_perm E M mac).mem_iff.mpr (List.mem_map.mpr ⟨i,selected,rfl⟩)
  refine ⟨⟨e,List.mem_filter.mpr ⟨stored,decide_eq_true ok⟩,trivial,?_⟩,eq⟩
  exact sides.elim (fun ⟨l,r⟩ => .inl ⟨l.symm,r.symm⟩) (fun ⟨l,r⟩ => .inr ⟨r.symm,l.symm⟩)

private theorem undo {x y : Vertex q} (one : NativeMergeHierarchy.Arc (retained q front back) (fun _ => True) x y) :
    Step q front back x y := by
  obtain ⟨e,mem,_,ways⟩ := one
  obtain ⟨stored,cheap⟩ := List.mem_filter.mp mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ((NativeWideMerge.sort_perm E M mac).mem_iff.mp stored)
  let e := NativeWideMerge.link E M mac i
  have tiny : (((net).get i).weight:Price)<gate e.tail := of_decide_eq_true cheap
  have inc : LocalArms.Uses net e.tail i e.head := ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  have yes := (restore q front back inc tiny).1
  rcases ways with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact yes
  · exact yes.symm

/-- This single union pass materializes all variable-gate atoms together.
There is no repeated SCC or forest computation for each different gate. -/
theorem materialized (x y : Vertex q) :
    Path (Step q front back) x y ↔ ∃ r t,(state q front back).trees.get r=some t ∧ x∈t.leaves ∧ y∈t.leaves := by
  have sorted := (NativeWideMerge.ordered E M mac).filter (fun e => decide ((e.height:Price)<gate e.tail))
  have exactCut := NativeMergeHierarchy.build_exact (retained q front back) sorted
    (fun _ => True) (fun _ _ => trivial) x y
  constructor
  · intro path
    have trace := (fixed q front back x y).mp path
    have push {g : Price} {u v : Vertex q}
        (walk : Path (HandledSpanningForest.Step net (fun w => (w:Price)<g)) u v) (start : gate u=g) :
        Path (NativeMergeHierarchy.Arc (retained q front back) (fun _ => True)) u v := by
      induction walk with
      | nil => exact .nil _
      | cons edge _ ih =>
        obtain ⟨i,sel,inc,price⟩ := edge
        obtain ⟨one,equal⟩ := kept_step q front back sel inc (start ▸ price)
        exact .cons one (ih (equal.symm.trans start))
    obtain ⟨r,t,read,cut⟩ := exactCut.mpr (push trace rfl)
    exact ⟨r,t,read,t.cut_inside _ cut⟩
  · rintro ⟨r,t,read,atX,atY⟩
    exact (exactCut.mp ⟨r,t,read,t.cut_whole _ (fun _ _ => trivial) atX atY⟩).mono (fun edge => undo q front back edge)

end UndirectedSSSP.NativeVariableAtoms
