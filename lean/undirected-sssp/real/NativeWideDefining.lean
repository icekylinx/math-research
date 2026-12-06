import NativeSCCAtoms
import NativeDefiningAtoms
import ExecutionBridge
import BusinessIndex

/-! The ordinary components of the actual wide mesh now supply their
own defining links, inherited route prices, directed demand occurrences
and private centers. Forward semantic occurrences are bucketed once by
the physical SCC of their source, retaining repeated IDs. -/

noncomputable section

namespace UndirectedSSSP.NativeWideDefining

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters)
open NativeWideRows (Id edges entries mesh macroRow outerPrice)
open NativeWideBlocks (index decode position)
open NativeRoles (Address)
open NativeDemandWords (Request)
open LocalCopies (Copy Arc)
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
local notation "bank" => NativeWideBlocks.bank E M (macroRow q)
abbrev Row := Arc (8*N) (NativeWideRows.demands q).length
abbrev Vertex := Fin (4*(8*N))

def role (i : Vertex q) : Address N := Address.decode q.source (decode i).site.val

private theorem generated (i : Id q) : ((entries q).get i).Generated (P).guard (NativeRoles.table G) :=
  (NativeBaseForest.demands_exact G (P).guard _).1 (List.get_mem (NativeWideRows.demands q) i)

private theorem edge_read (i : Id q) : (E).get i =
    ⟨((entries q).get i).tail.index,((entries q).get i).head.index,outerPrice q 4 ((entries q).get i)⟩ :=
  Vector.getElem_map _ i.isLt

theorem paid (a : Row q) (real : a∈bank) :
    NativePlanningMetric.Paid q (role q (index a.tail)) (role q (index a.head)) (NativeWideBlocks.price E a) := by
  have inc := ExecutionBridge.actual_arc real
  obtain ⟨x,id,y⟩ := a
  simp only [role,NativeWideBlocks.decode_index]
  cases id with
  | none =>
    have same := (ExecutionBridge.turn_incidence inc).2
    change x.site=y.site at same
    rw [same]
    exact ⟨0,.nil,by simp [NativeWideBlocks.price]⟩
  | some i =>
    have edge := ExecutionBridge.numbered_incidence_iff.1 inc
    obtain ⟨t,found,_,ends⟩ := edge
    change some ((E).get i)=some t at found
    obtain rfl := Option.some.inj found
    rw [edge_read] at ends
    change NativePlanningMetric.Paid q (Address.decode q.source x.site.val)
      (Address.decode q.source y.site.val) ((E).get i).weight
    rw [edge_read]
    have cost := NativePlanningMetric.generated q ((entries q).get i) (generated q i)
    rcases ends with ⟨left,right⟩ | ⟨left,right⟩
    · change ((entries q).get i).tail.index=x.site at left
      change ((entries q).get i).head.index=y.site at right
      simpa only [←left,←right,Address.decode_index] using cost
    · change ((entries q).get i).tail.index=y.site at left
      change ((entries q).get i).head.index=x.site at right
      simpa only [←left,←right,Address.decode_index] using NativePlanningMetric.reverse q cost

def occurrence (a : Row q) : Option (Occurrence G (role q) (P).guard) :=
  match a.id with
  | none => none
  | some i =>
      let e := (entries q).get i
      if align : role q (index a.tail)=e.tail ∧ role q (index a.head)=e.head then
        some ⟨index a.tail,index a.head,e,generated q i,align.1,align.2⟩
      else none

theorem numbered (x y : Copy (8*N)) (i : Id q) {e : Request q.numerical} (id : (entries q).get i=e)
    (left : x.site=e.tail.index) (right : y.site=e.head.index) :
    ∃ o, occurrence q ⟨x,some i,y⟩=some o ∧ o.fromPort=index x ∧ o.toPort=index y ∧ o.demand=e := by
  have start : role q (index x)=((entries q).get i).tail := by simp only [role,NativeWideBlocks.decode_index,id,left,Address.decode_index]
  have finish : role q (index y)=((entries q).get i).head := by simp only [role,NativeWideBlocks.decode_index,id,right,Address.decode_index]
  let o : Occurrence G (role q) (P).guard := ⟨index x,index y,_,generated q i,start,finish⟩
  refine ⟨o,?_,rfl,rfl,id⟩
  apply dite_eq_left (And.intro start finish)

variable (keep : Row q → Bool)
local notation "state" => NativeSCCAtoms.state E M (macroRow q) keep
local notation "order" => position E M (macroRow q) keep
local notation "retained" => NativeSCCAtoms.links E M (macroRow q) keep

def batches :=
  let owner := NativeSCCAtoms.positions E M (macroRow q) keep
  BusinessIndex.bucketed (fun o : Occurrence G (role q) (P).guard => some (owner.get o.fromPort)) ((bank).filterMap (occurrence q))

private def cost (e : Link (4*(8*N)) (Row q) Nat) := NativeWideBlocks.price E e.id

private theorem physical {r : Vertex q} {t : Tree (4*(8*N)) (Row q) Nat} (read : (state).trees.get r=some t)
    (e : Link (4*(8*N)) (Row q) Nat) (mem : e∈t.links) :
    ∃ w, OriginalWalk (graph q.numerical) ((NativeRoles.table G).get (role q e.tail).site).host
      ((NativeRoles.table G).get (role q e.head).site).host w ∧ w≤1*cost q e := by
  obtain ⟨a,member,rfl⟩ := NativeSCCAtoms.original E M (macroRow q) keep read mem
  have inside := ((NativeSCCAtoms.mem_interior E M (macroRow q) keep a).1 member).1
  have authentic : a∈bank := (List.mem_filter.mp inside).1
  obtain ⟨w,route,bill⟩ := paid q a authentic
  refine ⟨w,route,?_⟩
  rw [one_mul]
  exact_mod_cast (le_add_of_nonneg_right (abs_nonneg _)).trans bill

variable {r : Vertex q} {t : Tree (4*(8*N)) (Row q) Nat} (read : (state).trees.get r=some t)
variable (scratch : Vector Nat (4*(8*N)))

def roster (t : Tree (4*(8*N)) (Row q) Nat) (h : (state).trees.get r=some t) (workspace : Vector Nat (4*(8*N))) : NativeDefiningAtoms.Roster (4*(8*N)) :=
  NativeDefiningAtoms.roster t ((NativeMergeHierarchy.build_valid (retained)).unique r t h) workspace

def atom (t : Tree (4*(8*N)) (Row q) Nat) (read : (state).trees.get r=some t) (scratch : Vector Nat (4*(8*N))) : Atom G (role q ∘ (roster q keep t read scratch).names.get) 1 (P).guard :=
  NativeDefiningAtoms.compile t ((NativeMergeHierarchy.build_valid (retained)).joined r t read)
    ((NativeMergeHierarchy.build_valid (retained)).unique r t read) scratch (cost q) (physical q keep read)
    ((batches q keep).get (order (decode (roster q keep t read scratch).first)))

end UndirectedSSSP.NativeWideDefining
