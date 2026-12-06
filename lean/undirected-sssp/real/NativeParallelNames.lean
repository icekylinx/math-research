import HostReferencePairs
import NativeMergePointers

/-! Dense owner-pair names for a physical request multigraph. The two
integer passes and one run minimum leave each raw request with its
representative's array position. Every representative retains an actual
request ID and the dictionary has at most the square of its pivot count
many input rows, independently of the number of physical parallels. -/
noncomputable section
namespace UndirectedSSSP.NativeParallelNames
open scoped NNReal
open OriginalSSSP (Edges)
open BodyRootVolume (Run)
open HostReferencePairs (runs pairKey ordered representative)
variable {n m : Nat} (es : Edges n m)

abbrev Slot := Fin (runs es).length
private def table : Vector (Run (Fin m)) (runs es).length := ⟨(runs es).toArray,by simp⟩
private theorem at_run (i : Slot es) : (table es).get i=(runs es).get i := by simp [table,Vector.get]

def best := (table es).map (representative es)
def edges := (best es).map es.get

private def registrations :=
  let groups := table es
  (List.finRange (runs es).length).flatMap (fun i => ((groups.get i).members).map (fun row => (row,i)))

def inverse := NativeMergePointers.scatter (registrations es)

theorem best_at (i : Slot es) : (best es).get i=representative es ((runs es).get i) :=
  (Vector.getElem_map _ i.isLt).trans (congrArg (representative es) (at_run es i))

theorem row (i : Slot es) : (edges es).get i=es.get ((best es).get i) := Vector.getElem_map _ i.isLt

private theorem registered (r : Fin m) (i : Slot es) : (r,i)∈registrations es ↔ r∈((runs es).get i).members := by
  unfold registrations
  simp only [List.mem_flatMap,List.mem_map,List.mem_finRange,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨g,t,hit,rfl,rfl⟩; simpa only [at_run] using hit
  · intro h; exact ⟨i,r,by simpa only [at_run] using h,rfl,rfl⟩

private theorem belongs (r : Fin m) : ∃ i : Slot es,r∈((runs es).get i).members := by
  have inside := (HostReferencePairs.ordered_perm es).mem_iff.mpr (List.mem_finRange r)
  rw [←BodyRootVolume.runs_flatten (pairKey es) (ordered es)] at inside
  obtain ⟨g,group,has⟩ := List.mem_flatMap.mp inside
  obtain ⟨i,ok,same⟩ := List.mem_iff_getElem.mp group
  refine ⟨⟨i,ok⟩,?_⟩
  change r∈((BodyRootVolume.runs (pairKey es) (ordered es))[i]).members
  rw [same]; exact has

private theorem unique (r : Fin m) {a b : Slot es} (l : r∈((runs es).get a).members) (h : r∈((runs es).get b).members) : a=b := by
  let key := fun i : Slot es => pairKey es ((runs es).get i).first
  have k : key a=key b := (BodyRootVolume.run_homogeneous (pairKey es) _ (List.get_mem _ a) r l).symm.trans
    (BodyRootVolume.run_homogeneous (pairKey es) _ (List.get_mem _ b) r h)
  have ordered := BodyRootVolume.run_separation (pairKey es) (ordered es) (HostReferencePairs.ordered_pairs es)
  rcases lt_trichotomy a b with l|same|h
  · exact ((ordered.rel_get_of_lt l).ne k).elim
  · exact same
  · exact ((ordered.rel_get_of_lt h).ne k.symm).elim

theorem address (r : Fin m) :
    ∃ i : Slot es,(inverse es).get r=some i ∧ pairKey es ((best es).get i)=pairKey es r ∧ ((edges es).get i).weight≤(es.get r).weight := by
  obtain ⟨i,inside⟩ := belongs es r
  have installed := NativeMergePointers.scatter_read (registrations es) r i ((registered es r i).mpr inside)
    (fun j h => unique es r ((registered es r j).mp h) inside)
  apply Exists.intro i
  refine ⟨installed,?_,?_⟩
  · rw [best_at]
    have same := BodyRootVolume.run_homogeneous (pairKey es) _ (List.get_mem _ i)
    exact (same _ (HostReferencePairs.representative_minimum es _).1).trans (same r inside).symm
  · rw [row,best_at]; exact (HostReferencePairs.representative_minimum es _).2 r inside

def names : Fin m → Slot es :=
  let slots := inverse es
  fun r => (slots.get r).get (by obtain ⟨i,h,_⟩ := address es r; simp [slots,h])

theorem named (r : Fin m) : pairKey es ((best es).get (names es r))=pairKey es r ∧
    ((edges es).get (names es r)).weight≤(es.get r).weight := by
  obtain ⟨i,read,eq,low⟩ := address es r
  have atI : names es r=i := Option.get_of_mem _ read
  rw [atI]; exact ⟨eq,low⟩

theorem size : (runs es).length≤n*n := by
  let ls := (HostReferencePairs.representatives es).map (pairKey es)
  have unique : ls.Nodup := HostReferencePairs.distinct_pairs es
  let plain := ls.map ofLex
  have uniquePlain : plain.Nodup := unique.map ofLex.injective
  have h := List.Nodup.length_le_card uniquePlain
  simpa [plain,ls,HostReferencePairs.representatives,Fintype.card_prod] using h

end UndirectedSSSP.NativeParallelNames
