import NativeCertificateCopyRoster
import NativeOldFibers
import NativeCappedForest

/-! Order all old leaves once by a shared physical certificate stream,
then distribute them to their own roots. Inert leaves remain in the
per-root permutation. Dense source buckets are initialized only once
for the whole forest, independently of its number of execution roots. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeSharedLeafOrder
open NativeCappedForest (ClockTree)
open NativeOldFibers (leaves)
open MarkTree (Site)
open NativeCertificateCopies (roster)
variable {roots sources : Nat} (trees : Nat→ClockTree)

abbrev Address := (i : Fin roots) × Site (trees i.val)

def inventory : List (Address (roots:=roots) trees) :=
  (List.finRange roots).flatMap fun i => (leaves (trees i.val)).map (Sigma.mk i)

def atRoot (i : Fin roots) (a : Address (roots:=roots) trees) : Option (Site (trees i.val)) :=
  if same : a.1=i then some (same ▸ a.2) else none

private theorem single {A B : Type*} [DecidableEq A] (f : A→List B) (i : A) (xs : List A)
    (unique : xs.Nodup) (present : i∈xs) (away : ∀j,j≠i → f j=[]) : xs.flatMap f=f i := by
  induction xs with
  | nil => contradiction
  | cons j rest ih =>
    rw [List.flatMap_cons]
    by_cases same : j=i
    · subst j
      have absent := (List.nodup_cons.mp unique).1
      have empty : rest.flatMap f=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a belongs
        obtain ⟨j,held,got⟩ := List.mem_flatMap.mp belongs
        rw [away j (fun same => absent (same ▸ held))] at got
        exact List.not_mem_nil got
      rw [empty,List.append_nil]
    · rw [away j same,List.nil_append]
      exact ih (List.nodup_cons.mp unique).2 ((List.mem_cons.mp present).resolve_left (Ne.symm same))

theorem inventory_at (i : Fin roots) :
    (inventory trees).filterMap (atRoot trees i)=leaves (trees i.val) := by
  unfold inventory
  rw [List.filterMap_flatMap]
  let f := fun j : Fin roots => ((leaves (trees j.val)).map (Sigma.mk j)).filterMap (atRoot trees i)
  have here : f i=leaves (trees i.val) := by simp [f,atRoot,Function.comp_def]
  have away (j : Fin roots) (different : j≠i) : f j=[] := by simp [f,atRoot,different,Function.comp_def]
  exact (single f i _ (List.nodup_finRange roots) (List.mem_finRange i) away).trans here

private theorem unfilter (i : Fin roots) (xs : List (Address trees)) :
    (xs.filter (fun a => decide (a.1=i))).filterMap (atRoot trees i)=xs.filterMap (atRoot trees i) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    by_cases same : a.1=i
    · simp [same,atRoot,ih]
    · simp [same,atRoot,ih]

variable (key : Address (roots:=roots) trees→Fin sources) (order : List (Fin sources))

def sorted := roster key (inventory trees) order

def table := BusinessIndex.bucketed (fun a : Address trees => some a.1) (sorted trees key order)

def localOrder (i : Fin roots) := ((table trees key order).get i).filterMap (atRoot trees i)

theorem selected (i : Fin roots) :
    localOrder trees key order i=(sorted trees key order).filterMap (atRoot trees i) := by
  unfold localOrder table
  rw [BusinessIndex.bucketed_at]
  simp only [Option.some.injEq]
  exact unfilter trees i _

theorem partition (complete : order.Perm (List.finRange sources)) (i : Fin roots) :
    (localOrder trees key order i).Perm (leaves (trees i.val)) := by
  rw [selected]
  have all := NativeCertificateCopyRoster.perm key (inventory trees) order
    (complete.nodup_iff.mpr (List.nodup_finRange _)) (fun _ _ => complete.mem_iff.mpr (List.mem_finRange _))
  exact (all.filterMap (atRoot trees i)).trans (List.Perm.of_eq (inventory_at trees i))

structure Output where
  rows : Vector (List (Address (roots:=roots) trees)) roots
  reads : Nat
  writes : Nat

def run : Output (roots:=roots) trees :=
  let sorted := NativeCertificateCopyRoster.run key (inventory trees) order
  let rows := BusinessIndex.bucketed (fun a : Address trees => some a.1) sorted.values
  ⟨rows,sorted.reads+sorted.values.length,sorted.writes+roots+sorted.values.length⟩

theorem rows : (run trees key order).rows=table trees key order := by
  simp only [run,NativeCertificateCopyRoster.values,table,sorted]

theorem work (complete : order.Perm (List.finRange sources)) :
    (run trees key order).reads=sources+(inventory (roots:=roots) trees).length ∧
      (run trees key order).writes=sources+roots+3*(inventory (roots:=roots) trees).length := by
  have counts := NativeCertificateCopyRoster.work key (inventory trees) order
    (complete.nodup_iff.mpr (List.nodup_finRange _)) (fun _ _ => complete.mem_iff.mpr (List.mem_finRange _))
  have count : (NativeCertificateCopyRoster.run key (inventory trees) order).values.length=(inventory (roots:=roots) trees).length := by
    rw [NativeCertificateCopyRoster.values]
    exact (NativeCertificateCopyRoster.perm key (inventory trees) order
      (complete.nodup_iff.mpr (List.nodup_finRange _)) (fun _ _ => complete.mem_iff.mpr (List.mem_finRange _))).length_eq
  have extent := complete.length_eq.trans List.length_finRange
  simp only [run]
  rw [counts.1,counts.2,count,extent]
  constructor <;> omega

end UndirectedSSSP.NativeSharedLeafOrder
