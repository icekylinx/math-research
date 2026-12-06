import NativeSourceDispatch

/-! Batch all local DFS roots in the one true physical preorder.
A single list of labeled parent/child ordinals is bucketed by the
chosen entrance point, streamed in physical order, then bucketed by
parent. Each finite parent reads its own resulting list. -/

namespace UndirectedSSSP.NativeRootDispatch
open scoped BigOperators
variable {c n : Nat} (size : Fin c→Nat)
abbrev Label := (p : Fin c) × Fin (size p)
def labels := (List.finRange c).flatMap (fun p => (List.finRange (size p)).map (Sigma.mk p))

def localize (p : Fin c) (a : Label size) : Option (Fin (size p)) :=
  if h : a.1=p then some (h ▸ a.2) else none

theorem localized (p : Fin c) : (labels size).filterMap (localize size p)=List.finRange (size p) := by
  unfold labels
  rw [List.filterMap_flatMap]
  have one (u : Fin c) : ((List.finRange (size u)).map (Sigma.mk u)).filterMap (localize size p)=
      if u=p then List.finRange (size p) else [] := by
    by_cases eq : u=p
    · subst u
      simp [localize,Function.comp_def]
    · simp [localize,eq,Function.comp_def]
  simp_rw [one]
  have pick (ls : List (Fin c)) (distinct : ls.Nodup) :
      (ls.flatMap (fun u => if u=p then List.finRange (size p) else []))=
        if p∈ls then List.finRange (size p) else [] := by
    induction ls with
    | nil => simp
    | cons u us ih =>
      by_cases eq : u=p
      · subst u
        simp [ih (List.nodup_cons.mp distinct).2,(List.nodup_cons.mp distinct).1]
      · simp [eq,Ne.symm eq,ih (List.nodup_cons.mp distinct).2]
  simpa using pick (List.finRange c) (List.nodup_finRange c)

variable (first : Label size→Fin n)
def collect := BusinessIndex.bucketed (fun a => some (first a)) (labels size)

def distribute (order : List (Fin n)) :=
  let byPoint := collect size first
  BusinessIndex.bucketed (fun a : Label size => some a.fst) (order.flatMap byPoint.get)

def read (table : Vector (List (Label size)) c) (p : Fin c) := (table.get p).filterMap (localize size p)

theorem at_point (p : Fin c) (x : Fin n) : ((collect size first).get x).filterMap (localize size p)=
    (List.finRange (size p)).filter (fun i => decide (first ⟨p,i⟩=x)) := by
  rw [collect,BusinessIndex.bucketed_at,←localized size p,List.filterMap_filter,List.filter_filterMap]
  apply List.filterMap_congr
  intro row _
  rcases row with ⟨u,i⟩
  by_cases same : u=p
  · subst u
    by_cases match_ : first ⟨p,i⟩=x <;> simp [localize,match_,Option.filter]
  · simp [localize,same]

theorem read_at (order : List (Fin n)) (p : Fin c) :
    read size (distribute size first order) p=
      order.flatMap (fun x => (List.finRange (size p)).filter (fun i => decide (first ⟨p,i⟩=x))) := by
  rw [read,distribute,BusinessIndex.bucketed_at,List.filterMap_filter]
  have proj (a : Label size) : (if decide (some a.1=some p) then localize size p a else none)=localize size p a := by
    by_cases h : a.1=p <;> simp [localize,h]
  simp only [proj,List.filterMap_flatMap,at_point]

theorem count : (labels size).length=∑p,size p := by
  simp only [labels,List.length_flatMap,List.length_map,List.length_finRange]
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem volume (order : List (Fin n)) (complete : order.Perm (List.finRange n)) :
    (∑p,((distribute size first order).get p).length)=∑p,size p := by
  have output := NativeBucketQueries.bucket_volume (fun a : Label size => a.1) (order.flatMap (collect size first).get)
  change (∑p,((distribute size first order).get p).length)=(order.flatMap (collect size first).get).length at output
  rw [output,List.length_flatMap,(complete.map (fun x => ((collect size first).get x).length)).sum_eq,
    ←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  exact (NativeBucketQueries.bucket_volume first (labels size)).trans (count size)

end UndirectedSSSP.NativeRootDispatch
