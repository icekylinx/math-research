import TruncatedPrim
import SSSP.OriginalOutput
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Shared direct-address adjacency rows for input edge vectors. Each original
edge contributes both darts, even if it is a loop. Construction uses edge
identifiers and endpoints and leaves weights in the input vector. -/

namespace UndirectedSSSP.OriginalRows

open scoped BigOperators
open OriginalOutput (Edge Graph Incident)

abbrev Input (n m : Nat) (D : Type u) := Vector (Edge (Fin n) D) m
abbrev Adj (n m : Nat) := Vector (List (Fin n × Fin m)) n

variable {n m : Nat} {D : Type u}

/-- Use the original edge IDs as distinct keys for the dart table. -/
def numbered (es : Input n m D) : TruncatedPrim.Graph n m (Fin m) where
  edge i := ⟨(es.get i).left, i, (es.get i).right⟩
  unique := by intro _ _ equal; exact equal

def graph (es : Input n m D) : Graph (Fin n) D (Fin m) := fun i => some (es.get i)

def destination (es : Input n m D) (d : TruncatedPrim.Dart m) : Fin n × Fin m :=
  (TruncatedPrim.head (numbered es) d, d.1)

/-- Both incidences of each original edge, in input record order. -/
def darts (m : Nat) : List (TruncatedPrim.Dart m) :=
  (List.finRange m).flatMap fun i => [(i,false),(i,true)]

private theorem darts_mem (d : TruncatedPrim.Dart m) : d ∈ darts m := by
  obtain ⟨i,b⟩ := d
  apply List.mem_flatMap.mpr
  exact ⟨i,List.mem_finRange i,by cases b <;> simp⟩

private theorem darts_nodup (m : Nat) : (darts m).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => by simp, (List.nodup_finRange m).imp ?_⟩
  intro i j h x hx y hy e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  have ix : x.1 = i := hx.elim (congrArg Prod.fst) (congrArg Prod.fst)
  have jy : y.1 = j := hy.elim (congrArg Prod.fst) (congrArg Prod.fst)
  exact h (ix.symm.trans ((congrArg Prod.fst e).trans jy))

def oriented (es : Input n m D) : TruncatedPrim.Rows (numbered es) :=
  TruncatedPrim.rowsOn (numbered es) (darts m) darts_mem (darts_nodup m)

def build (es : Input n m D) : Adj n m :=
  let orient := oriented es
  Vector.ofFn fun x => (orient.row x).map (destination es)

theorem build_get (es : Input n m D) (x : Fin n) :
    (build es).get x = ((oriented es).row x).map (destination es) :=
  Vector.getElem_ofFn x.isLt

theorem ordered_row (es : Input n m D) (x : Fin n) :
    ((oriented es).row x) = (darts m).filter (fun d => decide (TruncatedPrim.tail (numbered es) d = x)) :=
  TruncatedPrim.rowsOn_order (numbered es) (darts m) darts_mem (darts_nodup m) x

theorem incidence (es : Input n m D) (x y : Fin n) (id : Fin m) :
    (y,id) ∈ (build es).get x ↔ Incident (graph es) id x (es.get id).weight y := by
  rw [build_get]
  let orient := oriented es
  constructor
  · rintro mem
    obtain ⟨⟨i,face⟩,hi,eq⟩ := List.mem_map.mp mem
    have dx := (orient.belongs x (i,face)).mp hi
    have dy := congrArg Prod.fst eq
    have ide : i = id := congrArg Prod.snd eq
    subst i
    refine ⟨es.get id,rfl,rfl,?_⟩
    cases face
    · exact .inl ⟨dx,dy⟩
    · exact .inr ⟨dy,dx⟩
  · rintro ⟨e,he,_,h⟩
    have equal : es.get id = e := Option.some.inj he
    subst e
    rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact List.mem_map.mpr ⟨(id,false),(orient.belongs x (id,false)).mpr hx,
        Prod.ext hy rfl⟩
    · exact List.mem_map.mpr ⟨(id,true),(orient.belongs x (id,true)).mpr hx,
        Prod.ext hy rfl⟩

/-- Every dart is stored in exactly one row. -/
theorem row_mass (es : Input n m D) : ∑ x : Fin n, ((build es).get x).length = 2*m := by
  let g := numbered es
  calc
    _ = ∑ x : Fin n, (TruncatedPrim.incidences g {x}).card := by
      apply Finset.sum_congr rfl
      intro x _
      rw [build_get,List.length_map,TruncatedPrim.one_row]
    _ = (TruncatedPrim.incidences g Finset.univ).card := by
      simp only [TruncatedPrim.incidences,Finset.mem_singleton]
      exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (TruncatedPrim.tail g)
    _ = 2*m := TruncatedPrim.all_incidences g

/-- Restrict both darts of each edge using one stored decision per original ID. -/
def select (rows : Adj n m) (keep : Vector Bool m) : Adj n m :=
  Vector.ofFn fun x => (rows.get x).filter fun dart => keep.get dart.2

theorem select_get (rows : Adj n m) (keep : Vector Bool m) (x : Fin n) :
    (select rows keep).get x = (rows.get x).filter fun dart => keep.get dart.2 :=
  Vector.getElem_ofFn x.isLt

theorem selected_incidence (es : Input n m D) (keep : Vector Bool m) (x y : Fin n)
    (id : Fin m) :
    (y,id) ∈ (select (build es) keep).get x ↔
      Incident (graph es) id x (es.get id).weight y ∧ keep.get id = true := by
  rw [select_get, List.mem_filter, incidence]

theorem selected_mass (es : Input n m D) (keep : Vector Bool m) :
    ∑ x : Fin n, ((select (build es) keep).get x).length ≤ 2*m := by
  rw [← row_mass es]
  apply Finset.sum_le_sum
  intro x _
  rw [select_get]
  exact List.length_filter_le _ _

end UndirectedSSSP.OriginalRows
