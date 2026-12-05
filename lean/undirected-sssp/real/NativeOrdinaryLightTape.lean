import NativeOrdinaryLightSuffix
import NativeBranchLightGraph
import NativeSubatomBusinessRows
import LocalWords

/-! Encode an original light suffix with the exact numbered rows of the
packet compiler, preserving incidence and the whole fare. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryLightTape
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchDispatch (Atom atom flags)
open OriginalSSSP (Edges)
open LocalArms (Uses)
variable {n m h : Nat}

inductive Tape (es : Edges n m) : Fin n → Fin n → ℝ≥0 → Prop
  | nil (x) : Tape es x x 0
  | snoc {x u v w} (before : Tape es x u w) (id : Fin m) (row : Uses es u id v) :
    Tape es x v (w+(es.get id).weight)

private theorem slice_same (f g : Nat → Fin m) (N : Nat) (same : ∀t<N,f t=g t) :
    LocalWords.slice f 0 N=LocalWords.slice g 0 N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [LocalWords.slice,zero_add,ih (fun t lt => same t (Nat.lt.step lt)),same N (Nat.lt_succ_self N)]

theorem numbered {es : Edges n m} (base : Fin m) {x y q} (path : Tape es x y q) :
    ∃(N : Nat) (v : Nat→Fin n) (id : Nat→Fin m),v 0=x ∧ v N=y ∧
      (∀t<N,Uses es (v t) (id t) (v (t+1))) ∧
      NativeSubatomBusinessRows.weight es (LocalWords.slice id 0 N)=q := by
  induction path with
  | nil x => exact ⟨0,fun _ => x,fun _ => base,rfl,rfl,by intro t lt;omega,rfl⟩
  | @snoc x u y p before edge row ih =>
    obtain ⟨N,v,id,first,last,used,total⟩ := ih
    let vs (t : Nat) := if t≤N then v t else y
    let ids (t : Nat) := if t<N then id t else edge
    refine ⟨N+1,vs,ids,by simpa [vs] using first,by simp [vs],?_,?_⟩
    · intro t ht
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt|rfl
      · simpa only [vs,ids,if_pos lt,if_pos (Nat.le_of_lt lt),if_pos (Nat.succ_le_of_lt lt)] using used t lt
      · simpa [vs,ids,last] using row
    · have prefix_ := slice_same ids id N (fun t lt => if_pos lt)
      simp only [LocalWords.slice,zero_add,prefix_,ids,lt_irrefl,if_false,NativeSubatomBusinessRows.weight,
        List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      exact congrArg (·+(es.get edge).weight) total

theorem empty {es : Edges n m} (zero : m=0) {x y q} (p : Tape es x y q) : x=y ∧ q=0 := by
  cases p with
  | nil => exact ⟨rfl,rfl⟩
  | snoc _ i _ => have impossible := i.isLt;omega

variable (P : Input n m h)
local notation "idx" => NativeBranchAtomPrograms.index P
local notation "old" => NativeInducedParts.row P.edges (flags P)
local notation "graph" => NativeBranchLightGraph.input P

private theorem edge_at (a : Atom P) {u v : Fin n} {id : Fin m} (edge : Uses P.edges u id v)
    (kept : (flags P).get id=true) (left : atom P u=a) (right : atom P v=a) :
    ∃q,Uses (graph a) (idx a u) q (idx a v) ∧ ((graph a).get q).weight=(P.edges.get id).weight := by
  have inside := NativeInducedParts.endpoints P.edges (flags P) edge left right
  let j := NativeInducedParts.ordinal P.edges (flags P) a id inside
  have name : old a j=id := NativeInducedParts.row_ordinal P.edges (flags P) a id inside
  have inList : j∈NativeBranchLightGraph.ids P a := List.mem_filter.mpr ⟨List.mem_finRange j,name.symm ▸ kept⟩
  obtain ⟨q,read⟩ := List.mem_iff_get.mp inList
  obtain ⟨record,stored,price,ends⟩ := NativeInducedParts.down P.edges (flags P) (a:=a) (j:=j) (name ▸ edge)
  refine ⟨q,⟨record,?_,?_,ends⟩,?_⟩
  · change some ((graph a).get q)=some record
    rw [NativeBranchLightGraph.get,read];exact stored
  · rw [NativeBranchLightGraph.get,read];exact price
  · rw [NativeBranchLightGraph.get,read,NativeInducedParts.get]
    change (P.edges.get (old a j)).weight=(P.edges.get id).weight
    rw [name]

theorem compile (a : Atom P) {x y q} (p : NativeOrdinaryLightSuffix.Light P x y q) (start : atom P x=a) :
    Tape (graph a) (idx a x) (idx a y) q := by
  induction p with
  | nil => exact .nil _
  | @snoc x u v w prev id edge kept ih =>
    have left := (NativeOrdinaryLightSuffix.Light.owner P prev).symm.trans start
    have right := ((NativeBareComponents.connected P.edges (flags P) u v).mpr
      (.cons ⟨id,edge,kept⟩ (.nil _))).symm.trans left
    obtain ⟨j,row,price⟩ := edge_at P a edge kept left right
    rw [←price]
    exact .snoc (by first | exact ih start | exact ih) j row

end UndirectedSSSP.NativeOrdinaryLightTape
