import NativePhysicalRoot
import NativeRecordLegs
import NativeForestVolume
import NativeDefiningAtoms

/-! Collect the true endpoint links of a whole certificate forest in
one numbered graph. An added vertex has a zero edge to one actual
anchor per component, so only one linear-space rooted-tree index is
needed, including when every physical component is isolated. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCertificateGraph
open scoped NNReal
open NativeMergeHierarchy (Tree Link State Valid)
open NativeCertificateOrder (start)
open OriginalSSSP (Edges)
open TruncatedPrim (Walk)
open Bottleneck (Path)
variable {n : Nat} {I W : Type*}

inductive Row (n : Nat) (I W : Type*) where
  | link (edge : Link n I W)
  | root (site : Fin n)

def Row.left : Row n I W → Fin (n+1)
  | .link e => e.tail.castSucc
  | .root _ => Fin.last n

def Row.right : Row n I W → Fin (n+1)
  | .link e => e.head.castSucc
  | .root x => x.castSucc

def Row.cost (fee : Link n I W→ℝ≥0) : Row n I W → ℝ≥0
  | .link e => fee e
  | .root _ => 0

def links : Tree n I W → List (Row n I W) → List (Row n I W)
  | .leaf _,tail => tail
  | .join l e r,tail => .link e::links l (links r tail)

def entries : List (Tree n I W) → List (Row n I W)
  | [] => []
  | t::ts => .root (start t).val::links t (entries ts)

theorem materialized (t : Tree n I W) (tail : List (Row n I W)) :
    links t tail=t.links.map Row.link++tail := by
  induction t generalizing tail with
  | leaf => rfl
  | join l e r il ir => simp [links,Tree.links,il,ir,List.append_assoc]

theorem sites (ts : List (Tree n I W)) : (entries ts).length=(ts.flatMap Tree.leaves).length := by
  have one (t : Tree n I W) : t.links.length+1=t.leaves.length := by
    induction t with
    | leaf => rfl
    | join l e r il ir => simp only [Tree.links,Tree.leaves,List.length_cons,List.length_append];omega
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [entries,materialized,List.length_cons,List.length_append,List.length_map,
      List.flatMap_cons,ih]; have localCount := one t;omega

theorem contains (ts : List (Tree n I W)) (t : Tree n I W) (listed : t∈ts) :
    Row.root (start t).val∈entries ts ∧ ∀e∈t.links,Row.link e∈entries ts := by
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    rw [entries,materialized]
    rcases List.mem_cons.mp listed with rfl|rest
    · exact ⟨List.mem_cons_self,fun e he => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem he))⟩
    · have sub := ih rest
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ sub.1), fun e he => List.mem_cons_of_mem _ (List.mem_append_right _ (sub.2 e he))⟩

def record (fee : Link n I W→ℝ≥0) (row : Row n I W) :
    OriginalOutput.Edge (Fin (n+1)) ℝ≥0 := ⟨row.left,row.right,row.cost fee⟩

def edges (fee : Link n I W→ℝ≥0) (rs : List (Row n I W)) : Edges (n+1) rs.length :=
  ⟨(rs.map (record fee)).toArray,by simp⟩

theorem get (fee : Link n I W→ℝ≥0) (rs : List (Row n I W)) (i : Fin rs.length) :
    (edges fee rs).get i=record fee (rs.get i) := by simp [edges,Vector.get];rfl

variable (fee : Link n I W→ℝ≥0) (ts : List (Tree n I W))
local notation "rs" => entries ts
local notation "G" => OriginalLocal.tagged (edges fee rs)
local notation "ids" => List.finRange (rs).length

theorem step (a : Row n I W) (seen : a∈rs) :
    TruncatedPrim.arc G ids a.left a.right ∧ TruncatedPrim.arc G ids a.right a.left := by
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp seen
  have row := (get fee rs i).trans (congrArg (record fee) eq)
  refine ⟨⟨(i,false),List.mem_finRange i,?_,?_⟩,⟨(i,true),List.mem_finRange i,?_,?_⟩⟩
  · change ((edges fee rs).get i).left=_
    rw [row];rfl
  · change ((edges fee rs).get i).right=_
    rw [row];rfl
  · change ((edges fee rs).get i).right=_
    rw [row];rfl
  · change ((edges fee rs).get i).left=_
    rw [row];rfl

theorem reached (joined : ∀t∈ts,t.Joined) (complete : (ts.flatMap Tree.leaves).Perm (List.finRange n))
    (x : Fin (n+1)) : Walk G ids (Fin.last n) x := by
  induction x using Fin.lastCases with
  | last => exact .nil _
  | cast x =>
    obtain ⟨t,root,found⟩ := List.mem_flatMap.mp (complete.mem_iff.mpr (List.mem_finRange x))
    have rows := contains ts t root
    have path := NativeDefiningAtoms.connected t (joined t root) (start t).property found
    have castWalk {a b} (p : Path (NativeDefiningAtoms.Arc t) a b) : Walk G ids a.castSucc b.castSucc := by
      induction p with
      | nil => exact .nil _
      | cons one _ ih =>
        obtain ⟨e,he,ways⟩ := one
        have trueEdge := step fee ts (.link e) (rows.2 e he)
        rcases ways with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .cons trueEdge.1 ih
        · exact .cons trueEdge.2 ih
    exact .cons (step fee ts (.root (start t).val) rows.1).1 (castWalk path)

def rooted (joined : ∀t∈ts,t.Joined) (complete : (ts.flatMap Tree.leaves).Perm (List.finRange n)) :=
  let rows := entries ts
  let input := edges fee rows
  let graph := OriginalLocal.tagged input
  let adjacency := TruncatedPrim.rows graph
  let subset := List.finRange rows.length
  NativePhysicalRoot.rooted graph adjacency subset (Fin.last n) (reached fee ts joined complete)

theorem count (complete : (ts.flatMap Tree.leaves).Perm (List.finRange n)) : (entries ts).length=n :=
  (sites ts).trans (complete.length_eq.trans List.length_finRange)

end UndirectedSSSP.NativeCertificateGraph
