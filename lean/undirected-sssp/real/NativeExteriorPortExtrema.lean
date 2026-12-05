import NativeBufferedScaleRead

/-! Register the first and last physical occurrences belonging to every true
exterior child. Source occurrences are bucketed once by their old names. One
postorder factors the extrema of each subtree and writes them at the existing
preorder catalogue addresses. Child queries need no descent or leaf filter. -/
namespace UndirectedSSSP.NativeExteriorPortExtrema
open NativeMergeHierarchy (Tree)
open NativeCertificateRestrictions (Node)
open NativeBufferedScaleRead (coordinate)
open NativeLevelGroups (size)
variable {V I W : Type*} {n : Nat}
abbrev Entry (V : Type*) := Nat×V
structure Pair (V : Type*) where
  first : Entry V
  last : Entry V
abbrev Cell (V : Type*) := Option (Pair V)

def merge : Cell V→Cell V→Cell V
  | none,y => y
  | x,none => x
  | some x,some y => some ⟨if x.first.1≤y.first.1 then x.first else y.first,
      if x.last.1≤y.last.1 then y.last else x.last⟩

def Covers (has : Entry V→Prop) : Cell V→Prop
  | none => ∀x,¬has x
  | some s => has s.first ∧ has s.last ∧ ∀x,has x→s.first.1≤x.1 ∧ x.1≤s.last.1

private theorem congr {p q : Entry V→Prop} (x : Cell V) (eq : ∀z,p z↔q z) :
    Covers p x ↔ Covers q x := by
  have same : p=q := funext (fun z => propext (eq z))
  cases same;rfl

private theorem joined {p q : Entry V→Prop} (x y : Cell V) (left : Covers p x) (right : Covers q y) :
    Covers (fun z => p z ∨ q z) (merge x y) := by
  cases x with
  | none =>
    exact (congr y (fun z => (or_iff_right (left z)).symm)).mp right
  | some a =>
    cases y with
    | none => exact (congr (some a) (fun z => (or_iff_left (right z)).symm)).mp left
    | some b =>
      obtain ⟨firstA,lastA,ab⟩ := left
      obtain ⟨firstB,lastB,bb⟩ := right
      simp only [merge,Covers]
      split <;> split <;> refine ⟨by first | exact .inl firstA | exact .inr firstB,
        by first | exact .inl lastA | exact .inr lastB,?_⟩ <;>
        intro z h <;> rcases h with present|present
      all_goals first | have bnd := ab z present;omega | have bnd := bb z present;omega

def fold (xs : List (Entry V)) : Cell V := xs.foldr (fun x next => merge (some ⟨x,x⟩) next) none

theorem folded (xs : List (Entry V)) : Covers (·∈xs) (fold xs) := by
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    have singleton : Covers (·=x) (some (⟨x,x⟩ : Pair V)) := ⟨rfl,rfl,fun _ eq => eq ▸ ⟨le_rfl,le_rfl⟩⟩
    apply (congr _ (fun _ => List.mem_cons.symm)).mp
    exact joined _ _ singleton ih

def buckets (key : V→Fin n) (xs : List (Entry V)) :=
  (BusinessIndex.bucketed (fun x : Entry V => some (key x.2)) xs).map fold

theorem atVertex (key : V→Fin n) (xs : List (Entry V)) (x : Fin n) :
    Covers (fun z => z∈xs ∧ key z.2=x) ((buckets key xs).get x) := by
  rw [show (buckets key xs).get x=fold ((BusinessIndex.bucketed (fun z : Entry V => some (key z.2)) xs).get x)
    from Vector.getElem_map _ x.isLt,BusinessIndex.bucketed_at]
  apply (congr _ (fun z => ?_)).mp (folded _)
  simp

def atTree (slots : Vector (Cell V) n) : Tree n I W→Cell V
  | .leaf x => slots.get x
  | .join l _ r => merge (atTree slots l) (atTree slots r)

theorem selected (key : V→Fin n) (xs : List (Entry V)) (t : Tree n I W) :
    Covers (fun z => z∈xs ∧ key z.2∈t.leaves) (atTree (buckets key xs) t) := by
  induction t with
  | leaf x => simpa [atTree,Tree.leaves] using atVertex key xs x
  | join l e r il ir =>
    apply (congr _ (fun z => ?_)).mp (joined _ _ il ir)
    simp only [Tree.leaves,List.mem_append,and_or_left]

def run (slots : Vector (Cell V) n) : Tree n I W→List (Cell V)→Cell V×List (Cell V)
  | .leaf x,tail => (slots.get x,slots.get x::tail)
  | .join l _ r,tail =>
    let right := run slots r tail
    let left := run slots l right.2
    let value := merge left.1 right.1
    (value,value::left.2)

theorem result (slots : Vector (Cell V) n) (t : Tree n I W) (tail : List (Cell V)) :
    (run slots t tail).1=atTree slots t := by
  induction t generalizing tail with
  | leaf => rfl
  | join l e r il ir => simp only [run,atTree,il,ir]

theorem carries (slots : Vector (Cell V) n) (t : Tree n I W) (tail : List (Cell V)) :
    (run slots t tail).2=(run slots t []).2++tail := by
  induction t generalizing tail with
  | leaf => rfl
  | join l e r il ir =>
    simp only [run,result,List.cons_append]
    rw [il,il (run slots r []).2,ir,List.append_assoc]

theorem volume (slots : Vector (Cell V) n) (t : Tree n I W) (tail : List (Cell V)) :
    (run slots t tail).2.length=size t+tail.length := by
  induction t generalizing tail with
  | leaf => simp [run,size,Nat.add_comm]
  | join l e r il ir => simp only [run,List.length_cons,il,ir,size];omega

theorem lookup (slots : Vector (Cell V) n) {t : Tree n I Nat} (u : Node t) (tail : List (Cell V)) :
    (run slots t tail).2[coordinate u]?=some (atTree slots u.tree) := by
  induction u generalizing tail with
  | @root t => cases t <;> simp only [run,coordinate,Node.tree,List.getElem?_cons_zero,result,atTree]
  | @left l r e u ih =>
    simp only [run,coordinate,Node.tree,Nat.add_comm 1,List.getElem?_cons_succ]
    exact ih _
  | @right l r e u ih =>
    simp only [run,coordinate,Node.tree,show 1+size l+coordinate u=size l+coordinate u+1 by omega,List.getElem?_cons_succ]
    rw [carries slots l,List.getElem?_append_right (by rw [volume];simp)]
    simpa only [volume,List.length_nil,Nat.add_zero,Nat.add_sub_cancel_left] using ih tail

def forest (slots : Vector (Cell V) n) (ts : List (Tree n I Nat)) :=
  ts.foldr (fun t tail => (run slots t tail).2) []

private theorem registered (slots : Vector (Cell V) n) (ts : List (Tree n I Nat)) (base : Nat)
    (past : List (NativeGroupRosters.Entry n I)) (a : NativeGroupRosters.Entry n I)
    (seen : a∈(NativeForestCatalog.run ts base past).entries) :
    a∈past ∨ base≤a.node ∧ (forest slots ts)[a.node-base]?=some (atTree slots a.tree) := by
  induction ts generalizing base past with
  | nil => exact .inl seen
  | cons t ts ih =>
    let first := NativeGroupRosters.walk t none base past
    have next : first.next=base+size t := NativeGroupRosters.next ..
    rcases ih first.next first.entries seen with old|⟨after,read⟩
    · rcases NativeBufferedScaleRead.located a t none base past old with kept|⟨u,same,key⟩
      · exact .inl kept
      · refine .inr ⟨by omega,?_⟩
        simp only [forest,List.foldr_cons,key,Nat.add_sub_cancel_left,same]
        exact lookup slots u _
    · refine .inr ⟨by omega,?_⟩
      change ((run slots t (forest slots ts)).2)[a.node-base]?=_
      rw [carries,List.getElem?_append_right (by rw [volume];simp;omega)]
      simpa only [volume,List.length_nil,Nat.add_zero,next,Nat.sub_sub] using read

def directory {b : Nat} (rows : List (NativeMergeHierarchy.Link n I (Fin b))) (key : V→Fin n)
    (xs : List (Entry V)) := (forest (buckets key xs) (NativeCatalogBoundaries.trees rows)).toArray

theorem actual {b : Nat} (rows : List (NativeMergeHierarchy.Link n I (Fin b))) (key : V→Fin n)
    (xs : List (Entry V)) (a : NativeGroupKeys.Member rows) :
    Covers (fun z => z∈xs ∧ key z.2∈a.val.tree.leaves) (((directory rows key xs)[a.val.node]?).join) := by
  have located := ((registered (buckets key xs) (NativeCatalogBoundaries.trees rows) 0 [] a.val a.property).resolve_left (by simp)).2
  rw [directory,List.getElem?_toArray,show (forest (buckets key xs) (NativeCatalogBoundaries.trees rows))[a.val.node]?=_ from (Nat.sub_zero a.val.node) ▸ located,Option.join_some]
  exact selected key xs a.val.tree

end UndirectedSSSP.NativeExteriorPortExtrema
