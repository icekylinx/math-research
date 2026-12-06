import NativeCertificateRestrictions

/-! Transport an actual physical certificate across an injective
renumbering. Link endpoints and subtree membership are preserved. -/
noncomputable section
namespace UndirectedSSSP.NativeGraftSourceMap
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
open NativeClockGaps (Anchors Leg)
variable {n m : Nat} {I W J V : Type*} (f : Fin n→Fin m) (data : Link n I W→J) (weight : Link n I W→V)

def edge (e : Link n I W) : Link m J V := ⟨f e.tail,f e.head,data e,weight e⟩
def map : Tree n I W→Tree m J V
  | .leaf x => .leaf (f x)
  | .join l e r => .join (map l) (edge f data weight e) (map r)

theorem leaves (t : Tree n I W) : (map f data weight t).leaves=t.leaves.map f := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp only [map,Tree.leaves,il,ir,List.map_append]

theorem links (t : Tree n I W) : (map f data weight t).links=t.links.map (edge f data weight) := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp only [map,Tree.links,il,ir,List.map_cons,List.map_append]

theorem joined (t : Tree n I W) (old : t.Joined) : (map f data weight t).Joined := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    exact ⟨leaves f data weight l ▸ List.mem_map_of_mem old.1,leaves f data weight r ▸ List.mem_map_of_mem old.2.1,
      il old.2.2.1,ir old.2.2.2⟩

def subtree {t : Tree n I W} : Node t→Node (map f data weight t)
  | .root => .root
  | .left u => .left (subtree u)
  | .right u => .right (subtree u)

theorem at_node {t : Tree n I W} (u : Node t) : (subtree f data weight u).tree=map f data weight u.tree := by
  induction u with
  | root => rfl
  | left u ih => exact ih
  | right u ih => exact ih

theorem exact {t : Tree n I W} (u : Node t) (inject : Function.Injective f) (x : Fin n) :
    f x∈(subtree f data weight u).tree.leaves ↔ x∈u.tree.leaves := by
  rw [at_node,leaves]
  exact List.mem_map_of_injective inject

open scoped NNReal
variable {S K : Type*} {G : OriginalOutput.Graph S ℝ≥0 K} {P : Anchors (Fin n) S} {Q : Anchors (Fin m) S}

def physical {t : Tree n I W} (leg : ∀e,e∈t.links→Leg G P e.tail e.head)
    (projection : ∀x,Q.site (f x)=P.site x ∧ Q.offset (f x)=P.offset x) (b : Link m J V) (h : b∈(map f data weight t).links) :
    Leg G Q b.tail b.head := by
  rw [links] at h
  let e := Classical.choose (List.mem_map.mp h)
  obtain ⟨inside,eq⟩ := Classical.choose_spec (List.mem_map.mp h)
  have src := congrArg Link.tail eq
  have dst := congrArg Link.head eq
  change f e.tail=b.tail at src
  change f e.head=b.head at dst
  let route := leg e inside
  refine ⟨route.horizontal,?_,route.vertical,?_⟩
  · change NativeClockGaps.Route G (Q.site b.tail) (Q.site b.head) route.horizontal
    rw [←src,←dst,(projection e.tail).1,(projection e.head).1]
    exact route.path
  · change |Q.offset b.head-Q.offset b.tail|≤(route.vertical:ℝ)
    rw [←src,←dst,(projection e.head).2,(projection e.tail).2]
    exact route.shift

theorem priced {t : Tree n I W} (price : J→ℝ) (leg : ∀e∈t.links,∃path : Leg G P e.tail e.head,path.cost≤price (data e))
    (projection : ∀x,Q.site (f x)=P.site x ∧ Q.offset (f x)=P.offset x) (b : Link m J V) (h : b∈(map f data weight t).links) :
    ∃path : Leg G Q b.tail b.head,path.cost≤price b.id := by
  rw [links] at h
  obtain ⟨e,inTree,rfl⟩ := List.mem_map.mp h
  obtain ⟨path,paid⟩ := leg e inTree
  refine ⟨⟨path.horizontal,?_,path.vertical,?_⟩,paid⟩
  · change NativeClockGaps.Route G (Q.site (f e.tail)) (Q.site (f e.head)) path.horizontal
    rw [(projection e.tail).1,(projection e.head).1];exact path.path
  · change |Q.offset (f e.head)-Q.offset (f e.tail)|≤(path.vertical:ℝ)
    rw [(projection e.head).2,(projection e.tail).2];exact path.shift

end UndirectedSSSP.NativeGraftSourceMap
