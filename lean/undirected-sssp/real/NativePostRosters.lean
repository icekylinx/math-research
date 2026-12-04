import NativeGroupParents

/-! Maximal stored groups with root height h are genuine components at
the post-boundary h+1. Their rosters are disjoint, including equal-height
chains that the catalog deliberately collapses. -/
namespace UndirectedSSSP.NativePostRosters
open NativeMergeHierarchy (Tree Link)
open NativeGroupRosters (Parent Entry walk shared owner)
variable {n : Nat} {I : Type*}

def height : Tree n I Nat → Option Nat
  | .leaf _ => none
  | .join _ e _ => some e.height

def selected (h : Nat) (es : List (Entry n I)) :=
  (es.filter (fun a => decide (height a.tree=some h))).map Entry.tree

def nodes : Tree n I Nat → Option Nat → Nat → List (Tree n I Nat)
  | .leaf _,_,_ => []
  | .join l e r,p,h =>
    (if e.height=h ∧ p≠some h then [.join l e r] else [])++
      nodes l (some e.height) h++nodes r (some e.height) h

theorem collected (t : Tree n I Nat) (p : Option Parent) (start h : Nat) (tail : List (Entry n I)) :
    selected h (walk t p start tail).entries=(nodes t (p.map Prod.snd) h).reverse++selected h tail := by
  induction t generalizing p start tail with
  | leaf => simp [walk,selected,height,nodes]
  | join l e r il ir =>
    simp only [walk]
    rw [ir,il]
    simp only [Option.map_some,NativeHeightRosters.owner_height,nodes,List.reverse_append]
    rw [NativeHeightRosters.shared_height]
    by_cases same : p.map Prod.snd=some e.height
    · by_cases eq : e.height=h
      · rw [eq] at same
        simp [eq,same,selected,height,List.append_assoc]
      · simp [same,eq,selected,height,List.append_assoc]
    · by_cases eq : e.height=h
      · rw [eq] at same
        simp [eq,same,selected,height,List.append_assoc]
      · simp [same,eq,selected,height,List.append_assoc]

theorem below (t : Tree n I Nat) (p : Option Nat) (h : Nat)
    (small : ∀e∈t.links,e.height<h) : nodes t p h=[] := by
  induction t generalizing p with
  | leaf => rfl
  | join l e r il ir =>
    have neq := (small e List.mem_cons_self).ne
    have left := il (some e.height) (fun f mem => small f (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
    have right := ir (some e.height) (fun f mem => small f (List.mem_cons_of_mem _ (List.mem_append_right _ mem)))
    simp [nodes,neq,left,right]

theorem shared_below (t : Tree n I Nat) (h : Nat) (order : t.Ordered)
    (small : ∀e∈t.links,e.height≤h) : nodes t (some h) h=[] := by
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    have bound := small e List.mem_cons_self
    by_cases eq : e.height=h
    · have left := il order.1 (fun f mem => small f (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
      have right := ir order.2.1 (fun f mem => small f (List.mem_cons_of_mem _ (List.mem_append_right _ mem)))
      simp [nodes,eq,left,right]
    · have low : e.height<h := lt_of_le_of_ne bound eq
      exact below (.join l e r) (some h) h (by
        intro f mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact low
        · exact (order.2.2 f mem).trans_lt low)

theorem sublist (t : Tree n I Nat) (order : t.Ordered) (p : Option Nat) (h : Nat) :
    (nodes t p h).Sublist (t.cutSubtrees (fun x => decide (x<h+1))) := by
  induction t generalizing p with
  | leaf => simp [nodes]
  | join l e r il ir =>
    by_cases low : e.height<h
    · have empty := below (.join l e r) p h (by
        intro f mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact low
        · exact (order.2.2 f mem).trans_lt low)
      rw [empty]
      exact List.nil_sublist _
    · by_cases same : e.height=h
      · have left := shared_below l h order.1 (fun f mem => same ▸ order.2.2 f (List.mem_append_left _ mem))
        have right := shared_below r h order.2.1 (fun f mem => same ▸ order.2.2 f (List.mem_append_right _ mem))
        simp only [nodes,same,left,right,List.append_nil,Tree.cutSubtrees,decide_eq_true_eq,Nat.lt_succ_self,ite_true,true_and]
        split <;> simp
      · have high : ¬e.height<h+1 := by omega
        simp only [nodes,same,false_and,ite_false,List.nil_append,Tree.cutSubtrees,decide_eq_true_eq,high]
        exact (il order.1 (some e.height)).append (ir order.2.1 (some e.height))

theorem forest (ts : List (Tree n I Nat)) (start h : Nat) (tail : List (Entry n I)) :
    selected h (NativeForestCatalog.run ts start tail).entries=
      (ts.flatMap (fun t => nodes t none h)).reverse++selected h tail := by
  induction ts generalizing start tail with
  | nil => simp [NativeForestCatalog.run]
  | cons t ts ih =>
    simp only [NativeForestCatalog.run]
    rw [ih,collected]
    simp only [Option.map_none,List.flatMap_cons,List.reverse_append,List.append_assoc]

theorem roster (ts : List (Tree n I Nat)) (order : ∀t∈ts,t.Ordered) (h : Nat) :
    (selected h (NativeForestCatalog.build ts order).entries).Sublist (NativeCutComponents.cuts ts (h+1)).reverse := by
  change (selected h (NativeForestCatalog.run ts 0 []).entries).Sublist _
  rw [forest]
  simp only [selected,List.filter_nil,List.map_nil,List.append_nil]
  apply List.Sublist.reverse
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    exact (sublist t (order t List.mem_cons_self) none h).append (ih (fun u mem => order u (List.mem_cons_of_mem _ mem)))

theorem unique (ts : List (Tree n I Nat)) (order : ∀t∈ts,t.Ordered)
    (distinct : (ts.flatMap Tree.leaves).Nodup) (h : Nat) :
    ((selected h (NativeForestCatalog.build ts order).entries).flatMap Tree.leaves).Nodup := by
  have direct : ((NativeCutComponents.cuts ts (h+1)).flatMap Tree.leaves).Nodup := by rw [NativeCutComponents.names];exact distinct
  have reverse := (List.Perm.flatMap_right Tree.leaves (List.reverse_perm (NativeCutComponents.cuts ts (h+1)))).nodup_iff.mpr direct
  exact reverse.sublist ((roster ts order h).flatMap Tree.leaves)

end UndirectedSSSP.NativePostRosters
