import NativeForestCatalog

/-! At any integer boundary, the catalog entries whose parent has that
height form a sublist of the actual cut components. This global fact
lets one sparse pair-key directory identify children of all groups. -/
namespace UndirectedSSSP.NativeHeightRosters
open NativeMergeHierarchy (Tree Link)
open NativeGroupRosters (Parent Entry walk shared owner)
variable {n : Nat} {I : Type*}

def selected (h : Nat) (es : List (Entry n I)) :=
  (es.filter (fun e => decide (e.parent.map Prod.snd=some h))).map Entry.tree

def nodes : Tree n I Nat → Option Nat → Nat → List (Tree n I Nat)
  | .leaf x,p,h => if p=some h then [.leaf x] else []
  | .join l e r,p,h =>
    (if p=some h ∧ p≠some e.height then [.join l e r] else [])++
      nodes l (some e.height) h++nodes r (some e.height) h

theorem owner_height (p : Option Parent) (start h : Nat) : (owner p start h).2=h := by
  cases p with
  | none => rfl
  | some q =>
    change (if q.2=h then q else (start,h)).2=h
    split <;> simp_all

theorem shared_height (p : Option Parent) (h : Nat) : shared p h=decide (p.map Prod.snd=some h) := by
  cases p <;> simp [shared]

theorem collected (t : Tree n I Nat) (p : Option Parent) (start h : Nat) (tail : List (Entry n I)) :
    selected h (walk t p start tail).entries=(nodes t (p.map Prod.snd) h).reverse++selected h tail := by
  induction t generalizing p start tail with
  | leaf x => by_cases atHeight : p.map Prod.snd=some h <;> simp [walk,selected,nodes,atHeight]
  | join l e r il ir =>
    simp only [walk]
    rw [ir,il]
    simp only [Option.map_some,owner_height,nodes,List.reverse_append]
    rw [shared_height]
    by_cases same : p.map Prod.snd=some e.height
    · simp [same,selected,List.append_assoc]
    · by_cases atHeight : p.map Prod.snd=some h
      · have different : h≠e.height := fun eq => same (atHeight.trans (congrArg some eq))
        simp [atHeight,different,selected,List.append_assoc]
      · simp [same,atHeight,selected,List.append_assoc]

theorem below (t : Tree n I Nat) (p : Option Nat) (h : Nat)
    (small : ∀e∈t.links,e.height<h) (different : p≠some h) : nodes t p h=[] := by
  induction t generalizing p with
  | leaf => simp [nodes,different]
  | join l e r il ir =>
    have low := small e List.mem_cons_self
    have next : some e.height≠some h := by simpa using low.ne
    have left := il (some e.height) (fun f mem => small f (List.mem_cons_of_mem _ (List.mem_append_left _ mem))) next
    have right := ir (some e.height) (fun f mem => small f (List.mem_cons_of_mem _ (List.mem_append_right _ mem))) next
    simp [nodes,different,left,right]

def Bound (p : Option Nat) (t : Tree n I Nat) := ∀k,p=some k → ∀e∈t.links,e.height≤k

theorem cut_sublist (t : Tree n I Nat) (ordered : t.Ordered) (p : Option Nat) (h : Nat)
    (bound : Bound p t) : (nodes t p h).Sublist (t.cutSubtrees (fun x => decide (x<h))) := by
  induction t generalizing p with
  | leaf x => by_cases atHeight : p=some h <;> simp [nodes,Tree.cutSubtrees,atHeight]
  | join l e r il ir =>
    have leftBound : Bound (some e.height) l := by
      intro k eq f mem
      have same := Option.some.inj eq
      simpa only [←same] using ordered.2.2 f (List.mem_append_left _ mem)
    have rightBound : Bound (some e.height) r := by
      intro k eq f mem
      have same := Option.some.inj eq
      simpa only [←same] using ordered.2.2 f (List.mem_append_right _ mem)
    by_cases low : e.height<h
    · have different : some e.height≠some h := by simpa using low.ne
      have left := below l (some e.height) h (fun f mem => (ordered.2.2 f (List.mem_append_left _ mem)).trans_lt low) different
      have right := below r (some e.height) h (fun f mem => (ordered.2.2 f (List.mem_append_right _ mem)).trans_lt low) different
      simp only [nodes,left,right,List.append_nil,Tree.cutSubtrees,decide_eq_true_eq,low,ite_true]
      split <;> simp
    · have absent : ¬(p=some h ∧ p≠some e.height) := by
        rintro ⟨same,distinct⟩
        have upper := bound h same e List.mem_cons_self
        have eq : e.height=h := by omega
        exact distinct (same.trans (congrArg some eq.symm))
      simp only [nodes,ite_eq_right absent,List.nil_append,Tree.cutSubtrees,decide_eq_true_eq,ite_eq_right low]
      exact (il ordered.1 (some e.height) leftBound).append (ir ordered.2.1 (some e.height) rightBound)

theorem forest (ts : List (Tree n I Nat)) (start h : Nat) (tail : List (Entry n I)) :
    selected h (NativeForestCatalog.run ts start tail).entries=
      (ts.flatMap (fun t => nodes t none h)).reverse++selected h tail := by
  induction ts generalizing start tail with
  | nil => simp [NativeForestCatalog.run]
  | cons t ts ih =>
    simp only [NativeForestCatalog.run]
    rw [ih,collected]
    simp only [Option.map_none,List.flatMap_cons,List.reverse_append,List.append_assoc]

theorem sublist (ts : List (Tree n I Nat)) (order : ∀t∈ts,t.Ordered) (h : Nat) :
    (selected h (NativeForestCatalog.build ts order).entries).Sublist
      (ts.flatMap (Tree.cutSubtrees (fun x => decide (x<h)))).reverse := by
  change (selected h (NativeForestCatalog.run ts 0 []).entries).Sublist _
  rw [forest]
  simp only [selected,List.filter_nil,List.map_nil,List.append_nil]
  apply List.Sublist.reverse
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons]
    exact (cut_sublist t (order t List.mem_cons_self) none h (by simp [Bound])).append
      (ih (fun u seen => order u (List.mem_cons_of_mem _ seen)))

end UndirectedSSSP.NativeHeightRosters
