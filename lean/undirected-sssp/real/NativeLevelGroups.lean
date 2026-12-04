import NativeForestVolume

/-! Expose every strict child of a maximal equal-height merge, before
ordering its children. The original tree remains the physical certificate;
the separate unit-labelled output contains only clock shape nodes. -/
namespace UndirectedSSSP.NativeLevelGroups
open NativeMergeHierarchy (Tree Link)
variable {n : Nat} {I W : Type*}

def size : Tree n I W → Nat
  | .leaf _ => 1
  | .join l _ r => size l+size r+1

theorem size_pos (t : Tree n I W) : 0<size t := by cases t <;> simp [size]

theorem cut_size (accept : W → Bool) (t c : Tree n I W) (mem : c∈t.cutSubtrees accept) : size c≤size t := by
  induction t with
  | leaf x => have eq : c=.leaf x := List.mem_singleton.mp mem; subst c; exact le_rfl
  | join l e r il ir =>
    by_cases yes : accept e.height=true
    · have eq : c=.join l e r := by simpa [Tree.cutSubtrees,yes] using mem
      subst c
      exact le_rfl
    · rw [Tree.cutSubtrees,ite_eq_right yes] at mem
      rcases List.mem_append.mp mem with left|right
      · exact (il left).trans (by simp only [size]; omega)
      · exact (ir right).trans (by simp only [size]; omega)

theorem cut_nonempty (accept : W → Bool) (t : Tree n I W) : t.cutSubtrees accept≠[] := by
  induction t with
  | leaf => simp [Tree.cutSubtrees]
  | join l e r il ir =>
    by_cases yes : accept e.height=true
    · simp [Tree.cutSubtrees,yes]
    · simp [Tree.cutSubtrees,yes,il]

section Linear
variable [LinearOrder W]

def children : Tree n I W → List (Tree n I W)
  | .leaf _ => []
  | .join l e r => l.cutSubtrees (fun v => decide (v<e.height)) ++
      r.cutSubtrees (fun v => decide (v<e.height))

theorem children_size (t c : Tree n I W) (mem : c∈children t) : size c<size t := by
  cases t with
  | leaf => cases mem
  | join l e r =>
    rcases List.mem_append.mp mem with left|right
    · have := cut_size _ l c left
      have := size_pos r
      simp only [size]
      omega
    · have := cut_size _ r c right
      have := size_pos l
      simp only [size]
      omega

theorem children_leaves (l r : Tree n I W) (e : Link n I W) :
    (children (.join l e r)).flatMap Tree.leaves=l.leaves++r.leaves := by
  simp only [children,List.flatMap_append,NativeForestVolume.cut_names]

theorem children_two (l r : Tree n I W) (e : Link n I W) : 2≤(children (.join l e r)).length := by
  have a := List.length_pos_iff.mpr (cut_nonempty (fun v => decide (v<e.height)) l)
  have b := List.length_pos_iff.mpr (cut_nonempty (fun v => decide (v<e.height)) r)
  simp only [children,List.length_append]
  omega

def first : Tree n I W → Fin n
  | .leaf x => x
  | .join l _ _ => first l

def join (height : W) (l r : Tree n Unit W) : Tree n Unit W :=
  .join l ⟨first l,first r,(),height⟩ r

def weld (height : W) (first : Tree n Unit W) : List (Tree n Unit W) → Tree n Unit W
  | [] => first
  | next::rest => join height first (weld height next rest)

def bundle (height : W) (fallback : Tree n Unit W) : List (Tree n Unit W) → Tree n Unit W
  | [] => fallback
  | head::tail => weld height head tail

omit [LinearOrder W] in
theorem weld_leaves (height : W) (head : Tree n Unit W) (tail : List (Tree n Unit W)) :
    (weld height head tail).leaves=head.leaves++tail.flatMap Tree.leaves := by
  induction tail generalizing head with
  | nil => simp [weld]
  | cons next rest ih => simp [weld,join,Tree.leaves,ih]

omit [LinearOrder W] in
theorem bundle_leaves (height : W) (fallback : Tree n Unit W) (ts : List (Tree n Unit W)) (nonempty : ts≠[]) :
    (bundle height fallback ts).leaves=ts.flatMap Tree.leaves := by
  cases ts with
  | nil => exact (nonempty rfl).elim
  | cons head tail => exact weld_leaves height head tail

abbrev Choice (n : Nat) (I W : Type*) := Tree n I W → List (Tree n I W)
def Proper (choose : Choice n I W) := ∀ t,(choose t).Perm (children t)

def normalize (choose : Choice n I W) (proper : Proper choose) : (t : Tree n I W) → Tree n Unit W
  | .leaf x => .leaf x
  | .join l e r =>
    let ts := ((choose (.join l e r)).attach).map (fun x => normalize choose proper x.val)
    bundle e.height (.leaf (first l)) ts
termination_by t => size t
decreasing_by exact children_size _ _ ((proper _).mem_iff.mp x.property)

theorem normalize_leaves (choose : Choice n I W) (proper : Proper choose) (t : Tree n I W) :
    (normalize choose proper t).leaves.Perm t.leaves := by
  cases t with
  | leaf x => rw [normalize]; exact List.Perm.refl _
  | join l e r =>
    let ts := ((choose (.join l e r)).attach).map (fun x => normalize choose proper x.val)
    have two : 2≤ts.length := by
      simp only [ts,List.length_map,List.length_attach,(proper _).length_eq]
      exact children_two l r e
    have nonempty : ts≠[] := by intro eq; rw [eq] at two; contradiction
    rw [normalize,bundle_leaves _ _ _ nonempty]
    have localPerm : (ts.flatMap Tree.leaves).Perm
        (((choose (.join l e r)).attach).flatMap (fun c => c.val.leaves)) := by
      rw [List.flatMap_map]
      apply List.Perm.flatMap_left
      intro c _
      exact normalize_leaves choose proper c.val
    have erase : (((choose (.join l e r)).attach).flatMap (fun c => c.val.leaves))=
        (choose (.join l e r)).flatMap Tree.leaves := by simp
    rw [erase] at localPerm
    exact (localPerm.trans (List.Perm.flatMap_right Tree.leaves (proper _))).trans
      (List.Perm.of_eq (children_leaves l r e))
termination_by size t
decreasing_by exact children_size _ _ ((proper _).mem_iff.mp c.property)

omit [LinearOrder W] in
theorem refined_cuts (accept : W → Bool) (allow : W → Prop)
    (cover : ∀ w,allow w → accept w=true) (t : Tree n I W) (x y : Fin n) :
    (∃ c∈t.cutSubtrees accept,c.Cut allow x y) ↔ t.Cut allow x y := by
  induction t with
  | leaf => simp [Tree.cutSubtrees]
  | join l e r il ir =>
    by_cases yes : accept e.height=true
    · simp [Tree.cutSubtrees,yes]
    · have blocked : ¬allow e.height := fun h => yes (cover _ h)
      simp only [Tree.cutSubtrees,ite_eq_right yes,Tree.Cut,blocked,false_and,or_false,
        List.mem_append,or_and_right,exists_or,il,ir]

omit [LinearOrder W] in
theorem weld_low (height : W) (allow : W → Prop) (no : ¬allow height)
    (head : Tree n Unit W) (tail : List (Tree n Unit W)) (x y : Fin n) :
    (weld height head tail).Cut allow x y ↔ ∃ c∈head::tail,c.Cut allow x y := by
  induction tail generalizing head with
  | nil => simp [weld]
  | cons next rest ih =>
    simp only [weld,join,Tree.Cut,no,false_and,or_false,ih,List.mem_cons,
      or_and_right,exists_or,exists_eq_left]

omit [LinearOrder W] in
theorem bundle_low (height : W) (allow : W → Prop) (no : ¬allow height)
    (fallback : Tree n Unit W) (ts : List (Tree n Unit W)) (nonempty : ts≠[]) (x y : Fin n) :
    (bundle height fallback ts).Cut allow x y ↔ ∃ c∈ts,c.Cut allow x y := by
  cases ts with
  | nil => exact (nonempty rfl).elim
  | cons head tail => exact weld_low height allow no head tail x y

omit [LinearOrder W] in
theorem bundle_high (height : W) (allow : W → Prop) (yes : allow height)
    (fallback : Tree n Unit W) (ts : List (Tree n Unit W)) (two : 2≤ts.length) (x y : Fin n) :
    (bundle height fallback ts).Cut allow x y ↔
      x∈(bundle height fallback ts).leaves ∧ y∈(bundle height fallback ts).leaves := by
  cases ts with
  | nil => contradiction
  | cons head tail =>
    cases tail with
    | nil => contradiction
    | cons next rest =>
      constructor
      · exact Tree.cut_inside allow _
      · intro both
        exact .inr (.inr ⟨yes,both⟩)

theorem normalize_cuts (choose : Choice n I W) (proper : Proper choose)
    (allow : W → Prop) (down : ∀ {u v},u≤v → allow v → allow u) (t : Tree n I W) (x y : Fin n) :
    (normalize choose proper t).Cut allow x y ↔ t.Cut allow x y := by
  cases t with
  | leaf => rw [normalize]; rfl
  | join l e r =>
    let ts := ((choose (.join l e r)).attach).map (fun c => normalize choose proper c.val)
    have two : 2≤ts.length := by
      simp only [ts,List.length_map,List.length_attach,(proper _).length_eq]
      exact children_two l r e
    have nonempty : ts≠[] := by intro eq; rw [eq] at two; contradiction
    by_cases yes : allow e.height
    · rw [normalize,bundle_high _ _ yes _ _ two]
      have names := normalize_leaves choose proper (.join l e r)
      rw [normalize] at names
      rw [names.mem_iff,names.mem_iff]
      exact ⟨fun both => .inr (.inr ⟨yes,both⟩),Tree.cut_inside allow _⟩
    · rw [normalize,bundle_low _ _ yes _ _ nonempty]
      have lifted : (∃ c∈ts,c.Cut allow x y) ↔ ∃ c∈children (.join l e r),c.Cut allow x y := by
        constructor
        · rintro ⟨c,mem,cut⟩
          obtain ⟨old,_,rfl⟩ := List.mem_map.mp mem
          exact ⟨old.val,(proper _).mem_iff.mp old.property,
            (normalize_cuts choose proper allow down old.val x y).mp cut⟩
        · rintro ⟨old,mem,cut⟩
          have found := (proper _).mem_iff.mpr mem
          refine ⟨normalize choose proper old,List.mem_map.mpr ⟨⟨old,found⟩,by simp,rfl⟩,?_⟩
          exact (normalize_cuts choose proper allow down old x y).mpr cut
      have cover (w : W) (allowed : allow w) : decide (w<e.height)=true :=
        decide_eq_true (lt_of_not_ge (fun ge => yes (down ge allowed)))
      rw [lifted]
      simp only [children,List.mem_append,or_and_right,exists_or,
        refined_cuts _ allow cover,Tree.Cut,yes,false_and,or_false]
termination_by size t
decreasing_by
  · exact children_size _ _ ((proper _).mem_iff.mp old.property)
  · exact children_size _ _ mem

omit [LinearOrder W] in
theorem cut_links (accept : W → Bool) (t c : Tree n I W) (mem : c∈t.cutSubtrees accept) : c.links⊆t.links := by
  induction t with
  | leaf x =>
    have eq : c=.leaf x := List.mem_singleton.mp mem
    subst c
    exact List.Subset.refl _
  | join l e r il ir =>
    by_cases yes : accept e.height=true
    · have eq : c=.join l e r := by simpa [Tree.cutSubtrees,yes] using mem
      subst c
      exact List.Subset.refl _
    · rw [Tree.cutSubtrees,ite_eq_right yes] at mem
      intro f atF
      rcases List.mem_append.mp mem with left|right
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (il left atF))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ir right atF))

theorem children_links (l r : Tree n I W) (e : Link n I W) (c : Tree n I W)
    (mem : c∈children (.join l e r)) : c.links⊆l.links++r.links := by
  intro f atF
  rcases List.mem_append.mp mem with left|right
  · exact List.mem_append_left _ (cut_links _ l c left atF)
  · exact List.mem_append_right _ (cut_links _ r c right atF)

theorem cut_ordered (accept : W → Bool) (t c : Tree n I W) (order : t.Ordered)
    (mem : c∈t.cutSubtrees accept) : c.Ordered := by
  induction t with
  | leaf x => have eq : c=.leaf x := List.mem_singleton.mp mem; subst c; trivial
  | join l e r il ir =>
    by_cases yes : accept e.height=true
    · have eq : c=.join l e r := by simpa [Tree.cutSubtrees,yes] using mem
      exact eq ▸ order
    · rw [Tree.cutSubtrees,ite_eq_right yes] at mem
      exact (List.mem_append.mp mem).elim (il order.1) (ir order.2.1)

theorem children_ordered (t c : Tree n I W) (order : t.Ordered) (mem : c∈children t) : c.Ordered := by
  cases t with
  | leaf => cases mem
  | join l e r =>
    exact (List.mem_append.mp mem).elim
      (cut_ordered _ l c order.1) (cut_ordered _ r c order.2.1)

theorem weld_bound (height cap : W) (small : height≤cap) (head : Tree n Unit W) (tail : List (Tree n Unit W))
    (parts : ∀ c∈head::tail,∀ e∈c.links,e.height≤cap) : ∀ e∈(weld height head tail).links,e.height≤cap := by
  induction tail generalizing head with
  | nil => exact parts head List.mem_cons_self
  | cons next rest ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl|below
    · exact small
    · rcases List.mem_append.mp below with left|right
      · exact parts head List.mem_cons_self e left
      · exact ih next (fun c mem => parts c (List.mem_cons_of_mem _ mem)) e right

theorem bundle_bound (height cap : W) (small : height≤cap) (fallback : Tree n Unit W)
    (ts : List (Tree n Unit W)) (nonempty : ts≠[]) (parts : ∀ c∈ts,∀ e∈c.links,e.height≤cap) :
    ∀ e∈(bundle height fallback ts).links,e.height≤cap := by
  cases ts with
  | nil => exact (nonempty rfl).elim
  | cons head tail => exact weld_bound height cap small head tail parts

theorem normalize_bound (choose : Choice n I W) (proper : Proper choose) (t : Tree n I W) (cap : W)
    (bound : ∀ e∈t.links,e.height≤cap) : ∀ e∈(normalize choose proper t).links,e.height≤cap := by
  cases t with
  | leaf => rw [normalize]; simp [Tree.links]
  | join l e r =>
    let ts := ((choose (.join l e r)).attach).map (fun c => normalize choose proper c.val)
    have two : 2≤ts.length := by
      simp only [ts,List.length_map,List.length_attach,(proper _).length_eq]
      exact children_two l r e
    have nonempty : ts≠[] := by intro eq; rw [eq] at two; contradiction
    rw [normalize]
    apply bundle_bound _ _ (bound e List.mem_cons_self) _ ts nonempty
    intro c mem
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp mem
    apply normalize_bound choose proper old.val cap
    intro f atF
    exact bound f (List.mem_cons_of_mem _ (children_links l r e old.val ((proper _).mem_iff.mp old.property) atF))
termination_by size t
decreasing_by
  subst_vars
  exact children_size _ _ ((proper _).mem_iff.mp old.property)

theorem weld_ordered (height : W) (head : Tree n Unit W) (tail : List (Tree n Unit W))
    (ordered : ∀ c∈head::tail,c.Ordered) (small : ∀ c∈head::tail,∀ e∈c.links,e.height≤height) :
    (weld height head tail).Ordered := by
  induction tail generalizing head with
  | nil => exact ordered head List.mem_cons_self
  | cons next rest ih =>
    refine ⟨ordered head List.mem_cons_self,ih next
      (fun c mem => ordered c (List.mem_cons_of_mem _ mem))
      (fun c mem => small c (List.mem_cons_of_mem _ mem)),?_⟩
    intro e mem
    rcases List.mem_append.mp mem with left|right
    · exact small head List.mem_cons_self e left
    · exact weld_bound height height le_rfl next rest
        (fun c mem => small c (List.mem_cons_of_mem _ mem)) e right

theorem normalize_ordered (choose : Choice n I W) (proper : Proper choose) (t : Tree n I W)
    (order : t.Ordered) : (normalize choose proper t).Ordered := by
  cases t with
  | leaf => rw [normalize]; trivial
  | join l e r =>
    let ts := ((choose (.join l e r)).attach).map (fun c => normalize choose proper c.val)
    have two : 2≤ts.length := by
      simp only [ts,List.length_map,List.length_attach,(proper _).length_eq]
      exact children_two l r e
    have nonempty : ts≠[] := by intro eq; rw [eq] at two; contradiction
    have each : ∀ c∈ts,c.Ordered := by
      intro c mem
      obtain ⟨old,_,rfl⟩ := List.mem_map.mp mem
      exact normalize_ordered choose proper old.val
        (children_ordered _ _ order ((proper _).mem_iff.mp old.property))
    have small : ∀ c∈ts,∀ f∈c.links,f.height≤e.height := by
      intro c mem
      obtain ⟨old,_,rfl⟩ := List.mem_map.mp mem
      apply normalize_bound choose proper old.val e.height
      exact fun f mem => order.2.2 f (children_links l r e old.val ((proper _).mem_iff.mp old.property) mem)
    rw [normalize]
    change (bundle e.height (.leaf (first l)) ts).Ordered
    cases shape : ts with
    | nil => exact (nonempty shape).elim
    | cons head tail =>
      exact weld_ordered e.height head tail
        (by simpa only [shape] using each) (by simpa only [shape] using small)
termination_by size t
decreasing_by
  subst_vars
  exact children_size _ _ ((proper _).mem_iff.mp old.property)

end Linear
end UndirectedSSSP.NativeLevelGroups
