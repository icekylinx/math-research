import HeapConsolidation

/-! Extract the current minimum, promote exactly its child row, and
consolidate the surviving roots. The next selected root is minimal among
all remaining live keys, including those that were not scanned. -/
namespace UndirectedSSSP.HeapDeleteMin

open HandledHeap HeapConsolidation

variable {n : Nat} {W : Type*}

private def write (a : Vector A n) (i : Site n) (v : A) : Vector A n :=
  a.set i.val v i.isLt

@[simp] private theorem get_write (a : Vector A n) (i j : Site n) (v : A) :
    (write a i v).get j=if j=i then v else a.get j := by
  by_cases same : j=i
  · subst j
    exact (Vector.getElem_set_self i.isLt).trans (by simp)
  · have ne : i.val≠j.val := fun e => same (Fin.ext e.symm)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne i.isLt j.isLt ne

private def writeAt (a : Vector A n) (i : Option (Site n)) (v : A) : Vector A n :=
  match i with
  | none => a
  | some j => write a j v

/-- Detach one root with two neighbor writes. Its child head and degree are
kept until the children have been promoted. -/
def removeRoot (h : Forest n) (x : Site n) : Forest n :=
  let left := h.left.get x
  let right := h.right.get x
  { h with
    live := write h.live x false
    left := write (writeAt h.left right left) x none
    right := write (writeAt h.right left right) x none
    marked := write h.marked x false
    firstRoot := if left.isNone then right else h.firstRoot }

def promote (h : Forest n) (x : Site n) : List (Site n) → Forest n
  | [] => h
  | c::cs => promote (cut h c x) x cs

@[simp] theorem promote_live (h : Forest n) (x : Site n) (children : List (Site n)) :
    (promote h x children).live=h.live := by
  induction children generalizing h with
  | nil => rfl
  | cons c cs ih => exact ih (cut h c x)

theorem promote_parent (h : Forest n) (x y : Site n) (children : List (Site n)) :
    (promote h x children).parent.get y=(if y∈children then none else h.parent.get y) := by
  induction children generalizing h with
  | nil => simp [promote]
  | cons c cs ih =>
    rw [promote,ih,cut_parent]
    by_cases eq : y=c <;> by_cases mem : y∈cs <;> simp [eq,mem]

theorem promote_degree (h : Forest n) (x : Site n) (children : List (Site n)) :
    (promote h x children).degree.get x = h.degree.get x-children.length := by
  induction children generalizing h with
  | nil => simp [promote]
  | cons c cs ih =>
    have one := (cut_links h c x x).2.2.2
    simp only [eq_self,ite_true] at one
    rw [promote,ih,one]
    simp only [List.length_cons]
    omega

def inputs (h : Forest n) (x : Site n) : List (Site n) :=
  (readRow h h.firstRoot n).filter (fun v => decide (v≠x)) ++ readChildren h x

def afterPromotion (h : Forest n) (x : Site n) : Forest n :=
  promote (removeRoot h x) x (readChildren h x)

def remainingKeys (h : Queue n W) (x : Site n) : Vector (Option W) n := write h.key x none

@[simp] theorem remainingKey (h : Queue n W) (x y : Site n) :
    (remainingKeys h x).get y=if y=x then none else h.key.get y := by simp [remainingKeys]

@[simp] theorem promotionLive (h : Forest n) (x y : Site n) :
    (afterPromotion h x).live.get y=if y=x then false else h.live.get y := by
  simp [afterPromotion,removeRoot]

theorem promotionParent (h : Forest n) (x y : Site n) :
    (afterPromotion h x).parent.get y=if y∈readChildren h x then none else h.parent.get y :=
  promote_parent (removeRoot h x) x y (readChildren h x)

section Order

variable [LinearOrder W]

/-- The cached minimum must be a root. Its child row and the physical root
row are exact, duplicate-free enumerations. The parent ranking and key order
provide the least-root certificate for handles outside those rows. -/
structure Ready (h : Queue n W) (x : Site n) : Prop where
  root : Root h.forest x
  parents : Parents h.forest
  ordered : HeapOrdered h
  keyLive : ∀ v, h.forest.live.get v=true ↔ ∃ k, h.key.get v=some k
  rootRow : ∀ v, v∈readRow h.forest h.forest.firstRoot n ↔ Root h.forest v
  rootUnique : (readRow h.forest h.forest.firstRoot n).Nodup
  childRow : ∀ v, v∈readChildren h.forest x ↔ h.forest.live.get v=true ∧ h.forest.parent.get v=some x
  childUnique : (readChildren h.forest x).Nodup
  childDegree : (readChildren h.forest x).length=h.forest.degree.get x

theorem input_iff {h : Queue n W} {x : Site n} (r : Ready h x) (y : Site n) :
    y∈inputs h.forest x ↔ Root (afterPromotion h.forest x) y := by
  by_cases same : y=x
  · subst y
    have notChild : x∉readChildren h.forest x := by
      intro child
      have edge := ((r.childRow x).mp child).2
      rw [r.root.2] at edge
      cases edge
    simp [inputs,notChild,Root]
  · simp only [inputs,List.mem_append,List.mem_filter,decide_eq_true_eq,same,
      r.rootRow,r.childRow,Root,promotionLive,promotionParent]
    by_cases child : y∈readChildren h.forest x
    · have live := ((r.childRow y).mp child).1
      simp [live,((r.childRow y).mp child).2]
    · have nc := mt (r.childRow y).mpr child
      simp [nc,same]

theorem inputs_unique {h : Queue n W} {x : Site n} (r : Ready h x) : (inputs h.forest x).Nodup := by
  unfold inputs
  apply List.pairwise_append.mpr
  refine ⟨r.rootUnique.filter _,r.childUnique,?_⟩
  intro a ha y hy equal
  subst y
  have root := (r.rootRow a).mp (List.mem_filter.mp ha).1
  have other := (r.childRow a).mp hy
  rw [root.2] at other
  cases other.2

theorem input_count {h : Queue n W} {x : Site n} (r : Ready h x) :
    (inputs h.forest x).length = (readRow h.forest h.forest.firstRoot n).length-1 + h.forest.degree.get x := by
  have filter : (fun v : Site n => decide (v≠x)) = (· != x) := by
    funext v
    by_cases eq : v=x <;> simp [eq]
  have found := (r.rootRow x).mpr r.root
  simp only [inputs,List.length_append,filter,←r.rootUnique.erase_eq_filter x,List.length_erase_of_mem found,
    r.childDegree]

theorem afterPromotion_reset_degree {h : Queue n W} {x : Site n} (r : Ready h x) :
    (afterPromotion h.forest x).degree.get x=0 := by
  rw [afterPromotion,promote_degree,r.childDegree]
  exact Nat.sub_self _

theorem afterPromotion_parents {h : Queue n W} {x : Site n} (r : Ready h x) :
    Parents (afterPromotion h.forest x) := by
  have prev (a p : Site n) (edge : (afterPromotion h.forest x).parent.get a=some p) :
      h.forest.parent.get a=some p := by
    rw [promotionParent] at edge
    by_cases child : a∈readChildren h.forest x <;> simp_all
  obtain ⟨height,small,order⟩ := r.parents.ranking
  refine ⟨?_,⟨height,small,fun a p e => order a p (prev a p e)⟩⟩
  intro a p alive edge
  have was : h.forest.live.get a=true := by
    rw [promotionLive] at alive
    split at alive <;> simp_all
  have old := prev a p edge
  have different : p≠x := by
    intro eq
    subst p
    have child := (r.childRow a).mpr ⟨was,old⟩
    rw [promotionParent,ite_eq_left child] at edge
    cases edge
  simpa [different] using r.parents.liveParent a p was old

/-- Every remaining live handle has an input root with no larger key.
Walk up the old parent chain and stop before the deleted root. -/
theorem root_below {h : Queue n W} {x y : Site n} (r : Ready h x)
    (live : h.forest.live.get y=true) (different : y≠x) :
    ∃ v∈inputs h.forest x, NoLarger (remainingKeys h x) v y := by
  obtain ⟨height,small,parents⟩ := r.parents.ranking
  have ascend : ∀ level y, height y=level → h.forest.live.get y=true → y≠x →
      ∃ v∈inputs h.forest x, NoLarger (remainingKeys h x) v y := by
    intro level
    induction level using Nat.strong_induction_on with
    | ind level ih =>
      intro y atLevel ly different
      cases edge : h.forest.parent.get y with
      | none =>
        have root := (r.rootRow y).mpr ⟨ly,edge⟩
        exact ⟨y,by simp [inputs,root,different],NoLarger.refl _ _⟩
      | some p =>
        by_cases same : p=x
        · have ready := (r.childRow y).mpr ⟨ly,same ▸ edge⟩
          exact ⟨y,by simp [inputs,ready],NoLarger.refl _ _⟩
        · have lp := r.parents.liveParent y p ly edge
          have lower : height p<level := atLevel ▸ parents y p edge
          obtain ⟨root,mem,leRoot⟩ := ih (height p) lower p rfl lp same
          obtain ⟨k,hp⟩ := (r.keyLive p).mp lp
          refine ⟨root,mem,leRoot.trans ?_⟩
          intro w new
          have old : h.key.get y=some w := by simpa [different] using new
          exact ⟨k,by simpa [same] using hp,r.ordered y p w k edge old hp⟩
  exact ascend (height y) y rfl live different

theorem place_live (keys : Vector (Option W) n) (s : State n b) (x : Site n) (fuel : Nat) :
    (place keys s x fuel).state.forest.live=s.forest.live := by
  induction fuel generalizing s x with
  | zero => rfl
  | succ fuel ih =>
    by_cases ok : s.forest.degree.get x<b
    · let i : Fin b := ⟨s.forest.degree.get x,ok⟩
      cases row : s.buckets.get i with
      | none => simp [place,ok,show (⟨s.forest.degree.get x,ok⟩ : Fin b)=i from rfl,row]
      | some y =>
        let both := pair keys x y
        let next : State n b := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        have same : next.forest.live=s.forest.live := rfl
        have read := (ih next both.1).trans same
        simpa [place,ok,show (⟨s.forest.degree.get x,ok⟩ : Fin b)=i from rfl,row,next,both] using read
    · simp [place,ok]

theorem collect_live (keys : Vector (Option W) n) (s : State n b) (roots : List (Site n)) :
    (collect keys s roots).state.forest.live=s.forest.live := by
  induction roots generalizing s with
  | nil => rfl
  | cons x xs ih =>
    let first := place keys s x (b+1)
    exact (ih first.state).trans (place_live keys s x (b+1))

def plan (h : Queue n W) (x : Site n) (capacity : Nat) : Batch n capacity :=
  let group := readChildren h.forest x
  let survivors := (readRow h.forest h.forest.firstRoot n).filter (fun v => decide (v≠x))
  let topology := promote (removeRoot h.forest x) x group
  collect (remainingKeys h x) ⟨topology,Vector.replicate capacity none⟩ (survivors++group)

theorem plan_roots {h : Queue n W} {x : Site n} (r : Ready h x) (capacity : Nat) :
    ValidBuckets (plan h x capacity).state ∧ ∀ y∈(plan h x capacity).candidates,
      Root (plan h x capacity).state.forest y := by
  have inv : ValidBuckets (plan h x capacity).state ∧ ∀ v∈(plan h x capacity).extra,
      Root (plan h x capacity).state.forest v := by
    refine collect_roots _ ⟨afterPromotion h.forest x,Vector.replicate capacity none⟩ _ ?_ (inputs_unique r) ?_
    · intro i y entry
      simp [Vector.get] at entry
    · intro y mem
      refine ⟨(input_iff r y).mp mem,?_⟩
      rintro ⟨i,entry⟩
      simp [Vector.get] at entry
  refine ⟨inv.1,?_⟩
  intro y mem
  rcases ((plan h x capacity).candidates_mem y).mp mem with early | ⟨i,row⟩
  · exact inv.2 y early
  · exact (inv.1 i y row).1

theorem plan_live (h : Queue n W) (x y : Site n) (capacity : Nat) :
    (plan h x capacity).state.forest.live.get y=if y=x then false else h.forest.live.get y := by
  have storage := collect_live (remainingKeys h x) ⟨afterPromotion h.forest x,Vector.replicate capacity none⟩
    (inputs h.forest x)
  exact (congrArg (fun a => a.get y) storage).trans (promotionLive h.forest x y)

theorem plan_links (h : Queue n W) (x : Site n) (capacity : Nat) :
    (plan h x capacity).links + occupied (plan h x capacity).state.buckets +
      (plan h x capacity).extra.length = (inputs h.forest x).length := by
  have zero : occupied (Vector.replicate capacity none : Buckets n capacity)=0 := by
    simp [occupied,Vector.get]
  simpa only [plan,afterPromotion,inputs,zero,Nat.zero_add] using
    collect_count (remainingKeys h x) ⟨afterPromotion h.forest x,Vector.replicate capacity none⟩
      (inputs h.forest x)

def finish (h : Queue n W) (x : Site n) (capacity : Nat) : Queue n W :=
  let done := plan h x capacity
  ⟨done.state.forest,remainingKeys h x,done.minimum (remainingKeys h x)⟩

theorem finish_minimum {h : Queue n W} {x : Site n} (r : Ready h x) (capacity : Nat) :
    Minimum (finish h x capacity).key (finish h x capacity).minimum := by
  let done := plan h x capacity
  let keys := remainingKeys h x
  have below (v : Site n) (k : W) (row : keys.get v=some k) :
      ∃ y∈done.candidates, NoLarger keys y v := by
    have away : v≠x := by
      intro same
      simp [keys,same] at row
    have old : h.key.get v=some k := by simpa [keys,away] using row
    have live := (r.keyLive v).mpr ⟨k,old⟩
    obtain ⟨u,source,lower⟩ := root_below r live away
    obtain ⟨y,record,belowRoot⟩ := collect_min keys
      ⟨afterPromotion h.forest x,Vector.replicate capacity none⟩ (inputs h.forest x) u (Or.inl source)
    exact ⟨y,(done.candidates_mem y).mpr record,belowRoot.trans lower⟩
  have bh := best_spec keys done.candidates
  change Minimum keys (best keys done.candidates)
  cases hm : best keys done.candidates with
  | none =>
    change ∀ v, keys.get v=none
    have empty : done.candidates=[] := by simpa [hm] using bh
    intro v
    cases hv : keys.get v with
    | none => rfl
    | some k =>
      obtain ⟨y,mem,_⟩ := below v k hv
      simp [empty] at mem
  | some y =>
    have exactBest : y∈done.candidates ∧ ∀ v∈done.candidates, NoLarger keys y v := by simpa [hm] using bh
    have root := (plan_roots r capacity).2 y exactBest.1
    have live := root.1
    rw [plan_live h x y capacity] at live
    have diff : y≠x := by intro eq; simp [eq] at live
    have was : h.forest.live.get y=true := by simpa [diff] using live
    obtain ⟨w,row⟩ := (r.keyLive y).mp was
    have read : keys.get y=some w := by simpa [keys,diff] using row
    refine ⟨w,read,?_⟩
    intro v k hv
    obtain ⟨j,mem,lower⟩ := below v k hv
    obtain ⟨w',new,minimal⟩ := (NoLarger.trans (exactBest.2 j mem) lower) k hv
    exact Option.some.inj (read.symm.trans new) ▸ minimal

structure Deleted (n : Nat) (W : Type*) where
  handle : Site n
  weight : W
  remaining : Queue n W

def deleteMin (h : Queue n W) (capacity : Nat) : Option (Deleted n W) :=
  match h.minimum with
  | none => none
  | some x => (h.key.get x).map fun w => ⟨x,w,finish h x capacity⟩

theorem deleteMin_exact {h : Queue n W} {x : Site n} {w : W} (capacity : Nat)
    (head : h.minimum=some x) (weight : h.key.get x=some w) (least : Minimum h.key h.minimum)
    (r : Ready h x) :
    deleteMin h capacity=some ⟨x,w,finish h x capacity⟩ ∧
      (∀ y v, h.key.get y=some v → w≤v) ∧
      Minimum (finish h x capacity).key (finish h x capacity).minimum := by
  refine ⟨by simp [deleteMin,head,weight],?_,finish_minimum r capacity⟩
  rw [head] at least
  obtain ⟨k,read,lower⟩ := least
  have eq : k=w := Option.some.inj (read.symm.trans weight)
  exact eq ▸ lower

end Order

end UndirectedSSSP.HeapDeleteMin
