import GroupingFIFO
import Mathlib.Data.List.Nodup

/-! Direct-address growth for ordered grouping. Leaf arrays cache the current
interval and size. When a leaf splits, its slot becomes the fork and only the
vertices in the two new leaves need new addresses. -/

namespace UndirectedSSSP.IndexedGroupingGrowth

open SSSP.OrderedGrouping.Comparison

variable {n : Nat}

inductive Status where
  | excluded
  | free
  | resident (slot : Nat)
  deriving DecidableEq, Repr

structure Leaf (n : Nat) where
  block : Block (Fin n)
  size : Nat
  length_eq : block.members.length=size

inductive Node (n : Nat) where
  | leaf (contents : Leaf n)
  | fork (pivot : Fin n) (left right : Nat)

structure State (n : Nat) where
  nodes : Array (Node n)
  owners : Vector Status n

private def hasSite (node : Option (Node n)) (x : Fin n) : Prop :=
  ∃ b, node=some (.leaf b) ∧ x∈b.block.members

@[simp] private theorem hasSite_leaf (b : Leaf n) (x : Fin n) :
    hasSite (some (.leaf b)) x ↔ x∈b.block.members := by simp [hasSite]

@[simp] private theorem hasSite_fork (p : Fin n) (a b : Nat) (x : Fin n) :
    ¬hasSite (some (.fork p a b)) x := by simp [hasSite]

def State.Owns (s : State n) : Prop :=
  ∀ x i, s.owners.get x = .resident i ↔ hasSite s.nodes[i]? x

private def setOwner (tag : Status) (x : Fin n) (table : Vector Status n) : Vector Status n :=
  table.set x.val tag x.isLt

private theorem setOwner_get (tag : Status) (x y : Fin n) (a : Vector Status n) :
    (setOwner tag x a).get y = if x=y then tag else a.get y := by
  by_cases same : x=y
  · subst y
    rw [ite_eq_left rfl]
    exact Vector.getElem_set_self _
  · rw [ite_eq_right same]
    exact Vector.getElem_set_ne x.isLt y.isLt (fun eq => same (Fin.ext eq))

private def paint (tag : Status) (xs : List (Fin n)) (a : Vector Status n) : Vector Status n :=
  xs.foldr (setOwner tag) a

private theorem paint_get (tag : Status) (xs : List (Fin n)) (a : Vector Status n) (x : Fin n) :
    (paint tag xs a).get x = if x∈xs then tag else a.get x := by
  induction xs with
  | nil => simp [paint]
  | cons y ys ih =>
    change (setOwner tag y (paint tag ys a)).get x = _
    rw [setOwner_get,ih]
    by_cases same : y=x
    · subst y
      simp
    · simp [same,Ne.symm same]

def initial (seeds : List (Fin n)) : State n :=
  ⟨#[],paint .free seeds (Vector.replicate n .excluded)⟩

theorem initial_owns (seeds : List (Fin n)) : (initial seeds).Owns := by
  intro x i
  change (paint .free seeds (Vector.replicate n .excluded)).get x = .resident i ↔ _
  rw [paint_get]
  have empty : (Vector.replicate n Status.excluded).get x = .excluded := Vector.getElem_replicate x.isLt
  by_cases mem : x∈seeds <;> simp [initial,mem,empty,hasSite]

private def Leaf.add (b : Leaf n) (y : Fin n) : Leaf n :=
  ⟨⟨b.block.lower,b.block.upper,y::b.block.members⟩,b.size+1,by simp [b.length_eq]⟩

private def Leaf.singleton (y : Fin n) : Leaf n := ⟨⟨none,none,[y]⟩,1,rfl⟩

def start (s : State n) (y : Fin n) : State n :=
  ⟨s.nodes.push (.leaf (Leaf.singleton y)),setOwner (.resident s.nodes.size) y s.owners⟩

structure Selected (n : Nat) where
  slot : Nat
  contents : Leaf n

structure Candidate (n : Nat) where
  found : Option (Selected n)
  reads : Nat
  comparisons : Nat

/-- Check a queued incidence using the two vertex slots and at most one leaf
slot. The key comparisons are the two stored endpoint tests of the interval. -/
def candidate (lt : Less (Fin n)) (s : State n) (x y : Fin n) : Candidate n :=
  match s.owners.get y with
  | .free =>
    match s.owners.get x with
    | .resident i =>
      match s.nodes[i]? with
      | some (.leaf b) =>
        ⟨if b.block.inside lt y then some ⟨i,b⟩ else none,3,
          b.block.lower.isSome.toNat + b.block.upper.isSome.toNat⟩
      | _ => ⟨none,3,0⟩
    | _ => ⟨none,2,0⟩
  | _ => ⟨none,1,0⟩

theorem candidate_counts (lt : Less (Fin n)) (s : State n) (x y : Fin n) :
    (candidate lt s x y).reads ≤ 3 ∧ (candidate lt s x y).comparisons ≤ 2 := by
  unfold candidate
  split
  · split
    · split
      · rename_i b _
        have low : b.block.lower.isSome.toNat ≤ 1 := by cases b.block.lower <;> simp
        have high : b.block.upper.isSome.toNat ≤ 1 := by cases b.block.upper <;> simp
        change 3 ≤ 3 ∧ b.block.lower.isSome.toNat+b.block.upper.isSome.toNat ≤ 2
        exact ⟨Nat.le_refl _,by omega⟩
      · simp
    · simp
  · simp

theorem candidate_sound (lt : Less (Fin n)) (s : State n) (x y : Fin n) (a : Selected n)
    (won : (candidate lt s x y).found=some a) :
    s.owners.get y = .free ∧ s.owners.get x = .resident a.slot ∧
      s.nodes[a.slot]?=some (.leaf a.contents) ∧ a.contents.block.inside lt y = true := by
  unfold candidate at won
  split at won
  · split at won
    · split at won
      · simp only at won
        split at won
        · cases Option.some.inj won
          exact ⟨by assumption,by assumption,by assumption,by assumption⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

private def sorted (lt : Less (Fin n)) (b : Leaf n) (y : Fin n) : List (Fin n) :=
  ordered lt (y::b.block.members)

private theorem sorted_perm (lt : Less (Fin n)) (b : Leaf n) (y : Fin n) :
    (sorted lt b y).Perm (y::b.block.members) := List.mergeSort_perm _ _

structure Split (n : Nat) where
  pivot : Fin n
  left : Leaf n
  right : Leaf n

def split (lt : Less (Fin n)) (d : Nat) (b : Leaf n) (y : Fin n) (full : b.size+1=2*d) : Split n := by
  let xs := sorted lt b y
  let pivot := xs[d]?.getD y
  have len : xs.length = 2*d := by
    change (sorted lt b y).length = 2*d
    rw [(sorted_perm lt b y).length_eq,List.length_cons,b.length_eq,full]
  refine ⟨pivot,⟨⟨b.block.lower,some pivot,xs.take d⟩,d,?_⟩,
    ⟨⟨some pivot,b.block.upper,xs.drop d⟩,d,?_⟩⟩
  · rw [List.length_take,len,Nat.min_eq_left (by omega : d ≤ 2*d)]
  · rw [List.length_drop,len]
    omega

theorem split_partition (lt : Less (Fin n)) (d : Nat) (b : Leaf n) (y : Fin n)
    (full : b.size+1=2*d) :
    ((split lt d b y full).left.block.members ++ (split lt d b y full).right.block.members).Perm
      (y::b.block.members) := by
  change ((sorted lt b y).take d ++ (sorted lt b y).drop d).Perm (y::b.block.members)
  rw [List.take_append_drop]
  exact sorted_perm lt b y

theorem split_disjoint (lt : Less (Fin n)) (d : Nat) (b : Leaf n) (y : Fin n)
    (full : b.size+1=2*d) (nd : (y::b.block.members).Nodup) {x : Fin n}
    (left : x ∈ (split lt d b y full).left.block.members) :
    x ∉ (split lt d b y full).right.block.members := by
  have both := (split_partition lt d b y full).nodup_iff.mpr nd
  exact fun right => (List.nodup_append.mp both).2.2 x left x right rfl

structure Admission (n : Nat) where
  state : State n
  writes : Nat
  slotWrites : Nat
  sortSize : Nat

private def withoutSplit (s : State n) (i : Nat) (b : Leaf n) (y : Fin n) : Admission n :=
  ⟨⟨s.nodes.setIfInBounds i (.leaf (b.add y)),setOwner (.resident i) y s.owners⟩,1,1,0⟩

private def withSplit (s : State n) (i : Nat) (parts : Split n) : State n :=
  let left := s.nodes.size
  let right := left+1
  let nodes := s.nodes.setIfInBounds i (.fork parts.pivot left right)
  ⟨(nodes.push (.leaf parts.left)).push (.leaf parts.right),
    paint (.resident left) parts.left.block.members
      (paint (.resident right) parts.right.block.members s.owners)⟩

/-- Admission uses the already selected leaf slot. A split writes the three
node slots and updates one owner per vertex in the sorted leaf. -/
def admit (lt : Less (Fin n)) (d : Nat) (s : State n) (a : Selected n) (y : Fin n) : Admission n :=
  if full : a.contents.size+1=2*d then
    let parts := split lt d a.contents y full
    ⟨withSplit s a.slot parts,parts.left.size+parts.right.size,3,a.contents.size+1⟩
  else withoutSplit s a.slot a.contents y

theorem admit_counts (lt : Less (Fin n)) (d : Nat) (s : State n) (a : Selected n) (y : Fin n) :
    let r := admit lt d s a y
    (r.writes=1 ∧ r.slotWrites=1 ∧ r.sortSize=0) ∨
      (r.writes=2*d ∧ r.slotWrites=3 ∧ r.sortSize=2*d) := by
  dsimp only [admit]
  split
  · rename_i full
    exact Or.inr ⟨by simp [split,Nat.two_mul],rfl,full⟩
  · exact Or.inl ⟨rfl,rfl,rfl⟩

theorem split_owner_read (s : State n) (i : Nat) (parts : Split n) (x : Fin n) :
    (withSplit s i parts).owners.get x =
      if x∈parts.left.block.members then .resident s.nodes.size
      else if x∈parts.right.block.members then .resident (s.nodes.size+1)
      else s.owners.get x := by
  simp [withSplit,paint_get]

private theorem old_slot_lt {s : State n} {i : Nat} {b : Leaf n}
    (h : s.nodes[i]?=some (.leaf b)) : i < s.nodes.size :=
  (Array.getElem?_eq_some_iff.mp h).choose

theorem split_slot_reads (s : State n) (i : Nat) (parts : Split n) (inBounds : i<s.nodes.size) :
    let t := withSplit s i parts
    t.nodes[i]? = some (.fork parts.pivot s.nodes.size (s.nodes.size+1)) ∧
    t.nodes[s.nodes.size]? = some (.leaf parts.left) ∧
    t.nodes[s.nodes.size+1]? = some (.leaf parts.right) := by
  dsimp only [withSplit]
  simp only [Array.getElem?_push,Array.getElem?_setIfInBounds,Array.size_push,Array.size_setIfInBounds]
  have ne1 : i ≠ s.nodes.size := by omega
  have ne2 : i ≠ s.nodes.size+1 := by omega
  simp [ne1,ne2,inBounds]

private theorem split_other_slot (s : State n) (i : Nat) (parts : Split n) (j : Nat)
    (old : j≠i) (left : j≠s.nodes.size) (right : j≠s.nodes.size+1) :
    (withSplit s i parts).nodes[j]?=s.nodes[j]? := by
  simp [withSplit,Array.getElem?_push,left,right,Ne.symm old]

private theorem owner_exists_lt (s : State n) (owns : s.Owns) {x : Fin n} {i : Nat}
    (owner : s.owners.get x=.resident i) : i<s.nodes.size := by
  obtain ⟨b,got,_⟩ := (owns x i).mp owner
  exact old_slot_lt got

theorem start_owns (s : State n) (owns : s.Owns) (y : Fin n) (free : s.owners.get y=.free) :
    (start s y).Owns := by
  intro x j
  change (setOwner (.resident s.nodes.size) y s.owners).get x = _ ↔
    hasSite (s.nodes.push (.leaf (Leaf.singleton y)))[j]? x
  rw [setOwner_get,Array.getElem?_push]
  by_cases added : j=s.nodes.size
  · subst j
    have inactive : s.owners.get x ≠ .resident s.nodes.size := by
      intro h
      exact Nat.lt_irrefl _ (owner_exists_lt s owns h)
    by_cases eq : y=x
    · subst x
      simp [Leaf.singleton]
    · simp [eq,Ne.symm eq,inactive,Leaf.singleton]
  · rw [ite_eq_right added,←owns x j]
    by_cases eq : y=x
    · subst x
      simp [free,Ne.symm added]
    · simp [eq]

private theorem withoutSplit_owns (s : State n) (owns : s.Owns) {i : Nat} {b : Leaf n} {y : Fin n}
    (got : s.nodes[i]?=some (.leaf b)) (free : s.owners.get y=.free) :
    (withoutSplit s i b y).state.Owns := by
  intro x j
  change (setOwner (.resident i) y s.owners).get x = _ ↔
    hasSite (s.nodes.setIfInBounds i (.leaf (b.add y)))[j]? x
  rw [setOwner_get,Array.getElem?_setIfInBounds]
  by_cases slot : i=j
  · subst j
    have old := owns x i
    rw [got,hasSite_leaf] at old
    simp only [ite_eq_left (old_slot_lt got),Leaf.add]
    by_cases eq : y=x
    · subst x
      simp
    · simpa [eq,Ne.symm eq] using old
  · rw [ite_eq_right slot,←owns x j]
    by_cases eq : y=x
    · subst x
      simp [free,slot]
    · simp [eq]

private theorem withSplit_owns (lt : Less (Fin n)) (d : Nat) (s : State n) (owns : s.Owns)
    {i : Nat} {b : Leaf n} {y : Fin n} (got : s.nodes[i]?=some (.leaf b))
    (free : s.owners.get y=.free) (nd : b.block.members.Nodup) (full : b.size+1=2*d) :
    (withSplit s i (split lt d b y full)).Owns := by
  let parts := split lt d b y full
  have iLt := old_slot_lt got
  have slots := split_slot_reads s i parts iLt
  have nd' : (y::b.block.members).Nodup := by
    apply List.nodup_cons.mpr ⟨?_,nd⟩
    intro bad
    have before := (owns y i).mpr ⟨b,got,bad⟩
    rw [free] at before
    contradiction
  intro x j
  change (withSplit s i parts).owners.get x = .resident j ↔ hasSite (withSplit s i parts).nodes[j]? x
  rw [split_owner_read]
  have merged : (x∈parts.left.block.members ∨ x∈parts.right.block.members) ↔
      (x=y ∨ x∈b.block.members) := by
    rw [←List.mem_append,←List.mem_cons]
    exact (split_partition lt d b y full).mem_iff
  have outside : s.owners.get x ≠ .resident i ∨ x∈parts.left.block.members ∨ x∈parts.right.block.members := by
    by_cases old : s.owners.get x=.resident i
    · have oldMem := (owns x i).mp old
      rw [got,hasSite_leaf] at oldMem
      exact .inr (merged.mpr (.inr oldMem))
    · exact .inl old
  have moved : x∈parts.left.block.members ∨ x∈parts.right.block.members →
      s.owners.get x=.free ∨ s.owners.get x=.resident i := by
    intro changed
    rcases merged.mp changed with rfl | other
    · exact .inl free
    · exact .inr ((owns x i).mpr ⟨b,got,other⟩)
  by_cases jLeft : j=s.nodes.size
  · subst j
    rw [slots.2.1,hasSite_leaf]
    by_cases mem : x∈parts.left.block.members
    · simp [mem]
    · have notOld : s.owners.get x ≠ .resident s.nodes.size := by
        intro old
        exact Nat.lt_irrefl _ (owner_exists_lt s owns old)
      by_cases memRight : x∈parts.right.block.members <;> simp [mem,memRight,notOld]
  · by_cases jRight : j=s.nodes.size+1
    · subst j
      rw [slots.2.2,hasSite_leaf]
      by_cases mem : x∈parts.left.block.members
      · have noRight : x∉parts.right.block.members := split_disjoint lt d b y full nd' mem
        simp [mem,noRight]
      · have notOld : s.owners.get x ≠ .resident (s.nodes.size+1) := by
          intro old
          have lt := owner_exists_lt s owns old
          omega
        by_cases memRight : x∈parts.right.block.members <;> simp [mem,memRight,notOld]
    · by_cases target : j=i
      · subst j
        rw [slots.1]
        have noL : s.nodes.size ≠ i := by omega
        have noR : s.nodes.size+1 ≠ i := by omega
        rcases outside with stays | mem | mem
        · by_cases l : x∈parts.left.block.members <;> by_cases r : x∈parts.right.block.members <;>
            simp [l,r,noL,noR,stays]
        · simp [mem,noL]
        · by_cases l : x∈parts.left.block.members <;> simp [l,mem,noL,noR]
      · rw [split_other_slot s i parts j target jLeft jRight,←owns x j]
        have notOther (h : x∈parts.left.block.members ∨ x∈parts.right.block.members) :
            s.owners.get x ≠ .resident j := by
          rcases moved h with e | e
          · simp [e]
          · simp [e,Ne.symm target]
        by_cases l : x∈parts.left.block.members
        · simp [l,Ne.symm jLeft,notOther (.inl l)]
        · by_cases r : x∈parts.right.block.members
          · simp [l,r,Ne.symm jRight,notOther (.inr r)]
          · simp [l,r]

theorem admit_owns (lt : Less (Fin n)) (d : Nat) (s : State n) (owns : s.Owns)
    (a : Selected n) (y : Fin n) (got : s.nodes[a.slot]?=some (.leaf a.contents))
    (free : s.owners.get y=.free) (nd : a.contents.block.members.Nodup) : (admit lt d s a y).state.Owns := by
  unfold admit
  split
  · exact withSplit_owns lt d s owns got free nd ‹_›
  · exact withoutSplit_owns s owns got free

structure State.Valid (s : State n) : Prop where
  owns : s.Owns
  distinct : ∀ {i : Nat} {b : Leaf n}, s.nodes[i]?=some (.leaf b) → b.block.members.Nodup

theorem initial_valid (seeds : List (Fin n)) : (initial seeds).Valid := by
  refine ⟨initial_owns seeds,?_⟩
  intro i b got
  simp [initial] at got

theorem start_valid (s : State n) (good : s.Valid) (y : Fin n) (free : s.owners.get y=.free) :
    (start s y).Valid := by
  refine ⟨start_owns s good.owns y free,?_⟩
  intro i b got
  change (s.nodes.push (.leaf (Leaf.singleton y)))[i]? = _ at got
  rw [Array.getElem?_push] at got
  split at got
  · cases Node.leaf.inj (Option.some.inj got)
    simp [Leaf.singleton]
  · exact good.distinct got

theorem admit_valid (lt : Less (Fin n)) (d : Nat) (s : State n) (good : s.Valid)
    (a : Selected n) (y : Fin n) (got : s.nodes[a.slot]?=some (.leaf a.contents))
    (free : s.owners.get y=.free) : (admit lt d s a y).state.Valid := by
  have nd := good.distinct got
  refine ⟨admit_owns lt d s good.owns a y got free nd,?_⟩
  have fresh : y∉a.contents.block.members := by
    intro mem
    have bad := (good.owns y a.slot).mpr ⟨_,got,mem⟩
    rw [free] at bad
    contradiction
  intro i b read
  unfold admit at read
  split at read
  · rename_i full
    let parts := split lt d a.contents y full
    have newNodes := split_slot_reads s a.slot parts (old_slot_lt got)
    have pairND := List.nodup_append.mp ((split_partition lt d a.contents y full).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨fresh,nd⟩))
    change (withSplit s a.slot parts).nodes[i]?=some (.leaf b) at read
    by_cases eq : i=a.slot
    · subst i
      rw [newNodes.1] at read
      cases read
    · by_cases left : i=s.nodes.size
      · subst i
        rw [newNodes.2.1] at read
        cases Node.leaf.inj (Option.some.inj read)
        exact pairND.1
      · by_cases right : i=s.nodes.size+1
        · subst i
          rw [newNodes.2.2] at read
          cases Node.leaf.inj (Option.some.inj read)
          exact pairND.2.1
        · exact good.distinct ((split_other_slot s a.slot parts i eq left right).symm.trans read)
  · change (s.nodes.setIfInBounds a.slot (.leaf (a.contents.add y)))[i]? = _ at read
    rw [Array.getElem?_setIfInBounds] at read
    by_cases equal : a.slot=i
    · rw [ite_eq_left equal,ite_eq_left (old_slot_lt got)] at read
      cases Node.leaf.inj (Option.some.inj read)
      exact List.nodup_cons.mpr ⟨fresh,nd⟩
    · exact good.distinct (by simpa [equal] using read)

open GroupingFIFO (Queue)

structure Drained (n : Nat) where
  state : State n
  fuel : Nat
  pops : Nat
  reads : Nat
  comparisons : Nat
  splits : Nat
  splitWrites : Nat

private def splitEvent (a : Admission n) : Nat := if a.slotWrites=3 then 1 else 0

private def splitWriteCharge (a : Admission n) : Nat := if a.slotWrites=3 then a.writes else 0

private theorem admission_tally (lt : Less (Fin n)) (d : Nat) (s : State n) (a : Selected n) (y : Fin n) :
    let r := admit lt d s a y
    r.state.nodes.size = s.nodes.size+2*splitEvent r ∧
      splitWriteCharge r = 2*d*splitEvent r ∧ r.sortSize = splitWriteCharge r ∧
      splitEvent r = (if a.contents.size+1=2*d then 1 else 0) := by
  dsimp only [admit]
  split <;> simp [splitEvent,splitWriteCharge,withSplit,withoutSplit,split,Nat.two_mul, *]

/-- Continue with the existing two-list FIFO after a constant-time owner
lookup. Successful admissions append the new resident's incidence row. -/
def drain (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat) :
    Nat → State n → Queue (Fin n × Fin n) → Drained n
  | 0, s, _ => ⟨s,0,0,0,0,0,0⟩
  | fuel+1, s, todo =>
    match todo.pop with
    | none => ⟨s,fuel+1,0,0,0,0,0⟩
    | some ((x,y),rest) =>
      let test := candidate lt s x y
      let next := match test.found with
        | none => (s,rest,0,0)
        | some b =>
          let step := admit lt d s b y
          (step.state,rest.push (row adj y),splitEvent step,splitWriteCharge step)
      let result := drain lt adj d fuel next.1 next.2.1
      ⟨result.state,result.fuel,result.pops+1,result.reads+test.reads,
        result.comparisons+test.comparisons,result.splits+next.2.2.1,result.splitWrites+next.2.2.2⟩

theorem drain_valid (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d fuel : Nat)
    (s : State n) (todo : Queue (Fin n × Fin n)) (good : s.Valid) : (drain lt adj d fuel s todo).state.Valid := by
  induction fuel generalizing s todo with
  | zero => exact good
  | succ fuel ih =>
    cases q : todo.pop with
    | none => simpa [drain,q] using good
    | some popped =>
      obtain ⟨⟨x,y⟩,rest⟩ := popped
      cases h : (candidate lt s x y).found with
      | none => simpa [drain,q,h] using ih s rest good
      | some b =>
        have valid := candidate_sound lt s x y b h
        have child := admit_valid lt d s good b y valid.2.2.1 valid.1
        simpa [drain,q,h] using ih (admit lt d s b y).state (rest.push (row adj y)) child

theorem drain_counts (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d fuel : Nat)
    (s : State n) (todo : Queue (Fin n × Fin n)) :
    let r := drain lt adj d fuel s todo
    r.pops+r.fuel ≤ fuel ∧ r.reads ≤ 3*r.pops ∧ r.comparisons ≤ 2*r.pops := by
  induction fuel generalizing s todo with
  | zero => simp [drain]
  | succ fuel ih =>
    cases q : todo.pop with
    | none => simp [drain,q]
    | some popped =>
      obtain ⟨⟨x,y⟩,rest⟩ := popped
      obtain ⟨reads,comparisons⟩ := candidate_counts lt s x y
      cases h : (candidate lt s x y).found with
      | none =>
        obtain ⟨used,ra,ca⟩ := ih s rest
        simp only [drain,q,h]
        omega
      | some b =>
        obtain ⟨used,ra,ca⟩ := ih (admit lt d s b y).state (rest.push (row adj y))
        simp only [drain,q,h]
        omega

theorem drain_allocation (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d fuel : Nat)
    (s : State n) (todo : Queue (Fin n × Fin n)) :
    let r := drain lt adj d fuel s todo
    r.state.nodes.size=s.nodes.size+2*r.splits ∧ r.splitWrites=2*d*r.splits := by
  induction fuel generalizing s todo with
  | zero => simp [drain]
  | succ fuel ih =>
    cases q : todo.pop with
    | none => simp [drain,q]
    | some popped =>
      obtain ⟨⟨x,y⟩,rest⟩ := popped
      cases h : (candidate lt s x y).found with
      | none => simpa [drain,q,h] using ih s rest
      | some a =>
        let step := admit lt d s a y
        let later := drain lt adj d fuel step.state (rest.push (row adj y))
        obtain ⟨slots,charged,_,_⟩ := admission_tally lt d s a y
        obtain ⟨size,writes⟩ := ih step.state (rest.push (row adj y))
        simp only [drain,q,h,Nat.mul_add]
        change later.state.nodes.size = step.state.nodes.size+2*later.splits at size
        change step.state.nodes.size = s.nodes.size+2*splitEvent step at slots
        change later.state.nodes.size = s.nodes.size+(2*later.splits+2*splitEvent step) ∧
          later.splitWrites+splitWriteCharge step = 2*d*later.splits+2*d*splitEvent step
        constructor
        · rw [size,slots]
          omega
        · exact congrArg₂ Nat.add writes charged

structure Grown (n : Nat) where
  state : State n
  roots : List Nat
  fuel : Nat
  pops : Nat
  reads : Nat
  comparisons : Nat
  splits : Nat
  splitWrites : Nat

/-- Visit the original seed order once. Resident entries skip seeds claimed by
earlier regions, and each region receives the remaining global incidence fuel. -/
def regions (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat) :
    List (Fin n) → Nat → State n → Grown n
  | [], fuel, s => ⟨s,[],fuel,0,0,0,0,0⟩
  | x::xs, fuel, s =>
    if s.owners.get x = .free then
      let root := s.nodes.size
      let formed := drain lt adj d fuel (start s x) ⟨row adj x,[]⟩
      let later := regions lt adj d xs formed.fuel formed.state
      ⟨later.state,root::later.roots,later.fuel,formed.pops+later.pops,
        formed.reads+later.reads,formed.comparisons+later.comparisons,
        formed.splits+later.splits,formed.splitWrites+later.splitWrites⟩
    else regions lt adj d xs fuel s

theorem regions_valid (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat)
    (seeds : List (Fin n)) (fuel : Nat) (s : State n) (good : s.Valid) :
    (regions lt adj d seeds fuel s).state.Valid := by
  induction seeds generalizing fuel s with
  | nil => exact good
  | cons x xs ih =>
    unfold regions
    split
    · rename_i free
      exact ih _ _ (drain_valid lt adj d fuel _ _ (start_valid s good x free))
    · exact ih fuel s good

theorem regions_counts (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat)
    (seeds : List (Fin n)) (fuel : Nat) (s : State n) :
    let r := regions lt adj d seeds fuel s
    r.pops+r.fuel ≤ fuel ∧ r.reads ≤ 3*r.pops ∧ r.comparisons ≤ 2*r.pops := by
  induction seeds generalizing fuel s with
  | nil => simp [regions]
  | cons x xs ih =>
    dsimp only [regions]
    split
    · let current := drain lt adj d fuel (start s x) ⟨row adj x,[]⟩
      let later := regions lt adj d xs current.fuel current.state
      obtain ⟨used,ra,ca⟩ := drain_counts lt adj d fuel (start s x) ⟨row adj x,[]⟩
      obtain ⟨remaining,rb,cb⟩ := ih current.fuel current.state
      change current.pops+current.fuel ≤ fuel at used
      change current.reads ≤ 3*current.pops at ra
      change current.comparisons ≤ 2*current.pops at ca
      change later.pops+later.fuel ≤ current.fuel at remaining
      change later.reads ≤ 3*later.pops at rb
      change later.comparisons ≤ 2*later.pops at cb
      change (current.pops+later.pops)+later.fuel ≤ fuel ∧
        current.reads+later.reads ≤ 3*(current.pops+later.pops) ∧
        current.comparisons+later.comparisons ≤ 2*(current.pops+later.pops)
      omega
    · exact ih fuel s

theorem regions_allocation (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat)
    (seeds : List (Fin n)) (fuel : Nat) (s : State n) :
    let r := regions lt adj d seeds fuel s
    r.state.nodes.size=s.nodes.size+r.roots.length+2*r.splits ∧ r.splitWrites=2*d*r.splits := by
  induction seeds generalizing fuel s with
  | nil => simp [regions]
  | cons x xs ih =>
    dsimp only [regions]
    split
    · let current := drain lt adj d fuel (start s x) ⟨row adj x,[]⟩
      let later := regions lt adj d xs current.fuel current.state
      obtain ⟨allocated,paid⟩ := drain_allocation lt adj d fuel (start s x) ⟨row adj x,[]⟩
      obtain ⟨final,writes⟩ := ih current.fuel current.state
      rw [show (start s x).nodes.size=s.nodes.size+1 by simp [start]] at allocated
      change current.state.nodes.size = s.nodes.size+1+2*current.splits at allocated
      change current.splitWrites = 2*d*current.splits at paid
      change later.state.nodes.size = current.state.nodes.size+later.roots.length+2*later.splits at final
      change later.splitWrites = 2*d*later.splits at writes
      change later.state.nodes.size = s.nodes.size+(later.roots.length+1)+2*(current.splits+later.splits) ∧
        current.splitWrites+later.splitWrites = 2*d*(current.splits+later.splits)
      constructor
      · omega
      · rw [Nat.mul_add,paid,writes]
    · exact ih fuel s

def run (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat) (seeds : List (Fin n)) : Grown n :=
  regions lt adj d seeds (rowMass adj seeds) (initial seeds)

theorem run_valid (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat) (seeds : List (Fin n)) :
    (run lt adj d seeds).state.Valid := regions_valid lt adj d seeds _ _ (initial_valid seeds)

theorem run_counts (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat) (seeds : List (Fin n)) :
    let r := run lt adj d seeds
    r.pops+r.fuel ≤ rowMass adj seeds ∧ r.reads ≤ 3*r.pops ∧ r.comparisons ≤ 2*r.pops :=
  regions_counts lt adj d seeds _ _

theorem run_allocation (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat) (seeds : List (Fin n)) :
    let r := run lt adj d seeds
    r.state.nodes.size=r.roots.length+2*r.splits ∧ r.splitWrites=2*d*r.splits := by
  simpa [run,initial] using regions_allocation lt adj d seeds (rowMass adj seeds) (initial seeds)

private theorem regions_root_count (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat)
    (seeds : List (Fin n)) (fuel : Nat) (s : State n) : (regions lt adj d seeds fuel s).roots.length ≤ seeds.length := by
  induction seeds generalizing fuel s with
  | nil => simp [regions]
  | cons x xs ih =>
    dsimp only [regions]
    split
    · exact Nat.succ_le_succ (ih _ _)
    · exact Nat.le_succ_of_le (ih fuel s)

theorem run_root_count (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d : Nat) (seeds : List (Fin n)) :
    (run lt adj d seeds).roots.length ≤ seeds.length := regions_root_count lt adj d seeds _ _

/-- Read the stored split structure in left-to-right order. Fuel is a bound on
the depth of the projected node array. -/
def project (s : State n) : Nat → Nat → Option (Tree (Fin n))
  | 0, _ => none
  | fuel+1, i =>
    match s.nodes[i]? with
    | none => none
    | some (.leaf b) => some (.leaf b.block.members)
    | some (.fork p l r) => do
      let left ← project s fuel l
      let right ← project s fuel r
      some (.fork p left right)

def Grown.forest (grown : Grown n) : List (Tree (Fin n)) :=
  grown.roots.filterMap (project grown.state grown.state.nodes.size)

/-- A projected leaf update agrees with the comparison algorithm's admission
at that leaf. This lemma concerns the selected slot, including an actual split. -/
theorem project_admit (lt : Less (Fin n)) (d : Nat) (s : State n) (a : Selected n) (y : Fin n)
    (got : s.nodes[a.slot]?=some (.leaf a.contents)) (fuel : Nat) :
    project (admit lt d s a y).state (fuel+2) a.slot =
      some ((Tree.leaf a.contents.block.members).admit lt d y) := by
  have size := a.contents.length_eq
  simp only [admit,Tree.admit,List.length_cons,size]
  split
  · rename_i full
    let parts := split lt d a.contents y full
    have info := split_slot_reads s a.slot parts (old_slot_lt got)
    change project (withSplit s a.slot parts) (fuel+2) a.slot = _
    simp only [project,info.1,info.2.1,info.2.2]
    rfl
  · simp only [project,withoutSplit,Array.getElem?_setIfInBounds,ite_eq_left (old_slot_lt got)]
    rfl

/- A proof-only tree carries the array slots of the comparison tree. -/
inductive Shadow (n : Nat) where
  | leaf (slot : Nat) (contents : Leaf n)
  | fork (slot : Nat) (pivot : Fin n) (left right : Shadow n)

def Shadow.slot : Shadow n → Nat
  | .leaf i _ => i
  | .fork i _ _ _ => i

def Shadow.indices : Shadow n → List Nat
  | .leaf i _ => [i]
  | .fork i _ l r => i::(l.indices++r.indices)

def Shadow.tree : Shadow n → Tree (Fin n)
  | .leaf _ b => .leaf b.block.members
  | .fork _ p l r => .fork p l.tree r.tree

def Shadow.Rep (s : State n) : Shadow n → Prop
  | .leaf i b => s.nodes[i]?=some (.leaf b)
  | .fork i p l r => s.nodes[i]?=some (.fork p l.slot r.slot) ∧ l.Rep s ∧ r.Rep s

def Shadow.locate (lt : Less (Fin n)) (y : Fin n) : Shadow n → Selected n
  | .leaf i b => ⟨i,b⟩
  | .fork _ p l r => if lt y p then l.locate lt y else r.locate lt y

def Shadow.admit (lt : Less (Fin n)) (d next : Nat) (y : Fin n) : Shadow n → Shadow n
  | .leaf i b =>
    if full : b.size+1=2*d then
      let parts := split lt d b y full
      .fork i parts.pivot (.leaf next parts.left) (.leaf (next+1) parts.right)
    else .leaf i (b.add y)
  | .fork i p l r =>
    if lt y p then .fork i p (l.admit lt d next y) r else .fork i p l (r.admit lt d next y)

@[simp] theorem Shadow.admit_slot (lt : Less (Fin n)) (d next : Nat) (y : Fin n) (t : Shadow n) :
    (t.admit lt d next y).slot=t.slot := by
  cases t <;> simp only [Shadow.admit] <;> split <;> rfl

@[simp] theorem Shadow.admit_tree (lt : Less (Fin n)) (d next : Nat) (y : Fin n) (t : Shadow n) :
    (t.admit lt d next y).tree=t.tree.admit lt d y := by
  induction t with
  | leaf i b =>
    simp only [Shadow.admit,Shadow.tree,Tree.admit,List.length_cons,b.length_eq]
    split <;> rfl
  | fork i p l r il ir =>
    cases test : lt y p <;> simp [Shadow.admit,Shadow.tree,Tree.admit,test,il,ir]

theorem Shadow.locate_mem (lt : Less (Fin n)) (y : Fin n) (t : Shadow n) :
    (t.locate lt y).slot ∈ t.indices := by
  induction t with
  | leaf => simp [Shadow.locate,Shadow.indices]
  | fork i p l r il ir =>
    cases test : lt y p <;> simp [Shadow.locate,Shadow.indices,test,il,ir]

theorem Shadow.Rep.locate {s : State n} {t : Shadow n} (rep : t.Rep s) (lt : Less (Fin n)) (y : Fin n) :
    s.nodes[(t.locate lt y).slot]? = some (.leaf (t.locate lt y).contents) := by
  induction t with
  | leaf => exact rep
  | fork i p l r il ir =>
    have inside : l.Rep s ∧ r.Rep s := rep.2
    cases test : lt y p <;> simp [Shadow.locate,test,il inside.1,ir inside.2]

theorem Shadow.Rep.bounded {s : State n} {t : Shadow n} (rep : t.Rep s) {i : Nat}
    (hi : i∈t.indices) : i<s.nodes.size := by
  induction t with
  | leaf j b =>
    simp [Shadow.indices] at hi
    subst i
    exact old_slot_lt rep
  | fork j p l r il ir =>
    have both : l.Rep s ∧ r.Rep s := rep.2
    rcases List.mem_cons.mp hi with rfl | later
    · exact (Array.getElem?_eq_some_iff.mp rep.1).choose
    · rcases List.mem_append.mp later with member | member
      · exact il both.1 member
      · exact ir both.2 member

private theorem rep_rewrite {s s' : State n} {t : Shadow n} (rep : t.Rep s)
    (same : ∀ i∈t.indices, s'.nodes[i]?=s.nodes[i]?) : t.Rep s' := by
  induction t with
  | leaf i b => exact (same i (by simp [Shadow.indices])).trans rep
  | fork i p l r il ir =>
    refine ⟨(same i (by simp [Shadow.indices])).trans rep.1,il rep.2.1 ?_,ir rep.2.2 ?_⟩
    · intro j hj
      exact same j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))
    · intro j hj
      exact same j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))

private theorem admit_other_slot (lt : Less (Fin n)) (d : Nat) (s : State n)
    (a : Selected n) (y : Fin n) {j : Nat} (old : j<s.nodes.size) (other : j≠a.slot) :
    (admit lt d s a y).state.nodes[j]?=s.nodes[j]? := by
  unfold admit
  split
  · exact split_other_slot s a.slot _ j other (by omega) (by omega)
  · simp [withoutSplit,Ne.symm other]

private theorem admit_selected_fork (lt : Less (Fin n)) (d : Nat) (s : State n)
    (a : Selected n) (y : Fin n) (got : s.nodes[a.slot]?=some (.leaf a.contents)) (full : a.contents.size+1=2*d) :
    let parts := split lt d a.contents y full
    let nodes := (admit lt d s a y).state.nodes
    nodes[a.slot]?=some (.fork parts.pivot s.nodes.size (s.nodes.size+1)) ∧
    nodes[s.nodes.size]?=some (.leaf parts.left) ∧ nodes[s.nodes.size+1]?=some (.leaf parts.right) := by
  simp only [admit,dite_eq_left full]
  exact split_slot_reads s a.slot _ (old_slot_lt got)

private theorem selected_frame (lt : Less (Fin n)) (d : Nat) {s : State n} {t : Shadow n}
    (rep : t.Rep s) (a : Selected n) (y : Fin n) (apart : a.slot∉t.indices) :
    t.Rep (admit lt d s a y).state := by
  apply rep_rewrite rep
  intro j member
  exact admit_other_slot lt d s a y (rep.bounded member) (fun e => apart (e ▸ member))

/-- The shadow update follows the comparison descent. At the selected leaf,
the native store writes the same new tree. Other occupied slots stay intact. -/
theorem Shadow.Rep.update {s : State n} {t : Shadow n} (rep : t.Rep s) (nd : t.indices.Nodup)
    (lt : Less (Fin n)) (d : Nat) (y : Fin n) :
    (t.admit lt d s.nodes.size y).Rep (IndexedGroupingGrowth.admit lt d s (t.locate lt y) y).state := by
  induction t with
  | leaf i b =>
    let a : Selected n := ⟨i,b⟩
    change s.nodes[i]?=some (.leaf b) at rep
    by_cases full : b.size+1=2*d
    · let parts := split lt d b y full
      have nodes := admit_selected_fork lt d s a y rep full
      simpa [Shadow.admit,Shadow.locate,full,Shadow.Rep,Shadow.slot] using nodes
    · have read : (IndexedGroupingGrowth.admit lt d s a y).state.nodes[i]?=some (.leaf (b.add y)) := by
        simp [IndexedGroupingGrowth.admit,withoutSplit,a,full,old_slot_lt rep]
      simpa [Shadow.admit,Shadow.locate,full,Shadow.Rep,a] using read
  | fork i p l r il ir =>
    obtain ⟨root,lRep,rRep⟩ := rep
    obtain ⟨fresh,tails⟩ := List.nodup_cons.mp nd
    obtain ⟨lND,rND,disjoint⟩ := List.nodup_append.mp tails
    by_cases test : lt y p
    · have member := l.locate_mem lt y
      have distinctRoot : i ≠ (l.locate lt y).slot := fun eq =>
        fresh (List.mem_append_left _ (eq ▸ member))
      have apart : (l.locate lt y).slot∉r.indices := fun h => disjoint _ member _ h rfl
      have later := il lRep lND
      have same := selected_frame lt d rRep (l.locate lt y) y apart
      have before : i<s.nodes.size := (Array.getElem?_eq_some_iff.mp root).choose
      have here := (admit_other_slot lt d s (l.locate lt y) y before distinctRoot).trans root
      simpa [Shadow.admit,Shadow.locate,test,Shadow.Rep] using And.intro here (And.intro later same)
    · have member := r.locate_mem lt y
      have distinctRoot : i ≠ (r.locate lt y).slot := fun eq =>
        fresh (List.mem_append_right _ (eq ▸ member))
      have apart : (r.locate lt y).slot∉l.indices := fun h => disjoint _ h _ member rfl
      have later := ir rRep rND
      have same := selected_frame lt d lRep (r.locate lt y) y apart
      have before : i<s.nodes.size := (Array.getElem?_eq_some_iff.mp root).choose
      have here := (admit_other_slot lt d s (r.locate lt y) y before distinctRoot).trans root
      simpa [Shadow.admit,Shadow.locate,test,Shadow.Rep] using And.intro here (And.intro same later)

end UndirectedSSSP.IndexedGroupingGrowth

namespace SSSP.OrderedGrouping.Comparison.GrowthOrder

variable {V : Type u} {rank : V → Nat} {lt : Less V}

def Inside (rank : V → Nat) (lower upper : Option V) (x : V) : Prop :=
  (∀ p, lower = some p → rank p ≤ rank x) ∧ (∀ p, upper = some p → rank x < rank p)

theorem inside_iff (order : ∀ x y, lt x y = decide (rank x < rank y))
    (b : Block V) (x : V) : b.inside lt x = true ↔ Inside rank b.lower b.upper x := by
  obtain ⟨l,h,xs⟩ := b
  cases l <;> cases h <;> simp [Inside,Block.inside,Option.all,order,Nat.not_lt]

def WellBounded (rank : V → Nat) (l h : Option V) : Tree V → Prop
  | .leaf xs => ∀ x ∈ xs, Inside rank l h x
  | .fork p a b => Inside rank l h p ∧ WellBounded rank l (some p) a ∧ WellBounded rank (some p) h b

private theorem left_parent {l h : Option V} {p x : V} (pivot : Inside rank l h p)
    (child : Inside rank l (some p) x) : Inside rank l h x :=
  ⟨child.1, fun q read => Nat.lt_trans (child.2 p rfl) (pivot.2 q read)⟩

private theorem right_parent {l h : Option V} {p x : V} (pivot : Inside rank l h p)
    (child : Inside rank (some p) h x) : Inside rank l h x :=
  ⟨fun q read => Nat.le_trans (pivot.1 q read) (child.1 p rfl), child.2⟩

theorem all_leaf_bounds {t : Tree V} {l h : Option V} (well : WellBounded rank l h t)
    {b : Block V} (leaf : b ∈ t.blocks l h) {x : V} (inside : Inside rank b.lower b.upper x) :
    Inside rank l h x := by
  induction t generalizing l h with
  | leaf xs =>
    have eq : b = ⟨l,h,xs⟩ := List.mem_singleton.mp leaf
    subst b
    exact inside
  | fork p a b ihA ihB =>
    obtain ⟨wp,wa,wb⟩ := well
    rcases List.mem_append.mp leaf with left | right
    · exact left_parent wp (ihA wa left)
    · exact right_parent wp (ihB wb right)

theorem leaf_members_inside {t : Tree V} {l h : Option V} (well : WellBounded rank l h t)
    {b : Block V} (leaf : b ∈ t.blocks l h) {x : V} (inside : x ∈ b.members) :
    Inside rank b.lower b.upper x := by
  induction t generalizing l h with
  | leaf xs =>
    have eq : b = ⟨l,h,xs⟩ := List.mem_singleton.mp leaf
    subst b
    exact well x inside
  | fork p a b ihA ihB =>
    rcases List.mem_append.mp leaf with left | right
    · exact ihA well.2.1 left
    · exact ihB well.2.2 right

theorem atKey_of_inside (order : ∀ x y, lt x y = decide (rank x < rank y))
    {t : Tree V} {l h : Option V} (well : WellBounded rank l h t)
    {b : Block V} (leaf : b ∈ t.blocks l h) {x : V} (incoming : Inside rank b.lower b.upper x) :
    t.atKey lt x l h = b := by
  induction t generalizing l h with
  | leaf xs => exact (List.mem_singleton.mp leaf).symm
  | fork p a b ihA ihB =>
    rcases List.mem_append.mp leaf with left | right
    · have test : lt x p = true := by
        rw [order]
        exact decide_eq_true ((all_leaf_bounds well.2.1 left incoming).2 p rfl)
      simp only [Tree.atKey,test,ite_true]
      exact ihA well.2.1 left
    · have test : lt x p = false := by
        rw [order]
        exact decide_eq_false (Nat.not_lt_of_ge ((all_leaf_bounds well.2.2 right incoming).1 p rfl))
      simp only [Tree.atKey,test,Bool.false_eq_true,ite_false]
      exact ihB well.2.2 right

theorem atKey_congr (order : ∀ x y, lt x y = decide (rank x < rank y))
    {t : Tree V} {l h : Option V} (well : WellBounded rank l h t)
    {b : Block V} (leaf : b ∈ t.blocks l h) {x y : V}
    (member : x ∈ b.members) (test : b.inside lt y = true) :
    t.atKey lt x l h = b ∧ t.atKey lt y l h = b :=
  ⟨atKey_of_inside order well leaf (leaf_members_inside well leaf member),
    atKey_of_inside order well leaf ((inside_iff order b y).mp test)⟩

theorem rank_sorted (order : ∀ x y, lt x y = decide (rank x < rank y)) (xs : List V) :
    (ordered lt xs).Pairwise (fun a b => rank a ≤ rank b) := by
  have h := List.pairwise_mergeSort (le := fun a b => !(lt b a))
    (fun a b c ab bc => by simp [order,Nat.not_lt] at *; omega)
    (fun a b => by simp [order,Nat.not_lt]; omega) xs
  exact h.imp (by simp [order,Nat.not_lt])

theorem strict_rank_sorted (order : ∀ x y, lt x y = decide (rank x < rank y))
    (injective : ∀ {a b}, rank a = rank b → a = b) (xs : List V) (unique : xs.Nodup) :
    (ordered lt xs).Pairwise (fun a b => rank a < rank b) := by
  have distinct := (List.mergeSort_perm xs (fun a b => !(lt b a))).nodup_iff.mpr unique
  refine (List.pairwise_and_iff.mpr ⟨rank_sorted order xs, distinct⟩).imp ?_
  intro a b hab
  exact Nat.lt_of_le_of_ne hab.1 (fun eq => hab.2 (injective eq))

theorem ordered_halves (order : ∀ x y, lt x y = decide (rank x < rank y))
    (injective : ∀ {a b}, rank a = rank b → a = b) (xs : List V) (unique : xs.Nodup)
    (d : Nat) (hd : d < (ordered lt xs).length) {l h : Option V}
    (bounds : ∀ x ∈ xs, Inside rank l h x) :
    let s := ordered lt xs
    let p := s[d]
    Inside rank l h p ∧ (∀ x ∈ s.take d, Inside rank l (some p) x) ∧
      (∀ x ∈ s.drop d, Inside rank (some p) h x) := by
  let s := ordered lt xs
  let p := s[d]'hd
  have strict : s.Pairwise (fun a b => rank a < rank b) := strict_rank_sorted order injective xs unique
  have hmem (x : V) (hx : x ∈ s) : Inside rank l h x :=
    bounds x ((List.mergeSort_perm xs (fun a b => !(lt b a))).mem_iff.mp hx)
  have pDrop : p ∈ s.drop d := List.mem_drop_iff_getElem.mpr ⟨0, by simpa, by simp [p]⟩
  refine ⟨hmem p (List.mem_of_mem_drop pDrop), ?_, ?_⟩
  · intro x hx
    exact ⟨(hmem x (List.mem_of_mem_take hx)).1, fun q read => by
      cases Option.some.inj read
      exact strict.rel_of_mem_take_of_mem_drop hx pDrop⟩
  · intro x hx
    refine ⟨?_,(hmem x (List.mem_of_mem_drop hx)).2⟩
    intro q read
    cases Option.some.inj read
    obtain ⟨i,hi,eq⟩ := List.mem_drop_iff_getElem.mp hx
    by_cases zero : i = 0
    · subst i
      rw [← eq]
      simp
    · rw [← eq]
      exact Nat.le_of_lt (strict.rel_getElem_of_lt hd (by omega) (by omega))

theorem atKey_mem (lt : Less V) (t : Tree V) (x : V) (l h : Option V) :
    t.atKey lt x l h ∈ t.blocks l h := by
  induction t generalizing l h with
  | leaf xs => simp [Tree.atKey,Tree.blocks]
  | fork p a b ihA ihB =>
    by_cases test : lt x p = true
    · simpa [Tree.atKey,Tree.blocks,test] using List.mem_append_left (b.blocks (some p) h) (ihA l (some p))
    · have no : lt x p = false := Bool.eq_false_iff.mpr test
      simpa [Tree.atKey,Tree.blocks,no] using List.mem_append_right (a.blocks l (some p)) (ihB (some p) h)

theorem admit_well (order : ∀ x y, lt x y = decide (rank x < rank y))
    (injective : ∀ {a b}, rank a = rank b → a = b) (d : Nat) {t : Tree V} {l h : Option V}
    (well : WellBounded rank l h t) {y : V} (proposed : Inside rank l h y)
    (unique : (y::(t.atKey lt y l h).members).Nodup) : WellBounded rank l h (t.admit lt d y) := by
  induction t generalizing l h with
  | leaf xs =>
    have members (x : V) (hx : x ∈ y::xs) : Inside rank l h x := by
      rcases List.mem_cons.mp hx with rfl | prior
      · exact proposed
      · exact well x prior
    simp only [Tree.admit]
    split
    · rename_i full
      have hd : d < (ordered lt (y::xs)).length := by
        have length := List.length_mergeSort (le := fun a b => !(lt b a)) (y::xs)
        change (ordered lt (y::xs)).length = (y::xs).length at length
        simp only [List.length_cons] at full length
        omega
      have halves := ordered_halves order injective (y::xs) unique d hd members
      simpa only [WellBounded,List.getElem?_eq_getElem hd,Option.getD_some] using halves
    · exact members
  | fork p a b ihA ihB =>
    by_cases test : lt y p = true
    · have less : rank y < rank p := by simpa [order] using test
      have inChild : Inside rank l (some p) y := ⟨proposed.1, by intro q read; cases Option.some.inj read; exact less⟩
      have nd : (y::(a.atKey lt y l (some p)).members).Nodup := by simpa [Tree.atKey,test] using unique
      simpa only [Tree.admit,test,ite_true,WellBounded] using
        And.intro well.1 (And.intro (ihA well.2.1 inChild nd) well.2.2)
    · have no : lt y p = false := Bool.eq_false_iff.mpr test
      have less : rank p ≤ rank y := by simpa [order,Nat.not_lt] using no
      have inChild : Inside rank (some p) h y := ⟨by intro q read; cases Option.some.inj read; exact less, proposed.2⟩
      have nd : (y::(b.atKey lt y (some p) h).members).Nodup := by simpa [Tree.atKey,no] using unique
      simpa only [Tree.admit,no,Bool.false_eq_true,ite_false,WellBounded] using
        And.intro well.1 (And.intro well.2.1 (ihB well.2.2 inChild nd))

def members : Tree V → List V
  | .leaf xs => xs
  | .fork _ a b => members a ++ members b

theorem leaf_sublist {t : Tree V} {l h : Option V} {b : Block V} (leaf : b ∈ t.blocks l h) :
    b.members.Sublist (members t) := by
  induction t generalizing l h with
  | leaf xs =>
    have eq : b = ⟨l,h,xs⟩ := List.mem_singleton.mp leaf
    subst b
    exact List.Sublist.refl _
  | fork p a b ihA ihB =>
    rcases List.mem_append.mp leaf with left | right
    · exact (ihA left).trans (List.sublist_append_left _ _)
    · exact (ihB right).trans (List.sublist_append_right _ _)

theorem admit_members (lt : Less V) (d : Nat) (y : V) (t : Tree V) :
    (members (t.admit lt d y)).Perm (y :: members t) := by
  induction t with
  | leaf xs =>
    simp only [Tree.admit]
    split
    · simp only [members,List.take_append_drop]
      exact List.mergeSort_perm _ _
    · exact List.Perm.refl _
  | fork p a b ihA ihB =>
    by_cases test : lt y p = true
    · simpa only [Tree.admit,test,ite_true,members,List.cons_append] using ihA.append_right (members b)
    · have no : lt y p = false := Bool.eq_false_iff.mpr test
      simpa only [Tree.admit,no,Bool.false_eq_true,ite_false,members] using
        (ihB.append_left (members a)).trans List.perm_middle

theorem admit_well_of_fresh (order : ∀ x y, lt x y = decide (rank x < rank y))
    (injective : ∀ {a b}, rank a = rank b → a = b) (d : Nat) {t : Tree V} {l h : Option V}
    (well : WellBounded rank l h t) {y : V} (proposed : Inside rank l h y)
    (unique : (members t).Nodup) (fresh : y ∉ members t) :
    WellBounded rank l h (t.admit lt d y) ∧ (members (t.admit lt d y)).Nodup := by
  have subset := leaf_sublist (atKey_mem lt t y l h)
  exact ⟨admit_well order injective d well proposed
    (List.nodup_cons.mpr ⟨fun seen => fresh (subset.subset seen),unique.sublist subset⟩),
    (admit_members lt d y t).nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,unique⟩)⟩

end SSSP.OrderedGrouping.Comparison.GrowthOrder

namespace UndirectedSSSP.IndexedGroupingGrowth

open SSSP.OrderedGrouping.Comparison
open GrowthOrder (Inside WellBounded)
open GroupingFIFO (Queue)
variable {n : Nat}

def Shadow.Fits (l h : Option (Fin n)) : Shadow n → Prop
  | .leaf _ b => b.block.lower=l ∧ b.block.upper=h
  | .fork _ p a b => a.Fits l (some p) ∧ b.Fits (some p) h

theorem Shadow.locate_block (lt : Less (Fin n)) (y : Fin n) {t : Shadow n} {l h : Option (Fin n)}
    (fits : t.Fits l h) : (t.locate lt y).contents.block=t.tree.atKey lt y l h := by
  induction t generalizing l h with
  | leaf i b =>
    change b.block = ⟨l,h,b.block.members⟩
    have ends : b.block.lower=l ∧ b.block.upper=h := fits
    generalize b.block = block at ends ⊢
    cases block
    simpa only [Block.mk.injEq,and_true] using ends
  | fork i p a b ia ib =>
    obtain ⟨af,bf⟩ := fits
    cases choose : lt y p <;> simp [Shadow.locate,Shadow.tree,Tree.atKey,choose,ia af,ib bf]

theorem Shadow.admit_fits (lt : Less (Fin n)) (d next : Nat) (y : Fin n) {t : Shadow n}
    {l h : Option (Fin n)} (fits : t.Fits l h) : (t.admit lt d next y).Fits l h := by
  induction t generalizing l h with
  | leaf i b =>
    have ends : b.block.lower=l ∧ b.block.upper=h := fits
    simp only [Shadow.admit]
    split <;> simp [Shadow.Fits,split,Leaf.add,ends]
  | fork i p a b ia ib =>
    obtain ⟨af,bf⟩ := fits
    cases choose : lt y p <;> simp [Shadow.admit,Shadow.Fits,choose,ia af,ib bf,af,bf]

theorem Shadow.indices_admit (lt : Less (Fin n)) (d next : Nat) (y : Fin n) (t : Shadow n) :
    (t.admit lt d next y).indices.Perm
      (t.indices ++ if (t.locate lt y).contents.size+1=2*d then [next,next+1] else []) := by
  induction t with
  | leaf i b =>
    simp only [Shadow.admit,Shadow.locate]
    split <;> simp [Shadow.indices, *]
  | fork i p a b ia ib =>
    cases choose : lt y p
    · simpa [Shadow.admit,Shadow.locate,Shadow.indices,choose,List.append_assoc] using
        List.Perm.cons i (ib.append_left a.indices)
    · let extra := if (a.locate lt y).contents.size+1=2*d then [next,next+1] else []
      have moved : ((a.indices++extra)++b.indices).Perm ((a.indices++b.indices)++extra) := by
        simpa only [List.append_assoc] using
          (List.perm_append_comm : (extra++b.indices).Perm (b.indices++extra)).append_left a.indices
      simpa [Shadow.admit,Shadow.locate,Shadow.indices,choose,extra] using
        List.Perm.cons i ((ia.append_right b.indices).trans moved)

theorem Shadow.Rep.admit_nd {s : State n} {t : Shadow n} (rep : t.Rep s) (nd : t.indices.Nodup)
    (lt : Less (Fin n)) (d : Nat) (y : Fin n) : (t.admit lt d s.nodes.size y).indices.Nodup := by
  apply (t.indices_admit lt d s.nodes.size y).nodup_iff.mpr
  split
  · apply List.nodup_append.mpr
    refine ⟨nd,by simp,?_⟩
    intro a ha b hb
    have lt := rep.bounded ha
    rcases List.mem_cons.mp hb with rfl | eq
    · omega
    · have same := List.mem_singleton.mp eq
      omega
  · simpa using nd

theorem Shadow.admit_pivots (lt : Less (Fin n)) (d next : Nat) (y : Fin n) (t : Shadow n) :
    (t.admit lt d next y).tree.pivots.length = t.tree.pivots.length +
      (if (t.locate lt y).contents.size+1=2*d then 1 else 0) := by
  induction t with
  | leaf i b =>
    simp only [Shadow.admit,Shadow.locate]
    split <;> simp [Shadow.tree,Tree.pivots, *]
  | fork i p a b ia ib =>
    cases choose : lt y p with
    | false =>
      simp only [Shadow.admit,Shadow.locate,choose,Bool.false_eq_true,ite_false,Shadow.tree,Tree.pivots,
        List.length_cons,List.length_append] at *
      omega
    | true =>
      simp only [Shadow.admit,Shadow.locate,choose,ite_true,Shadow.tree,Tree.pivots,
        List.length_cons,List.length_append] at *
      omega

theorem Shadow.Rep.project {s : State n} {t : Shadow n} (rep : t.Rep s) (nd : t.indices.Nodup)
    {fuel : Nat} (enough : t.indices.length ≤ fuel) : project s fuel t.slot=some t.tree := by
  induction t generalizing fuel with
  | leaf i b =>
    cases fuel with
    | zero => simp [Shadow.indices] at enough
    | succ fuel =>
      change IndexedGroupingGrowth.project s (fuel+1) i = some (Tree.leaf b.block.members)
      change s.nodes[i]?=some (.leaf b) at rep
      rw [IndexedGroupingGrowth.project,rep]
  | fork i p a b ia ib =>
    obtain ⟨root,left,right⟩ := rep
    have disjoint := List.nodup_append.mp (List.nodup_cons.mp nd).2
    cases fuel with
    | zero => simp [Shadow.indices] at enough
    | succ fuel =>
      have kids : a.indices.length+b.indices.length ≤ fuel := by simpa [Shadow.indices] using enough
      have ra := ia left disjoint.1 (by omega : a.indices.length ≤ fuel)
      have rb := ib right disjoint.2.1 (by omega : b.indices.length ≤ fuel)
      change IndexedGroupingGrowth.project s (fuel+1) i = some (.fork p a.tree b.tree)
      rw [IndexedGroupingGrowth.project,root]
      change (IndexedGroupingGrowth.project s fuel a.slot).bind (fun left =>
        (IndexedGroupingGrowth.project s fuel b.slot).bind (fun right => some (Tree.fork p left right))) = _
      rw [ra]
      simp [rb]

theorem Shadow.Rep.project_full {s : State n} {t : Shadow n} (rep : t.Rep s) (nd : t.indices.Nodup) :
    IndexedGroupingGrowth.project s s.nodes.size t.slot = some t.tree := by
  have subset (i : Nat) (mem : i∈t.indices) : i∈List.range s.nodes.size := List.mem_range.mpr (rep.bounded mem)
  have length : t.indices.length ≤ s.nodes.size := by simpa using nd.length_le_of_subset subset
  exact rep.project nd length

private theorem selected_ext {a b : Selected n} (slot : a.slot=b.slot) (contents : a.contents=b.contents) : a=b := by
  cases a
  cases b
  simp only [Selected.mk.injEq]
  exact ⟨slot,contents⟩

/-- A queued source contained in the current shadow uses the same leaf as
tree descent. If its interval accepts the target, direct admission also uses
the target's tree-descent leaf. -/
theorem Shadow.candidate_eq {rank : Fin n → Nat} {lt : Less (Fin n)}
    (order : ∀ a b, lt a b=decide (rank a<rank b)) {s : State n} (owns : s.Owns)
    {t : Shadow n} (rep : t.Rep s) (fits : t.Fits none none) (well : WellBounded rank none none t.tree)
    (x y : Fin n) (source : x∈(t.tree.atKey lt x none none).members) :
    (candidate lt s x y).found =
      if s.owners.get y=.free ∧ (t.tree.atKey lt x none none).inside lt y=true
      then some (t.locate lt y) else none := by
  let a := t.locate lt x
  let b := t.locate lt y
  have ax : a.contents.block = t.tree.atKey lt x none none := t.locate_block lt x fits
  have ay : b.contents.block = t.tree.atKey lt y none none := t.locate_block lt y fits
  have readA := rep.locate lt x
  have readB := rep.locate lt y
  have memberA : x∈a.contents.block.members := ax ▸ source
  have ownerA := (owns x a.slot).mpr ⟨a.contents,readA,memberA⟩
  by_cases free : s.owners.get y=.free
  · have leaf : a.contents.block∈t.tree.blocks none none := ax ▸ GrowthOrder.atKey_mem lt t.tree x none none
    by_cases inside : a.contents.block.inside lt y=true
    · have sameKey := (GrowthOrder.atKey_congr order well leaf memberA inside).2
      have memberB : x∈b.contents.block.members := (ay.trans sameKey) ▸ memberA
      have ownerB := (owns x b.slot).mpr ⟨b.contents,readB,memberB⟩
      have sameSlot := Status.resident.inj (ownerA.symm.trans ownerB)
      change s.nodes[a.slot]?=some (.leaf a.contents) at readA
      change s.nodes[b.slot]?=some (.leaf b.contents) at readB
      have replaced : s.nodes[b.slot]?=some (.leaf a.contents) := sameSlot ▸ readA
      have sameLeaf := Node.leaf.inj (Option.some.inj (replaced.symm.trans readB))
      have eq := selected_ext sameSlot sameLeaf
      change (candidate lt s x y).found =
        (if s.owners.get y=.free ∧ (t.tree.atKey lt x none none).inside lt y=true then some b else none)
      have native : (candidate lt s x y).found=some a := by simp [candidate,free,ownerA,readA,inside]
      simp only [free,true_and,←ax,inside,ite_true]
      exact native.trans (congrArg some eq)
    · change s.nodes[a.slot]?=some (.leaf a.contents) at readA
      simp [candidate,free,ownerA,←ax,inside,readA]
  · cases got : s.owners.get y <;> simp_all [candidate]

private theorem admit_free (lt : Less (Fin n)) (d : Nat) (s : State n) (owns : s.Owns)
    (a : Selected n) (y z : Fin n) (got : s.nodes[a.slot]?=some (.leaf a.contents)) :
    (admit lt d s a y).state.owners.get z=.free ↔ s.owners.get z=.free ∧ z≠y := by
  unfold admit
  split
  · rename_i full
    rw [split_owner_read]
    let parts := split lt d a.contents y full
    have merged : (z∈parts.left.block.members ∨ z∈parts.right.block.members) ↔
        (z=y ∨ z∈a.contents.block.members) := by
      rw [←List.mem_append,←List.mem_cons]
      exact (split_partition lt d a.contents y full).mem_iff
    have cannot (present : z∈parts.left.block.members ∨ z∈parts.right.block.members) :
        ¬(s.owners.get z=.free ∧ z≠y) := by
      rintro ⟨free,neq⟩
      have old := (owns z a.slot).mpr ⟨_,got,(merged.mp present).resolve_left neq⟩
      rw [free] at old
      contradiction
    change (if z∈parts.left.block.members then .resident s.nodes.size
      else if z∈parts.right.block.members then .resident (s.nodes.size+1) else s.owners.get z)=.free ↔ _
    by_cases left : z∈parts.left.block.members
    · simp [left,cannot (.inl left)]
    · by_cases right : z∈parts.right.block.members
      · simp [left,right,cannot (.inr right)]
      · have neq : z≠y := fun eq => (merged.mpr (.inl eq)).elim left right
        simp [left,right,neq]
  · change (setOwner (.resident a.slot) y s.owners).get z=.free ↔ _
    rw [setOwner_get]
    by_cases same : y=z
    · subst z
      simp
    · simp [same,Ne.symm same]

private theorem start_free (s : State n) (x y : Fin n) :
    (start s x).owners.get y=.free ↔ s.owners.get y=.free ∧ y≠x := by
  change (setOwner (.resident s.nodes.size) x s.owners).get y=.free ↔ _
  rw [setOwner_get]
  by_cases same : x=y
  · subst y
    simp
  · simp [same,Ne.symm same]

private theorem erase_filter {α : Type*} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (p : α → Bool) (y : α) : (xs.filter p).erase y = xs.filter (fun x => p x && decide (x≠y)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases same : x=y
    · subst x
      have no : y∉xs.filter p := fun h => fresh ((List.mem_filter.mp h).1)
      have saved : (xs.filter p).erase y = xs.filter p := List.erase_of_not_mem no
      have sameTail := saved.symm.trans (ih tail)
      cases test : p y <;> simpa [test,saved] using sameTail
    · cases test : p x <;> simp [test,same,ih tail]

private theorem source_mem_atKey {rank : Fin n → Nat} {lt : Less (Fin n)}
    (order : ∀ a b, lt a b=decide (rank a<rank b)) {t : Tree (Fin n)} {l h : Option (Fin n)}
    (well : WellBounded rank l h t) {x : Fin n} (member : x∈GrowthOrder.members t) :
    x∈(t.atKey lt x l h).members := by
  have found (t' : Tree (Fin n)) (lo hi : Option (Fin n)) (hx : x∈GrowthOrder.members t') :
      ∃ b∈t'.blocks lo hi, x∈b.members := by
    induction t' generalizing lo hi with
    | leaf xs => exact ⟨⟨lo,hi,xs⟩,by simp [Tree.blocks],hx⟩
    | fork p a b ia ib =>
      rcases List.mem_append.mp hx with left | right
      · obtain ⟨c,here,m⟩ := ia lo (some p) left
        exact ⟨c,List.mem_append_left _ here,m⟩
      · obtain ⟨c,here,m⟩ := ib (some p) hi right
        exact ⟨c,List.mem_append_right _ here,m⟩
  obtain ⟨b,leaf,inLeaf⟩ := found t l h member
  rw [GrowthOrder.atKey_of_inside order well leaf (GrowthOrder.leaf_members_inside well leaf inLeaf)]
  exact inLeaf

private def freeList (s : State n) (seeds : List (Fin n)) : List (Fin n) :=
  seeds.filter fun x => decide (s.owners.get x=.free)

private theorem freeList_mem {s : State n} {seeds : List (Fin n)}
    (allFree : ∀ x, s.owners.get x=.free → x∈seeds) (x : Fin n) :
    x∈freeList s seeds ↔ s.owners.get x=.free := by
  simp only [freeList,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨allFree x h,h⟩⟩

private structure RegionInv (rank : Fin n → Nat) (s : State n) (t : Shadow n) (floor : Nat) : Prop where
  valid : s.Valid
  rep : t.Rep s
  nd : t.indices.Nodup
  fits : t.Fits none none
  well : WellBounded rank none none t.tree
  after : ∀ i∈t.indices, floor ≤ i

private theorem region_admit {rank : Fin n → Nat} {lt : Less (Fin n)}
    (order : ∀ x y, lt x y=decide (rank x<rank y)) (injective : Function.Injective rank)
    {s : State n} {t : Shadow n} {floor : Nat} (inv : RegionInv rank s t floor)
    (d : Nat) (y : Fin n) (free : s.owners.get y=.free) :
    let a := t.locate lt y
    let out := (admit lt d s a y).state
    RegionInv rank out (t.admit lt d s.nodes.size y) floor ∧
      ∀ i, i<floor → out.nodes[i]?=s.nodes[i]? := by
  let a := t.locate lt y
  have got := inv.rep.locate lt y
  have here := t.locate_mem lt y
  have bound := Nat.le_trans (inv.after _ here) (Nat.le_of_lt (inv.rep.bounded here))
  have fresh : y∉a.contents.block.members := by
    intro mem
    have bad := (inv.valid.owns y a.slot).mpr ⟨a.contents,got,mem⟩
    simp [free] at bad
  have unique : (y::(t.tree.atKey lt y none none).members).Nodup := by
    rw [←t.locate_block lt y inv.fits]
    exact List.nodup_cons.mpr ⟨fresh,inv.valid.distinct got⟩
  refine ⟨⟨admit_valid lt d s inv.valid a y got free,inv.rep.update inv.nd lt d y,
    inv.rep.admit_nd inv.nd lt d y,t.admit_fits lt d s.nodes.size y inv.fits,?_,?_⟩,?_⟩
  · rw [Shadow.admit_tree]
    exact GrowthOrder.admit_well order (fun h => injective h) d inv.well
      ⟨by simp,by simp⟩ unique
  · intro i mem
    rcases List.mem_append.mp ((t.indices_admit lt d s.nodes.size y).mem_iff.mp mem) with lost | new
    · exact inv.after i lost
    · split at new
      · rcases List.mem_cons.mp new with rfl | next
        · exact bound
        · have eq := List.mem_singleton.mp next
          omega
      · simp at new
  · intro i hi
    have neq : i≠a.slot := by
      intro eq
      subst i
      exact Nat.not_lt_of_ge (inv.after _ here) hi
    exact admit_other_slot lt d s a y (by omega) neq

private theorem drain_agrees {rank : Fin n → Nat} {lt : Less (Fin n)}
    (order : ∀ x y, lt x y=decide (rank x<rank y)) (injective : Function.Injective rank)
    (adj : Fin n → List (Fin n)) (d fuel floor : Nat) (s : State n) (t : Shadow n)
    (seeds : List (Fin n)) (nd : seeds.Nodup) (allFree : ∀ x, s.owners.get x=.free → x∈seeds)
    (todo : Queue (Fin n × Fin n)) (pending : ∀ x y, (x,y)∈todo.read → x∈GrowthOrder.members t.tree)
    (inv : RegionInv rank s t floor) :
    let native := drain lt adj d fuel s todo
    let ref := GroupingFIFO.drain lt adj d fuel t.tree (freeList s seeds) todo
    ∃ out : Shadow n, RegionInv rank native.state out floor ∧ native.fuel=ref.fuel ∧
      out.tree=ref.tree ∧ out.slot=t.slot ∧ native.splits+t.tree.pivots.length=ref.tree.pivots.length ∧
      ref.free=freeList native.state seeds ∧
      (∀ x, native.state.owners.get x=.free → x∈seeds) ∧
      ∀ i, i<floor → native.state.nodes[i]?=s.nodes[i]? := by
  induction fuel generalizing s t todo with
  | zero => exact ⟨t,inv,rfl,rfl,rfl,by simp [drain,GroupingFIFO.drain],rfl,allFree,fun _ _ => rfl⟩
  | succ fuel ih =>
    cases pop : todo.pop with
    | none =>
      exact ⟨t,by simpa [drain,pop] using inv,by simp [drain,GroupingFIFO.drain,pop],
        by simp [GroupingFIFO.drain,pop],rfl,by simp [drain,GroupingFIFO.drain,pop],
        by simp [drain,GroupingFIFO.drain,pop],
        by simpa [drain,pop] using allFree,by simp [drain,pop]⟩
    | some popped =>
      obtain ⟨⟨x,y⟩,rest⟩ := popped
      have read := todo.pop_sound
      rw [pop] at read
      have queued : x∈GrowthOrder.members t.tree := pending x y (by simp [read])
      have fromRest (u v : Fin n) (mem : (u,v)∈rest.read) : u∈GrowthOrder.members t.tree :=
        pending u v (by simpa [read] using Or.inr mem : (u,v)∈todo.read)
      have direct := t.candidate_eq order inv.valid.owns inv.rep inv.fits inv.well x y
        (source_mem_atKey order inv.well queued)
      by_cases accepted : y∈freeList s seeds ∧ (t.tree.atKey lt x none none).inside lt y=true
      · have free := (freeList_mem allFree y).mp accepted.1
        have chosen : (candidate lt s x y).found=some (t.locate lt y) := by simp [direct,free,accepted.2]
        let a := t.locate lt y
        let next := (admit lt d s a y).state
        let nextTree := t.admit lt d s.nodes.size y
        let nextQueue := rest.push (row adj y)
        have got := inv.rep.locate lt y
        obtain ⟨after,frames⟩ := region_admit order injective inv d y free
        have nextFree (z : Fin n) (hz : next.owners.get z=.free) : z∈seeds :=
          allFree z ((admit_free lt d s inv.valid.owns a y z got).mp hz).1
        have freeEq : (freeList s seeds).erase y = freeList next seeds := by
          unfold freeList
          rw [erase_filter seeds nd]
          apply congrArg (fun p => seeds.filter p)
          funext z
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true,decide_eq_true_eq]
          exact (admit_free lt d s inv.valid.owns a y z got).symm
        have newTodo (u v : Fin n) (mem : (u,v)∈nextQueue.read) : u∈GrowthOrder.members nextTree.tree := by
          rw [Queue.read_push] at mem
          rw [Shadow.admit_tree]
          apply (GrowthOrder.admit_members lt d y t.tree).mem_iff.mpr
          rcases List.mem_append.mp mem with older | new
          · exact List.mem_cons_of_mem _ (fromRest u v older)
          · obtain ⟨p,_,eq⟩ := List.mem_map.mp new
            exact List.mem_cons.mpr (.inl (congrArg Prod.fst eq).symm)
        obtain ⟨out,invOut,fuelOut,treeOut,slotOut,splitOut,freeOut,allOut,prefixOut⟩ :=
          ih next nextTree nextFree nextQueue newTodo after
        have oldRef : y∈freeList s seeds ∧ (t.tree.atKey lt x none none).inside lt y := accepted
        refine ⟨out,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · simpa [drain,pop,chosen,next,nextQueue] using invOut
        · simpa [drain,GroupingFIFO.drain,pop,chosen,oldRef,next,nextTree,nextQueue,freeEq] using fuelOut
        · simpa [GroupingFIFO.drain,pop,oldRef,nextTree,nextQueue,freeEq] using treeOut
        · exact slotOut.trans (t.admit_slot lt d s.nodes.size y)
        · have delta := t.admit_pivots lt d s.nodes.size y
          have tally := (admission_tally lt d s a y).2.2.2
          let later := drain lt adj d fuel next nextQueue
          let reference := GroupingFIFO.drain lt adj d fuel nextTree.tree (freeList next seeds) nextQueue
          change later.splits+nextTree.tree.pivots.length=reference.tree.pivots.length at splitOut
          change nextTree.tree.pivots.length = t.tree.pivots.length +
            (if a.contents.size+1=2*d then 1 else 0) at delta
          have combined : later.splits + splitEvent (admit lt d s a y) + t.tree.pivots.length =
              reference.tree.pivots.length := by omega
          simpa [drain,GroupingFIFO.drain,pop,chosen,oldRef,next,nextTree,nextQueue,freeEq,later,reference,a]
            using combined
        · simpa [drain,GroupingFIFO.drain,pop,chosen,oldRef,next,nextTree,nextQueue,freeEq] using freeOut
        · simpa [drain,pop,chosen,next,nextQueue] using allOut
        · intro i hi
          simpa [drain,pop,chosen,next,nextQueue] using (prefixOut i hi).trans (frames i hi)
      · have no : ¬(s.owners.get y=.free ∧ (t.tree.atKey lt x none none).inside lt y=true) :=
          fun won => accepted ⟨(freeList_mem allFree y).mpr won.1,won.2⟩
        have chosen : (candidate lt s x y).found=none := by simp [direct,no]
        obtain ⟨out,invOut,fuelOut,treeOut,slotOut,splitOut,freeOut,allOut,prefixOut⟩ := ih s t allFree rest fromRest inv
        refine ⟨out,?_,?_,?_,slotOut,?_,?_,?_,?_⟩
        · simpa [drain,pop,chosen] using invOut
        · simpa [drain,GroupingFIFO.drain,pop,chosen,accepted] using fuelOut
        · simpa [GroupingFIFO.drain,pop,accepted] using treeOut
        · simpa [drain,GroupingFIFO.drain,pop,chosen,accepted] using splitOut
        · simpa [drain,GroupingFIFO.drain,pop,chosen,accepted] using freeOut
        · simpa [drain,pop,chosen] using allOut
        · simpa [drain,pop,chosen] using prefixOut

private theorem drain_free_mono (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (d fuel : Nat)
    (s : State n) (todo : Queue (Fin n × Fin n)) (good : s.Valid) (x : Fin n)
    (free : (drain lt adj d fuel s todo).state.owners.get x=.free) : s.owners.get x=.free := by
  induction fuel generalizing s todo with
  | zero => exact free
  | succ fuel ih =>
    cases pop : todo.pop with
    | none => simpa [drain,pop] using free
    | some popped =>
      obtain ⟨⟨u,v⟩,rest⟩ := popped
      cases selected : (candidate lt s u v).found with
      | none => exact ih s rest good (by simpa [drain,pop,selected] using free)
      | some a =>
        have hit := candidate_sound lt s u v a selected
        have update := admit_valid lt d s good a v hit.2.2.1 hit.1
        have still := ih _ _ update (by simpa [drain,pop,selected] using free)
        exact ((admit_free lt d s good.owns a v x hit.2.2.1).mp still).1

private theorem start_region (rank : Fin n → Nat) (s : State n) (good : s.Valid)
    (x : Fin n) (free : s.owners.get x=.free) :
    RegionInv rank (start s x) (.leaf s.nodes.size (Leaf.singleton x)) s.nodes.size := by
  refine ⟨start_valid s good x free,?_,by simp [Shadow.indices],⟨rfl,rfl⟩,?_,?_⟩
  · simp [Shadow.Rep,start]
  · intro y member
    exact ⟨by simp,by simp⟩
  · intro i member
    simpa [Shadow.indices] using Nat.le_of_eq (List.mem_singleton.mp member).symm

private theorem regions_agree {rank : Fin n → Nat} {lt : Less (Fin n)}
    (order : ∀ x y, lt x y=decide (rank x<rank y)) (injective : Function.Injective rank)
    (adj : Fin n → List (Fin n)) (d budget fuel : Nat) (s : State n) (seeds : List (Fin n))
    (nd : seeds.Nodup) (valid : s.Valid) (allFree : ∀ x, s.owners.get x=.free → x∈seeds)
    (enough : (freeList s seeds).length ≤ budget) :
    let native := regions lt adj d seeds fuel s
    let ref := GroupingFIFO.regions lt adj d budget fuel (freeList s seeds)
    ∃ shadows : List (Shadow n), shadows.map Shadow.slot = native.roots ∧ shadows.map Shadow.tree = ref ∧
      native.splits = (ref.flatMap Tree.pivots).length ∧
      (∀ t∈shadows, t.Rep native.state ∧ t.indices.Nodup) ∧
      ∀ i, i<s.nodes.size → native.state.nodes[i]?=s.nodes[i]? := by
  induction seeds generalizing budget fuel s with
  | nil =>
    cases budget <;> exact ⟨[],rfl,rfl,rfl,by simp,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨fresh,ndTail⟩ := List.nodup_cons.mp nd
    by_cases free : s.owners.get x=.free
    · let before := start s x
      let initialTree : Shadow n := .leaf s.nodes.size (Leaf.singleton x)
      let todo : Queue (Fin n × Fin n) := ⟨row adj x,[]⟩
      have activeTail : ∀ v, before.owners.get v=.free → v∈xs := by
        intro v hv
        obtain ⟨old,different⟩ := (start_free s x v).mp hv
        exact (List.mem_cons.mp (allFree v old)).resolve_left different
      have cutList : freeList s (x::xs)=x::freeList before xs := by
        have rest : freeList s xs = freeList before xs := by
          apply List.filter_congr
          intro v mem
          have neq : v≠x := fun eq => fresh (eq ▸ mem)
          apply Bool.eq_iff_iff.mpr
          simp [before,start_free,neq]
        simp only [freeList,List.filter_cons,free,decide_true,ite_true]
        exact congrArg (List.cons x) rest
      have queueReady (u v : Fin n) (mem : (u,v)∈todo.read) : u∈GrowthOrder.members initialTree.tree := by
        have inRow : (u,v)∈row adj x := by simpa [Queue.read,todo] using mem
        obtain ⟨w,_,eq⟩ := List.mem_map.mp inRow
        exact List.mem_singleton.mpr (congrArg Prod.fst eq).symm
      have started : RegionInv rank before initialTree s.nodes.size := start_region rank s valid x free
      have formedProof := drain_agrees order injective adj d fuel s.nodes.size before initialTree xs ndTail
        activeTail todo queueReady started
      let formed := drain lt adj d fuel before todo
      let refPart := GroupingFIFO.drain lt adj d fuel initialTree.tree (freeList before xs) todo
      obtain ⟨one,oneInv,fuelEq,oneTree,root,splitsHere,freeEq,freeTail,beforeFrame⟩ := formedProof
      change one.slot=s.nodes.size at root
      have enoughNext : (freeList formed.state xs).length ≤ (freeList before xs).length := by
        have sub : freeList formed.state xs ⊆ freeList before xs := by
          intro v mem
          exact (freeList_mem activeTail v).mpr
            (drain_free_mono lt adj d fuel before todo started.valid v ((freeList_mem freeTail v).mp mem))
        exact (ndTail.filter _).length_le_of_subset sub
      cases budget with
      | zero => simp [cutList] at enough
      | succ budget =>
        have permitted : (freeList formed.state xs).length ≤ budget := by
          rw [cutList,List.length_cons] at enough
          omega
        obtain ⟨later,roots,trees,splitsLater,models,unchanged⟩ := ih budget formed.fuel formed.state ndTail
          oneInv.valid freeTail permitted
        let final := regions lt adj d xs formed.fuel formed.state
        have oneModel : one.Rep final.state := by
          apply rep_rewrite oneInv.rep
          intro i hi
          exact unchanged i (oneInv.rep.bounded hi)
        have size : s.nodes.size ≤ formed.state.nodes.size := by
          have member := one.locate_mem lt x
          have lo := oneInv.after _ member
          have hi := oneInv.rep.bounded member
          exact Nat.le_trans lo (Nat.le_of_lt hi)
        have floorFrame (i : Nat) (bound : i<s.nodes.size) : final.state.nodes[i]?=s.nodes[i]? := by
          have old : before.nodes[i]?=s.nodes[i]? := by
            simp [before,start,Array.getElem?_push,show i≠s.nodes.size by omega]
          exact (unchanged i (by omega)).trans ((beforeFrame i bound).trans old)
        refine ⟨one::later,?_,?_,?_,?_,?_⟩
        · simpa [regions,free,formed,todo,before,root] using
            congrArg (List.cons s.nodes.size) roots
        · simp only [List.map_cons,cutList,GroupingFIFO.regions]
          change one.tree :: later.map Shadow.tree = refPart.tree ::
            GroupingFIFO.regions lt adj d budget refPart.fuel refPart.free
          rw [oneTree,trees,←fuelEq,freeEq]
        · have first : formed.splits=refPart.tree.pivots.length := by
            simpa [formed,refPart,initialTree,Shadow.tree,Tree.pivots] using splitsHere
          simp only [regions,free,ite_true,cutList,GroupingFIFO.regions,List.flatMap_cons,List.length_append]
          change formed.splits+final.splits=refPart.tree.pivots.length+
            ((GroupingFIFO.regions lt adj d budget refPart.fuel refPart.free).flatMap Tree.pivots).length
          rw [first,splitsLater,←fuelEq,freeEq]
        · intro t mem
          have same : (regions lt adj d (x::xs) fuel s).state = final.state := by
            simp [regions,free,formed,todo,before,final]
          rw [same]
          rcases List.mem_cons.mp mem with rfl | laterMem
          · exact ⟨oneModel,oneInv.nd⟩
          · exact models t laterMem
        · simpa [regions,free,formed,todo,before,final] using floorFrame
    · have skipped : freeList s (x::xs)=freeList s xs := by simp [freeList,free]
      have activeTail (v : Fin n) (hv : s.owners.get v=.free) : v∈xs := by
        rcases List.mem_cons.mp (allFree v hv) with rfl | mem
        · exact (free hv).elim
        · exact mem
      obtain ⟨later,roots,trees,splits,models,frames⟩ := ih budget fuel s ndTail valid activeTail (by simpa [skipped] using enough)
      exact ⟨later,by simpa [regions,free] using roots,by simpa [skipped] using trees,
        by simpa [regions,free,skipped] using splits,
        by simpa [regions,free] using models,by simpa [regions,free] using frames⟩

private theorem run_agrees {rank : Fin n → Nat} {lt : Less (Fin n)}
    (order : ∀ x y, lt x y=decide (rank x<rank y)) (injective : Function.Injective rank)
    (adj : Fin n → List (Fin n)) (d : Nat) (seeds : List (Fin n)) (nd : seeds.Nodup) :
    (run lt adj d seeds).forest = GroupingFIFO.forest lt adj d seeds ∧
      (run lt adj d seeds).splits = ((GroupingFIFO.forest lt adj d seeds).flatMap Tree.pivots).length := by
  have initialFree (x : Fin n) : (initial seeds).owners.get x=.free ↔ x∈seeds := by
    have empty : (Vector.replicate n Status.excluded).get x=.excluded := Vector.getElem_replicate x.isLt
    change (paint .free seeds (Vector.replicate n .excluded)).get x=.free ↔ _
    rw [paint_get,empty]
    split <;> simp_all
  have initialList : freeList (initial seeds) seeds = seeds :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true ((initialFree x).mpr hx))
  obtain ⟨shadows,slots,trees,splits,reps,_⟩ := regions_agree order injective adj d seeds.length
    (rowMass adj seeds) (initial seeds) seeds nd (initial_valid seeds)
    (fun x h => (initialFree x).mp h) (by simp [initialList])
  let grown := run lt adj d seeds
  change shadows.map Shadow.slot = grown.roots at slots
  have same : grown.forest = shadows.map Shadow.tree := by
    unfold Grown.forest
    rw [←slots,List.filterMap_map,←List.filterMap_eq_map]
    apply List.filterMap_congr
    intro t ht
    exact (reps t ht).1.project_full (reps t ht).2
  exact ⟨same.trans (by simpa [GroupingFIFO.forest,initialList] using trees),
    by simpa [run,GroupingFIFO.forest,initialList] using splits⟩

/-- The direct-address program and comparison FIFO return the same forest for
a strict order represented by an injective ranking of the native vertex IDs. -/
theorem forest_eq {rank : Fin n → Nat} {lt : Less (Fin n)}
    (order : ∀ x y, lt x y=decide (rank x<rank y)) (injective : Function.Injective rank)
    (adj : Fin n → List (Fin n)) (d : Nat) (seeds : List (Fin n)) (nd : seeds.Nodup) :
    (run lt adj d seeds).forest = GroupingFIFO.forest lt adj d seeds :=
  (run_agrees order injective adj d seeds nd).1

/-- One recorded native split per pivot in the actual grouping output. -/
theorem split_count {rank : Fin n → Nat} {lt : Less (Fin n)}
    (order : ∀ x y, lt x y=decide (rank x<rank y)) (injective : Function.Injective rank)
    (adj : Fin n → List (Fin n)) (d : Nat) (seeds : List (Fin n)) (nd : seeds.Nodup) :
    let r := run lt adj d seeds
    r.splits = (r.forest.flatMap Tree.pivots).length := by
  obtain ⟨forest,count⟩ := run_agrees order injective adj d seeds nd
  exact count.trans (congrArg (fun x => (x.flatMap Tree.pivots).length) forest).symm

/-- A cover that certifies the pivot count bounds native split writes and the
total number of allocated node slots. Each split sort consumes `2*d` elements,
the same charge as relabeling the two new leaves. -/
theorem cover_cost {rank : Fin n → Nat} {lt : Less (Fin n)}
    (order : ∀ x y, lt x y=decide (rank x<rank y)) (injective : Function.Injective rank)
    (adj : Fin n → List (Fin n)) (d : Nat) (positive : 0<d) (seeds : List (Fin n)) (nd : seeds.Nodup)
    {bound : Nat} {rows : SSSP.OrderedGrouping.Rows} {vs : List Nat}
    (cover : SSSP.OrderedGrouping.Cover d bound rows vs)
    (same : ((run lt adj d seeds).forest.flatMap Tree.pivots).length=cover.pivots.length) :
    let r := run lt adj d seeds
    r.splitWrites ≤ 2*vs.length ∧ r.state.nodes.size ≤ seeds.length+2*vs.length := by
  let r := run lt adj d seeds
  have counts := (split_count order injective adj d seeds nd).trans same
  obtain ⟨slots,writes⟩ := run_allocation lt adj d seeds
  have root := run_root_count lt adj d seeds
  have charged := SSSP.OrderedGrouping.Costs.total_split_entries cover
  change r.splits = cover.pivots.length at counts
  change r.state.nodes.size=r.roots.length+2*r.splits at slots
  change r.splitWrites=2*d*r.splits at writes
  change r.roots.length≤seeds.length at root
  have lower : 2*r.splits ≤ 2*d*r.splits := Nat.mul_le_mul_right _ (by omega)
  rw [←counts] at charged
  change r.splitWrites ≤ 2*vs.length ∧ r.state.nodes.size ≤ seeds.length+2*vs.length
  omega

end UndirectedSSSP.IndexedGroupingGrowth
