import SSSP.GroupingCosts

/-! Concrete direct-address storage for grouping. Vertex addresses are original
IDs; their price order is an independent Boolean comparison oracle. Grow and
split never search the price tree to obtain a resident's current block. -/
namespace SSSP.OrderedGrouping.OwnerIndex
open Comparison

abbrev Site (n : Nat) := Fin n
abbrev Tile (n : Nat) := Comparison.Block (Site n)

structure Store (n : Nat) where
  owners : Vector (Option Nat) n
  blocks : Array (Tile n)
  deriving Repr

def empty (n : Nat) : Store n := ⟨Vector.replicate n none,#[]⟩

def atSite (h : Store n) (x : Site n) : Option Nat := h.owners[x.val]'x.isLt

def current (h : Store n) (x : Site n) : Option (Tile n) :=
  (atSite h x).bind (fun index => h.blocks[index]?)

/-- Two indexed loads suffice for a successful current-block lookup. -/
theorem direct_read (h : Store n) (x : Site n) (index : Nat) (b : Tile n)
    (owner : atSite h x=some index) (slot : h.blocks[index]?=some b) : current h x=some b := by
  simp [current,owner,slot]

private def markOne (a : Vector (Option Nat) n) (x : Site n) (slot : Nat) :=
  a.set x.val (some slot) x.isLt

/-- One indexed word write per listed member. -/
def mark (a : Vector (Option Nat) n) (slot : Nat) : List (Site n) → Vector (Option Nat) n
  | [] => a
  | x::xs => mark (markOne a x slot) slot xs

private theorem one_read (a : Vector (Option Nat) n) (x y : Site n) (slot : Nat) :
    (markOne a y slot)[x.val]'x.isLt = if x=y then some slot else a[x.val]'x.isLt := by
  simp only [markOne,Vector.getElem_set]
  by_cases eq : x=y
  · subst y; simp
  · have ne : y.val≠x.val := fun h => eq (Fin.ext h.symm)
    simp [eq,ne]

theorem mark_read (a : Vector (Option Nat) n) (slot : Nat) (xs : List (Site n)) (x : Site n) :
    (mark a slot xs)[x.val]'x.isLt = if x∈xs then some slot else a[x.val]'x.isLt := by
  induction xs generalizing a with
  | nil => simp [mark]
  | cons y ys ih =>
    rw [mark,ih,one_read]
    by_cases he : x=y <;> by_cases rest : x∈ys <;> simp [he,rest]

def contains (lt : Less (Site n)) (b : Tile n) (y : Site n) : Bool × Nat :=
  let upper : Bool × Nat := match b.upper with
    | none => (true,0)
    | some h => (lt y h,1)
  match b.lower with
  | none => upper
  | some l => if lt y l then (false,1) else (upper.1,upper.2+1)

theorem contains_checked (lt : Less (Site n)) (b : Tile n) (y : Site n) :
    (contains lt b y).1=b.inside lt y ∧ (contains lt b y).2≤2 := by
  obtain ⟨l,h,xs⟩ := b
  cases l <;> cases h <;> simp [contains,Comparison.Block.inside,Option.all] <;>
    split <;> simp_all

def openSeed (h : Store n) (s : Site n) : Store n :=
  ⟨markOne h.owners s h.blocks.size,h.blocks.push ⟨none,none,[s]⟩⟩

def insertSite (h : Store n) (j : Nat) (b : Tile n) (y : Site n) : Store n :=
  ⟨markOne h.owners y j,h.blocks.setIfInBounds j {b with members:=y::b.members}⟩

def installSplit (h : Store n) (j : Nat) (left right : Tile n) : Store n :=
  ⟨mark (mark h.owners j left.members) h.blocks.size right.members,
     (h.blocks.setIfInBounds j left).push right⟩

def Sound (h : Store n) : Prop :=
  (∀x j, atSite h x=some j → ∃b,h.blocks[j]?=some b ∧ x∈b.members) ∧
  (∀j b,h.blocks[j]?=some b → ∀x∈b.members,atSite h x=some j)

theorem empty_sound (n : Nat) : Sound (empty n) := by
  constructor <;> simp [empty,atSite]

/-- The slot relation after adding a fresh seed. -/
theorem seed_sound (h : Store n) (sound : Sound h) (s : Site n) (free : atSite h s=none) :
    Sound (openSeed h s) := by
  have op (x : Site n) : atSite (openSeed h s) x = if x=s then some h.blocks.size else atSite h x :=
    one_read h.owners x s _
  constructor
  · intro x j owner
    rw [op] at owner
    by_cases eq : x=s
    · have e : h.blocks.size=j := Option.some.inj (by simpa [eq] using owner); subst j
      exact ⟨⟨none,none,[s]⟩,by simp [openSeed,Array.getElem?_push],by simp [eq]⟩
    · obtain ⟨b,slot,member⟩ := sound.1 x j (by simpa [eq] using owner)
      have ne : j≠h.blocks.size := by intro e; simp [e] at slot
      exact ⟨b,by simpa [openSeed,Array.getElem?_push,ne] using slot,member⟩
  · intro j b entry x hx
    change (h.blocks.push ⟨none,none,[s]⟩)[j]?=some b at entry
    rw [Array.getElem?_push] at entry
    by_cases fresh : j=h.blocks.size
    · have e : (⟨none,none,[s]⟩ : Tile n)=b := Option.some.inj (by simpa [fresh] using entry)
      subst b; have eq : x=s := by simpa using hx
      simp [op,eq,fresh]
    · have before := sound.2 j b (by simpa [fresh] using entry) x hx
      have ne : x≠s := by intro e; rw [e,free] at before; contradiction
      simpa [op,ne] using before

/-- Adding one member changes one vertex pointer and one block slot. Members
already in that block immediately see its updated member list. -/
theorem insert_sound (h : Store n) (sound : Sound h) (j : Nat) (b : Tile n)
    (slot : h.blocks[j]?=some b) (y : Site n) (free : atSite h y=none) :
    Sound (insertSite h j b y) := by
  let new : Tile n := {b with members:=y::b.members}
  have physical : j<h.blocks.size := Array.getElem?_eq_some_iff.mp slot |>.1
  have owner (x : Site n) : atSite (insertSite h j b y) x=if x=y then some j else atSite h x :=
    one_read h.owners x y j
  have row (s : Nat) : (insertSite h j b y).blocks[s]? = if s=j then some new else h.blocks[s]? := by
    simp only [insertSite,Array.getElem?_setIfInBounds,if_pos physical]
    by_cases eq : s=j <;> simp [eq,Ne.symm,new] at *
  constructor
  · intro x k own
    rw [owner] at own
    by_cases equal : x=y
    · have ij : j=k := Option.some.inj (by simpa [equal] using own); subst k
      exact ⟨new,by simp [row],by simp [new,equal]⟩
    · obtain ⟨v,old,xv⟩ := sound.1 x k (by simpa [equal] using own)
      by_cases same : k=j
      · subst k; have e : v=b := Option.some.inj (old.symm.trans slot); subst v
        exact ⟨new,by simp [row],by simp [new,xv]⟩
      · exact ⟨v,by simpa [row,same] using old,xv⟩
  · intro k v newrow x xv
    rw [row] at newrow
    by_cases same : k=j
    · subst k; have e : new=v := Option.some.inj (by simpa using newrow); subst v
      rcases List.mem_cons.mp xv with xy | prior
      · simp [owner,xy]
      · have old := sound.2 j b slot x prior
        by_cases equal : x=y <;> simp [owner,equal,old]
    · have old := sound.2 k v (by simpa [same] using newrow) x xv
      have ne : x≠y := by intro e; rw [e,free] at old; contradiction
      simpa [owner,ne] using old

/-- Splitting a slot overwrites the old slot with its left child and appends
its right child. Exactly the vertices in the two supplied child lists are
rewritten, so no unaffected high-degree vertex is revisited. -/
theorem split_sound (h : Store n) (sound : Sound h) (j : Nat) (b left right : Tile n)
    (slot : h.blocks[j]?=some b) (y : Site n) (free : atSite h y=none)
    (partition : (left.members++right.members).Perm (y::b.members))
    (separate : ∀x∈left.members,x∉right.members) : Sound (installSplit h j left right) := by
  have physical : j<h.blocks.size := Array.getElem?_eq_some_iff.mp slot |>.1
  have neg : j≠h.blocks.size := Nat.ne_of_lt physical
  have owners (x : Site n) : atSite (installSplit h j left right) x =
      if x∈right.members then some h.blocks.size else if x∈left.members then some j else atSite h x := by
    simp only [installSplit,atSite,mark_read]
  have rows (k : Nat) : (installSplit h j left right).blocks[k]? =
      if k=h.blocks.size then some right else if k=j then some left else h.blocks[k]? := by
    simp only [installSplit,Array.getElem?_push,Array.size_setIfInBounds,Array.getElem?_setIfInBounds,if_pos physical]
    by_cases eq : k=j <;> simp [eq,Ne.symm] at *
  have before (x : Site n) (mem : x∈left.members++right.members) (k : Nat) (old : atSite h x=some k) : k=j := by
    rcases List.mem_cons.mp (partition.mem_iff.mp mem) with eq | inB
    · rw [eq,free] at old; contradiction
    · exact Option.some.inj (old.symm.trans (sound.2 j b slot x inB))
  constructor
  · intro x k own
    rw [owners] at own
    by_cases r : x∈right.members
    · have e : h.blocks.size=k := Option.some.inj (by simpa [r] using own); subst k
      exact ⟨right,by simp [rows],r⟩
    · by_cases l : x∈left.members
      · have e : j=k := Option.some.inj (by simpa [r,l] using own); subst k
        exact ⟨left,by simp [rows,neg],l⟩
      · obtain ⟨v,has,mem⟩ := sound.1 x k (by simpa [r,l] using own)
        have noFresh : k≠h.blocks.size := by intro e; simp [e] at has
        have noOld : k≠j := by
          intro e; subst k; have vv : v=b := Option.some.inj (has.symm.trans slot); subst v
          have joined := partition.mem_iff.mpr (List.mem_cons_of_mem y mem)
          exact (List.mem_append.mp joined).elim l r
        exact ⟨v,by simpa [rows,noFresh,noOld] using has,mem⟩
  · intro k v newrow x member
    rw [rows] at newrow
    by_cases fresh : k=h.blocks.size
    · have vr : right=v := Option.some.inj (by simpa [fresh] using newrow); subst v
      simp [owners,member,fresh]
    · by_cases same : k=j
      · have vl : left=v := Option.some.inj (by simpa [fresh,same,neg] using newrow); subst v
        simp [owners,member,separate x member,same]
      · have old := sound.2 k v (by simpa [fresh,same] using newrow) x member
        have noLeft : x∉left.members := fun hx => same (before x (List.mem_append_left _ hx) k old)
        have noRight : x∉right.members := fun hx => same (before x (List.mem_append_right _ hx) k old)
        simpa [owners,noLeft,noRight] using old

/-- One actual native FIFO incidence. `ownerWrites` charges assignments to vertex
slots, `blockWrites` counts writes/appends to block slots, and `keys` counts
only calls to the native price order. -/
structure Result (n : Nat) where
  store : Store n
  admitted : Bool
  bought : Option (Site n)
  keys : Nat
  ownerWrites : Nat
  blockWrites : Nat
  deriving Repr

def add (lt : Less (Site n)) (d : Nat) (h : Store n) (j : Nat) (b : Tile n) (y : Site n)
    (tests : Nat) : Result n :=
  let members := y::b.members
  if members.length=2*d then
    let sorted := Costs.sort (fun a b => !(lt b a)) members
    let p := sorted.1[d]?.getD y
    let left : Tile n := ⟨b.lower,some p,sorted.1.take d⟩
    let right : Tile n := ⟨some p,b.upper,sorted.1.drop d⟩
    ⟨installSplit h j left right,true,some p,tests+sorted.2,left.members.length+right.members.length,2⟩
  else ⟨insertSite h j b y,true,none,tests,1,1⟩

def step (lt : Less (Site n)) (d : Nat) (h : Store n) (x y : Site n) : Result n :=
  let skip (tests : Nat) : Result n := ⟨h,false,none,tests,0,0⟩
  match atSite h y, atSite h x with
  | none,some j => match h.blocks[j]? with
    | none => skip 0
    | some b => let check := contains lt b y
                if check.1 then add lt d h j b y check.2 else skip check.2
  | _,_ => skip 0

/-- The indexed step has exactly the semantic interval acceptance decision at
its resident source and immediately ignores already assigned destinations. -/
theorem step_at (lt : Less (Site n)) (d : Nat) (h : Store n) (x y : Site n)
    (j : Nat) (b : Tile n) (owner : atSite h x=some j) (slot : h.blocks[j]?=some b)
    (free : atSite h y=none) :
    (step lt d h x y).admitted = b.inside lt y := by
  have equal := (contains_checked lt b y).1
  simp only [step,free,owner,slot]
  split
  · rename_i accept; have yes : b.inside lt y=true := equal.symm.trans accept
    rw [yes]; simp only [add]; split <;> rfl
  · rename_i reject; have no : b.inside lt y=false := Bool.eq_false_iff.mpr (fun hb => reject (equal.trans hb))
    exact no.symm

theorem step_owned (lt : Less (Site n)) (d : Nat) (h : Store n) (x y : Site n)
    (occupied : atSite h y=some j) : step lt d h x y = ⟨h,false,none,0,0,0⟩ := by
  simp [step,occupied]

/-- Precise per-event RAM and comparison costs at a full leaf. -/
theorem full_price (lt : Less (Site n)) (d height : Nat) (h : Store n) (j : Nat) (b : Tile n)
    (y : Site n) (tests : Nat) (full : (y::b.members).length=2*d) (cap : 2*d≤2^height) :
    let result := add lt d h j b y tests
    result.bought.isSome ∧ result.ownerWrites=2*d ∧ result.blockWrites=2 ∧ result.keys≤tests+2*d*height := by
  let xs := y::b.members
  let le := fun a b => !(lt b a)
  let zs := Costs.sort le xs
  have width : xs.length=2*d := full
  have len : zs.1.length=2*d := by
    change (Costs.sort le xs).1.length=_
    rw [Costs.sort_correct,List.length_mergeSort,width]
  have cmp := Costs.sort_comparisons le height xs (Nat.le_trans (Nat.le_of_eq width) cap)
  rw [width] at cmp
  change (add lt d h j b y tests).bought.isSome=true ∧ _
  simp only [add,if_pos full,Option.isSome_some,Bool.true_eq, true_and]
  change (zs.1.take d).length+(zs.1.drop d).length=2*d ∧ tests+zs.2≤_
  simp only [List.length_take,List.length_drop,len,eq_self,true_and]
  have enough : d≤2*d := by omega
  rw [Nat.min_eq_left enough]
  exact ⟨by omega, Nat.add_le_add_left cmp tests⟩

theorem added_sound (lt : Less (Site n)) (d : Nat) (h : Store n) (sound : Sound h) (j : Nat)
    (b : Tile n) (slot : h.blocks[j]?=some b) (y : Site n) (free : atSite h y=none)
    (nd : b.members.Nodup) (tests : Nat) : Sound (add lt d h j b y tests).store := by
  have fresh : y∉b.members := by intro hy; have o := sound.2 j b slot y hy; rw [free] at o; contradiction
  by_cases full : (y::b.members).length=2*d
  · let sorted := (Costs.sort (fun a b => !(lt b a)) (y::b.members)).1
    have perm : sorted.Perm (y::b.members) := by
      dsimp [sorted]; rw [Costs.sort_correct]; exact List.mergeSort_perm _ _
    have sortedND := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,nd⟩)
    have parts : (sorted.take d ++ sorted.drop d).Perm (y::b.members) := by simpa using perm
    have distinct : ∀x∈sorted.take d,x∉sorted.drop d := by
      have sep : (sorted.take d ++ sorted.drop d).Nodup := by simpa using sortedND
      intro x hx hr
      exact (List.pairwise_append.mp sep).2.2 x hx x hr rfl
    simp only [add,if_pos full]
    apply split_sound h sound j b _ _ slot y free parts distinct
  · simpa only [add,if_neg full] using insert_sound h sound j b slot y free

/-- A successful ordinary admission does not revisit existing members. -/
theorem nonfull_price (lt : Less (Site n)) (d : Nat) (h : Store n) (j : Nat) (b : Tile n)
    (y : Site n) (tests : Nat) (small : (y::b.members).length≠2*d) :
    let r := add lt d h j b y tests
    r.bought=none ∧ r.ownerWrites=1 ∧ r.blockWrites=1 ∧ r.keys=tests := by
  simp only [add,if_neg small,eq_self,and_self]

/-- A source block can be used to filter its neighboring IDs by two native
owner slots. The test makes no comparisons of input prices. -/
def exteriorID (h : Store n) (home : Nat) (y : Site n) : Bool :=
  (atSite h y).any (fun j => decide (j≠home))

private theorem home_iff (h : Store n) (sound : Sound h) (j : Nat) (b : Tile n)
    (entry : h.blocks[j]?=some b) (y : Site n) : atSite h y=some j ↔ y∈b.members := by
  constructor
  · intro hh; obtain ⟨v,found,member⟩ := sound.1 y j hh
    have same : v=b := Option.some.inj (found.symm.trans entry); simpa [same] using member
  · exact sound.2 j b entry y

theorem external_test (h : Store n) (sound : Sound h) (vs : List (Site n))
    (complete : ∀y, (atSite h y).isSome=true ↔ y∈vs)
    (j : Nat) (b : Tile n) (entry : h.blocks[j]?=some b) (y : Site n) :
    exteriorID h j y = decide (y∈vs ∧ y∉b.members) := by
  have iff := home_iff h sound j b entry y
  have all := complete y
  cases own : atSite h y with
  | none =>
    have absent : y∉vs := by intro h; have hy := all.mpr h; simp [own] at hy
    simp [exteriorID,own,absent]
  | some z =>
    have present : y∈vs := all.mp (by simp [own])
    by_cases eq : z=j
    · have inside := iff.mp (eq ▸ own); simp [exteriorID,own,eq,present,inside]
    · have outside : y∉b.members := fun hm => eq (Option.some.inj (own.symm.trans (iff.mpr hm)))
      simp [exteriorID,own,eq,present,outside]

/-- The proposal builder's physical fallback reads the target's block lower
endpoint directly, with no scan over final blocks. -/
def physicalBoundary (lt : Less (Site n)) (h : Store n) (b : Tile n) (y : Site n) : Option (Site n) :=
  if b.upper.any (fun p => !(lt y p)) then b.upper else (current h y).bind Comparison.Block.lower

private theorem array_find (h : Store n) (sound : Sound h) (y : Site n) :
    h.blocks.toList.find? (fun b => decide (y∈b.members)) = current h y := by
  cases own : atSite h y with
  | none =>
    have absent : ∀b∈h.blocks.toList, y∉b.members := by
      intro b hb ym
      obtain ⟨k,ke⟩ := List.mem_iff_getElem?.mp hb
      have qe : h.blocks[k]?=some b := by simpa using ke
      have found := sound.2 k b qe y ym
      rw [own] at found; contradiction
    rw [List.find?_eq_none.mpr (by intro b hb; simpa using absent b hb)]
    simp [current,own]
  | some j =>
    obtain ⟨b,entry,member⟩ := sound.1 y j own
    have present : b∈h.blocks.toList := List.mem_iff_getElem?.mpr ⟨j,by simpa using entry⟩
    cases hit : h.blocks.toList.find? (fun q => decide (y∈q.members)) with
    | none => have hs := List.find?_eq_none.mp hit b present; simp [member] at hs
    | some z =>
      have zm : y∈z.members := by simpa using List.find?_some hit
      have zrow := List.mem_of_find?_eq_some hit
      obtain ⟨k,ke⟩ := List.mem_iff_getElem?.mp zrow
      have qe : h.blocks[k]?=some z := by simpa using ke
      have addr := sound.2 k z qe y zm
      have eq : k=j := Option.some.inj (addr.symm.trans own); subst k
      have back : z=b := Option.some.inj (qe.symm.trans entry)
      simp [current,own,entry,back]

theorem boundary_same (lt : Less (Site n)) (h : Store n) (sound : Sound h) (b : Tile n) (y : Site n) :
    physicalBoundary lt h b y = Comparison.boundary lt h.blocks.toList b y := by
  simp [physicalBoundary,Comparison.boundary,array_find h sound y]

/-- Source lookup is hoisted out of the adjacency row. Each neighbor is tested
by vertex address. Only a higher external endpoint can enter the local minimum. -/
def directProposal (lt : Less (Site n)) (h : Store n) (adj : Site n→List (Site n))
    (j : Nat) (b : Tile n) (x : Site n) : Option (Site n) :=
  (Comparison.least? lt ((adj x).filter (fun y => exteriorID h j y && lt x y))).bind
    (physicalBoundary lt h b)

theorem direct_proposal_same (lt : Less (Site n)) (h : Store n) (sound : Sound h)
    (vs : List (Site n)) (complete : ∀y, (atSite h y).isSome=true ↔ y∈vs)
    (j : Nat) (b : Tile n) (entry : h.blocks[j]?=some b) (adj : Site n→List (Site n)) (x : Site n) :
    directProposal lt h adj j b x=Comparison.proposal lt adj vs h.blocks.toList b x := by
  simp [directProposal,Comparison.proposal,external_test h sound vs complete j b entry,
    funext (boundary_same lt h sound b)]

/-- The full physical vertex-pointer write allowance reserves one mark per seed
or admission and one per member of each recorded split. The block-slot writes
reserve one per seed/admission and one additional slot per split. -/
theorem recorded_writes (hd : 0<d) (adj : Rows) (symm : SymmetricRows adj)
    (vs : List Nat) (nd : vs.Nodup) (ub : ∀z∈vs,z<n) :
    let forest := Comparison.regions Refinement.natLT adj d vs.length vs
    let log := Costs.forestLog Refinement.natLT adj d vs.length vs
    forest.length + log.admissions + (log.inputs.map List.length).sum ≤ 3*vs.length ∧
    forest.length + log.admissions + log.inputs.length ≤ 2*vs.length := by
  let lt := Refinement.natLT
  let forest := Comparison.regions lt adj d vs.length vs
  let log := Costs.forestLog lt adj d vs.length vs
  have bound := Costs.forest_logged lt adj d vs.length vs
  have accepted : forest.length+log.admissions≤vs.length := bound.2.2.1
  have cap : 2*d ≤ 2^(2*d) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have all := (Costs.indexed_key_bound hd adj symm vs nd ub (2*d) cap).1
  change (log.inputs.map List.length).sum≤_ at all
  have pivot : log.inputs.length≤vs.length := by
    let cert := terminalCover hd adj symm vs nd ub
    have paid := (Refinement.forest_same hd adj symm vs.length vs nd ub (Nat.le_refl _)).1
    change forest.flatMap Comparison.Tree.pivots=cert.pivots at paid
    have sz : (forest.flatMap Comparison.Tree.pivots).length=log.inputs.length := bound.2.1
    have H := Costs.total_split_entries cert
    rw [←paid,sz] at H
    have lower := Nat.mul_le_mul_right log.inputs.length (show 2≤2*d by omega)
    omega
  change forest.length+log.admissions+(log.inputs.map List.length).sum≤_ ∧ forest.length+log.admissions+log.inputs.length≤_
  exact ⟨by omega,by omega⟩

private theorem positioned (xs : List α) (j : Nat) (old : α) (entry : xs[j]?=some old) :
    ∃ before after, xs=before++old::after ∧ ∀v,xs.set j v=before++v::after := by
  induction xs generalizing j with
  | nil => simp at entry
  | cons a xs ih =>
    cases j with
    | zero => have eq : a=old := Option.some.inj entry; subst a; exact ⟨[],xs,rfl,fun _ => rfl⟩
    | succ j =>
      obtain ⟨before,after,tail,seteq⟩ := ih j entry
      exact ⟨a::before,after,congrArg (a::·) tail,fun v => congrArg (a::·) (seteq v)⟩

/-- The physical mutation replaces exactly the one semantic leaf selected by
its source pointer, with the same children and pivot as comparison-tree admit.
The array keeps the right child's newly allocated slot at its end. -/
theorem stored_leaf_refines (lt : Less (Site n)) (d : Nat) (h : Store n) (j : Nat) (b : Tile n)
    (slot : h.blocks[j]?=some b) (y : Site n) (tests : Nat) :
    ∃before after, h.blocks.toList=before++b::after ∧
      (add lt d h j b y tests).store.blocks.toList.Perm
          (before++((Comparison.Tree.leaf b.members).admit lt d y).blocks b.lower b.upper++after) := by
  obtain ⟨pre,post,base,update⟩ := positioned h.blocks.toList j b (by simpa using slot)
  refine ⟨pre,post,base,?_⟩
  by_cases full : (y::b.members).length=2*d
  · let sorted := Comparison.ordered lt (y::b.members)
    let p := sorted[d]?.getD y
    let left : Tile n := ⟨b.lower,some p,sorted.take d⟩
    let right : Tile n := ⟨some p,b.upper,sorted.drop d⟩
    have good : (Costs.sort (fun a b => !(lt b a)) (y::b.members)).1=sorted := Costs.sort_correct _ _
    have raw : ((Comparison.Tree.leaf b.members).admit lt d y).blocks b.lower b.upper = [left,right] := by
      simp only [Comparison.Tree.admit,if_pos full,Comparison.Tree.blocks]; rfl
    rw [raw]
    simp only [add,if_pos full,good,installSplit,Array.toList_setIfInBounds] at ⊢
    rw [Array.toList_push]
    change ((h.blocks.setIfInBounds j left).toList++[right]).Perm (pre++[left,right]++post)
    rw [Array.toList_setIfInBounds,update]
    rw [List.append_assoc,List.append_assoc]
    exact (List.Perm.cons left (List.perm_append_singleton right post)).append_left pre
  · have raw : ((Comparison.Tree.leaf b.members).admit lt d y).blocks b.lower b.upper =
        [⟨b.lower,b.upper,y::b.members⟩] := by simp only [Comparison.Tree.admit,if_neg full,Comparison.Tree.blocks]
    rw [raw]
    simp only [add,if_neg full,insertSite,Array.toList_setIfInBounds,update,List.append_assoc]
    exact List.Perm.refl _

/-- The two-list FIFO appends neighbors in their input order. The queue's
rear list is reversed in the library representation. -/
def appendRow (adj : Site n→List (Site n)) (q : Std.Queue (Site n×Site n)) (x : Site n) :=
  (adj x).foldl (fun q y => q.enqueue (x,y)) q

def queueList (q : Std.Queue α) := q.dList++q.eList.reverse

private theorem enqueue_list (q : Std.Queue α) (x : α) : queueList (q.enqueue x)=queueList q++[x] := by
  simp [queueList,Std.Queue.enqueue,List.append_assoc]

theorem append_row_fifo (adj : Site n→List (Site n)) (q : Std.Queue (Site n×Site n)) (x : Site n) :
    queueList (appendRow adj q x)=queueList q++Comparison.row adj x := by
  let ys := adj x
  change queueList (ys.foldl _ q) = queueList q ++ ys.map _
  induction ys generalizing q with
  | nil => simp
  | cons y ys ih => simp [List.foldl,ih,enqueue_list,List.append_assoc]

/-- A physical growth run, interleaving seed scans with FIFO incidences. The
single fuel bound can be computed once from all input row lengths. -/
structure RunState (n : Nat) where
  table : Store n
  bought : List (Site n)
  keys : Nat
  pops : Nat
  ownerWrites : Nat
  blockWrites : Nat
  deriving Repr

def exec (lt : Less (Site n)) (adj : Site n→List (Site n)) (d : Nat) :
    Nat → List (Site n) → Std.Queue (Site n×Site n) → RunState n → RunState n
  | 0,_,_,s => s
  | fuel+1,seeds,q,s =>
    match q.dequeue? with
    | some ((x,y),tail) =>
      let v := step lt d s.table x y
      let next := if v.admitted then appendRow adj tail y else tail
      let bought := match v.bought with | none => s.bought | some z => z::s.bought
      exec lt adj d fuel seeds next ⟨v.store,bought,s.keys+v.keys,s.pops+1,
        s.ownerWrites+v.ownerWrites,s.blockWrites+v.blockWrites⟩
    | none => match seeds with
      | [] => s
      | x::xs =>
        if (atSite s.table x).isSome then exec lt adj d fuel xs q s
        else exec lt adj d fuel xs (appendRow adj q x)
          {s with table:=openSeed s.table x,ownerWrites:=s.ownerWrites+1,blockWrites:=s.blockWrites+1}

def grow (lt : Less (Site n)) (adj : Site n→List (Site n)) (d : Nat) (seeds : List (Site n)) :=
  exec lt adj d (seeds.length+Comparison.rowMass adj seeds) seeds ∅ ⟨empty n,[],0,0,0,0⟩

end SSSP.OrderedGrouping.OwnerIndex
