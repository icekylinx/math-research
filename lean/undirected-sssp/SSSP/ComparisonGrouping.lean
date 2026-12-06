import Std

/-! Comparison-only executable counterpart of the finite rank model. The original
vertex IDs form the data type `V`. A caller supplies its strict comparison, an
arbitrary seed order, and the adjacency rows. The only sorts occur when a leaf
reaches capacity or when its final proposals and members are merged. -/
namespace SSSP.OrderedGrouping.Comparison

abbrev Less (V : Type u) := V → V → Bool

structure Block (V : Type u) where
  lower : Option V
  upper : Option V
  members : List V
  deriving Repr, DecidableEq

inductive Tree (V : Type u) where
  | leaf (members : List V)
  | fork (pivot : V) (left right : Tree V)
  deriving Repr, DecidableEq

def Block.inside (lt : Less V) (b : Block V) (y : V) : Bool :=
  b.lower.all (fun p => !(lt y p)) && b.upper.all (fun p => lt y p)

def Tree.atKey (lt : Less V) (x : V) (l h : Option V) : Tree V → Block V
  | .leaf vs => ⟨l,h,vs⟩
  | .fork p left right => if lt x p then left.atKey lt x l (some p) else right.atKey lt x (some p) h

def Tree.blocks (l h : Option V) : Tree V → List (Block V)
  | .leaf vs => [⟨l,h,vs⟩]
  | .fork p left right => left.blocks l (some p) ++ right.blocks (some p) h

def Tree.pivots : Tree V → List V
  | .leaf _ => []
  | .fork p left right => p :: (left.pivots ++ right.pivots)

def ordered (lt : Less V) (xs : List V) := xs.mergeSort (fun a b => !(lt b a))

def Tree.admit (lt : Less V) (d : Nat) (y : V) : Tree V → Tree V
  | .leaf vs =>
    let xs := y::vs
    if xs.length = 2*d then
      let sort := ordered lt xs
      .fork (sort[d]?.getD y) (.leaf (sort.take d)) (.leaf (sort.drop d))
    else .leaf xs
  | .fork p left right =>
    if lt y p then .fork p (left.admit lt d y) right else .fork p left (right.admit lt d y)

def row (adj : V → List V) (x : V) := (adj x).map (fun y => (x,y))

def rowMass (adj : V → List V) : List V → Nat
  | [] => 0
  | x::xs => (adj x).length + rowMass adj xs

/-- FIFO incidences and a fuel value fixed solely by row lengths. -/
def drain [DecidableEq V] (lt : Less V) (adj : V → List V) (d : Nat) :
    Nat → Tree V → List V → List (V×V) → Tree V × List V
  | 0, t, free, _ => (t,free)
  | _+1, t, free, [] => (t,free)
  | q+1, t, free, (x,y)::todo =>
    if y∈free ∧ (t.atKey lt x none none).inside lt y then
      drain lt adj d q (t.admit lt d y) (free.erase y) (todo ++ row adj y)
    else drain lt adj d q t free todo

def regions [DecidableEq V] (lt : Less V) (adj : V → List V) (d : Nat) : Nat → List V → List (Tree V)
  | 0, _ => []
  | _+1, [] => []
  | k+1, s::xs =>
    let a := drain lt adj d (rowMass adj (s::xs)) (.leaf [s]) xs (row adj s)
    a.1 :: regions lt adj d k a.2

def least? (lt : Less V) : List V → Option V
  | [] => none
  | x::xs => match least? lt xs with
    | none => some x
    | some y => some (if lt x y then x else y)

def boundary [DecidableEq V] (lt : Less V) (blocks : List (Block V)) (b : Block V)
    (y : V) : Option V :=
  if b.upper.any (fun h => !(lt y h)) then b.upper
  else (blocks.find? (fun v => decide (y∈v.members))).bind Block.lower

def proposal [DecidableEq V] (lt : Less V) (adj : V → List V) (univ : List V)
    (blocks : List (Block V)) (b : Block V) (x : V) : Option V :=
  (least? lt ((adj x).filter (fun y => decide (y∈univ ∧ y∉b.members) && lt x y))).bind
    (boundary lt blocks b)

def sweep (lt : Less V) : List V → List V → List (V × Option V)
  | _, [] => []
  | cuts, x::xs =>
    let remaining := cuts.dropWhile (fun p => lt p x)
    (x,remaining.head?) :: sweep lt remaining xs

structure Answer (V : Type u) where
  purchases : List V
  /-- A bag ID is the pair of row number and the `Option V` closer within that row. -/
  blocks : List (List (V × Option V))
  deriving Repr, DecidableEq

def finishBlock [DecidableEq V] (lt : Less V) (adj : V → List V) (seeds : List V)
    (bs : List (Block V)) (b : Block V) :=
  let cuts := b.members.filterMap (proposal lt adj seeds bs b)
  sweep lt (ordered lt cuts) (ordered lt b.members)

/-- The full procedure on native IDs. The key interface is precisely `lt`; in
particular, the function has no key-ranking, arithmetic-key, or hashing operation. -/
def run [DecidableEq V] (lt : Less V) (adj : V → List V) (d : Nat) (seeds : List V) : Answer V :=
  let forest := regions lt adj d seeds.length seeds
  let bs := forest.flatMap (Tree.blocks none none)
  ⟨forest.flatMap Tree.pivots, bs.map (finishBlock lt adj seeds bs)⟩

/-- Agreement of comparison oracles preserves the entire concrete output,
regardless of adaptive comparison order, seed order, or incidence multiplicity. -/
theorem oracle_agreement [DecidableEq V] (a b : Less V) (oracle : ∀ x y, a x y = b x y)
    (adj : V → List V) (d : Nat) (seeds : List V) : run a adj d seeds = run b adj d seeds := by
  have eq : a = b := funext (fun x => funext (oracle x))
  rw [eq]

/-- The ranks in this theorem appear only in the mathematical right-hand run.
The native run on the left receives only the same pairwise comparison replies. -/
theorem native_agrees_with_rank_oracle [DecidableEq V] (lt : Less V) (rank : V→Nat)
    (ord : ∀ x y, lt x y = decide (rank x < rank y)) (adj : V → List V) (d : Nat) (seeds : List V) :
    run lt adj d seeds = run (fun x y => decide (rank x < rank y)) adj d seeds :=
  oracle_agreement _ _ ord _ _ _

end SSSP.OrderedGrouping.Comparison

namespace SSSP.OrderedGrouping.Comparison

structure Embedding (f : V→W) (small : Less V) (large : Less W) : Prop where
  injective : ∀ {x y}, f x=f y → x=y
  compares : ∀ x y, large (f x) (f y) = small x y

def Block.rename (f : V→W) (b : Block V) : Block W :=
  ⟨b.lower.map f,b.upper.map f,b.members.map f⟩

def Tree.rename (f : V→W) : Tree V → Tree W
  | .leaf xs => .leaf (xs.map f)
  | .fork p l r => .fork (f p) (l.rename f) (r.rename f)

private def pair (f : V→W) (xy : V×V) : W×W := (f xy.1,f xy.2)
private def entry (f : V→W) (xp : V×Option V) : W×Option W := (f xp.1,xp.2.map f)

def Answer.rename (f : V→W) (a : Answer V) : Answer W :=
  ⟨a.purchases.map f,a.blocks.map (List.map (entry f))⟩

theorem Embedding.ordered {f : V→W} (E : Embedding f small large) (xs : List V) :
    ordered large (xs.map f) = (ordered small xs).map f :=
  (List.map_mergeSort (fun a _ b _ => by simp [E.compares])).symm

private theorem Embedding.has {f : V→W} (E : Embedding f small large) {x : V} {xs : List V} :
    f x ∈ xs.map f ↔ x ∈ xs := by
  constructor
  · intro h; obtain ⟨a,ha,e⟩ := List.mem_map.mp h; exact E.injective e ▸ ha
  · intro h; exact List.mem_map.mpr ⟨x,h,rfl⟩

private theorem Embedding.erase [DecidableEq V] [DecidableEq W] {f : V→W}
    (E : Embedding f small large) (xs : List V) (y : V) :
    (xs.map f).erase (f y) = (xs.erase y).map f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x=y
    · subst x; simp
    · have ne : f x ≠ f y := fun h => eq (E.injective h)
      simp [List.erase_cons,eq, ne, ih]

private theorem map_default (f : V→W) (o : Option V) (y : V) :
    (o.map f).getD (f y) = f (o.getD y) := by cases o <;> rfl

private theorem Embedding.inside {f : V→W} (E : Embedding f small large) (b : Block V) (z : V) :
    (b.rename f).inside large (f z) = b.inside small z := by
  obtain ⟨l,h,vs⟩ := b
  cases l <;> cases h <;> simp [Block.inside,Block.rename,Option.all,E.compares]

private theorem Embedding.atKey {f : V→W} (E : Embedding f small large) (t : Tree V) (z : V)
    (l h : Option V) : (t.rename f).atKey large (f z) (l.map f) (h.map f) =
      (t.atKey small z l h).rename f := by
  induction t generalizing l h with
  | leaf _ => rfl
  | fork p left right il ir =>
    by_cases test : small z p <;> simp [Tree.rename,Tree.atKey,E.compares,test,il,ir]
    · exact il l (some p)
    · exact ir (some p) h

private theorem Embedding.admit {f : V→W} (E : Embedding f small large) (t : Tree V) (d : Nat) (z : V) :
    (t.rename f).admit large d (f z) = (t.admit small d z).rename f := by
  induction t with
  | leaf xs =>
    simp only [Tree.rename,Tree.admit,List.length_cons,List.length_map]
    split
    · have eq := E.ordered (z::xs)
      simp only [List.map_cons] at eq
      simp [eq,Tree.rename,List.getElem?_map,map_default]
    · rfl
  | fork p l r il ir =>
    by_cases test : small z p <;> simp [Tree.rename,Tree.admit,E.compares,test,il,ir]

private theorem blocks_map (f : V→W) (t : Tree V) (l h : Option V) :
    (t.rename f).blocks (l.map f) (h.map f) = (t.blocks l h).map (Block.rename f) := by
  induction t generalizing l h with
  | leaf _ => rfl
  | fork p left right il ir =>
    simp only [Tree.rename,Tree.blocks,List.map_append]
    rw [←il l (some p), ←ir (some p) h]
    rfl

private theorem pivots_map (f : V→W) (t : Tree V) :
    (t.rename f).pivots = t.pivots.map f := by
  induction t with
  | leaf _ => rfl
  | fork p l r il ir => simp [Tree.rename,Tree.pivots,il,ir]

private theorem row_map (f : V→W) (rows : ∀ x, other (f x) = (adj x).map f) (x : V) :
    row other (f x) = (row adj x).map (pair f) := by simp [row,rows,List.map_map,Function.comp_def,pair]

private theorem mass_map (f : V→W) (rows : ∀ x, other (f x) = (adj x).map f) (xs : List V) :
    rowMass other (xs.map f) = rowMass adj xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rowMass,rows,ih]

private theorem Embedding.drain [DecidableEq V] [DecidableEq W] {f : V→W}
    (E : Embedding f small large) (rows : ∀ x, other (f x) = (adj x).map f)
    (fuel d : Nat) (t : Tree V) (xs : List V) (todo : List (V×V)) :
    drain large other d fuel (t.rename f) (xs.map f) (todo.map (pair f)) =
    let result := drain small adj d fuel t xs todo
    (result.1.rename f, result.2.map f) := by
  induction fuel generalizing t xs todo with
  | zero => rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons e todo =>
      obtain ⟨a,b⟩ := e
      have allowed : ((t.rename f).atKey large (f a) none none).inside large (f b) =
         (t.atKey small a none none).inside small b := by
        rw [show (t.rename f).atKey large (f a) none none = _ from E.atKey t a none none,E.inside]
      simp only [List.map_cons,pair,Comparison.drain,allowed,E.has]
      split
      · rw [E.admit, E.erase, row_map f rows, ←List.map_append]
        exact ih _ _ _
      · exact ih _ _ _

private theorem Embedding.regions [DecidableEq V] [DecidableEq W] {f : V→W}
    (E : Embedding f small large) (rows : ∀ x, other (f x) = (adj x).map f)
    (fuel d : Nat) (xs : List V) :
    regions large other d fuel (xs.map f) = (regions small adj d fuel xs).map (Tree.rename f) := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have step := E.drain rows (rowMass adj (x::xs)) d (.leaf [x]) xs (row adj x)
      simp only [Tree.rename,List.map_cons,List.map_nil, ← row_map f rows] at step
      simp only [List.map_cons,Comparison.regions,←row_map f rows,Tree.rename,List.map_nil]
      have mass := mass_map f rows (x::xs)
      simp only [List.map_cons] at mass
      rw [mass,step,ih]

end SSSP.OrderedGrouping.Comparison

namespace SSSP.OrderedGrouping.Comparison

private theorem Embedding.least {f : V→W} (E : Embedding f small large) (xs : List V) :
    least? large (xs.map f) = (least? small xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases he : least? small xs with
    | none => simp [least?,ih,he]
    | some y => by_cases h : small x y <;> simp [least?,ih,he,E.compares,h]

private theorem Embedding.boundary [DecidableEq V] [DecidableEq W] {f : V→W}
    (E : Embedding f small large) (bs : List (Block V)) (b : Block V) (y : V) :
    boundary large (bs.map (Block.rename f)) (b.rename f) (f y) = (boundary small bs b y).map f := by
  have find : (bs.map (Block.rename f)).find? (fun v => decide (f y∈v.members)) =
      (bs.find? (fun v => decide (y∈v.members))).map (Block.rename f) := by
    rw [List.find?_map]
    simp [Function.comp_def,Block.rename,E.has]
  have atHi : (b.rename f).upper.any (fun h => !(large (f y) h)) = b.upper.any (fun h => !(small y h)) := by
    cases z : b.upper <;> simp [Block.rename,z,Option.any,E.compares]
  unfold Comparison.boundary
  rw [atHi,find]
  split
  · rfl
  · cases (bs.find? (fun v => decide (y∈v.members))) <;> rfl

private theorem Embedding.proposal [DecidableEq V] [DecidableEq W] {f : V→W}
    (E : Embedding f small large) (rows : ∀ x, other (f x) = (adj x).map f)
    (seeds : List V) (bs : List (Block V)) (b : Block V) (x : V) :
    proposal large other (seeds.map f) (bs.map (Block.rename f)) (b.rename f) (f x) =
    (proposal small adj seeds bs b x).map f := by
  let kept := (adj x).filter (fun y => decide (y∈seeds ∧ y∉b.members) && small x y)
  have filter : ((other (f x)).filter (fun y => decide (y∈seeds.map f ∧ y∉(b.rename f).members) && large (f x) y))
      = kept.map f := by
    rw [rows,List.filter_map]
    apply congrArg (List.map f)
    apply List.filter_congr
    intro y _
    change (decide (f y ∈ seeds.map f ∧ f y ∉ b.members.map f) && large (f x) (f y)) = _
    simp only [E.has, E.compares]
  unfold Comparison.proposal
  rw [filter,E.least]
  change ((least? small kept).map f).bind _ = ((least? small kept).bind _).map f
  cases h : least? small kept with
  | none => rfl
  | some y => exact E.boundary bs b y

private theorem Embedding.drop [DecidableEq V] [DecidableEq W] {f : V→W}
    (E : Embedding f small large) (xs : List V) (x : V) :
    (xs.map f).dropWhile (fun p => large p (f x)) = (xs.dropWhile (fun p => small p x)).map f := by
  induction xs with
  | nil => rfl
  | cons z zs ih => by_cases h : small z x <;> simp [List.dropWhile,h,E.compares,ih]

private theorem Embedding.sweep [DecidableEq V] [DecidableEq W] {f : V→W}
    (E : Embedding f small large) (xs cuts : List V) :
    sweep large (cuts.map f) (xs.map f) = (sweep small cuts xs).map (entry f) := by
  induction xs generalizing cuts with
  | nil => rfl
  | cons x xs ih => simp [Comparison.sweep,E.drop,ih,entry]

private theorem Embedding.finish [DecidableEq V] [DecidableEq W] {f : V→W}
    (E : Embedding f small large) (rows : ∀ x, other (f x) = (adj x).map f)
    (seeds : List V) (bs : List (Block V)) (b : Block V) :
    finishBlock large other (seeds.map f) (bs.map (Block.rename f)) (b.rename f) =
    (finishBlock small adj seeds bs b).map (entry f) := by
  let cut := Comparison.proposal small adj seeds bs b
  have filters : (b.rename f).members.filterMap
      (Comparison.proposal large other (seeds.map f) (bs.map (Block.rename f)) (b.rename f)) =
      (b.members.filterMap cut).map f := by
    change (b.members.map f).filterMap _ = _
    rw [List.filterMap_map,List.map_filterMap]
    apply congrArg (fun g => b.members.filterMap g)
    funext z
    exact E.proposal rows seeds bs b z
  unfold finishBlock
  rw [filters]
  change Comparison.sweep large (Comparison.ordered large ((b.members.filterMap cut).map f))
    (Comparison.ordered large (b.members.map f)) = _
  rw [E.ordered,E.ordered,E.sweep]

theorem blocks_rename [DecidableEq V] [DecidableEq W] {f : V→W}
    (E : Embedding f small large) (rows : ∀ x, other (f x) = (adj x).map f)
    (d : Nat) (seeds : List V) :
    (regions large other d (seeds.map f).length (seeds.map f)).flatMap (Tree.blocks none none) =
      ((regions small adj d seeds.length seeds).flatMap (Tree.blocks none none)).map (Block.rename f) := by
  rw [List.length_map,E.regions rows]
  generalize regions small adj d seeds.length seeds = forest
  induction forest with
  | nil => rfl
  | cons t ts ih =>
    have one := blocks_map f t none none
    change (t.rename f).blocks none none = (t.blocks none none).map (Block.rename f) at one
    simp [one,ih]

/-- Full output transport for the executable comparison-only grouping. This
includes FIFO admissions and rejects, median purchases, final endpoint choices,
and the local sorted two-list scan. The injected names may be semantic ranks. -/
theorem run_rename [DecidableEq V] [DecidableEq W] {f : V→W}
    (E : Embedding f small large) (rows : ∀ x, other (f x) = (adj x).map f)
    (d : Nat) (seeds : List V) :
    run large other d (seeds.map f) = (run small adj d seeds).rename f := by
  let forest := regions small adj d seeds.length seeds
  let bs := forest.flatMap (Tree.blocks none none)
  have leaves := blocks_rename E rows d seeds
  rw [List.length_map,E.regions rows] at leaves
  change (forest.map (Tree.rename f)).flatMap (Tree.blocks none none) = bs.map (Block.rename f) at leaves
  have buys : (forest.map (Tree.rename f)).flatMap Tree.pivots = (forest.flatMap Tree.pivots).map f := by
    induction forest with
    | nil => rfl
    | cons t ts ih => simp [pivots_map,ih]
  unfold run
  rw [List.length_map,E.regions rows]
  change Answer.mk ((forest.map (Tree.rename f)).flatMap Tree.pivots)
           (((forest.map (Tree.rename f)).flatMap (Tree.blocks none none)).map _) = _
  rw [leaves,buys]
  simp [Answer.rename,forest,bs,List.map_map,Function.comp_def,E.finish rows,leaves]

end SSSP.OrderedGrouping.Comparison
