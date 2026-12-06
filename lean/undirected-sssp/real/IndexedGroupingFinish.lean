import SSSP.ComparisonGrouping
import Mathlib.Data.List.Nodup

/-! Indexed finishing for the comparison grouping procedure. An original vertex
stores its final block ordinal and lower boundary once. The row scan consumes
these entries directly and carries the winning neighbor's boundary with it. -/

namespace UndirectedSSSP.IndexedGroupingFinish

open SSSP.OrderedGrouping
open Comparison (Block Less)

variable {n : Nat}

structure Owner (n : Nat) where
  ordinal : Nat
  lower : Option (Fin n)

abbrev Slots (n : Nat) := Vector (Option (Owner n)) n

private def write (owner : Owner n) (slots : Slots n) (y : Fin n) : Slots n :=
  slots.set y.val (some owner) y.isLt

private def writeBlock (slots : Slots n) (ordinal : Nat) (b : Block (Fin n)) : Slots n :=
  b.members.foldl (write ⟨ordinal,b.lower⟩) slots

private def populate : Nat → Slots n → List (Block (Fin n)) → Slots n
  | _, slots, [] => slots
  | k, slots, b::bs => populate (k+1) (writeBlock slots k b) bs

/-- One write per member, and an empty entry for every inactive vertex. -/
def index (bs : List (Block (Fin n))) : Slots n :=
  populate 0 (Vector.replicate n none) bs

private theorem write_get (owner : Owner n) (slots : Slots n) (v y : Fin n) :
    (write owner slots v).get y = if v=y then some owner else slots.get y := by
  by_cases eq : v=y
  · subst v
    rw [ite_eq_left rfl]
    exact Vector.getElem_set_self _
  · rw [ite_eq_right eq]
    exact Vector.getElem_set_ne v.isLt y.isLt (fun h => eq (Fin.ext h))

private theorem writeBlock_get (slots : Slots n) (k : Nat) (b : Block (Fin n)) (y : Fin n) :
    (writeBlock slots k b).get y = if y ∈ b.members then some ⟨k,b.lower⟩ else slots.get y := by
  unfold writeBlock
  induction b.members generalizing slots with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,write_get,List.mem_cons]
    by_cases hy : y∈xs
    · simp [hy]
    · by_cases eq : x=y
      · subst x
        simp [hy]
      · simp [hy,eq,Ne.symm eq]

-- Specification used only in proofs. The executable reads `index` instead.
private def first (y : Fin n) : Nat → List (Block (Fin n)) → Option (Owner n)
  | _, [] => none
  | k, b::bs => if y∈b.members then some ⟨k,b.lower⟩ else first y (k+1) bs

private theorem first_some (y : Fin n) (k : Nat) (bs : List (Block (Fin n))) :
    (first y k bs).isSome = true ↔ y∈bs.flatMap Block.members := by
  induction bs generalizing k with
  | nil => simp [first]
  | cons b bs ih =>
    by_cases found : y∈b.members <;> simp [first,found,ih]

private theorem first_none (y : Fin n) (k : Nat) (bs : List (Block (Fin n))) :
    first y k bs = none ↔ y∉bs.flatMap Block.members := by
  have spec := first_some y k bs
  cases got : first y k bs <;> simp [got] at spec ⊢ <;> exact spec

private theorem first_lower (y : Fin n) (k : Nat) (bs : List (Block (Fin n))) :
    (first y k bs).bind Owner.lower =
      (bs.find? (fun b => decide (y∈b.members))).bind Block.lower := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    by_cases found : y∈b.members <;> simp [first,found,ih]

private theorem populate_get (y : Fin n) (k : Nat) (slots : Slots n)
    (bs : List (Block (Fin n))) (nd : (bs.flatMap Block.members).Nodup) :
    (populate k slots bs).get y = (first y k bs).or (slots.get y) := by
  induction bs generalizing k slots with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨_,ndTail,disjoint⟩ := List.nodup_append.mp nd
    rw [populate,ih _ _ ndTail,writeBlock_get,first]
    by_cases found : y∈b.members
    · have absent : y∉bs.flatMap Block.members := fun h => disjoint y found y h rfl
      rw [(first_none _ _ _).2 absent,ite_eq_left found,ite_eq_left found]
      rfl
    · rw [ite_eq_right found,ite_eq_right found]

private theorem index_get (bs : List (Block (Fin n))) (nd : (bs.flatMap Block.members).Nodup)
    (y : Fin n) : (index bs).get y = first y 0 bs := by
  unfold index
  rw [populate_get _ _ _ _ nd]
  have getNone : (Vector.replicate n (none : Option (Owner n))).get y = none :=
    Vector.getElem_replicate y.isLt
  rw [getNone]
  cases first y 0 bs <;> rfl

private theorem first_ordinal_ge {y : Fin n} {k : Nat} {bs : List (Block (Fin n))} {o : Owner n}
    (h : first y k bs = some o) : k ≤ o.ordinal := by
  induction bs generalizing k with
  | nil => simp [first] at h
  | cons b bs ih =>
    rw [first] at h
    split at h
    · cases Option.some.inj h
      exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih h)

private theorem first_ordinal {k i : Nat} {bs : List (Block (Fin n))} {b : Block (Fin n)}
    (atI : bs[i]? = some b) (nd : (bs.flatMap Block.members).Nodup) (y : Fin n) :
    (first y k bs).any (fun o => o.ordinal == k+i) = true ↔ y∈b.members := by
  induction bs generalizing k i with
  | nil => simp at atI
  | cons head tail ih =>
    obtain ⟨_,ndTail,disjoint⟩ := List.nodup_append.mp nd
    cases i with
    | zero =>
      have eq : head=b := Option.some.inj atI
      subst b
      by_cases found : y∈head.members
      · simp [first,found]
      · simp only [first,Nat.add_zero,found,iff_false]
        cases got : first y (k+1) tail with
        | none => simp
        | some o =>
          have large := first_ordinal_ge got
          have neq : o.ordinal ≠ k := by omega
          simpa [Option.any] using neq
    | succ i =>
      have pos : tail[i]? = some b := atI
      by_cases found : y∈head.members
      · have notHere : y∉b.members := by
          intro localMem
          obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp pos
          exact disjoint y found y (List.mem_flatMap.mpr ⟨_,List.getElem_mem h,localMem⟩) rfl
        simp [first,found,notHere]
      · have shift : k+(i+1) = k+1+i := by omega
        rw [first,ite_eq_right found,shift]
        exact ih pos ndTail

structure Candidate (n : Nat) where
  site : Fin n
  lower : Option (Fin n)

structure Scan (n : Nat) where
  winner : Option (Candidate n)
  reads : Nat
  eligibilityComparisons : Nat
  minimumComparisons : Nat

private def put (lt : Less (Fin n)) (candidate : Candidate n) (r : Scan n) : Scan n :=
  match r.winner with
  | none => { r with winner := some candidate }
  | some prior =>
    ⟨some (if lt candidate.site prior.site then candidate else prior), r.reads,
      r.eligibilityComparisons, r.minimumComparisons+1⟩

/-- One slot read per dart. The key comparison `x < y` is needed only for a
member of another block, and a second comparison only when merging minima. -/
def scan (lt : Less (Fin n)) (slots : Slots n) (k : Nat) (x : Fin n) : List (Fin n) → Scan n
  | [] => ⟨none,0,0,0⟩
  | y::ys =>
    let tail := scan lt slots k x ys
    let read := { tail with reads := tail.reads+1 }
    match slots.get y with
    | none => read
    | some owner =>
      if owner.ordinal = k then read
      else
        let tested := { read with eligibilityComparisons := read.eligibilityComparisons+1 }
        if lt x y then put lt ⟨y,owner.lower⟩ tested else tested

private def eligible (lt : Less (Fin n)) (slots : Slots n) (k : Nat) (x y : Fin n) : Bool :=
  (slots.get y).any (fun o => o.ordinal != k) && lt x y

private theorem put_winner (lt : Less (Fin n)) (a : Candidate n) (r : Scan n) :
    (put lt a r).winner.map Candidate.site =
      match r.winner.map Candidate.site with
      | none => some a.site
      | some y => some (if lt a.site y then a.site else y) := by
  unfold put
  cases h : r.winner with
  | none => simp
  | some b => by_cases less : lt a.site b.site <;> simp [less]

private theorem put_origin (lt : Less (Fin n)) (a : Candidate n) (r : Scan n) (c : Candidate n)
    (h : (put lt a r).winner = some c) : c=a ∨ r.winner=some c := by
  unfold put at h
  cases got : r.winner with
  | none => simp [got] at h; exact Or.inl h.symm
  | some b =>
    by_cases less : lt a.site b.site
    · simp [got,less] at h
      exact Or.inl h.symm
    · simp [got,less] at h
      exact Or.inr (congrArg some h)

private theorem scan_spec (lt : Less (Fin n)) (slots : Slots n) (k : Nat) (x : Fin n)
    (ys : List (Fin n)) :
    let r := scan lt slots k x ys
    r.winner.map Candidate.site = Comparison.least? lt (ys.filter (eligible lt slots k x)) ∧
    ∀ c, r.winner = some c → ∃ o, slots.get c.site = some o ∧ c.lower = o.lower := by
  induction ys with
  | nil => simp [scan,Comparison.least?]
  | cons y ys ih =>
    obtain ⟨least,origin⟩ := ih
    cases owner : slots.get y with
    | none => simpa [scan,eligible,owner] using And.intro least origin
    | some o =>
      by_cases same : o.ordinal=k
      · simpa [scan,eligible,owner,same] using And.intro least origin
      · cases test : lt x y with
        | false => simpa [scan,eligible,owner,same,test] using And.intro least origin
        | true =>
          simp only [scan,owner,ite_eq_right same,test,ite_true]
          constructor
          · rw [put_winner,least]
            simp [Comparison.least?,eligible,owner,same,test]
            cases Comparison.least? lt (ys.filter (eligible lt slots k x)) <;> rfl
          · intro c won
            rcases put_origin _ _ _ _ won with rfl | prior
            · exact ⟨o,owner,rfl⟩
            · exact origin c prior

theorem scan_counts (lt : Less (Fin n)) (slots : Slots n) (k : Nat) (x : Fin n)
    (ys : List (Fin n)) :
    let r := scan lt slots k x ys
    r.reads = ys.length ∧ r.eligibilityComparisons ≤ ys.length ∧
      r.minimumComparisons ≤ r.eligibilityComparisons := by
  induction ys with
  | nil => simp [scan]
  | cons y ys ih =>
    obtain ⟨reads,tests,mins⟩ := ih
    cases owner : slots.get y with
    | none => simp [scan,owner,reads,mins,Nat.le_succ_of_le tests]
    | some o =>
      by_cases same : o.ordinal=k
      · simp [scan,owner,same,reads,mins,Nat.le_succ_of_le tests]
      · cases test : lt x y with
        | false =>
          simp [scan,owner,same,test,reads,tests,Nat.le_succ_of_le mins]
        | true =>
          cases old : (scan lt slots k x ys).winner <;>
            simp [scan,owner,same,test,put,old,reads,Nat.succ_le_succ tests,mins,Nat.le_succ_of_le mins]

/-- The single final upper-bound test uses the original key comparator.
The other possible boundary is stored in the winning candidate. -/
def proposal (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (slots : Slots n)
    (k : Nat) (b : Block (Fin n)) (x : Fin n) : Option (Fin n) :=
  (scan lt slots k x (adj x)).winner.bind fun y =>
    if b.upper.any (fun h => !(lt y.site h)) then b.upper else y.lower

private theorem eligible_eq (lt : Less (Fin n)) (seeds : List (Fin n))
    (bs : List (Block (Fin n))) (nd : (bs.flatMap Block.members).Nodup)
    (partition : (bs.flatMap Block.members).Perm seeds) {k : Nat} {b : Block (Fin n)}
    (atK : bs[k]? = some b) (x y : Fin n) :
    eligible lt (index bs) k x y = (decide (y∈seeds ∧ y∉b.members) && lt x y) := by
  unfold eligible
  rw [index_get _ nd]
  have active := (first_some y 0 bs).trans partition.mem_iff
  have inBlock := first_ordinal (k := 0) atK nd y
  rw [Nat.zero_add] at inBlock
  cases got : first y 0 bs with
  | none =>
    have notSeed : y∉seeds := by simp [got] at active; exact active
    simp [notSeed]
  | some o =>
    have seed : y∈seeds := active.mp (by simp [got])
    have same : o.ordinal=k ↔ y∈b.members := by simpa [got] using inBlock
    by_cases h : o.ordinal=k <;> simp [h,seed,←same]

theorem proposal_eq (lt : Less (Fin n)) (adj : Fin n → List (Fin n))
    (seeds : List (Fin n)) (bs : List (Block (Fin n)))
    (nd : (bs.flatMap Block.members).Nodup) (partition : (bs.flatMap Block.members).Perm seeds)
    {k : Nat} {b : Block (Fin n)} (atK : bs[k]? = some b) (x : Fin n) :
    proposal lt adj (index bs) k b x = Comparison.proposal lt adj seeds bs b x := by
  obtain ⟨least,origin⟩ := scan_spec lt (index bs) k x (adj x)
  rw [funext (eligible_eq lt seeds bs nd partition atK x)] at least
  unfold proposal Comparison.proposal
  rw [←least]
  cases h : (scan lt (index bs) k x (adj x)).winner with
  | none => rfl
  | some y =>
    obtain ⟨o,got,lower⟩ := origin y h
    have bound : ((index bs).get y.site).bind Owner.lower =
        (bs.find? (fun b => decide (y.site∈b.members))).bind Block.lower := by
      rw [index_get _ nd,first_lower]
    rw [got] at bound
    change o.lower = _ at bound
    simp only [Option.map_some,Option.bind_some,Comparison.boundary]
    rw [lower,bound]

def finishBlock (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (slots : Slots n)
    (k : Nat) (b : Block (Fin n)) : List (Fin n × Option (Fin n)) :=
  let cuts := b.members.filterMap (proposal lt adj slots k b)
  Comparison.sweep lt (Comparison.ordered lt cuts) (Comparison.ordered lt b.members)

theorem finishBlock_eq (lt : Less (Fin n)) (adj : Fin n → List (Fin n))
    (seeds : List (Fin n)) (bs : List (Block (Fin n)))
    (nd : (bs.flatMap Block.members).Nodup) (partition : (bs.flatMap Block.members).Perm seeds)
    {k : Nat} {b : Block (Fin n)} (atK : bs[k]? = some b) :
    finishBlock lt adj (index bs) k b = Comparison.finishBlock lt adj seeds bs b := by
  unfold finishBlock Comparison.finishBlock
  rw [funext (proposal_eq lt adj seeds bs nd partition atK)]

private def finishFrom (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (slots : Slots n) :
    Nat → List (Block (Fin n)) → List (List (Fin n × Option (Fin n)))
  | _, [] => []
  | k, b::bs => finishBlock lt adj slots k b :: finishFrom lt adj slots (k+1) bs

/-- Finish all blocks with one shared index. The sort and sweep retain their
original comparison order and returned block assignments. -/
def finish (lt : Less (Fin n)) (adj : Fin n → List (Fin n))
    (bs : List (Block (Fin n))) : List (List (Fin n × Option (Fin n))) :=
  finishFrom lt adj (index bs) 0 bs

theorem finish_eq (lt : Less (Fin n)) (adj : Fin n → List (Fin n))
    (seeds : List (Fin n)) (bs : List (Block (Fin n)))
    (nd : (bs.flatMap Block.members).Nodup) (partition : (bs.flatMap Block.members).Perm seeds) :
    finish lt adj bs = bs.map (Comparison.finishBlock lt adj seeds bs) := by
  let slots := index bs
  have go (rest : List (Block (Fin n))) (start : Nat)
      (atRest : ∀ i, bs[start+i]?=rest[i]?) :
      finishFrom lt adj slots start rest = rest.map (Comparison.finishBlock lt adj seeds bs) := by
    induction rest generalizing start with
    | nil => rfl
    | cons b tail ih =>
      have head : bs[start]? = some b := by simpa using atRest 0
      have later : ∀ i, bs[start+1+i]?=tail[i]? := by
        intro i
        rw [show start+1+i=start+(i+1) by omega,atRest,List.getElem?_cons_succ]
      simp only [finishFrom,List.map_cons]
      rw [finishBlock_eq lt adj seeds bs nd partition head,ih _ later]
  exact go bs 0 (by simp)

private def proposalCharge (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (slots : Slots n)
    (k : Nat) (b : Block (Fin n)) (x : Fin n) : Nat :=
  let r := scan lt slots k x (adj x)
  r.reads + r.eligibilityComparisons + r.minimumComparisons +
    (if r.winner.isSome && b.upper.isSome then 1 else 0)

private theorem proposalCharge_le (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (slots : Slots n)
    (k : Nat) (b : Block (Fin n)) (x : Fin n) :
    proposalCharge lt adj slots k b x ≤ 3*(adj x).length+1 := by
  obtain ⟨reads,tests,mins⟩ := scan_counts lt slots k x (adj x)
  dsimp only [proposalCharge]
  split <;> omega

private theorem memberCharge_le (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (slots : Slots n)
    (k : Nat) (b : Block (Fin n)) (xs : List (Fin n)) :
    (xs.map (proposalCharge lt adj slots k b)).sum ≤ 3*Comparison.rowMass adj xs+xs.length := by
  induction xs with
  | nil => simp [Comparison.rowMass]
  | cons x xs ih =>
    have one := proposalCharge_le lt adj slots k b x
    simp only [List.map_cons,List.sum_cons,Comparison.rowMass,List.length_cons]
    omega

private theorem rowMass_append (adj : Fin n → List (Fin n)) (xs ys : List (Fin n)) :
    Comparison.rowMass adj (xs++ys) = Comparison.rowMass adj xs + Comparison.rowMass adj ys := by
  induction xs with
  | nil => simp [Comparison.rowMass]
  | cons x xs ih => simp [Comparison.rowMass,ih,Nat.add_assoc]

private theorem rowMass_perm (adj : Fin n → List (Fin n)) {xs ys : List (Fin n)}
    (perm : xs.Perm ys) : Comparison.rowMass adj xs = Comparison.rowMass adj ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [Comparison.rowMass,ih]
  | swap => simp only [Comparison.rowMass]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def scanChargeFrom (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (slots : Slots n) :
    Nat → List (Block (Fin n)) → Nat
  | _, [] => 0
  | k, b::bs => (b.members.map (proposalCharge lt adj slots k b)).sum + scanChargeFrom lt adj slots (k+1) bs

private theorem scanChargeFrom_le (lt : Less (Fin n)) (adj : Fin n → List (Fin n)) (slots : Slots n)
    (k : Nat) (bs : List (Block (Fin n))) :
    scanChargeFrom lt adj slots k bs ≤ 3*Comparison.rowMass adj (bs.flatMap Block.members) +
      (bs.flatMap Block.members).length := by
  induction bs generalizing k with
  | nil => simp [scanChargeFrom,Comparison.rowMass]
  | cons b bs ih =>
    have now := memberCharge_le lt adj slots k b b.members
    have later := ih (k+1)
    simp only [scanChargeFrom,List.flatMap_cons,rowMass_append,List.length_append]
    omega

/-- Address initialization and writes, visits to the blocks during indexing and
finishing, and the measured proposal scans. The existing sorts and sweep come
after each block's proposal scan. -/
def finishScanCharge (lt : Less (Fin n)) (adj : Fin n → List (Fin n))
    (bs : List (Block (Fin n))) : Nat :=
  n + 2*bs.length + (bs.flatMap Block.members).length + scanChargeFrom lt adj (index bs) 0 bs

theorem finishScanCharge_le (lt : Less (Fin n)) (adj : Fin n → List (Fin n))
    (seeds : List (Fin n)) (bs : List (Block (Fin n)))
    (partition : (bs.flatMap Block.members).Perm seeds) :
    finishScanCharge lt adj bs ≤ n + 2*bs.length + 2*seeds.length + 3*Comparison.rowMass adj seeds := by
  have scans := scanChargeFrom_le lt adj (index bs) 0 bs
  have length := partition.length_eq
  have mass := rowMass_perm adj partition
  unfold finishScanCharge
  omega

end UndirectedSSSP.IndexedGroupingFinish
