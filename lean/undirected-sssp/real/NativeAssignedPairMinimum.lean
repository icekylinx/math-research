import NativePairGroups
import NativeMergePointers
import NativeMixedItineraryMetric

/-! Batch minimum purchase of original numbered roads. Both key ranges
are counting-sorted independently. An arbitrary number of parallel bids
and requests occupy one integer-pair run. Every request keeps its own
output cell. Ties retain one real input bid, including its path witness. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeAssignedPairMinimum
open scoped NNReal
open BodyRootVolume (Run)
variable {A : Type*} {h n d : Nat} (key : A→Fin h×Fin n) (price : A→ℝ≥0)
  (asks : Vector (Fin h×Fin n) d)
abbrev Event (A : Type*) (d : Nat) := Sum A (Fin d)
def address : Event A d→Fin h×Fin n := Sum.elim key asks.get

def events (stock : List A) : List (Event A d) :=
  stock.map .inl++(List.finRange d).map .inr

structure Scan (A : Type*) where
  value : Option A
  visits : Nat
  comparisons : Nat

def step (e : Event A d) (rest : Scan A) : Scan A :=
  match e with
  | .inr _ => {rest with visits := rest.visits+1}
  | .inl b => match rest.value with
    | none => ⟨some b,rest.visits+1,rest.comparisons⟩
    | some a => ⟨some (if price b≤price a then b else a),rest.visits+1,rest.comparisons+1⟩

def scan (xs : List (Event A d)) : Scan A := xs.foldr (step price) ⟨none,0,0⟩

private def Sound (xs : List (Event A d)) : Option A→Prop
  | none => ∀a,Sum.inl a∉xs
  | some a => Sum.inl a∈xs ∧ ∀b,Sum.inl b∈xs → price a≤price b

private theorem sound (xs : List (Event A d)) : Sound price xs (scan price xs).value := by
  induction xs with
  | nil => simp [scan,Sound]
  | cons e xs ih =>
    cases e with
    | inr i =>
      cases saved : (scan price xs).value with
      | none =>
        have empty : ∀b,Sum.inl b∉xs := by simpa only [saved,Sound] using ih
        change Sound price (.inr i::xs) (scan price xs).value
        simpa [saved,Sound] using empty
      | some a =>
        have old : Sum.inl a∈xs ∧ ∀b,Sum.inl b∈xs → price a≤price b := by simpa only [saved,Sound] using ih
        change Sound price (.inr i::xs) (scan price xs).value
        simpa [saved,Sound] using old
    | inl b =>
      change Sound price (.inl b::xs) (step price (.inl b : Event A d) (scan price xs)).value
      cases saved : (scan price xs).value with
      | none =>
        have absent : ∀a,Sum.inl a∉xs := by simpa only [saved,Sound] using ih
        simp only [step,saved,Sound]
        refine ⟨List.mem_cons_self,?_⟩
        intro c seen
        rcases List.mem_cons.mp seen with same|later
        · exact (congrArg price (Sum.inl.inj same)).symm.le
        · exact (absent _ later).elim
      | some a =>
        have old : Sum.inl a∈xs ∧ ∀c,Sum.inl c∈xs → price a≤price c := by simpa only [saved,Sound] using ih
        by_cases less : price b≤price a
        · simp only [step,saved,if_pos less,Sound]
          refine ⟨List.mem_cons_self,?_⟩
          intro c seen
          rcases List.mem_cons.mp seen with same|later
          · exact (congrArg price (Sum.inl.inj same)).symm.le
          · exact less.trans (old.2 _ later)
        · simp only [step,saved,if_neg less,Sound]
          refine ⟨List.mem_cons_of_mem _ old.1,?_⟩
          intro c seen
          rcases List.mem_cons.mp seen with same|later
          · rw [Sum.inl.inj same];exact le_of_not_ge less
          · exact old.2 _ later

theorem scan_work (xs : List (Event A d)) :
    (scan price xs).visits=xs.length ∧ (scan price xs).comparisons≤xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    rcases x with b|q
    · change (step price (.inl b : Event A d) (scan price xs)).visits=xs.length+1 ∧
        (step price (.inl b : Event A d) (scan price xs)).comparisons≤xs.length+1
      cases h : (scan price xs).value <;> simp only [step,h] <;> omega
    · change (scan price xs).visits+1=xs.length+1 ∧ (scan price xs).comparisons≤xs.length+1
      omega

def answer (a : A) : Event A d→Option (Fin d×A)
  | .inl _ => none
  | .inr i => some (i,a)

def emit (g : Run (Event A d)) : List (Fin d×A) :=
  match (scan price g.members).value with
  | none => []
  | some a => g.members.filterMap (answer a)

private theorem emitted (g : Run (Event A d)) (i : Fin d) (a : A) :
    (i,a)∈emit price g ↔ Sum.inr i∈g.members ∧ (scan price g.members).value=some a := by
  cases found : (scan price g.members).value with
  | none => simp [emit,found]
  | some b =>
    rw [emit,found]
    constructor
    · intro hit
      obtain ⟨e,listed,read⟩ := List.mem_filterMap.mp hit
      cases e with
      | inl v => contradiction
      | inr j =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
        exact ⟨listed,rfl⟩
    · rintro ⟨on,equal⟩
      cases Option.some.inj equal
      exact List.mem_filterMap.mpr ⟨.inr i,on,rfl⟩

variable (stock : List A)
local notation "input" => events (d:=d) stock
local notation "addr" => address key asks
local notation "runs" => NativePairGroups.groups addr input

def rows := (runs).flatMap (emit price)
def build := NativeMergePointers.scatter (rows key price asks stock)

private theorem group_unique (g j : Run (Event A d)) (hg : g∈runs) (hj : j∈runs) (i : Fin d)
    (one : Sum.inr i∈g.members) (two : Sum.inr i∈j.members) : g=j := by
  have l := NativePairGroups.homogeneous addr input g hg (.inr i) one
  have r := NativePairGroups.homogeneous addr input j hj (.inr i) two
  exact List.inj_on_of_nodup_map (NativePairGroups.unique addr input) hg hj
    (congrArg NativePairGroups.code (l.symm.trans r))

theorem purchase (i : Fin d) (b : A) (available : b∈stock) (same : key b=asks.get i) :
    ∃a∈stock,key a=asks.get i ∧ (build key price asks stock).get i=some a ∧
      ∀c∈stock,key c=asks.get i → price a≤price c := by
  have present : Sum.inr i∈input := List.mem_append_right _ (List.mem_map_of_mem (f:=Sum.inr) (List.mem_finRange i))
  obtain ⟨g,hg,inside⟩ := NativePairGroups.contains addr input (.inr i) present
  have home := NativePairGroups.homogeneous addr input g hg (.inr i) inside
  have carries (c : A) (hc : c∈stock) (k : key c=asks.get i) : Sum.inl c∈g.members := by
    exact (NativePairGroups.member addr input g hg (.inl c) (List.mem_append_left _
      (List.mem_map_of_mem (f:=Sum.inl) hc))).mpr (k.trans home)
  cases found : (scan price g.members).value with
  | none =>
    have empty : ∀v,Sum.inl v∉g.members := by simpa only [found,Sound] using sound price g.members
    exact (empty b (carries b available same)).elim
  | some a =>
    have least : Sum.inl a∈g.members ∧ ∀c,Sum.inl c∈g.members → price a≤price c := by simpa only [found,Sound] using sound price g.members
    have supplied := NativePairGroups.origin addr input g hg (.inl a) least.1
    have member : a∈stock := by simpa [events] using supplied
    have k : key a=asks.get i := (NativePairGroups.homogeneous addr input g hg (.inl a) least.1).trans home.symm
    refine ⟨a,member,k,?_,fun c hc sameKey => least.2 c (carries c hc sameKey)⟩
    apply NativeMergePointers.scatter_read
    · exact List.mem_flatMap.mpr ⟨g,hg,(emitted price g i a).mpr ⟨inside,found⟩⟩
    · intro v out
      obtain ⟨j,hj,wrote⟩ := List.mem_flatMap.mp out
      obtain ⟨hit,selected⟩ := (emitted price j i v).mp wrote
      obtain rfl := group_unique key asks stock g j hg hj i inside hit
      exact Option.some.inj (selected.symm.trans found)

theorem absent (i : Fin d) (missing : ∀a∈stock,key a≠asks.get i) :
    (build key price asks stock).get i=none := by
  have no (a : A) (hit : (i,a)∈rows key price asks stock) : False := by
    obtain ⟨g,on,wrote⟩ := List.mem_flatMap.mp hit
    obtain ⟨inside,found⟩ := (emitted price g i a).mp wrote
    have least : Sum.inl a∈g.members ∧ ∀c,Sum.inl c∈g.members → price a≤price c := by simpa only [found,Sound] using sound price g.members
    have fromStock := NativePairGroups.origin addr input g on (.inl a) least.1
    have seen : a∈stock := by simpa [events] using fromStock
    exact missing _ seen ((NativePairGroups.homogeneous addr input g on (.inl a) least.1).trans
      (NativePairGroups.homogeneous addr input g on (.inr i) inside).symm)
  have skip (xs : List (Fin d×A)) (tab : Vector (Option A) d) (clean : ∀a,(i,a)∉xs) :
      (xs.foldl NativeMergePointers.write tab).get i=tab.get i := by
    induction xs generalizing tab with
    | nil => rfl
    | cons x xs ih =>
      have diff : x.1≠i := by
        intro eq
        exact clean x.2 (List.mem_cons.mpr (.inl (Prod.ext eq.symm rfl)))
      rw [List.foldl_cons,ih _ (fun a on => clean a (List.mem_cons_of_mem _ on)),NativeMergePointers.write_read,if_neg diff]
  unfold build NativeMergePointers.scatter
  rw [skip _ _ no]
  simp [Vector.get]

theorem amounts {d' : Nat} (other : Vector (Fin h×Fin n) d') (i : Fin d) (j : Fin d')
    (same : asks.get i=other.get j) :
    ((build key price asks stock).get i).map price=((build key price other stock).get j).map price := by
  by_cases exists_ : ∃b∈stock,key b=asks.get i
  · obtain ⟨b,listed,atB⟩ := exists_
    obtain ⟨a,ha,ka,one,lower⟩ := purchase key price asks stock i b listed atB
    obtain ⟨c,hc,kc,two,minimum⟩ := purchase key price other stock j b listed (atB.trans same)
    rw [one,two,Option.map_some,Option.map_some]
    exact congrArg some (le_antisymm (lower c hc (kc.trans same.symm)) (minimum a ha (ka.trans same)))
  · have left (a : A) (on : a∈stock) : key a≠asks.get i := fun k => exists_ ⟨a,on,k⟩
    rw [absent key price asks stock i left,absent key price other stock j (fun a h k => left a h (k.trans same.symm))]

theorem row_work :
    (((runs).map (fun g => (scan price g.members).visits)).sum=(input).length) ∧
    ((runs).map (fun g => (scan price g.members).comparisons)).sum≤(input).length ∧
    (rows key price asks stock).length≤(input).length := by
  have local_ (gs : List (Run (Event A d))) :
      (gs.map (fun g => (scan price g.members).visits)).sum=(gs.map (fun g => g.members.length)).sum ∧
      (gs.map (fun g => (scan price g.members).comparisons)).sum≤(gs.map (fun g => g.members.length)).sum ∧
      (gs.flatMap (emit price)).length≤(gs.map (fun g => g.members.length)).sum := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have small : (emit price g).length≤g.members.length := by
        unfold emit
        split
        · exact Nat.zero_le _
        · exact List.length_filterMap_le ..
      obtain ⟨visits,checks⟩ := scan_work price g.members
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
      exact ⟨congrArg₂ (·+·) visits ih.1,Nat.add_le_add checks ih.2.1,Nat.add_le_add small ih.2.2⟩
  simpa only [rows,NativePairGroups.volume] using local_ runs

/-- Counting-sort cells include both full directories. One subsequent
run scan finds the minimum and one emits all matching request IDs.
Scatter initializes exactly the request range and writes each answer. -/
def work :=
  NativeIntegerBuckets.cells (fun e => (addr e).2) input+
  NativeIntegerBuckets.cells (fun e => (addr e).1) (NativeIntegerBuckets.order (fun e => (addr e).2) input)+
  (input).length+((runs).map (fun g => (scan price g.members).visits+(scan price g.members).comparisons+g.members.length)).sum+
  d+(rows key price asks stock).length

theorem bound : work key price asks stock≤h+n+d+9*(stock.length+d) := by
  have sort := NativePairGroups.sorting_cells addr input
  have all := NativePairGroups.volume addr input
  obtain ⟨visits,checks,writes⟩ := row_work key price asks stock
  have split (gs : List (Run (Event A d))) :
      (gs.map (fun g => (scan price g.members).visits+(scan price g.members).comparisons+g.members.length)).sum=
        (gs.map (fun g => (scan price g.members).visits)).sum+
        (gs.map (fun g => (scan price g.members).comparisons)).sum+
        (gs.map (fun g => g.members.length)).sum := by
    induction gs with
    | nil => rfl
    | cons g gs ih => simp only [List.map_cons,List.sum_cons,ih];omega
  have size : (input).length=stock.length+d := by simp [events]
  unfold work
  rw [sort,split,visits,all]
  omega

end UndirectedSSSP.NativeAssignedPairMinimum
