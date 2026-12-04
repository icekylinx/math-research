import NativeCappedPartitionStep

/-! Sparse split--findmin leases in physical traversal order. Cold
records own exactly one current interval. A resident child can own
several current intervals, all inside its own directory bounds.
Disjoint work preserves each such interval in the very same bank. -/

namespace UndirectedSSSP.NativeCappedFenceSweep

open NativeColdPhysical (State)
open NativeColdOffers (Handles Synced)
open NativeColdOrder (Item Acc Service)
open NativeColdIntervals (Range Within)
open NativeColdPivot (Directory)
open NativeCappedPartitionStep (Idle Apart)
open NativeSplitInvariant (Correct)
open NativeSplitBlocks (Index)

def Bank (slots : Handles A h) (s : State A T g h) (cuts : Index h → Prop) :=
  Synced slots s.store ∧ Correct 3 h s.store.bank cuts

def Inside (lo hi : Nat) (r : Range h) := lo≤r.first.val ∧ r.last.val<hi
def Outside (lo hi : Nat) (r : Range h) := r.last.val<lo ∨ hi≤r.first.val
def Following (r s : Range h) := r.last.val<s.first.val

def area (d : Directory h m) : Item M h m → Range h
  | .cold r => r
  | .hot i _ => d.bounds.get i

structure Needs (h m : Nat) (M : Type) where
  ranges : Fin (m+1) → M → List (Range h)
  valid : Fin (m+1) → M → Prop

def allowed (need : Needs h m M) : Item M h m → Prop
  | .cold _ => True
  | .hot i memo => need.valid i memo

def leases (need : Needs h m M) : Item M h m → List (Range h)
  | .cold r => [r]
  | .hot i memo => need.ranges i memo

def Good (d : Directory h m) (need : Needs h m M) (cuts : Index h → Prop) (piece : Item M h m) :=
  allowed need piece ∧ ∀r∈leases need piece,Within (area d piece) r ∧ Idle cuts r

theorem cold (d : Directory h m) (need : Needs h m M) (cuts : Index h → Prop) (r : Range h) :
    Good d need cuts (.cold r) ↔ Idle cuts r := by
  constructor
  · intro good;exact (good.2 r List.mem_cons_self).2
  · intro live;refine ⟨trivial,?_⟩
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨⟨le_rfl,le_rfl⟩,live⟩

def Protect (lo hi : Nat) (before after_ : Index h → Prop) := ∀r,Outside lo hi r → Idle before r → Idle after_ r

theorem carry (d : Directory h m) (need : Needs h m M) {before after_ : Index h → Prop}
    {lo hi : Nat} (p : Item M h m) (out : Outside lo hi (area d p)) (same : Protect lo hi before after_)
    (valid : Good d need before p) : Good d need after_ p := by
  refine ⟨valid.1,?_⟩
  intro s mem
  obtain ⟨⟨l,r⟩,live⟩ := valid.2 s mem
  refine ⟨⟨l,r⟩,same s ?_ live⟩
  exact out.elim (fun earlier => .inl (r.trans_lt earlier)) (fun later => .inr (later.trans l))

variable {A T M : Type} (slots : Handles A h) (d : Directory h m) (need : Needs h m M)

structure Result (lo hi : Nat) (before after_ : Index h → Prop) (a b : Acc A T g h m M) (out : List (Item M h m)) : Prop where
  bank : Bank slots b.state after_
  protect : Protect lo hi before after_
  records : b.reverse=out.reverse++a.reverse
  sorted : out.Pairwise (fun x y => Following (area d x) (area d y))
  bounded : ∀p∈out,Inside lo hi (area d p)
  good : ∀p∈out,Good d need after_ p

def Run (lo hi : Nat) (before : Index h → Prop) (a b : Acc A T g h m M) :=
  ∃after_ out,Result slots d need lo hi before after_ a b out

theorem skip (lo hi : Nat) (cuts : Index h → Prop) (a : Acc A T g h m M) (ok : Bank slots a.state cuts) :
    Run slots d need lo hi cuts a a :=
  ⟨cuts,[],⟨ok,fun _ _ e => e,rfl,.nil,by simp,by simp⟩⟩

theorem join {lo mid hi : Nat} (first : lo≤mid) (last : mid≤hi) {ca cb cc : Index h → Prop}
    {a b c : Acc A T g h m M} {xs ys : List (Item M h m)}
    (early : Result slots d need lo mid ca cb a b xs) (late : Result slots d need mid hi cb cc b c ys) :
    Result slots d need lo hi ca cc a c (xs++ys) := by
  constructor
  · exact late.bank
  · intro r outside paid
    rcases outside with left|right
    · exact late.protect _ (.inl (left.trans_le first)) (early.protect _ (.inl left) paid)
    · exact late.protect _ (.inr right) (early.protect _ (.inr (last.trans right)) paid)
  · rw [late.records,early.records,List.reverse_append,List.append_assoc]
  · exact List.pairwise_append.mpr ⟨early.sorted,late.sorted,
      fun x hx y hy => (early.bounded x hx).2.trans_le (late.bounded y hy).1⟩
  · intro piece present
    rcases List.mem_append.mp present with left|right
    · exact ⟨(early.bounded _ left).1,(early.bounded _ left).2.trans_le last⟩
    · exact ⟨first.trans (late.bounded _ right).1,(late.bounded _ right).2⟩
  · intro piece present
    rcases List.mem_append.mp present with left|right
    · exact carry d need piece (.inl (early.bounded _ left).2) late.protect (early.good _ left)
    · exact late.good _ right

def Visit (service : Service A T g h m M) (i : Fin (m+1)) (memo : M) (s : State A T g h) (cuts : Index h → Prop) :=
  let scope := d.bounds.get i
  let out := service.visit i memo s
  ∃next,Bank slots out.1 next ∧ Protect scope.first.val (scope.last.val+1) cuts next ∧
    ∀ret,out.2=some ret → Good d need next (.hot i ret)

theorem hot (service : Service A T g h m M) (i : Fin (m+1)) (memo : M) (a : Acc A T g h m M)
    (cuts : Index h → Prop) (law : Visit slots d need service i memo a.state cuts) :
    Run slots d need (d.bounds.get i).first.val ((d.bounds.get i).last.val+1) cuts a (NativeColdOrder.hot service i memo a) := by
  obtain ⟨next,bank,keep,valid⟩ := law
  let done_ := service.visit i memo a.state
  cases saved : done_.2 with
  | none =>
    refine ⟨next,[],bank,keep,?_,.nil,by simp,by simp⟩
    simp [NativeColdOrder.hot,show (service.visit i memo a.state).2=none from saved]
  | some cache =>
    refine ⟨next,[.hot i cache],bank,keep,?_,by simp,?_,?_⟩
    · simp [NativeColdOrder.hot,show (service.visit i memo a.state).2=some cache from saved]
    · intro p mem;obtain rfl := List.mem_singleton.mp mem;exact ⟨le_rfl,Nat.lt_succ_self _⟩
    · intro p mem;obtain rfl := List.mem_singleton.mp mem;exact valid cache saved

end UndirectedSSSP.NativeCappedFenceSweep
