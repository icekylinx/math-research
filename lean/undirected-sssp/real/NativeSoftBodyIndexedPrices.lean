import NativeSoftBodyPriceReport
import NativeSoftBodyFrontierTransaction

/-! Retain each physical raw price at its own ticket address. The write
journal repairs exactly the touched slots and exterior receipts. Addresses
that do not round trip through the finite ticket codec have no price. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyIndexedPrices
open scoped NNReal
open IndexedPassiveRetirement (Addressing Storage)
open NativeSoftBodyPriceTrie (Hit Trie Sound get put)

abbrev Page (n : Nat) := Trie n (n.log2+1)

variable {T : Type} (addr : Addressing T n) (owner : Fin n → Option (Fin b))
variable (home ordinal : Fin n → Nat) (bias : Fin n → ℝ)

def quote (s : Storage n ℝ≥0) (i : Fin n) : Option (Hit n) :=
  match owner i,s.done.get i,s.raw.get i with
  | some j,none,some z => some ⟨i,j.val,home i,ordinal i,bias i+(z:ℝ)⟩
  | _,_,_ => none

def expected (s : Storage n ℝ≥0) (k : Nat) : Option (Hit n) :=
  if h : k<n then
    let i : Fin n := ⟨k,h⟩
    if addr.slot (addr.decode i)=i then quote owner home ordinal bias s i else none
  else none

def Ready (s : Storage n ℝ≥0) (p : Page n) : Prop :=
  Sound p ∧ ∀ k, k<2^(n.log2+1) → get p k=expected addr owner home ordinal bias s k

def own (xs : List T) (k : Nat) := k∈xs.map (fun t => (addr.slot t).val)

instance (xs : List T) (k : Nat) : Decidable (own addr xs k) :=
  inferInstanceAs (Decidable (k∈xs.map (fun t => (addr.slot t).val)))

def sync (s : Storage n ℝ≥0) : List T → Page n → Page n
  | [],p => p
  | x::xs,p =>
    let k := (addr.slot x).val
    sync s xs (put (n.log2+1) p k (expected addr owner home ordinal bias s k))

theorem initial (s : Storage n ℝ≥0) (empty : ∀t,(s.view addr).raw t=none) :
    Ready addr owner home ordinal bias s .nil := by
  refine ⟨trivial,?_⟩
  intro k room
  unfold expected
  split
  · rename_i h
    let i : Fin n := ⟨k,h⟩
    change none=if addr.slot (addr.decode i)=i then quote owner home ordinal bias s i else none
    split
    · rename_i yes
      have raw := empty (addr.decode i)
      change s.raw.get (addr.slot (addr.decode i))=none at raw
      rw [yes] at raw
      cases own_ : owner i <;> cases done_ : s.done.get i <;> simp [quote,own_,done_,raw]
    · rfl
  · rfl

theorem fixed (s : Storage n ℝ≥0) (xs : List T) (p : Page n) (good : Sound p) :
    Sound (sync addr owner home ordinal bias s xs p) ∧
    ∀ k, k<2^(n.log2+1) → get (sync addr owner home ordinal bias s xs p) k=
      if own addr xs k then expected addr owner home ordinal bias s k else get p k := by
  classical
  induction xs generalizing p with
  | nil => simp [sync,own,good]
  | cons x xs ih =>
    let key := (addr.slot x).val
    let val := expected addr owner home ordinal bias s key
    let q := put (n.log2+1) p key val
    have next := ih q (NativeSoftBodyPriceTrie.soundPut p good key val)
    refine ⟨next.1,?_⟩
    intro k room
    change get (sync addr owner home ordinal bias s xs q) k=_
    rw [next.2 k room]
    have small : key<2^(n.log2+1) := (addr.slot x).isLt.trans Nat.lt_log2_self
    have read : get q k=if k=key then val else get p k :=
      NativeSoftBodyPriceTrie.readBack p key k small room val
    rw [read]
    by_cases tail : own addr xs k
    · have all : own addr (x::xs) k := List.mem_cons_of_mem _ tail
      simp [tail,all]
    · by_cases same : k=key
      · subst k
        have all : own addr (x::xs) key := List.mem_cons_self
        simp [tail,all,val]
      · have no : ¬own addr (x::xs) k := fun h => (List.mem_cons.mp h).elim same tail
        simp [tail,same,no]

theorem updated (before after : Storage n ℝ≥0) (xs : List T) (p : Page n)
    (good : Ready addr owner home ordinal bias before p)
    (quiet : ∀t,t∉xs → (after.view addr).raw t=(before.view addr).raw t ∧
      (after.view addr).done t=(before.view addr).done t) :
    Ready addr owner home ordinal bias after (sync addr owner home ordinal bias after xs p) := by
  classical
  obtain ⟨valid,read⟩ := fixed addr owner home ordinal bias after xs p good.1
  refine ⟨valid,?_⟩
  intro k room
  rw [read k room]
  split
  · rfl
  · rename_i miss
    rw [good.2 k room]
    unfold expected
    split
    · rename_i h
      let i : Fin n := ⟨k,h⟩
      change (if addr.slot (addr.decode i)=i then quote owner home ordinal bias before i else none)=
        (if addr.slot (addr.decode i)=i then quote owner home ordinal bias after i else none)
      by_cases tagged : addr.slot (addr.decode i)=i
      · simp only [if_pos tagged]
        have absent : addr.decode i∉xs := by
          intro listed
          apply miss
          exact List.mem_map.mpr ⟨addr.decode i,listed,congrArg Fin.val tagged⟩
        obtain ⟨raw,done_⟩ := quiet (addr.decode i) absent
        change after.raw.get (addr.slot (addr.decode i))=before.raw.get (addr.slot (addr.decode i)) at raw
        change after.done.get (addr.slot (addr.decode i))=before.done.get (addr.slot (addr.decode i)) at done_
        rw [tagged] at raw done_
        simp only [quote,raw,done_]
      · simp [tagged]
    · rfl

theorem seen (s : Storage n ℝ≥0) (p : Page n) (good : Ready addr owner home ordinal bias s p)
    (t : T) (j : Fin b) (owned : owner (addr.slot t)=some j)
    (alive : (s.view addr).done t=none) (z : ℝ≥0) (raw : (s.view addr).raw t=some z) :
    let i := addr.slot t
    (⟨i,j.val,home i,ordinal i,bias i+(z:ℝ)⟩ : Hit n)∈NativeSoftBodyPriceTrie.entries p := by
  let i := addr.slot t
  apply NativeSoftBodyPriceTrie.member p i.val
  rw [good.2 i.val (i.isLt.trans Nat.lt_log2_self)]
  change s.done.get (addr.slot t)=none at alive
  change s.raw.get (addr.slot t)=some z at raw
  simp [expected,quote,i,addr.decode_slot,(addr.slot t).isLt,owned,alive,raw]

end UndirectedSSSP.NativeSoftBodyIndexedPrices
