import NativeSoftBodySplitWake

/-! A single bounded probe crosses the two addressed generations
without copying either list. Only the selected generations are
detached. Tickets beyond this root stay parked after the first wake. -/
namespace UndirectedSSSP.NativeSoftBodySplitProbe
open NativeSoftBodySplitWake (Page Good Member collect)
open NativeSoftBodySurvivorReplay (Probe probe)
open NativeSoftBodyWakeBank (select)
open IndexedPassiveRetirement (Addressing)

abbrev Choice (b : Nat) := Option (Fin b) × Option (Fin b)
def pick (p : Page n b) (root : Nat) (body : Option (Fin b)) : Choice b :=
  (select p.current root body,select p.future root body)

def take (active : Choice b) (p : Page n b) : List (Fin n) × Page n b :=
  let current := NativeSoftBodyWakeBank.take active.1 p.current
  let future := NativeSoftBodyWakeBank.take active.2 p.future
  (current.1++future.1,⟨current.2,future.2⟩)

def moved (ready : X → Bool) : Nat → List X → List X → Probe
  | k,[],ys => probe ready k ys
  | 0,_::_,_ => ⟨true,0⟩
  | k+1,x::xs,ys =>
    if ready x then ⟨true,1⟩ else
      let rest := moved ready k xs ys
      ⟨rest.use,rest.tests+1⟩

theorem joined (ready : X → Bool) (k : Nat) (xs ys : List X) :
    moved ready k xs ys=probe ready k (xs++ys) := by
  induction k generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [moved,List.cons_append,probe,ih]

structure Decision (b : Nat) where
  active : Choice b
  tests : Nat

def check (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) (budget : Nat) : Decision b :=
  let choice := pick p root body
  let current := choice.1.elim [] p.current.bank.pending.get
  let future := choice.2.elim [] p.future.bank.pending.get
  let seen := moved ready budget current future
  ⟨if seen.use then choice else (none,none),seen.tests⟩

private theorem read (p : NativeSoftBodyWakeBank.Page n b) (sel : Option (Fin b)) :
    sel.elim [] p.bank.pending.get=(NativeSoftBodyWakeBank.take sel p).1 := by cases sel <;> rfl

theorem spec (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) (budget : Nat) :
    let choice := pick p root body
    let groups := (take choice p).1
    let seen := probe ready budget groups
    check p root body ready budget=⟨if seen.use then choice else (none,none),seen.tests⟩ := by
  simp only [check,joined,read,take];rfl

theorem work (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) (budget : Nat) :
    (check p root body ready budget).tests≤budget := by
  rw [spec];exact (NativeSoftBodySurvivorReplay.probed ready budget _).1

theorem released (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) (budget : Nat) :
    let xs := (take (check p root body ready budget).active p).1
    xs=[] ∨ budget<xs.length ∨ ∃i∈xs,ready i=true := by
  have fact := (NativeSoftBodySurvivorReplay.probed ready budget (take (pick p root body) p).1).2
  rw [spec];dsimp only
  split
  · exact .inr (fact.mp (by assumption))
  · exact .inl rfl

variable (owner : Fin n → Option (Fin b)) (home : Fin n → Nat)

private theorem selected (p : NativeSoftBodyWakeBank.Page n b) (ok : NativeSoftBodyWakeBank.Good owner home p)
    (root : Nat) (j : Fin b) (mem : i∈p.bank.pending.get j) (rank : home i≤root) :
    i∈(NativeSoftBodyWakeBank.take (select p root (some j)) p).1 := by
  rw [(NativeSoftBodyWakeBank.selection owner home p ok root j).mpr ⟨i,mem,rank⟩]
  exact mem

theorem present (p : Page n b) (ok : Good owner home p) (root : Nat) (j : Fin b) (ready : Fin n→Bool)
    (budget : Nat) (i : Fin n) (mem : Member p i j) (rank : home i≤root) (due : ready i=true) :
    i∈(take (check p root (some j) ready budget).active p).1 := by
  have seen : i∈(take (pick p root (some j)) p).1 := by
    rcases mem with hot|cold
    · exact List.mem_append_left _ (selected owner home _ ok.current root j hot rank)
    · exact List.mem_append_right _ (selected owner home _ ok.future root j cold rank)
  have yes := (NativeSoftBodySurvivorReplay.probed ready budget (take (pick p root (some j)) p).1).2.mpr (.inr ⟨i,seen,due⟩)
  rw [spec];simpa only [ite_eq_left yes] using seen

theorem taken (p : Page n b) (ok : Good owner home p) (active : Choice b) :
    let out := take active p
    Good owner home out.2 ∧ ∀k j,Member p k j → Member out.2 k j ∨ k∈out.1 := by
  obtain ⟨hot,h⟩ := NativeSoftBodyWakeBank.taken owner home p.current ok.current active.1
  obtain ⟨cold,c⟩ := NativeSoftBodyWakeBank.taken owner home p.future ok.future active.2
  refine ⟨⟨hot,cold,fun k j a b => ok.unique k j ((h k j).mp a).2 ((c k j).mp b).2⟩,?_⟩
  intro k j inside
  rcases inside with left|right
  · by_cases used : active.1=some j
    · right;apply List.mem_append_left;rw [used];exact left
    · exact .inl (.inl ((h k j).mpr ⟨used,left⟩))
  · by_cases used : active.2=some j
    · right;apply List.mem_append_right;rw [used];exact right
    · exact .inl (.inr ((c k j).mpr ⟨used,right⟩))

theorem capacity (p : Page n b) (ok : Good owner home p) (active : Choice b) : (take active p).1.length≤n := by
  have one (a : NativeSoftBodyWakeBank.Page n b) (good : NativeSoftBodyWakeBank.Good owner home a)
      (sel : Option (Fin b)) : (NativeSoftBodyWakeBank.take sel a).1.Nodup := by
    cases sel with
    | none => exact .nil
    | some j => exact good.bank.unique j
  have row (a : NativeSoftBodyWakeBank.Page n b) (sel : Option (Fin b)) (i : Fin n)
      (here : i∈(NativeSoftBodyWakeBank.take sel a).1) : ∃j,i∈a.bank.pending.get j := by
    cases sel with
    | none => contradiction
    | some j => exact ⟨j,here⟩
  have cards : (take active p).1.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨one _ ok.current _,one _ ok.future _,?_⟩
    intro x hot y cold equal
    subst y
    obtain ⟨a,left⟩ := row _ _ x hot
    obtain ⟨b,right⟩ := row _ _ x cold
    have same := Option.some.inj (((ok.current.bank.marked x a).mp left).1.symm.trans ((ok.future.bank.marked x b).mp right).1)
    exact ok.unique x a left (same ▸ right)
  simpa only [List.toFinset_card_of_nodup cards,Fintype.card_fin] using Finset.card_le_univ (take active p).1.toFinset

theorem sleeping (p : Page n b) (ok : Good owner home p) (root : Nat) (j : Fin b) (ready : Fin n→Bool)
    (budget : Nat) (addr : Addressing T n) (xs : List T)
    (awoke : (check p root (some j) ready budget).active≠(none,none) ∨ select p.future root (some j)=none) :
    let active := (check p root (some j) ready budget).active
    let next := collect owner home root addr xs (take active p).2
    select next.future root (some j)=none := by
  intro active next
  have parked (k : Fin n) (member : k∈next.future.bank.pending.get j) : root<home k := by
    have bank := (taken owner home p ok active).1
    rcases (NativeSoftBodySplitWake.collected owner home root addr xs _ bank).2.2 k j member with keep|later
    · obtain ⟨unmoved,old⟩ := (NativeSoftBodyWakeBank.taken owner home p.future ok.future active.2).2 k j |>.mp keep
      by_contra! due
      have was := (NativeSoftBodyWakeBank.selection owner home p.future ok.future root j).mpr ⟨k,old,due⟩
      rcases awoke with woke|asleep
      · apply unmoved
        unfold active
        rw [spec] at woke ⊢
        dsimp only at woke ⊢
        split at woke
        · rename_i yes
          rw [ite_eq_left yes];exact was
        · contradiction
      · rw [was] at asleep;contradiction
    · exact later
  have good := (NativeSoftBodySplitWake.collected owner home root addr xs _ (taken owner home p ok active).1).1
  have denied : select next.future root (some j)≠some j := fun h => by
    obtain ⟨k,hit,fits⟩ := (NativeSoftBodyWakeBank.selection owner home next.future good.future root j).mp h
    exact (parked k hit).not_ge fits
  unfold select at denied ⊢
  cases rank : next.future.first.get j with
  | none => simp [rank]
  | some r => by_cases go : r≤root <;> simp_all

end UndirectedSSSP.NativeSoftBodySplitProbe
