import NativeSoftBodySurvivorReplay

/-! Separate sleepers whose earliest root is still ahead from the
current survivor generation. Each ticket has a single live row, even
when another arrival reaches it before its original generation wakes. -/
namespace UndirectedSSSP.NativeSoftBodySplitWake
open IndexedPassiveRetirement (Addressing)
open NativeSoftBodyWakeBank (select)
open NativeSoftBodySurvivorReplay (Probe probe)

structure Page (n b : Nat) where
  current : NativeSoftBodyWakeBank.Page n b
  future : NativeSoftBodyWakeBank.Page n b

def blank (n b : Nat) : Page n b := ⟨NativeSoftBodyWakeBank.blank n b,NativeSoftBodyWakeBank.blank n b⟩

variable (owner : Fin n → Option (Fin b)) (home : Fin n → Nat)
def Member (p : Page n b) (i : Fin n) (j : Fin b) :=
  i∈p.current.bank.pending.get j ∨ i∈p.future.bank.pending.get j

structure Good (p : Page n b) : Prop where
  current : NativeSoftBodyWakeBank.Good owner home p.current
  future : NativeSoftBodyWakeBank.Good owner home p.future
  unique : ∀i j,i∈p.current.bank.pending.get j → i∉p.future.bank.pending.get j

theorem initial : Good owner home (blank n b) :=
  ⟨NativeSoftBodyWakeBank.empty_good _ _,NativeSoftBodyWakeBank.empty_good _ _,
    by simp [blank,NativeSoftBodyWakeBank.blank,NativeSoftBodyPending.empty,Vector.get]⟩

def offer (root : Nat) (p : Page n b) (i : Fin n) : Page n b :=
  match owner i with
  | none => p
  | some j =>
    if p.current.bank.stamps.get i=p.current.bank.epoch.get j ∨ p.future.bank.stamps.get i=p.future.bank.epoch.get j then p
    else if root<home i then {p with future:=NativeSoftBodyWakeBank.offer owner home p.future i}
    else {p with current:=NativeSoftBodyWakeBank.offer owner home p.current i}

theorem offered (root : Nat) (p : Page n b) (ok : Good owner home p) (i : Fin n) :
    let next := offer owner home root p i
    Good owner home next ∧
      (∀k j,Member next k j ↔ Member p k j ∨ k=i ∧ owner i=some j) ∧
      ∀k j,k∈next.future.bank.pending.get j →
        k∈p.future.bank.pending.get j ∨ k=i ∧ root<home k := by
  cases owned : owner i with
  | none => simp [offer,owned,ok];exact fun _ _ => Or.inl
  | some j =>
    have marked (a : Fin b) (sa : owner i=some a) :
        Member p i a ↔ p.current.bank.stamps.get i=p.current.bank.epoch.get a ∨ p.future.bank.stamps.get i=p.future.bank.epoch.get a := by
      simp only [Member,ok.current.bank.marked,ok.future.bank.marked,sa,true_and]
    by_cases active : p.current.bank.stamps.get i=p.current.bank.epoch.get j ∨ p.future.bank.stamps.get i=p.future.bank.epoch.get j
    · simp only [offer,owned,ite_eq_left active]
      refine ⟨ok,?_,fun _ _ h => .inl h⟩
      intro k a
      constructor
      · exact Or.inl
      · rintro (old|⟨rfl,h⟩)
        · exact old
        · cases h; exact (marked j owned).mpr active
    · have absent : ¬Member p i j := fun h => active ((marked j owned).mp h)
      by_cases later : root<home i
      · simp only [offer,owned,ite_eq_right active,ite_eq_left later]
        obtain ⟨next,has⟩ := NativeSoftBodyWakeBank.offered owner home p.future ok.future i
        refine ⟨⟨ok.current,next,?_⟩,?_,?_⟩
        · intro k a hot cold
          rcases (has k a).mp cold with old|⟨rfl,eq⟩
          · exact ok.unique k a hot old
          · obtain rfl := Option.some.inj (owned.symm.trans eq)
            exact absent (.inl hot)
        · intro k a
          simp only [Member,has,owned];tauto
        · intro k a hit
          rcases (has k a).mp hit with old|⟨rfl,_⟩
          · exact .inl old
          · exact .inr ⟨rfl,later⟩
      · simp only [offer,owned,ite_eq_right active,ite_eq_right later]
        obtain ⟨next,has⟩ := NativeSoftBodyWakeBank.offered owner home p.current ok.current i
        refine ⟨⟨next,ok.future,?_⟩,?_,fun _ _ hit => .inl hit⟩
        · intro k a hot cold
          rcases (has k a).mp hot with old|⟨rfl,eq⟩
          · exact ok.unique k a old cold
          · obtain rfl := Option.some.inj (owned.symm.trans eq)
            exact absent (.inr cold)
        · intro k a
          simp only [Member,has,owned];tauto

def collect (root : Nat) (addr : Addressing T n) (xs : List T) (p : Page n b) :=
  xs.foldl (fun s t => offer owner home root s (addr.slot t)) p

theorem collected (root : Nat) (addr : Addressing T n) (xs : List T) (p : Page n b) (ok : Good owner home p) :
    let next := collect owner home root addr xs p
    Good owner home next ∧
      (∀k j,Member next k j ↔ Member p k j ∨ (∃t∈xs,addr.slot t=k) ∧ owner k=some j) ∧
      ∀k j,k∈next.future.bank.pending.get j → k∈p.future.bank.pending.get j ∨ root<home k := by
  induction xs generalizing p with
  | nil => simpa [collect] using And.intro ok (show (∀k j,Member p k j ↔ Member p k j) ∧
      ∀k j,k∈p.future.bank.pending.get j → k∈p.future.bank.pending.get j ∨ root<home k from ⟨fun _ _ => Iff.rfl,fun _ _ => Or.inl⟩)
  | cons t ts ih =>
    obtain ⟨valid,one,late⟩ := offered owner home root p ok (addr.slot t)
    obtain ⟨done_,all,later⟩ := ih _ valid
    refine ⟨done_,?_,?_⟩
    · intro k j
      change Member (collect owner home root addr ts (offer owner home root p (addr.slot t))) k j ↔ _
      rw [all,one];simp only [List.mem_cons];grind
    · intro k j h
      rcases later k j h with old|after_
      · exact (late k j old).imp_right And.right
      · exact .inr after_

end UndirectedSSSP.NativeSoftBodySplitWake
