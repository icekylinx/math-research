import NativeSoftBodySplitProbe

/-! Each body can release its future generation at most once over a root.
The potential counts physical owner handles of still-due bodies. Newly
parked prices do not create that potential during the same root. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodySplitMass
open NativeSoftBodySplitWake (Page Good collect)
open NativeSoftBodySplitProbe (Choice check take pick)
open NativeSoftBodyWakeBank (select)
open IndexedPassiveRetirement (Addressing)

variable (owner : Fin n → Option (Fin b)) (home : Fin n → Nat)

def stock (root : Nat) (p : Page n b) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∃j,owner i=some j ∧ select p.future root (some j)=some j

theorem holds (root : Nat) (p : Page n b) (i : Fin n) :
    i∈stock owner root p ↔ ∃j,owner i=some j ∧ select p.future root (some j)=some j := by
  classical
  simp [stock]

theorem limit (root : Nat) (p : Page n b) : (stock owner root p).card≤n := by
  simpa using Finset.card_le_univ (stock owner root p)

private theorem issued (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) (budget : Nat)
    (j : Fin b) (yes : (check p root body ready budget).active.2=some j) : select p.future root (some j)=some j := by
  rw [NativeSoftBodySplitProbe.spec] at yes
  dsimp only at yes
  split at yes
  · change select p.future root body=some j at yes
    cases body with
    | none => contradiction
    | some k =>
      cases rank : p.future.first.get k with
      | none => simp [select,rank] at yes
      | some r =>
        by_cases inside : r≤root
        · obtain rfl : k=j := Option.some.inj (by simpa [select,rank,inside] using yes)
          exact yes
        · simp [select,rank,inside] at yes
  · contradiction

theorem paid (p : Page n b) (ok : Good owner home p) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool)
    (budget : Nat) (addr : Addressing T n) (xs : List T) :
    let a := (check p root body ready budget).active
    let next := collect owner home root addr xs (take a p).2
    (NativeSoftBodyWakeBank.take a.2 p.future).1.length+(stock owner root next).card≤(stock owner root p).card := by
  classical
  intro a next
  let removed := (NativeSoftBodyWakeBank.take a.2 p.future).1
  have uniq : removed.Nodup := by
    unfold removed; cases a.2 with
    | none => exact .nil
    | some j => exact ok.future.bank.unique j
  have valid := (NativeSoftBodySplitProbe.taken owner home p ok a).1
  have inserted := NativeSoftBodySplitWake.collected owner home root addr xs _ valid
  have erased := (NativeSoftBodyWakeBank.taken owner home p.future ok.future a.2).2
  have old (j : Fin b) (hot : select next.future root (some j)=some j) :
      ∃k∈p.future.bank.pending.get j,home k≤root ∧ a.2≠some j := by
    obtain ⟨k,found,due⟩ := (NativeSoftBodyWakeBank.selection owner home next.future inserted.1.future root j).mp hot
    have seen := (inserted.2.2 k j found).resolve_right (not_lt_of_ge due)
    obtain ⟨away,prior⟩ := (erased k j).mp seen
    exact ⟨k,prior,due,away⟩
  have sub : stock owner root next⊆stock owner root p := by
    intro i hit
    obtain ⟨j,belongs,there⟩ := (holds owner root next i).mp hit
    obtain ⟨k,mem,due,_⟩ := old j there
    exact (holds owner root p i).mpr ⟨j,belongs,(NativeSoftBodyWakeBank.selection owner home p.future ok.future root j).mpr ⟨k,mem,due⟩⟩
  have earlier (i : Fin n) (mem : i∈removed) :
      ∃j,owner i=some j ∧ a.2=some j ∧ select p.future root (some j)=some j := by
    cases k : a.2 with
    | none => simp [removed,k,NativeSoftBodyWakeBank.take] at mem
    | some j =>
      change i∈(NativeSoftBodyWakeBank.take a.2 p.future).1 at mem
      rw [k] at mem
      exact ⟨j,((ok.future.bank.marked i j).mp mem).1,rfl,issued p root body ready budget j k⟩
  have disjoint : Disjoint removed.toFinset (stock owner root next) := by
    apply Finset.disjoint_left.mpr
    intro i hit held
    obtain ⟨j,atJ,taken,_⟩ := earlier i (List.mem_toFinset.mp hit)
    obtain ⟨k,atK,hot⟩ := (holds owner root next i).mp held
    obtain rfl := Option.some.inj (atJ.symm.trans atK)
    obtain ⟨_,_,_,away⟩ := old _ hot
    exact away taken
  have together : removed.toFinset∪stock owner root next⊆stock owner root p := by
    intro i seen
    rcases Finset.mem_union.mp seen with hit|rest
    · obtain ⟨j,atJ,_,due⟩ := earlier i (List.mem_toFinset.mp hit)
      exact (holds owner root p i).mpr ⟨j,atJ,due⟩
    · exact sub rest
  have lower := Finset.card_le_card together
  rwa [Finset.card_union_of_disjoint disjoint,List.toFinset_card_of_nodup uniq] at lower

end UndirectedSSSP.NativeSoftBodySplitMass
