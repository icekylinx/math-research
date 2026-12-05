import NativeSoftBodyHomeCalendar
import NativeSoftBodyReplayCoverage

/-! The root boundary supplies exactly the tickets whose old-root obligation
starts here. Shifting across several skipped roots consumes the intervening
slabs of the actual registration; earlier pending addresses are preserved. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHomeCoverage
open scoped NNReal
open NativeSoftBodyHomeCalendar (Cursor Event Slabs openAt send)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)
variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat) (book : Book A T)

theorem keeps (fuel : Nat) (c : Cursor n) (s : Carry n b) (valid : Valid addr owner home degree book s)
    (x : Fin n) (j : Fin b) (pending : x∈s.inbox.pending.get j) :
    x∈(openAt owner fuel c s).2.inbox.pending.get j := by
  induction fuel generalizing c s with
  | zero => exact pending
  | succ k ih =>
    cases hs : c.rest with
    | nil => simpa only [openAt,hs] using pending
    | cons xs tail =>
      have h := NativeSoftBodyHomeCalendar.sent addr owner home degree book s valid xs
      simp only [openAt,hs]
      exact ih _ _ h.1 ((h.2.2 x j).mpr (.inl pending))

theorem read (fuel : Nat) (c : Cursor n) (s : Carry n b) (valid : Valid addr owner home degree book s)
    (i : Nat) (inside : i<fuel) (xs : List (Event n)) (at_ : c.rest[i]?=some xs)
    (e : Event n) (listed : e∈xs) (j : Fin b) (owns : owner e.2=some j) :
    e.2∈(openAt owner fuel c s).2.inbox.pending.get j := by
  induction fuel generalizing c s i with
  | zero => omega
  | succ k ih =>
    cases hs : c.rest with
    | nil => simp [hs] at at_
    | cons row tail =>
      let after_ := send owner s row
      let next : Cursor n := ⟨tail,c.reads+1,c.delivered+(after_.arrivals-s.arrivals)⟩
      have ready := NativeSoftBodyHomeCalendar.sent addr owner home degree book s valid row
      simp only [openAt,hs]
      cases i with
      | zero =>
        have same : row=xs := Option.some.inj (by simpa only [hs,List.getElem?_cons_zero] using at_)
        subst xs
        exact keeps addr owner home degree book k next after_ ready.1 e.2 j
          ((ready.2.2 e.2 j).mpr (.inr ⟨owns,e,listed,rfl⟩))
      | succ z =>
        have atTail : tail[z]?=some xs := by simpa only [hs,List.getElem?_cons_succ] using at_
        exact ih next after_ ready.1 z (by omega) atTail

def Past (registered : List T) (root : Nat) (s : Carry n b) := ∀t∈registered,∀j,
  owner (addr.slot t)=some j → home (addr.slot t)<root →
    (s.storage.view addr).done t=none → ∀v,(s.storage.view addr).raw t=some v →
      addr.slot t∈s.inbox.pending.get j

private theorem send_storage (s : Carry n b) (xs : List (Event n)) :
    (send owner s xs).storage=s.storage := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => exact ih (NativeSoftBodyGrowingDelivery.note owner s e.2)

theorem storage (fuel : Nat) (c : Cursor n) (s : Carry n b) : (openAt owner fuel c s).2.storage=s.storage := by
  induction fuel generalizing c s with
  | zero => rfl
  | succ k ih =>
    cases hs : c.rest with
    | nil => simp [openAt,hs]
    | cons xs tail =>
      simp only [openAt,hs]
      exact (ih _ _).trans (send_storage owner s xs)

theorem shift (r : Nat) (registered : List T) (c : Cursor n) (s : Carry n b)
    (valid : Valid addr owner home degree book s)
    (sync : c.rest=(NativeSoftBodyHomeCalendar.arrange addr home r registered).drop c.reads)
    (last : Nat) (before : c.reads≤last+1) (past : Past addr owner home registered last s)
    (cur : Fin r) (forward : last≤cur.val) :
    Past addr owner home registered cur.val (openAt owner (cur.val+1-c.reads) c s).2 := by
  intro t listed j owned earlier alive v raw
  have same := storage owner (cur.val+1-c.reads) c s
  rw [same] at alive raw
  by_cases old : home (addr.slot t)<last
  · exact keeps addr owner home degree book _ c s valid _ j (past t listed j owned old alive v raw)
  · let i : Fin r := ⟨home (addr.slot t)+1,by have := cur.isLt;omega⟩
    obtain ⟨xs,at_,yes⟩ := NativeSoftBodyHomeCalendar.registered addr home r registered t listed i (.inr rfl)
    have min_ : c.reads≤i.val := by dsimp [i];omega
    have inside : i.val-c.reads<cur.val+1-c.reads := by dsimp [i] at *;omega
    have seen : c.rest[i.val-c.reads]?=some xs := by
      rw [sync,List.getElem?_drop,show c.reads+(i.val-c.reads)=i.val by omega]
      exact at_
    exact read addr owner home degree book _ c s valid _ inside xs seen (i.val,addr.slot t) yes j owned

end UndirectedSSSP.NativeSoftBodyHomeCoverage
