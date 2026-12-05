import NativeSoftBodyReplayCalendar
import NativeSoftBodyDueRetirement

/-! Each owned receipt in a crossed slab is in the physical inbox after
the last crossed slab. Its original root is already strictly in the past,
so the real gate of the next matching callback admits its current price. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyReplayCoverage
open scoped NNReal
open NativeSoftBodyReplayCalendar (State Earlier tick walk post)
open NativeSoftBodyFrontierTransaction (Valid)
open NativeDonorBank (read_set)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book Ports)
variable {A T : Type} [DecidableEq T] (addr : Addressing T n)
variable (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (degree : T→Nat) (book : Book A T)

private theorem keep (fuel : Nat) (s : State n b r) (valid : Valid addr owner home degree book s.raw)
    (early : Earlier home s.calendar) (x : Fin n) (j : Fin b) (at_ : x∈s.raw.inbox.pending.get j) :
    x∈(walk owner fuel s).raw.inbox.pending.get j := by
  induction fuel generalizing s with
  | zero => exact at_
  | succ fuel ih =>
    have ready := NativeSoftBodyReplayCalendar.ticked addr owner home degree book s valid early
    apply ih (tick owner s) ready.valid ready.earlier
    by_cases hit : s.calendar.cursor<r
    · let i : Fin (r+1) := ⟨s.calendar.cursor,by omega⟩
      have moved := NativeSoftBodyReplayCalendar.posted addr owner home degree book s.raw valid (s.calendar.slabs.get i)
      change x∈(tick owner s).raw.inbox.pending.get j
      simp only [tick,hit,↓reduceDIte]
      exact (moved.2.2 x j).mpr (.inl at_)
    · simpa only [tick,hit,↓reduceDIte] using at_

theorem crosses (fuel : Nat) (s : State n b r) (valid : Valid addr owner home degree book s.raw)
    (early : Earlier home s.calendar) (inside : s.calendar.cursor+fuel≤r)
    (k : Fin (r+1)) (from_ : s.calendar.cursor≤k.val) (through : k.val<s.calendar.cursor+fuel)
    (z : Fin n × ℝ) (listed : z∈s.calendar.slabs.get k) (j : Fin b) (owned : owner z.1=some j) :
    z.1∈(walk owner fuel s).raw.inbox.pending.get j := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    have hit : s.calendar.cursor<r := by omega
    let i : Fin (r+1) := ⟨s.calendar.cursor,by omega⟩
    have cursor : (tick owner s).calendar.cursor=s.calendar.cursor+1 := by simp [tick,hit]
    have ready := NativeSoftBodyReplayCalendar.ticked addr owner home degree book s valid early
    by_cases same : k=i
    · have here : z∈s.calendar.slabs.get i := same ▸ listed
      have moved := NativeSoftBodyReplayCalendar.posted addr owner home degree book s.raw valid (s.calendar.slabs.get i)
      apply keep addr owner home degree book fuel (tick owner s) ready.valid ready.earlier
      simp only [tick,hit,↓reduceDIte]
      exact (moved.2.2 z.1 j).mpr (.inr ⟨owned,z,here,rfl⟩)
    · have apart : k.val≠s.calendar.cursor := fun eq => same (Fin.ext eq)
      have stored : (tick owner s).calendar.slabs.get k=s.calendar.slabs.get k := by
        simp only [tick,hit,↓reduceDIte]
        rw [read_set]
        exact if_neg same
      apply ih (tick owner s) ready.valid ready.earlier (by rw [cursor];omega) (by rw [cursor];omega)
        (by rw [cursor];omega)
      rw [stored];exact listed

theorem awakened (cur : Fin r) (s : State n b r) (valid : Valid addr owner home degree book s.raw)
    (early : Earlier home s.calendar) (k : Fin (r+1)) (from_ : s.calendar.cursor≤k.val) (through : k.val≤cur.val)
    (z : Fin n × ℝ) (listed : z∈s.calendar.slabs.get k) (j : Fin b) (owned : owner z.1=some j) :
    let out := NativeSoftBodyReplayCalendar.advance owner s cur
    z.1∈out.raw.inbox.pending.get j ∧ home z.1<cur.val := by
  have within := cur.isLt
  refine ⟨crosses addr owner home degree book _ s valid early (by omega) k from_ (by omega) z listed j owned,?_⟩
  exact (early k (by omega) z listed).trans_le through

variable {V I : Type} {G : OriginalOutput.Graph V ℝ≥0 I} {point : T→V}
variable (ports : Ports A T) (rows : PhysicalBusiness.GraphRows G point)
variable (cuts : A→NativeCuts.Cut ℝ) (a : A) (key : ℝ)

theorem retires (mono : ∀t,Monotone (ports.adjust t)) (t : T) (registered : t∈rows.tickets)
    (prior : ports.ticketRoot t<ports.root) (price : ℝ≥0) (present : book.physical.bank.raw t=some price) :
    ((ClosedPhysicalRoot.work ports rows cuts a key book).1.physical.bank.done t).isSome=true := by
  apply NativeSoftBodyDueRetirement.changed ports rows cuts a key book mono t registered price present
  classical
  change ClosedPhysicalRoot.gate ports cuts (ClosedPhysicalRoot.event ports a key book.next) t price=true
  exact decide_eq_true (.inl prior)

end UndirectedSSSP.NativeSoftBodyReplayCoverage
