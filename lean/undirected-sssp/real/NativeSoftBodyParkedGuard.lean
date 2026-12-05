import NativeSoftBodyHomeCalendar
import NativeSoftBodyReplayCalendar

/-! Both physical sleeper generations remain parked along the two real
root-notification calendars. These are the actual counters of the native
transaction, independent of its separately metered current-root guard. -/

namespace UndirectedSSSP.NativeSoftBodyParkedGuard
open NativeSoftBodyFrontierTransaction (Carry)
def Parked (c : Carry n b) := c.revisits=0 ∧ c.futureRevisits=0
variable (owner : Fin n→Option (Fin b))

theorem send (s : Carry n b) (p : Parked s) (xs : List (NativeSoftBodyHomeCalendar.Event n)) :
    Parked (NativeSoftBodyHomeCalendar.send owner s xs) := by
  induction xs generalizing s with
  | nil => exact p
  | cons e xs ih => exact ih (NativeSoftBodyGrowingDelivery.note owner s e.2) p

theorem static_ (fuel : Nat) (c : NativeSoftBodyHomeCalendar.Cursor n) (s : Carry n b) (p : Parked s) :
    Parked (NativeSoftBodyHomeCalendar.openAt owner fuel c s).2 := by
  induction fuel generalizing c s with
  | zero => exact p
  | succ k ih =>
    cases rest : c.rest with
    | nil => simpa only [NativeSoftBodyHomeCalendar.openAt,rest] using p
    | cons xs tail =>
      simp only [NativeSoftBodyHomeCalendar.openAt,rest]
      exact ih _ _ (send owner s p xs)

theorem post (s : Carry n b) (p : Parked s) (xs : List (NativeSoftBodyReplayCalendar.Receipt n)) :
    Parked (NativeSoftBodyReplayCalendar.post owner xs s) := by
  induction xs generalizing s with
  | nil => exact p
  | cons e xs ih => exact ih (NativeSoftBodyGrowingDelivery.note owner s e.1) p

theorem dynamic (fuel : Nat) (s : NativeSoftBodyReplayCalendar.State n b r) (p : Parked s.raw) :
    Parked (NativeSoftBodyReplayCalendar.walk owner fuel s).raw := by
  induction fuel generalizing s with
  | zero => exact p
  | succ k ih =>
    apply ih (NativeSoftBodyReplayCalendar.tick owner s)
    by_cases hit : s.calendar.cursor<r
    · simp only [NativeSoftBodyReplayCalendar.tick,hit,↓reduceDIte]
      exact post owner _ p _
    · simpa only [NativeSoftBodyReplayCalendar.tick,hit,↓reduceDIte] using p

end UndirectedSSSP.NativeSoftBodyParkedGuard
