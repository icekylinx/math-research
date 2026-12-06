import PhysicalBusiness

/-! Literal exterior original-edge rows, distinct direct/recovery banks,
and the actual timing of the first high sentinel. -/
noncomputable section
namespace UndirectedSSSP.ExteriorWrites
open scoped NNReal
open ProxyCalendar (Fire Ledger LocalMove)
open PhysicalBusiness (Body Row Order Batch GraphRows)
open NativeCuts (Cut Clock)
open RawRetirement (Covers)
local instance : Clock ℝ := ProxyCalendar.realClock
variable {T V Id : Type*} [DecidableEq T]

def slot (b : Body T) : Order → T → Option ℝ≥0
  | .receipt => b.bank.raw
  | .direct => b.direct
  | .exterior => b.exterior

theorem write_keeps (raw : T → Option ℝ≥0) (i j : T) (z u : ℝ≥0) (old : Covers (raw j) u) :
    Covers (RawRetirement.write raw i z j) u := by
  by_cases same : j=i
  · simpa [RawRetirement.write,same] using RawRetirement.improved_old z (same ▸ old)
  · simpa [RawRetirement.write,same] using old

theorem put_keeps (b : Body T) (a : T) (o : Order) (z : ℝ≥0) (i : T) (k : Order) (u : ℝ≥0)
    (old : Covers (slot b k i) u) : Covers (slot (PhysicalBusiness.put b a o z) k i) u := by
  cases o <;> cases k <;> first | exact old | exact write_keeps _ _ _ _ _ old

theorem put_writes (b : Body T) (a : T) (o : Order) (z : ℝ≥0) :
    Covers (slot (PhysicalBusiness.put b a o z) o a) z := by
  cases o <;> simp only [PhysicalBusiness.put,slot,RawRetirement.write,if_pos rfl] <;>
    exact RawRetirement.improved_new _ _

theorem row_keeps {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} {x : T}
    (z : ℝ≥0) (front : Fire → Cut ℝ) (r : Row g point x) (acc : Body T × List ScalarExecution.Proposal)
    (i : T) (k : Order) (u : ℝ≥0) (old : Covers (slot acc.1 k i) u) :
    Covers (slot (PhysicalBusiness.row z front r acc).1 k i) u := by
  cases r with
  | physical => exact put_keeps _ _ _ _ _ _ _ old
  | scalar | hostWake => exact old

theorem rows_keep {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} {x : T}
    (z : ℝ≥0) (front : Fire → Cut ℝ) (rs : List (Row g point x)) (acc : Body T × List ScalarExecution.Proposal)
    (i : T) (k : Order) (u : ℝ≥0) (old : Covers (slot acc.1 k i) u) :
    Covers (slot (rs.foldl (fun a r => PhysicalBusiness.row z front r a) acc).1 k i) u := by
  induction rs generalizing acc with
  | nil => exact old
  | cons r rest ih => exact ih _ (row_keeps z front r acc i k u old)

theorem physical_row {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} {x : T}
    (z : ℝ≥0) (front : Fire → Cut ℝ) (rs : List (Row g point x)) (acc : Body T × List ScalarExecution.Proposal)
    (y : T) (id : Id) (w : ℝ≥0) (edge : OriginalOutput.Incident g id (point x) w (point y)) (k : Order)
    (registered : Row.physical y id w edge k ∈ rs) :
    Covers (slot (rs.foldl (fun a r => PhysicalBusiness.row z front r a) acc).1 k y) (z+w) := by
  induction rs generalizing acc with
  | nil => simp at registered
  | cons r rest ih =>
    rcases List.mem_cons.mp registered with rfl | later
    · exact rows_keep z front rest _ y k (z+w) (put_writes acc.1 y k (z+w))
    · exact ih _ later

theorem sends_keep {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}
    (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) (rs : List (Batch g point))
    (acc : Body T × List ScalarExecution.Proposal) (i : T) (k : Order) (u : ℝ≥0)
    (old : Covers (slot acc.1 k i) u) :
    Covers (slot (rs.foldl (PhysicalBusiness.send c snapshot front) acc).1 k i) u := by
  induction rs generalizing acc with
  | nil => exact old
  | cons first later ih =>
    apply ih
    unfold PhysicalBusiness.send
    cases pick : PhysicalBusiness.source first c snapshot acc.1 with
    | none => exact old
    | some pair =>
      obtain ⟨z,flags⟩ := pair
      apply rows_keep
      cases k <;> exact old

/- Exterior hard, E and H writers read their own physical slot. The
preceding batch's state cannot remove or replace that donor snapshot. -/
def FixedSource {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}
    (b : Batch g point) (c : Fire) (snapshot : Body T) (z : ℝ≥0) :=
  ∀ live : Body T, ∃ flags, PhysicalBusiness.source b c snapshot live=some (z,flags)

omit [DecidableEq T] in
theorem direct_source {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}
    (b : Batch g point) (c : Fire) (snapshot : Body T) (z : ℝ≥0)
    (donor : b.donor=.direct c.address) (has : snapshot.direct b.ticket=some z) :
    FixedSource b c snapshot z := by
  intro running
  exact ⟨running.spent,by simp [PhysicalBusiness.source,donor,has]⟩

omit [DecidableEq T] in
theorem terminal_source {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}
    (b : Batch g point) (c : Fire) (snapshot : Body T) (z : ℝ≥0)
    (donor : b.donor=.terminal c.address) (has : snapshot.bank.done b.ticket=some z) :
    FixedSource b c snapshot z := by
  intro running
  exact ⟨running.spent,by simp [PhysicalBusiness.source,donor,has]⟩

theorem registered_send {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}
    (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) (rs : List (Batch g point))
    (acc : Body T × List ScalarExecution.Proposal) (batch : Batch g point) (installed : batch ∈ rs)
    (z : ℝ≥0) (has : FixedSource batch c snapshot z)
    (y : T) (id : Id) (w : ℝ≥0) (edge : OriginalOutput.Incident g id (point batch.ticket) w (point y))
    (k : Order) (registered : Row.physical y id w edge k ∈ batch.rows) :
    Covers (slot (rs.foldl (PhysicalBusiness.send c snapshot front) acc).1 k y) (z+w) := by
  induction rs generalizing acc with
  | nil => simp at installed
  | cons first later ih =>
    rcases List.mem_cons.mp installed with rfl | next
    · apply sends_keep c snapshot front later (PhysicalBusiness.send c snapshot front acc batch) y k (z+w)
      obtain ⟨flags,actual⟩ := has acc.1
      simp only [PhysicalBusiness.send,actual]
      exact physical_row z front batch.rows _ y id w edge k registered
    · exact ih _ next

omit [DecidableEq T] in
theorem exact_slot {g : OriginalOutput.Graph V ℝ≥0 Id} {src : V} {point : T → V}
    {b : Body T} (sound : PhysicalBusiness.Sound g src point b) {i : T} (k : Order) {d : ℝ≥0}
    (distance : OriginalOutput.IsDistance g src (point i) d) (paid : Covers (slot b k i) d) :
    slot b k i=some d := by
  obtain ⟨q,hq,upper⟩ := paid
  have walk : OriginalOutput.OriginalWalk g src (point i) q := by
    cases k with
    | receipt => exact sound.1.1 i q hq
    | direct => exact sound.2.1 i q hq
    | exterior => exact sound.2.2 i q hq
  exact le_antisymm upper (distance.2 _ walk) ▸ hq

/-- The first high J's *direct* raw must predate its own callback. This
does not follow merely from an upper deadline for J when it is already
fired. Its genuine lower baseline supplies strict temporal separation. -/
theorem first_high_writer (l : Ledger) (p y : Fire) (writer : p ∈ l.events) (head : y ∈ l.events)
    (order : p.root<y.root ∨ ∃ move : LocalMove l p y, p.key+move.charge<y.key) : p.serial<y.serial := by
  rcases order with earlier | ⟨move,cheaper⟩
  · exact l.roots p writer y head earlier
  · by_contra! reversed
    exact (not_le_of_gt cheaper) (move.past reversed)

end UndirectedSSSP.ExteriorWrites
