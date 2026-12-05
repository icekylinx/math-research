import NativeSoftBodyReplayCalendar
import NativeSoftBodyGrowingAccounts

/-! Schedule the residuals produced by the just-finished physical root.
Price batches retain their arriving quote. A descending address receives
its current quote from the same retained storage. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyReplayOffers
open scoped NNReal
open NativeSoftBodyReplayCalendar (Calendar Receipt Earlier place stock)
open NativeSoftBodyGrowingAccounts (Residual)
open NativeSoftBodyFrontierTransaction (Carry)

structure Index (n r : Nat) where
  calendar : Calendar n r
  visits : Nat
  batches : Nat
  rows : Nat

def initial (n r : Nat) : Index n r := ⟨NativeSoftBodyReplayCalendar.blank n r,0,0,0⟩
variable (home : Fin n→Nat) (cur : Fin r) (c : Carry n b)

def live (x : Fin n) := (c.storage.done.get x).isNone
def inspected (s : Index n r) : Index n r := {s with visits:=s.visits+1}

def submit (s : Index n r) (z : Receipt n) : Index n r :=
  if live c z.1 then {inspected s with calendar:=place home cur s.calendar z} else inspected s

def route (adjust : Fin n→ℝ≥0→ℝ) (s : Index n r) (x : Fin n) : Index n r :=
  if live c x then
    match c.storage.raw.get x with
    | some raw => {inspected s with calendar:=place home cur s.calendar (x,adjust x raw)}
    | none => inspected s
  else inspected s

structure Paid (a z : Index n r) : Prop where
  early : Earlier home z.calendar
  stock_ : stock z.calendar+a.calendar.placed=stock a.calendar+z.calendar.placed
  within : z.calendar.placed+a.visits≤a.calendar.placed+z.visits
  cursor : z.calendar.cursor=a.calendar.cursor
  probes : z.calendar.inspected=a.calendar.inspected

theorem unchanged (s : Index n r) (early : Earlier home s.calendar) : Paid home s s :=
  ⟨early,rfl,le_rfl,rfl,rfl⟩

theorem trans {a b c : Index n r} (h : Paid home a b) (j : Paid home b c) : Paid home a c := by
  obtain ⟨_,u,v,t,w⟩ := h
  obtain ⟨good,u',v',t',w'⟩ := j
  exact ⟨good,by omega,by omega,t'.trans t,w'.trans w⟩

private theorem skipped (s : Index n r) (ok : Earlier home s.calendar) : Paid home s (inspected s) :=
  ⟨ok,rfl,Nat.le_succ _,rfl,rfl⟩

private theorem added (s : Index n r) (ok : Earlier home s.calendar) (z : Receipt n) :
    Paid home s {inspected s with calendar:=place home cur s.calendar z} := by
  have h := NativeSoftBodyReplayCalendar.placed home cur s.calendar ok z
  refine ⟨h.1,?_,?_,rfl,rfl⟩
  · change stock (place home cur s.calendar z)+s.calendar.placed=stock s.calendar+(s.calendar.placed+1)
    rw [h.2.1]
    omega
  · change (s.calendar.placed+1)+s.visits≤s.calendar.placed+(s.visits+1)
    omega

theorem submitted (s : Index n r) (ok : Earlier home s.calendar) (z : Receipt n) :
    Paid home s (submit home cur c s z) ∧ (submit home cur c s z).visits=s.visits+1 := by
  unfold submit
  split
  · exact ⟨added home cur s ok z,rfl⟩
  · exact ⟨skipped home s ok,rfl⟩

theorem routed (adjust : Fin n→ℝ≥0→ℝ) (s : Index n r) (ok : Earlier home s.calendar) (x : Fin n) :
    Paid home s (route home cur c adjust s x) ∧ (route home cur c adjust s x).visits=s.visits+1 := by
  unfold route
  split
  · split
    · exact ⟨added home cur s ok _,rfl⟩
    · exact ⟨skipped home s ok,rfl⟩
  · exact ⟨skipped home s ok,rfl⟩

private theorem fold {α : Type} (f : Index n r→α→Index n r)
    (one : ∀s,Earlier home s.calendar → ∀x,Paid home s (f s x)) (xs : List α)
    (s : Index n r) (ok : Earlier home s.calendar) : Paid home s (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact unchanged home s ok
  | cons x xs ih =>
    have next := one s ok x
    exact trans home next (ih (f s x) next.early)

def batch (s : Index n r) (xs : List (Receipt n)) : Index n r :=
  xs.foldl (submit home cur c) {s with batches:=s.batches+1}

theorem batched (s : Index n r) (ok : Earlier home s.calendar) (xs : List (Receipt n)) :
    Paid home s (batch home cur c s xs) := by
  let t := {s with batches:=s.batches+1}
  have first : Paid home s t := ⟨ok,rfl,le_rfl,rfl,rfl⟩
  exact trans home first (fold home (submit home cur c) (fun a h x => (submitted home cur c a h x).1) xs t ok)

def child (s : Index n r) (items : List (NativeSoftBodyChildInbox.Item n)) : Index n r :=
  items.foldl (fun out item => submit home cur c out (item.ticket,item.price)) {s with batches:=s.batches+1}

theorem child_paid (s : Index n r) (ok : Earlier home s.calendar) (items : List (NativeSoftBodyChildInbox.Item n)) :
    Paid home s (child home cur c s items) := by
  let start := {s with batches:=s.batches+1}
  have base : Paid home s start := ⟨ok,rfl,le_rfl,rfl,rfl⟩
  exact trans home base (fold home _ (fun a h item => (submitted home cur c a h (item.ticket,item.price)).1) items start ok)

def body (adjust : Fin n→ℝ≥0→ℝ) (s : Index n r) (row : Residual n) : Index n r :=
  let next := row.prices.foldl (batch home cur c) {s with rows:=s.rows+1}
  let buried := row.childPrices.toList.foldl (child home cur c) next
  let returned := batch home cur c buried row.stale
  row.forward.foldl (route home cur c adjust) returned

theorem handled (adjust : Fin n→ℝ≥0→ℝ) (s : Index n r) (ok : Earlier home s.calendar) (row : Residual n) :
    Paid home s (body home cur c adjust s row) := by
  let t := {s with rows:=s.rows+1}
  have first : Paid home s t := ⟨ok,rfl,le_rfl,rfl,rfl⟩
  let after_ := row.prices.foldl (batch home cur c) t
  have middle : Paid home s after_ := trans home first (fold home (batch home cur c) (batched home cur c) row.prices t ok)
  let buried := row.childPrices.toList.foldl (child home cur c) after_
  have kids : Paid home s buried := trans home middle (fold home (child home cur c) (child_paid home cur c) row.childPrices.toList after_ middle.early)
  let returned := batch home cur c buried row.stale
  have older : Paid home s returned := trans home kids (batched home cur c buried kids.early row.stale)
  exact trans home older (fold home (route home cur c adjust) (fun a h x => (routed home cur c adjust a h x).1) row.forward returned older.early)

def arm (adjust : Fin n→ℝ≥0→ℝ) (s : Index n r) (rows : Vector (Residual n) b) : Index n r :=
  (List.finRange b).foldl (fun a j => body home cur c adjust a (rows.get j)) s

theorem armed (adjust : Fin n→ℝ≥0→ℝ) (s : Index n r) (ok : Earlier home s.calendar) (rows : Vector (Residual n) b) :
    Paid home s (arm home cur c adjust s rows) :=
  fold home _ (fun a h j => handled home cur c adjust a h (rows.get j)) (List.finRange b) s ok

end UndirectedSSSP.NativeSoftBodyReplayOffers
