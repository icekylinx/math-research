import NativeSoftBodyFrontierTransaction

/-! Actual indexed raw prices can only decrease, both inside the
handled-heap closure and across the exterior writer buckets. A mark
changes the done table and preserves every numerical raw upper bound. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyExpiryWrites
open scoped NNReal
open IndexedPassiveRetirement (Addressing TicketOrder Storage)
open PhysicalBusiness (Row Batch Body GraphRows)
open ProxyCalendar (Fire)
open NativeCuts (Cut)
open NativePassiveDeltas (Delivery)
open OriginalOutput (Graph)

variable {T A V I : Type} [DecidableEq T] {G : Graph V ℝ≥0 I} {pt : T→V}
variable (addr : Addressing T n)

def Bounds (a b : Storage n ℝ≥0) : Prop :=
  ∀t u,RawRetirement.Covers ((a.view addr).raw t) u → RawRetirement.Covers ((b.view addr).raw t) u

theorem refl (s : Storage n ℝ≥0) : Bounds addr s s := fun _ _ h => h

theorem trans {a b c : Storage n ℝ≥0} (p : Bounds addr a b) (q : Bounds addr b c) :
    Bounds addr a c := fun t u h => q t u (p t u h)

theorem write (s : Storage n ℝ≥0) (v : T) (p : ℝ≥0) : Bounds addr s (s.write addr v p) := by
  intro t u h
  rw [Storage.write_view]
  change RawRetirement.Covers (RawRetirement.write (s.view addr).raw v p t) u
  by_cases same : t=v
  · subst t
    rw [RawRetirement.write,ite_eq_left rfl]
    exact RawRetirement.improved_old p h
  · simpa only [RawRetirement.write,ite_eq_right same] using h

theorem mark (s : Storage n ℝ≥0) (v : T) (p : ℝ≥0) : Bounds addr s (s.mark addr v p) := by
  intro t u h
  rw [Storage.mark_view]
  exact h

private theorem fold {X Y : Type} (get : X→Storage n ℝ≥0) (f : X→Y→X)
    (each : ∀s y,Bounds addr (get s) (get (f s y))) (xs : List Y) (s : X) :
    Bounds addr (get s) (get (xs.foldl f s)) := by
  induction xs generalizing s with
  | nil => exact refl addr _
  | cons y ys ih => exact trans addr (each s y) (ih (f s y))

variable (order : TicketOrder T) (gate : T→ℝ≥0→Prop) [∀ t z,Decidable (gate t z)]

private theorem relaxed (p : ℝ≥0) (xs : List (T×ℝ≥0))
    (s : NativeSoftBodyHeapClosure.State order n) :
    Bounds addr s.store (NativeSoftBodyHeapClosure.relax addr order gate p xs s).store := by
  induction xs generalizing s with
  | nil => exact refl addr _
  | cons a xs ih =>
    obtain ⟨v,w⟩ := a
    exact trans addr (write addr s.store v (p+w)) (ih (NativeSoftBodyHeapClosure.write addr order gate s v (p+w)))

theorem running (rows : T→List (T×ℝ≥0)) (fuel : Nat) (s : NativeSoftBodyHeapClosure.State order n) :
    Bounds addr s.store (NativeSoftBodyHeapClosure.run addr order gate rows fuel s).store := by
  induction fuel generalizing s with
  | zero => exact refl addr _
  | succ fuel ih =>
    cases selected : NativeSoftBodyReadyHeap.winner order s.meter.heap with
    | none => simpa only [NativeSoftBodyHeapClosure.run,selected] using refl addr s.store
    | some x =>
      obtain ⟨v,p⟩ := x
      simp only [NativeSoftBodyHeapClosure.run,selected]
      let stopped := NativeSoftBodyHeapClosure.pop addr order gate s v p
      let next := NativeSoftBodyHeapClosure.relax addr order gate p (rows v) stopped
      exact trans addr (mark addr s.store v p) (trans addr (relaxed addr order gate p (rows v) stopped) (ih next))

theorem closed (q : NativeSoftBodyReadyHeap.Heap order) (edges : T→List (T×ℝ≥0))
    (s : Storage n ℝ≥0) (xs : List T) :
    Bounds addr s (NativeSoftBodyHeapClosure.close addr order gate q edges s xs).store :=
  running addr order gate edges order.entries.size (NativeSoftBodyHeapClosure.start addr order gate q s xs)

private theorem row (p : ℝ≥0) (front : Fire→Cut ℝ) {source : T}
    (part : Row G pt source) (x : Delivery T n) :
    Bounds addr x.storage (NativePassiveDeltas.row addr p front part x).storage := by
  cases part with
  | physical v id weight edge mode =>
    cases mode
    case receipt => exact write addr x.storage v (p+weight)
    case direct => exact refl addr _
    case exterior => exact refl addr _
  | scalar | hostWake => exact refl addr _

private theorem send (f : Fire) (snap : Body T) (front : Fire→Cut ℝ) (s : Delivery T n)
    (batch : Batch G pt) : Bounds addr s.storage (NativePassiveDeltas.send addr f snap front s batch).storage := by
  cases hit : PhysicalBusiness.source batch f snap s.physical.1 with
  | none => simpa only [NativePassiveDeltas.send,hit] using refl addr s.storage
  | some pair =>
    obtain ⟨z,flags⟩ := pair
    let running : Delivery T n := {s with physical:=({s.physical.1 with spent:=flags},s.physical.2)}
    simpa only [NativePassiveDeltas.send,hit] using
      fold addr (fun x : Delivery T n => x.storage) (fun x part => NativePassiveDeltas.row addr z front part x)
        (fun x part => row addr z front part x) batch.rows running

theorem delivered {ports : ClosedPhysicalRoot.Ports A T} {rows : GraphRows G pt}
    (dispatch : IndexedNativeCalendar.Dispatch ports rows a r) (handle : A) (f : Fire)
    (snap : Body T) (front : Fire→Cut ℝ) (s : Storage n ℝ≥0) :
    Bounds addr s (NativePassiveDeltas.deliver addr dispatch handle f snap front s).storage := by
  let selected := IndexedNativeCalendar.pick dispatch.table (dispatch.physical handle) (dispatch.ready handle)
  let initial : Delivery T n := ⟨(snap,[]),s,[]⟩
  exact fold addr (fun x : Delivery T n => x.storage)
    (fun x (batch : Batch G pt × Nat) => NativePassiveDeltas.send addr f snap front x batch.1)
    (fun x batch => send addr f snap front x batch.1) selected initial

theorem transact {ports : ClosedPhysicalRoot.Ports A T} {rows : GraphRows G pt}
    (owner : Fin n→Option (Fin b)) (home : Fin n→Nat)
    (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)
    (q : NativeSoftBodyReadyHeap.Heap order) (body : Option (Fin b)) (cuts : A→Cut ℝ)
    (handle : A) (key : ℝ) (book : ClosedPhysicalRoot.Book A T) (s : NativeSoftBodyFrontierTransaction.Carry n b) :
    Bounds addr s.storage
      (NativeSoftBodyFrontierTransaction.transact addr owner home dispatch order q body cuts handle key book s).carry.storage := by
  let f := ClosedPhysicalRoot.event ports handle key book.next
  let admits := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)
  let ready := NativeSoftBodySurvivorReplay.ready addr order admits s.storage
  let poll := NativeSoftBodySplitProbe.check s.waiting ports.root body ready (order.entries.size.log2+1)
  let xs := NativeSoftBodyFrontierTransaction.changed addr s poll.active body
  let store := (NativeSoftBodyHeapClosure.close addr order admits q rows.internal s.storage xs).store
  let snap := {book.physical with bank:=store.view addr}
  exact trans addr (closed addr order admits q rows.internal s.storage xs)
    (delivered addr dispatch handle f snap (fun y => cuts (ports.destination y)) store)

end UndirectedSSSP.NativeSoftBodyExpiryWrites
