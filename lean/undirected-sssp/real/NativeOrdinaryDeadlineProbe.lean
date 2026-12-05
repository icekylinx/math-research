import NativeOrdinaryExteriorFences
import NativeOrdinaryFinalProbe

/-! The actual exterior split lookup in a cold range with a due deposit either chooses a pivot no dearer than the deposit or exhibits a named, strictly earlier blocking key. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDeadlineProbe
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeColdIntervals (Range Includes Within)
open NativeColdOffers (Synced)
open NativeSplitInvariant (Correct)
open NativeSplitBlocks (Index)
open NativeSplitScopes (Span)
open NativeOrdinaryWorldBanks (Physical)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 850000
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => entry P k
local notation "ok" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P r ok
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "C" => Fin (r.2.tail.length+1)
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r ok
local notation "slots" => (plan).slots
local notation "dir" => (plan).child

theorem winner (j : Nat) (range : Range H) (flags : Vector Bool (r.2.tail.length+1)) (s : Physical P r.1)
    (cuts : Index H→Prop) (sync : Synced slots s.store) (correct : Correct 3 H s.store.bank cuts)
    (idle : Span cuts range.first range.last) (leaf : Index H) (u : Fin n)
    (inRange : Includes range leaf) (address : (slots).names.get leaf=some u)
    (limit : ℝ) (due : (frame j).slice.Contains limit) (envelope : s.store.machine.key u≤limit)
    (free : ∀v,s.store.machine.finished v=false)
    (layout : ∀x v,Includes range x → (slots).names.get x=some v →
      ∃i : C,NativeColdPivot.child dir x=some i ∧ flags.get i=false ∧ Within range ((dir).bounds.get i)) :
    (∃p,(NativeColdForce.step slots #[] (plan).gaps dir (frame j) range flags s).pivot=some p ∧ p.key≤limit) ∨
      ∃v x,Includes range x ∧ (slots).names.get x=some v ∧ s.store.machine.key v<(j:ℝ)*(plan).width := by
  classical
  let got := (NativeSplitBank.query 3 H s.store.bank range.first range.last).state
  obtain ⟨inside,value,minimum⟩ := NativeColdOffers.least sync correct range.first range.last idle
  have cheaper := minimum leaf inRange
  change got.2≤NativeColdOffers.raw s.store.machine.key ((slots).names.get leaf) at cheaper
  rw [address] at cheaper
  change got.2≤(s.store.machine.key u:NativeSplitRegisters.Price) at cheaper
  change NativeColdOffers.raw s.store.machine.key ((slots).names.get got.1)=got.2 at value
  change Includes range got.1 at inside
  cases named : (slots).names.get got.1 with
  | none =>
    rw [named] at value
    change (⊤:NativeSplitRegisters.Price)=got.2 at value
    rw [←value] at cheaper
    exact False.elim ((not_le_of_gt (WithTop.coe_lt_top _)) cheaper)
  | some v =>
    rw [named] at value
    change (s.store.machine.key v:NativeSplitRegisters.Price)=got.2 at value
    have price : s.store.machine.key v≤limit := (WithTop.coe_le_coe.mp (value.le.trans cheaper)).trans envelope
    by_cases stale : s.store.machine.key v<(j:ℝ)*(plan).width
    · exact .inr ⟨v,got.1,inside,named,stale⟩
    · have limits := (NativeBranchPieceScan.contains plan _ _).mp due
      have ready : (frame j).slice.Contains (s.store.machine.key v) :=
        (NativeBranchPieceScan.contains plan _ _).mpr ⟨le_of_not_gt stale,price.trans_lt limits.2.1,price.trans limits.2.2⟩
      obtain ⟨i,cached,unopened,fits⟩ := layout got.1 v inside named
      let p : NativeColdPivot.Pivot (Fin n) H r.2.tail.length := ⟨i,got.1,v,s.store.machine.key v⟩
      have chosen : NativeColdPivot.pick slots dir (frame j) range flags s got=some p := by
        unfold NativeColdPivot.pick
        have real : (got.2 : Option ℝ)=some (s.store.machine.key v) := value.symm
        simp [real,named,free,NativeColdPivot.eligible,ready,cached,unopened,NativeColdPivot.inside,p]
        exact ⟨fits.1,fits.2⟩
      have normal : (NativeColdPivot.step slots (plan).gaps dir (frame j) range flags s).pivot=some p :=
        (NativeColdOrder.selected ..).trans chosen
      exact .inl ⟨p,by rw [NativeColdForce.chosen,normal];rfl,price⟩

end UndirectedSSSP.NativeOrdinaryDeadlineProbe
