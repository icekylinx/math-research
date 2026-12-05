import NativeOrdinaryFundedCells

/-! In the actual output of the due ticket, the funded atom is open
provided the strictly cheaper vertices already have timely archive
samples. This is the descent step for the original distance induction. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryFundedOpenings
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeBranchDispatch (distance atom)
open NativeCappedFinalRoster (Piece raw)
open NativeCappedSpatial (read projected)
open NativeColdIntervals (Includes)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1000000

private theorem unfinished {A M : Type} {k : Nat} {owns : Fin (k+1)→A→Prop}
    {ok : NativeCappedSpatial.MemoOK A M k} {flags : Vector Bool (k+1)} {fin : A→Bool}
    {parts : List (Piece M k)} (form : ∀v,NativeCappedCheckpoint.Form owns ok v (read parts v) (flags.get v) fin)
    (i : Fin (k+1)) (clear : flags.get i=false) : ∃(l h : Fin (k+1)) (order : l.val≤h.val),
      Piece.cold l h order∈parts ∧ l.val≤i.val ∧ i.val≤h.val := by
  have listed : none∈read parts i := by
    have law := form i
    cases what : read parts i with
    | nil => rw [what] at law;exact False.elim (Bool.noConfusion (law.1.symm.trans clear))
    | cons x xs =>
      rw [what] at law
      cases xs with
      | nil => cases x with
        | none => exact List.mem_cons_self
        | some m => exact False.elim (Bool.noConfusion (law.1.symm.trans clear))
      | cons y ys => cases x <;> exact False.elim law
  obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp listed
  cases p with
  | cold l h order =>
    have yes : l.val≤i.val ∧ i.val≤h.val := by
      by_contra no
      simp [projected,no] at inside
    exact ⟨l,h,order,hp,yes⟩
  | hot j m => by_cases eq : i=j <;> simp [projected,eq] at inside

variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => entry P k
local notation "saved" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "band" => NativeOrdinaryPieceGeometry.bands P r saved
local notation "C" => Fin ((r).2.tail.length+1)
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "f" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "st" => NativeOrdinaryDistributedHistory.execute P
local notation "queue" => NativeOrdinaryTicketDispatch.stream P
local notation "rep" => fun (c : C) => (NativeBranchPieceChildren.anchors P r).get c
local notation "jOf" => fun (a : A) => a.val-(offsets P).get k

theorem visited (past tail : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::tail=queue)
    (i : C) (y : Fin n) (owned : atom P y=atom P (rep i)) (due : (f (jOf a)).slice.Contains (distance P y:ℝ))
    (paid : ((st past).shared.banks.read (r).1).store.machine.key y≤(distance P y:ℝ))
    (smaller : ∀(c : C) (v : Fin n),atom P v=atom P (rep c) → distance P v<distance P y →
      NativeOrdinaryPastOpenings.StartedBy P k c (distance P v:ℝ)) :
    let s := st past
    let out := (op).tick (jOf a) (s.caches.read k) s.shared
    out.1.opened.get i=true := by
  let s := st past
  let cache := s.caches.read k
  let j := jOf a
  let out := (op).tick j cache s.shared
  let x := NativeSplitRuns.handle (NativeBranchPieceBanks.indices P (r).1 y)
  obtain ⟨named,resident⟩ := NativeOrdinaryFundedCells.address P k i y owned
  change out.1.opened.get i=true
  cases eq : out.1.opened.get i with
  | true => rfl
  | false =>
    have shape := (NativeOrdinaryDistributedWaiting.current P r saved j cache s.shared
      (NativeOrdinaryDistributedCallBounds.once P past a k) (NativeOrdinaryDistributedWaiting.history P past k)
      (fun x => (NativeOrdinaryWorldEffects.reached P past _ x).1)).1
    obtain ⟨parts,stored,form⟩ := shape
    obtain ⟨l,t,ord,mem,lo,hi⟩ := unfinished form i eq
    let q := (band).span l t ord
    have present : NativeColdOrder.Item.cold q∈out.1.items := by
      rw [stored];exact List.mem_map.mpr ⟨_,mem,rfl⟩
    have inRow : Includes ((band).row i) x := by
      rw [←NativeOrdinaryPieceGeometry.indexed P r saved i]
      exact resident
    have within_ := (NativeCappedBands.members band l t i ord).mpr ⟨lo,hi⟩
    have inside : Includes q x := ⟨within_.1.trans inRow.1,inRow.2.trans within_.2⟩
    obtain ⟨ps,listed,blocked⟩ := NativeOrdinaryColdObstruction.blocked P k past tail a ticket y x named due paid
    change out.1.items=ps.map (raw band) at listed
    rw [listed] at present
    obtain ⟨part,member,physical⟩ := List.mem_map.mp present
    cases part with
    | hot i m => cases physical
    | cold low high order =>
      have coord : (band).span low high order=q := NativeColdOrder.Item.cold.inj physical
      obtain ⟨c,v,_,_,owner,lt,absent⟩ := blocked low high order member (by rwa [coord])
      exact False.elim (absent (smaller c v owner lt))

theorem opened (past tail : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::tail=queue)
    (i : C) (y : Fin n) (owned : atom P y=atom P (rep i)) (due : (f (jOf a)).slice.Contains (distance P y:ℝ))
    (paid : ((st past).shared.banks.read (r).1).store.machine.key y≤(distance P y:ℝ))
    (smaller : ∀(c : C) (v : Fin n),atom P v=atom P (rep c) → distance P v<distance P y →
      NativeOrdinaryColdObstruction.Attained P k c v) :
    let s := st past
    let out := (op).tick (jOf a) (s.caches.read k) s.shared
    out.1.opened.get i=true := by
  apply visited P k past tail a ticket i y owned due paid
  intro c v who less
  obtain ⟨book,e,logged,bound⟩ := smaller c v who less
  exact NativeOrdinaryPastOpenings.archive P k c book e logged (distance P v:ℝ) bound

end UndirectedSSSP.NativeOrdinaryFundedOpenings
