import NativeOrdinaryServiceSound

/-! Every scalar proposal in an ordinary writer's actual dispatch comes from an attained original walk. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryScalarOffers
open scoped NNReal
open NativeClockGaps (Route)
open NativeOrdinaryService (Receipt Seed offer begin Session Ready)
open PhysicalBusiness (Body Feasible)
open OriginalOutput (Graph OriginalWalk)
open ProxyCalendar (Fire)
set_option quotPrecheck false
set_option maxHeartbeats 60000
set_option pp.maxSteps 1800
variable {V I W D : Type} {k m w : Nat} (G : Graph V ℝ≥0 I) (sites : Fin k→V)
  (rows : Vector (NativeSubatomBusinessRows.Wire (Fin k) m) w) (root : Fin k→Nat)
variable {ambient : Graph W ℝ≥0 D} {src : W} {point : Fin k→W}
variable (witness : ∀i,Route ambient (point (rows.get i).tail) (point (rows.get i).head) (rows.get i).weight)
local notation "bank" => NativeOrdinaryWriters.writers G sites rows root
local notation "batch" => NativeOrdinaryWriters.batch G sites rows root
local notation "good" => Feasible ambient src point


variable (active : Nat) (fallback : Fin k) (dist : W→ℝ≥0)
variable (metric : ∀x,OriginalOutput.IsDistance ambient src x (dist x))
local notation "port" => NativeOrdinaryWriters.ports root active fallback
local notation "cost" => fun (a : Fin k) => (dist (point a):ℝ)
def Paid (xs : List ScalarExecution.Proposal) := ∀z∈xs,cost ((port).destination z.target)≤z.scalar

include witness metric in
theorem send (f : Fire) (snap : Body (Fin k)) (front : Fire→NativeCuts.Cut ℝ)
    (acc : BusinessIndex.Accumulator (Fin k)) (safe : good snap.direct)
    (old : Paid (point:=point) root active fallback dist acc.2) (i : Fin w) :
    Paid (point:=point) root active fallback dist (PhysicalBusiness.send f snap front acc (batch i)).2 := by
  let wire := rows.get i
  by_cases hit : f.address=wire.tail.val
  · cases seen : snap.direct wire.tail with
    | none =>
      simpa [PhysicalBusiness.send,PhysicalBusiness.source,NativeOrdinaryWriters.batch,wire,hit,seen] using old
    | some z =>
      have landed := (safe _ z seen).append (witness i).walk
      have paid : cost wire.head≤(z:ℝ)+(wire.weight:ℝ) := by exact_mod_cast (metric _).2 _ landed
      intro proposal known
      change proposal∈(PhysicalBusiness.send f snap front acc (batch i)).2 at known
      simp only [PhysicalBusiness.send,PhysicalBusiness.source,NativeOrdinaryWriters.batch,wire,hit,
        ite_true,seen,Option.map_some,List.foldl_cons,List.foldl_nil,PhysicalBusiness.row,PhysicalBusiness.Phase.offset,
        add_zero,List.mem_cons] at known
      rcases known with rfl|prior
      · change cost ((port).destination (NativeOrdinaryWriters.event root wire.head))≤(z:ℝ)+(wire.weight:ℝ)
        rw [NativeOrdinaryWriters.destination]
        exact paid
      · exact old _ prior
  · simpa [PhysicalBusiness.send,PhysicalBusiness.source,NativeOrdinaryWriters.batch,wire,hit] using old

include witness metric in
theorem delivered (f : Fire) (snap : Body (Fin k)) (front : Fire→NativeCuts.Cut ℝ) (safe : good snap.direct) :
    Paid (point:=point) root active fallback dist ((bank).deliver f front snap).2 := by
  have all (xs : List (Fin w)) (acc : BusinessIndex.Accumulator (Fin k))
      (old : Paid (point:=point) root active fallback dist acc.2) :
      Paid (point:=point) root active fallback dist ((xs.map batch).foldl (PhysicalBusiness.send f snap front) acc).2 := by
    induction xs generalizing acc with
    | nil => exact old
    | cons i xs ih => exact ih _ (send G sites rows root witness active fallback dist metric f snap front acc safe old i)
  exact all (List.finRange w) (snap,[]) (fun _ absent => by cases absent)

include witness metric in
theorem written (cuts : Fin k→NativeCuts.Cut ℝ) (a : Fin k) (key : ℝ)
    (b : ClosedPhysicalRoot.Book (Fin k) (Fin k)) (safe : good b.physical.direct) :
    ∀o∈(ClosedPhysicalRoot.work port bank cuts a key b).2,cost o.destination≤o.candidate := by
  let f := ClosedPhysicalRoot.event port a key b.next
  let front := fun y => cuts ((port).destination y)
  have priced := delivered G sites rows root witness active fallback dist metric f b.physical front safe
  intro o in_
  obtain ⟨proposal,local_,rfl⟩ := List.mem_map.mp in_
  exact priced proposal (List.mem_filter.mp local_).1

end UndirectedSSSP.NativeOrdinaryScalarOffers
