import NativeCappedMemoryProbeCost
import NativeMemoryBodyVolume

/-! Form soft-body passive rosters once with a direct-address scatter.
A body-local closure enumerates its own live tickets in the registered
tie order. The graph edges and emitter batches retain their original
IDs and records. A callback at a vertex with no soft body only runs
the registered emitters. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyBusiness
open scoped NNReal
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open NativePhysicalCalendar (Addressing)
open NativeColdOffers (Handles)
open NativeCuts (Cut)
open MarkTree (Site)
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {point : T→V}

structure Index (rows : GraphRows G point) (owner : T→Option (Fin b)) where
  bank : Vector (List T) b
  order : ∀body,bank.get body=rows.tickets.filter (fun x => decide (owner x=some body))

def build (rows : GraphRows G point) (owner : T→Option (Fin b)) : Index rows owner :=
  ⟨BusinessIndex.bucketed owner rows.tickets,BusinessIndex.bucketed_at owner rows.tickets⟩

variable {b : Nat} {owner : T→Option (Fin b)} {rows : GraphRows G point}
def read (idx : Index rows owner) (body : Option (Fin b)) : List T := body.elim [] idx.bank.get

def scope (rows : GraphRows G point) (idx : Index rows owner) (body : Option (Fin b)) : GraphRows G point :=
  {rows with tickets:=read idx body}

theorem tickets (rows : GraphRows G point) (idx : Index rows owner) (body : Fin b) (x : T) :
    x∈(scope rows idx (some body)).tickets ↔ x∈rows.tickets ∧ owner x=some body := by
  change x∈idx.bank.get body↔_
  rw [idx.order]
  simp

theorem volume (rows : GraphRows G point) (owner : T→Option (Fin b)) :
    ((List.finRange b).map (fun i => ((build rows owner).bank.get i).length)).sum≤rows.tickets.length :=
  NativeBucketVolume.bucket_mass owner rows.tickets

variable [DecidableEq A] [DecidableEq T] (slots : Handles A h) (loc : Addressing A T full)
variable (rows : GraphRows G point) (idx : Index rows owner) (atHandle : A→Option (Fin b))

def atSite (x : Site full) := scope rows idx ((loc.handle x).bind atHandle)
def visit : NativeCappedKernel.Visitor A T full h := fun x => NativeCappedKernel.callback slots loc (atSite loc rows idx atHandle x) x

theorem roster : NativeCappedVisitor.Law loc.handle (visit slots loc rows idx atHandle) :=
  ⟨fun x _ => (NativeCappedVisitor.physical slots loc (atSite loc rows idx atHandle x)).outside x,
   fun x _ => (NativeCappedVisitor.physical slots loc (atSite loc rows idx atHandle x)).retired x,
   fun x _ => (NativeCappedVisitor.physical slots loc (atSite loc rows idx atHandle x)).forced x⟩

omit [DecidableEq A] [DecidableEq T] in
theorem register (p : ClosedPhysicalRoot.Ports A T) (reg : NativePrices.Registered p rows) (x : Site full) :
    NativePrices.Registered p (atSite loc rows idx atHandle x) := reg

theorem business (opening : ℝ) (reg : NativePrices.Registered loc.ports rows)
    (injective : Function.Injective (fun a => (loc.ports.template a).address))
    (inverse : ∀x a,loc.handle x=some a→loc.address a=x) :
    NativeCappedFrontierDispatch.Business slots loc.handle loc.address (visit slots loc rows idx atHandle)
      (fun state => NativeCappedTimelyReceipt.History loc opening (NativeColdPhysical.physical state)) := by
  refine ⟨roster slots loc rows idx atHandle,?_,?_,inverse,NativeCappedTimelyReceipt.shrink _ _,?_⟩
  · intro x
    exact NativeCappedFenceExecution.physical slots loc (atSite loc rows idx atHandle x) x
  · intro a z x
    exact NativeCappedFrontierFloor.physical slots loc (atSite loc rows idx atHandle x) a z x
  · intro x _ p cuts s old floor_
    exact NativeCappedTimelyReceipt.leaf loc opening _ (register loc rows idx atHandle loc.ports reg x) injective slots x p cuts s old floor_

end UndirectedSSSP.NativeSoftBodyBusiness
