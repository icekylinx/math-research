import NativeSoftBodyBusiness
import NativeMemoryBodyVolume

/-! Attach the passive body index to the final registered memory
copies. The actual original-edge adjacency can only relax another
ticket of the same soft body. Each physical observer selects its
body by its native host site. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeSoftBodyMemory
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeRoles (Table)
open NativeCopiedRows (Copy Placement)
open NativeMemoryJobs (Handle capacity)
open NativeSoftBodyBusiness (build scope)
open NativeClockPhysical (Path)
open NativeCappedKernel (Visitor)
open OriginalOutput (Graph)
variable {N b c : Nat}

def owner (data : Table N b) (a : Copy N c) := (data.get a.site).body

theorem roster_size (data : Table N b) (placement : Placement N c) (body : Fin b) :
    ((NativeCopiedRows.roster data placement).filter fun a => decide (owner data a=some body)).length≤
      ((NativeBodyBoards.roster data).get body).length*c := by
  let copies := fun role : NativeRoles.Address N => (List.finRange c).map (Copy.mk role)
  let owned := fun a : Copy N c => decide (owner data a=some body)
  have all := NativeBucketVolume.filtered_expansion (NativeRoles.tickets data) copies (NativeBodyBoards.bodyTickets data body) owned c
    (fun _ _ => by simp [copies]) (fun _ _ y found => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp found;rfl)
  rw [NativeBodyBoards.roster_at]
  exact ((List.filter_sublist (p:=placement.live) (l:=(NativeRoles.tickets data).flatMap copies)).filter owned).length_le.trans all

variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : NativeMemoryJobs.Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => geometry q p
local notation "T" => NativeRoles.table (G)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

def bank := build (rows) (owner (T))

theorem member (body : Fin (G).bodyCount) (a : H) :
    a∈(bank q p D δ ε slot).bank.get body ↔ a∈(rows).tickets ∧ (G).owner.get a.site=some body := by
  rw [(bank q p D δ ε slot).order]
  simp only [List.mem_filter,decide_eq_true_eq,owner,NativeRoles.table_read]

theorem capacity_at (body : Fin (G).bodyCount) :
    ((bank q p D δ ε slot).bank.get body).length≤((NativeBodyBoards.roster (T)).get body).length*(2*capacity q D) := by
  rw [(bank q p D δ ε slot).order]
  exact roster_size (T) (L).placement body

theorem adjacent (a t : H) (weight : ℝ≥0) (row : (t,weight)∈(rows).internal a) :
    ∃body,(G).owner.get a.site=some body ∧ (G).owner.get t.site=some body := by
  obtain ⟨body,here,there⟩ := NativeCopiedRows.compiled_local (T) p.guard (L).placement (L).permits a t weight row
  exact ⟨body,by simpa only [NativeRoles.table_read] using here,by simpa only [NativeRoles.table_read] using there⟩

def visitor (j : J) (listed : j∈(L).jobs) :=
  NativeSoftBodyBusiness.visit (NativeColdMount.slots q p D δ ε slot j listed) j.original.location (rows) (bank q p D δ ε slot) (owner (T))

def begin (j : J) (listed : j∈(L).jobs) (before : ClosedPhysicalRoot.Book H H) :=
  let compiled := NativeMemoryPhysicalProgram.compile q p D δ ε slot j listed
  let job := NativeCappedMemoryForest.task q p D δ ε slot j listed compiled.geometry.reserve
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  NativeCappedKernel.begin slots compiled.code.leaders (visitor q p D δ ε slot j listed) compiled.code.program
    (job.opening before) (job.cap before) (NativeColdPhysical.mount slots (job.initial before))

end UndirectedSSSP.NativeSoftBodyMemory
