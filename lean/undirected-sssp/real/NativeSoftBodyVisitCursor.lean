import NativeSoftBodyOrder
import NativeWarmRegistration

/-! The future-depth cursor starts from the static list of real physical
handles. Its actual input is the chronological callback subsequence
registered on one soft body's compressed heavy path. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeSoftBodyVisitCursor
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeSoftBodyEntries (Entry)
open NativePhysicalCalendar (Sample)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "E" => Entry q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

def roster (slots : Handles A h) : List A := (List.finRange (2^h)).filterMap slots.names.get
private theorem unique (slots : Handles A h) (xs : List (Index h)) (nd : xs.Nodup) : (xs.filterMap slots.names.get).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons i rest ih =>
    have tail := ih (List.nodup_cons.mp nd).2
    cases here : slots.names.get i with
    | none => simpa [here] using tail
    | some a =>
      simp only [List.filterMap_cons,here,List.nodup_cons]
      refine ⟨?_,tail⟩
      intro inside
      obtain ⟨k,mem,marked⟩ := List.mem_filterMap.mp inside
      have equal := (slots.inverse _ _ here).symm.trans (slots.inverse _ _ marked)
      exact (List.nodup_cons.mp nd).1 (equal ▸ mem)

theorem permutation (e : E) :
    (roster (NativeColdMount.slots q p D δ ε slot e.job e.listed)).Perm (e.samples.map Sample.handle).reverse := by
  let slots := NativeColdMount.slots q p D δ ε slot e.job e.listed
  apply (List.perm_ext_iff_of_nodup (unique slots _ (List.nodup_finRange _)) (by rw [List.nodup_reverse];exact e.records.1.unique)).mpr
  intro a
  rw [List.mem_reverse]
  constructor
  · intro present
    obtain ⟨i,_,named⟩ := List.mem_filterMap.mp present
    obtain ⟨x,at_,_⟩ := NativeCappedStart.placed q p D δ ε slot e.job e.listed i a named
    exact e.records.2 a ⟨x,at_⟩
  · intro recorded
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp recorded
    have located := (e.records.1.logged x mem).assigned
    exact List.mem_filterMap.mpr ⟨NativeColdLeaves.address _ x.reading.address,List.mem_finRange _,
      (NativeColdLeaves.named _ _ x.reading.address).trans located⟩

def history (e : E) (depth : H→Option Nat) := (e.samples.map Sample.handle).reverse.filterMap depth

theorem replay (e : E) (width : Nat) (depth : H→Option Nat) (bound : ∀a d,depth a=some d→d≤width) :
    let registered := (roster (NativeColdMount.slots q p D δ ε slot e.job e.listed)).filterMap depth
    let actual := history q p D δ ε slot e depth
    let out := WarmCursor.replay (WarmCursor.prepare width registered) actual
    out.sweep=WarmDepths.run actual ∧ out.probes≤actual.length+width := by
  intro registered actual out
  apply WarmCursor.registered_replay
  · intro d mem;obtain ⟨a,_,eq⟩ := List.mem_filterMap.mp mem;exact bound a d eq
  · exact (permutation q p D δ ε slot e).filterMap depth

end UndirectedSSSP.NativeSoftBodyVisitCursor
