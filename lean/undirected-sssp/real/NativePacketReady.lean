import NativePhysicalPacketTable

/-! Every physically materialized packet is read successfully by the
actual recursive builder's count and child-ID checks. The proof follows
the same original binary view, including shared and silent wrappers. -/
noncomputable section
namespace UndirectedSSSP.NativePacketReady
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeColdGeometry (Tree View)
open NativeColdBuild (Packet)
open NativePhysicalPackets (emit packet)
open NativeClockBlueprint (size)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
set_option maxHeartbeats 2200000
variable (read : Nat→Option A) (fallback : A) (spare : Nat→ℝ≥0) (paths : ∀a b,Leg G pts a b)

def Ready (table : Array (Option (Packet G pts))) : {p : Option ℝ} → {t : Tree} → View A p t → Prop
  | _,_,.quiet _ => True
  | _,_,.real .. => True
  | _,_,.share _ _ _ l r => Ready table l ∧ Ready table r
  | _,_,.clock _ _ _ id _ l r => Ready table l ∧ Ready table r ∧
    match NativeColdFrontier.children l r with
    | [] => True
    | head::rest =>
      let part := packet read fallback spare paths head rest
      Packet.get table id part.ids=some part.paths

theorem complete (table : Array (Option (Packet G pts))) (v : View A p t)
    (stored : ∀row∈emit read fallback spare paths v [],table[row.1]?.join=some row.2) :
    Ready read fallback spare paths table v := by
  induction v with
  | quiet | real => trivial
  | share w id band l r il ir =>
    have rows : emit read fallback spare paths (.share w id band l r) []=
        emit read fallback spare paths l []++emit read fallback spare paths r [] := by
      exact NativePhysicalPackets.suffix read fallback spare paths l [] _
    refine ⟨il (fun row inside => stored row ?_),ir (fun row inside => stored row ?_)⟩
    · rw [rows];exact List.mem_append_left _ inside
    · rw [rows];exact List.mem_append_right _ inside
  | clock w pos radius id band l r il ir =>
    have children : ∀row∈emit read fallback spare paths l []++emit read fallback spare paths r [],
        table[row.1]?.join=some row.2 := by
      intro row inside
      apply stored row
      have combined : emit read fallback spare paths l (emit read fallback spare paths r [])=
          emit read fallback spare paths l []++emit read fallback spare paths r [] :=
        NativePhysicalPackets.suffix read fallback spare paths l [] (emit read fallback spare paths r [])
      rw [emit,combined]
      cases NativeColdFrontier.children l r with
      | nil => exact inside
      | cons head rest => exact List.mem_cons_of_mem _ inside
    refine ⟨il (fun row inside => children row (List.mem_append_left _ inside)),
      ir (fun row inside => children row (List.mem_append_right _ inside)),?_⟩
    cases choice : NativeColdFrontier.children l r with
    | nil => trivial
    | cons head rest =>
      let part := packet read fallback spare paths head rest
      have here : table[id]?.join=some part := by
        apply stored (id,part)
        rw [emit,choice]
        exact List.mem_cons_self
      exact Packet.found table id part.ids part.paths here

theorem materialized (v : View A p t) {reserve : Nat→ℝ} {id lo n : Nat}
    (valid : NativeColdRegistration.Valid read reserve id lo v) (room : id+size t≤n) :
    Ready read fallback spare paths (NativePhysicalPacketTable.build read fallback spare paths n v).toArray v := by
  apply complete
  intro row listed
  have lt : row.1<n := ((NativePhysicalPacketTable.bounded read fallback spare paths v valid).2 row listed).2.trans_le room
  let i : Fin n := ⟨row.1,lt⟩
  have atSlot := NativePhysicalPacketTable.stored read fallback spare paths v valid i row.2 listed
  have array : (NativePhysicalPacketTable.build read fallback spare paths n v).toArray[row.1]?=
      some ((NativePhysicalPacketTable.build read fallback spare paths n v).get i) := by
    exact Array.getElem?_eq_getElem (by simpa using lt)
  rw [array,Option.join_some,atSlot]

end UndirectedSSSP.NativePacketReady
