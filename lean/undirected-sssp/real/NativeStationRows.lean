import NativeCopiedBoundary

/-! A hard station or either physical H donor can continue through every
numbered original incidence. On a same-body edge the H reads its raw
terminal clone, while an exterior edge writes the H direct bank. Both
produce a separately registered scalar to the actual next clock. -/

noncomputable section
namespace UndirectedSSSP.NativeStationRows

open scoped NNReal
open NativeRoles (Role Address Source Target Edges Table Operation attach)
open NativeCopiedRows (Copy Placement Registered)
open PhysicalBusiness (Order Body)
open OriginalOutput (Incident)
open NativeCopiedReceipts (Callback)

variable {n m b c : Nat}

inductive Flavor where
  | hard | directH | terminalH
  deriving DecidableEq

namespace Flavor

def clock : Flavor → Role | .hard => .hard | _ => .late
def ticket : Flavor → Role | .hard => .hard | .directH => .late | .terminalH => .lateClone
def lane : Flavor → Order | .terminalH => .receipt | _ => .direct

def source (f : Flavor) (u : Fin n) : Source n := match f with
  | .hard => ⟨.hard,.direct ⟨u,.hard⟩⟩
  | .directH => ⟨.late,.direct ⟨u,.late⟩⟩
  | .terminalH => ⟨.lateClone,.terminal ⟨u,.late⟩⟩

def valid (f : Flavor) (data : Table n b) (u : Fin n) : Prop := (data.get u).hard = decide (f = .hard)

abbrev handle (f : Flavor) (u : Fin n) (a : Fin c) : Copy n c := ⟨⟨u,f.clock⟩,a⟩
abbrev cell (f : Flavor) (u : Fin n) (a : Fin c) : Copy n c := ⟨⟨u,f.ticket⟩,a⟩

def read (f : Flavor) (body : Body (Copy n c)) (u : Fin n) (a : Fin c) := match f with
  | .terminalH => body.bank.done (f.cell u a)
  | _ => body.direct (f.cell u a)

theorem real (f : Flavor) : f.clock.real = true := by cases f <;> rfl

theorem listed (f : Flavor) (data : Table n b) {u : Fin n} (ok : f.valid data u) :
    (⟨u,f.ticket⟩ : Address n) ∈ NativeRoles.tickets data := by
  apply (NativeRoles.ticket_iff ..).mpr
  cases f <;> simp [ticket,valid] at ok ⊢ <;> simp [ok,NativeRoles.available]

theorem eligible (f : Flavor) (data : Table n b) (factor : ℝ≥0) {u v : Fin n} (w : ℝ≥0) (ok : f.valid data u) :
    f.source u ∈ NativeRoles.externalSources data factor u v w := by
  cases f with
  | hard => exact NativeRoles.exterior_hard_source data factor ok
  | directH => exact NativeRoles.exterior_late_direct_source data factor ok
  | terminalH => exact NativeRoles.exterior_late_terminal_source data factor ok

abbrev command {edges : Edges n m} (f : Flavor) (i : Fin m) {u v : Fin n}
    (edge : Incident (OriginalRows.graph edges) i u (edges.get i).weight v) (target : Target) :=
  attach edges i u v edge (f.source u) target

theorem callback {edges : Edges n m} (f : Flavor) (i : Fin m) {u v : Fin n}
    (edge : Incident (OriginalRows.graph edges) i u (edges.get i).weight v) (target : Target)
    (layout : Placement n c) (k : Nat) (a b : Fin c) (event : ProxyCalendar.Fire × Body (Copy n c)) (d : ℝ≥0)
    (live : layout.live (f.handle u a) = true) (address : event.1.address = (f.handle u a).index.val)
    (priced : f.read event.2 u a = some d) : Callback layout ⟨k,f.command i edge target,a,b,a⟩ event d := by
  cases f with
  | hard => exact .direct ⟨u,.hard⟩ rfl live address.symm priced
  | directH => exact .direct ⟨u,.late⟩ rfl live address.symm priced
  | terminalH => exact .terminal ⟨u,.late⟩ rfl live address.symm priced

end Flavor

/-- The next bank is determined by the two input endpoint cells. -/
def next (data : Table n b) (u v : Fin n) : Flavor := by
  classical
  exact if (data.get v).hard then .hard else if NativeRoles.Boundary data u v then .directH else .terminalH

theorem next_valid (data : Table n b) (u v : Fin n) : (next data u v).valid data v := by
  classical
  cases h : (data.get v).hard <;> by_cases out : NativeRoles.Boundary data u v <;> simp [next,h,out,Flavor.valid]

/-- Each continuation consists of the actual raw write and the actual
separate scalar row, using the same oriented original edge ID. -/
theorem generated {edges : Edges n m} (data : Table n b) (factor : ℝ≥0) (f : Flavor) {u v : Fin n}
    (ok : f.valid data u) (i : Fin m) (edge : Incident (OriginalRows.graph edges) i u (edges.get i).weight v) :
    let dest := next data u v
    f.command i edge ⟨dest.ticket,.write dest.lane⟩ ∈ NativeRoles.operations edges data factor ∧
    f.command i edge ⟨dest.clock,.scalar dest.real⟩ ∈ NativeRoles.operations edges data factor := by
  classical
  intro dest
  have available := f.eligible data factor (v := v) (edges.get i).weight ok
  cases head : (data.get v).hard with
  | true =>
    have result := NativeRoles.exterior_hard_target data factor i edge head available
    have choice : dest = .hard := by simp [dest,next,head]
    rw [choice]
    exact result
  | false =>
    by_cases out : NativeRoles.Boundary data u v
    · have result := NativeRoles.exterior_late_target data factor i edge out head available
      have choice : dest = .directH := by simp [dest,next,head,out]
      rw [choice]
      exact ⟨result.1,result.2.1⟩
    · have isInside := Bool.eq_true_of_not_eq_false out
      have generated (t : Target) (forRaw : t = ⟨.lateClone,.write .receipt⟩ ∨ t = ⟨.late,.scalar rfl⟩) :
          f.command i edge t ∈ NativeRoles.operations edges data factor := by
        apply NativeRoles.directed_mem_operations data factor i edge
        unfold NativeRoles.directed
        simp only [isInside,ite_true,List.mem_append]
        cases f with
        | hard => exact (out (NativeRoles.boundary_of_hard_left data ok)).elim
        | directH =>
          rcases forRaw with rfl | rfl
          · apply Or.inl; apply List.mem_flatMap.mpr
            exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),List.mem_map.mpr
              ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩⟩
          · apply Or.inr; apply List.mem_flatMap.mpr
            exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,List.mem_map.mpr
              ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩⟩
        | terminalH =>
          rcases forRaw with rfl | rfl
          · apply Or.inl; apply List.mem_flatMap.mpr
            exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),List.mem_map.mpr
              ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩⟩
          · apply Or.inr; apply List.mem_flatMap.mpr
            exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),List.mem_map.mpr
              ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩⟩
      have choice : dest = .terminalH := by simp [dest,next,head,out]
      rw [choice]
      exact ⟨generated _ (.inl rfl),generated _ (.inr rfl)⟩

end UndirectedSSSP.NativeStationRows
