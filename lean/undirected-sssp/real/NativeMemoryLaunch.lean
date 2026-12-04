import NativeMemoryRegistration

/-! Preserve the launch bank of every emitted ready or terminal item.
The direct and passive cases use the selected donor's lane. -/
noncomputable section
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeMemoryLaunch
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest capacity)
open NativeMemoryRegistration (oldRow prior raw micro)
open NativeMemoryCopies (tracks read row)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "ops" => NativeRoles.operations (HardeningPipeline.edges q.numerical) T p.guard

def lane {N : Nat} (how : NativeRoles.Dispatch N) (donor other : Fin 2) : Fin 2 :=
  match how with
  | .direct _ | .passive => donor
  | .ready | .terminal _ => other

theorem installed (δ ε : ℝ) (start : Fin (capacity q D)) (r : oldRow q D)
    (issued : r∈NativeCopiedRows.register ops (prior q p D δ start).placement (prior q p D δ start).permits)
    (v : NativeBodyMemory.Variant r.op) (gen : v∈NativeBodyMemory.operationVariants G M r.op) (launch : Fin 2) :
    ∃ i j : Fin 2, let z := row r i j (lane r.op.dispatch i launch)
      z∈NativeCopiedRows.register ops (raw q p D δ ε start).placement (raw q p D δ ε start).permits ∧
      (tracks r.op.tail.role=true → read M z.tail=some v.band.tail) ∧
      (tracks r.op.head.role=true → read M z.head=some v.band.head) ∧
      (tracks r.op.tail.role=false → i=0) ∧ (tracks r.op.head.role=false → j=0) := by
  let older := prior q p D δ start
  let F := NativeMemoryJobs.firstFibers q p D δ
  let scope := NativeMemoryJobs.scope q p D δ ε
  obtain ⟨i,j,h,ta,he,fa,fz⟩ := NativeMemoryCopies.compiled G F older.placement scope δ p.guard r issued
    (NativeMemoryRegistration.soft q p) v gen launch
  refine ⟨i,j,?_,ta,he,fa,fz⟩
  have eq : (raw q p D δ ε start).permits=NativeOldRegistration.permits (NativeMemoryCopies.fibers F) δ p.guard T :=
    funext (NativeMemoryJobs.registered_price q p D δ ε (micro q) (NativeMemoryRegistration.micro_positive q) start)
  rw [eq]
  cases which : r.op.dispatch <;> simp only [which,lane] at h ⊢ <;> exact h

end UndirectedSSSP.NativeMemoryLaunch
