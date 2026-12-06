import NativeSoftBodyRetainedRoots

/-! Observational refinement of the retained indexed transaction forest.
A job's originating state and the addressing table determine the actual
opened entry. The retained and reference agendas therefore produce the
same book and the same physical samples at every opened root. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeSoftBodyRefinement
open NativeCappedRootAgenda (Spec Trace)
open ClosedPhysicalRoot (Book)
variable {A T P J E : Type} {r : Nat}
variable {spec : Spec A T P J E r} {seeds : List Nat}
variable (hot : ∀e,GraphForest.rootEnabled seeds (spec.before e) (spec.root (spec.declared e)).val=true)
variable (unique : ∀x y,spec.declared x=spec.declared y→spec.before x=spec.before y→x=y)
include hot unique in
theorem deterministic {js ks : List J} {b c last finish : Book A T} {xs ys : List E}
    (one : Trace spec seeds js b xs last) (two : Trace spec seeds ks c ys finish) (jobs : js=ks) (init : b=c) :
    xs=ys ∧ last=finish := by
  induction one generalizing ks c ys finish with
  | nil => cases two with
    | nil => exact ⟨rfl,init⟩
    | skip | step => contradiction
  | skip j cold next ih => cases two with
    | nil => contradiction
    | skip k ice later =>
      exact ih later (List.cons.inj jobs).2 init
    | step e later =>
      have h := hot e
      rw [←(List.cons.inj jobs).1,←init,cold] at h
      contradiction
  | step e rest ih => cases two with
    | nil => contradiction
    | skip j cold next =>
      have h := hot e
      rw [(List.cons.inj jobs).1,init,cold] at h
      contradiction
    | step a next =>
      have eq := unique e a (List.cons.inj jobs).1 init
      subst a
      obtain ⟨tail,last⟩ := ih next (List.cons.inj jobs).2 rfl
      exact ⟨congrArg (e::·) tail,last⟩

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeSoftBodyEntries (Entry)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "S" => NativeSoftBodyIndexedRoots.spec q p D δ ε slot
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot

private theorem entries (x y : Entry q p D δ ε slot) (job : x.job=y.job) (prior : x.before=y.before) : x=y := by
  cases x with
  | mk j reg before state ran active sound hist =>
    cases y with
    | mk k listed book rest loop hot ok story =>
      dsimp only at job prior
      subst k;subst book
      cases ran;cases loop;rfl

theorem actual (compare : DecidableLE ℝ) :
    let retained := NativeSoftBodyRetainedRoots.run q p D δ ε slot compare
    let reference := NativeSoftBodyIndexedRoots.run q p D δ ε slot compare
    retained.opened=reference.opened ∧ retained.book=reference.book ∧
      NativeSoftBodyPending.volume retained.carry.inbox+retained.carry.drained≤retained.carry.arrivals := by
  intro retained reference
  have active (e : Entry q p D δ ε slot) : GraphForest.rootEnabled (L).seeds ((S).before e) ((S).root ((S).declared e)).val=true :=
    e.job.named.symm ▸ e.active
  have eq := deterministic active (entries q p D δ ε slot) retained.trace reference.trace rfl rfl
  exact ⟨eq.1,eq.2,retained.valid.base.2.2⟩

end UndirectedSSSP.NativeSoftBodyRefinement
