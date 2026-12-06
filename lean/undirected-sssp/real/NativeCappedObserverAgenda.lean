import NativeCappedRootAgenda

/-! Ordered root activation with a retained arbitrary auxiliary state.
The callback implementation can carry the sparse soft-body owners
across roots and continue to use the same addressed activation table. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeCappedObserverAgenda
open scoped NNReal
open ClosedPhysicalRoot (Book)
open NativePatchedForest (Clocked Segment)
open IndexedRootForest (Valid)
open IndexedPassiveRetirement (Addressing Storage)
open NativeArchiveIndex (Tables)
variable {A T P J E : Type} [DecidableEq T]
open NativeCappedRootAgenda (Spec Result)
variable (spec : Spec A T P J E r) (seeds : List Nat)
variable {Carry : Type} (agrees : Carry → Book A T → Prop)
variable (addresses : Vector Nat d)

structure Entered (pr : P) (book : Book A T) where
  entry : E
  store : Carry
  job_eq : spec.declared entry=spec.job pr
  before_eq : spec.before entry=book
  prefix_ : Segment addresses book (spec.after_ entry)
  bank : agrees store (spec.after_ entry)
  valid : spec.valid (spec.after_ entry)

abbrev Open (spec : Spec A T P J E r) (seeds : List Nat) (agrees : Carry → Book A T → Prop) (addresses : Vector Nat d) :=
  (pr : P) → (book : Book A T) → (index : Tables r d) → (store : Carry) →
    Valid addresses book index → agrees store book →
    GraphForest.rootEnabled seeds book (spec.root (spec.job pr)).val=true → spec.valid book →
    Entered spec agrees addresses pr book

abbrev Continue (prs : List P) :=
  (book : Book A T) → (index : Tables r d) → (store : Carry) → Valid addresses book index →
    agrees store book → Clocked book → spec.valid book → Result spec seeds (prs.map spec.job) book

variable (compare : DecidableLE ℝ) (openRoot : Open spec seeds agrees addresses)
def advance (flags : Vector Bool r) (flags_eq : flags=NativeArchiveIndex.seeds r seeds) (pr : P) (tail : List P)
    (later : Continue spec seeds agrees addresses tail) : Continue spec seeds agrees addresses (pr::tail) := by
  intro book index store ok bank clock good
  let i := spec.root (spec.job pr)
  have guard : NativeArchiveIndex.enabled flags index i=GraphForest.rootEnabled seeds book i.val := by
    rw [flags_eq]
    exact NativeArchiveIndex.enabled_exact _ _ ok.1 _
  exact if selected : NativeArchiveIndex.enabled flags index i then by
    let done_ := openRoot pr book index store ok bank (guard.symm.trans selected) good
    let delta := NativePatchedForestCost.update compare addresses book (spec.after_ done_.entry) index ok clock done_.prefix_
    let rest := later _ delta.index done_.store delta.correct done_.bank delta.clocked done_.valid
    have trace := NativeCappedRootAgenda.Trace.step done_.entry rest.trace
    rw [done_.job_eq,done_.before_eq] at trace
    refine ⟨rest.book,done_.entry::rest.opened,rest.checks+1,delta.serialChecks+rest.serialChecks,delta.writes+rest.writes,
      trace,congrArg (·+1) rest.tested,?_,?_,rest.final_valid⟩
    · have first := delta.checks_le;have remaining := rest.examined;simp only [List.length_cons];omega
    · have first := delta.archive_growth;have remaining := rest.growth;omega
  else by
    let rest := later book index store ok bank clock good
    exact ⟨rest.book,rest.opened,rest.checks+1,rest.serialChecks,rest.writes,
      .skip (spec.job pr) (Bool.eq_false_iff.mpr (fun yes => selected (guard.trans yes))) rest.trace,
      congrArg (·+1) rest.tested,rest.examined,rest.growth,rest.final_valid⟩

def run (prs : List P) : Continue spec seeds agrees addresses prs :=
  let flags := NativeArchiveIndex.seeds r seeds
  List.rec (motive:=fun xs => Continue spec seeds agrees addresses xs)
    (fun book _ _ _ _ _ good => ⟨book,[],0,0,0,NativeCappedRootAgenda.Trace.nil _,rfl,Nat.zero_le _,(Nat.zero_add _).symm,good⟩)
    (fun pr tail later => advance spec seeds agrees addresses compare openRoot flags rfl pr tail later) prs

end UndirectedSSSP.NativeCappedObserverAgenda
