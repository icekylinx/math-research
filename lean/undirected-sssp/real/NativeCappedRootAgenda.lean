import NativeCappedPriorityJob

/-! The ordered root pass is independent of the chosen geometric program
compiler. It retains one activation index, one minimum quote index and
one physical word store across roots. The selected job receives those
live tables and returns its actual new store and serial-delimited writes. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeCappedRootAgenda
open scoped NNReal
open ClosedPhysicalRoot (Book)
open NativePatchedForest (Clocked Segment)
open IndexedRootForest (Valid)
open IndexedPassiveRetirement (Addressing Storage)
open NativeArchiveIndex (Tables)
variable {A T P J E : Type} [DecidableEq T]
structure Spec (A T P J E : Type) (r : Nat) where
  job : P → J
  root : J → Fin r
  declared : E → J
  before : E → Book A T
  after_ : E → Book A T
  valid : Book A T → Prop

variable (spec : Spec A T P J E r) (seeds : List Nat)
inductive Trace : List J → Book A T → List E → Book A T → Prop where
  | nil (b : Book A T) : Trace [] b [] b
  | skip {tail b log final_} (j : J) (cold : GraphForest.rootEnabled seeds b (spec.root j).val=false)
      (next : Trace tail b log final_) : Trace (j::tail) b log final_
  | step {tail log final_} (e : E) (next : Trace tail (spec.after_ e) log final_) :
      Trace (spec.declared e::tail) (spec.before e) (e::log) final_

structure Result (input : List J) (start : Book A T) where
  book : Book A T
  opened : List E
  checks : Nat
  serialChecks : Nat
  writes : Nat
  trace : Trace spec seeds input start opened book
  tested : checks=input.length
  examined : serialChecks≤writes+opened.length
  growth : book.offers.length=writes+start.offers.length
  final_valid : spec.valid book

variable (addresses : Vector Nat d) (addr : Addressing T n)

structure Entered (pr : P) (book : Book A T) where
  entry : E
  store : Storage n ℝ≥0
  job_eq : spec.declared entry=spec.job pr
  before_eq : spec.before entry=book
  prefix_ : Segment addresses book (spec.after_ entry)
  bank : store.view addr=(spec.after_ entry).physical.bank
  valid : spec.valid (spec.after_ entry)

abbrev Open (spec : Spec A T P J E r) (seeds : List Nat) (addresses : Vector Nat d) (addr : Addressing T n) :=
  (pr : P) → (book : Book A T) → (index : Tables r d) → (store : Storage n ℝ≥0) →
    Valid addresses book index → store.view addr=book.physical.bank →
    GraphForest.rootEnabled seeds book (spec.root (spec.job pr)).val=true → spec.valid book →
    Entered spec addresses addr pr book

abbrev Continue (prs : List P) :=
  (book : Book A T) → (index : Tables r d) → (store : Storage n ℝ≥0) → Valid addresses book index →
    store.view addr=book.physical.bank → Clocked book → spec.valid book → Result spec seeds (prs.map spec.job) book

variable (compare : DecidableLE ℝ) (openRoot : Open spec seeds addresses addr)
def advance (flags : Vector Bool r) (flags_eq : flags=NativeArchiveIndex.seeds r seeds) (pr : P) (tail : List P)
    (later : Continue spec seeds addresses addr tail) : Continue spec seeds addresses addr (pr::tail) := by
  intro book index store ok bank clock good
  let i := spec.root (spec.job pr)
  have guard : NativeArchiveIndex.enabled flags index i=GraphForest.rootEnabled seeds book i.val := by
    rw [flags_eq]
    exact NativeArchiveIndex.enabled_exact _ _ ok.1 _
  exact if selected : NativeArchiveIndex.enabled flags index i then by
    let done_ := openRoot pr book index store ok bank (guard.symm.trans selected) good
    let delta := NativePatchedForestCost.update compare addresses book (spec.after_ done_.entry) index ok clock done_.prefix_
    let rest := later _ delta.index done_.store delta.correct done_.bank delta.clocked done_.valid
    have trace := Trace.step done_.entry rest.trace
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

def run (prs : List P) : Continue spec seeds addresses addr prs :=
  let flags := NativeArchiveIndex.seeds r seeds
  List.rec (motive:=fun xs => Continue spec seeds addresses addr xs)
    (fun book _ _ _ _ _ good => ⟨book,[],0,0,0,.nil _,rfl,Nat.zero_le _,(Nat.zero_add _).symm,good⟩)
    (fun pr tail later => advance spec seeds addresses addr compare openRoot flags rfl pr tail later) prs

end UndirectedSSSP.NativeCappedRootAgenda
