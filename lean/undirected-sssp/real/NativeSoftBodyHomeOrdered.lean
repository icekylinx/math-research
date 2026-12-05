import NativeSoftBodyRetainedAgenda

/-! An activation pass for a state whose seed cursor advances monotonically.
Pass the true order of the original jobs into each opening. A skipped root
performs only the usual indexed enabled check. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 1700000
namespace UndirectedSSSP.NativeSoftBodyHomeOrdered
open ClosedPhysicalRoot (Book)
open NativePatchedForest (Clocked)
open NativeArchiveIndex (Tables)
open IndexedRootForest (Valid)
open NativeCappedRootAgenda (Spec)
open NativeCappedObserverAgenda (Entered)
open NativeSoftBodyRetainedAgenda (Outcome)
variable {A T P J E S : Type} [DecidableEq T] (spec : Spec A T P J E r) (seeds : List Nat)
variable (agrees : S→Book A T→Prop) (addresses : Vector Nat d) (last : S→Nat)

variable {C : Type} (log_ : S→List C) (receipt : E→C)

abbrev Open := (pr : P) → (book : Book A T) → (idx : Tables r d) → (s : S) →
  Valid addresses book idx → agrees s book → last s≤(spec.root (spec.job pr)).val →
  GraphForest.rootEnabled seeds book (spec.root (spec.job pr)).val=true → spec.valid book →
  {e : Entered spec agrees addresses pr book // last e.store=(spec.root (spec.job pr)).val ∧
    log_ e.store=receipt e.entry::log_ s}

def Ordered (xs : List P) := xs.Pairwise (fun a b => (spec.root (spec.job a)).val<(spec.root (spec.job b)).val)
def Ahead (xs : List P) (s : S) := ∀p∈xs,last s≤(spec.root (spec.job p)).val

variable (compare : DecidableLE ℝ) (serve : Open spec seeds agrees addresses last log_ receipt)
variable (flags : Vector Bool r) (computed : flags=NativeArchiveIndex.seeds r seeds)
abbrev Runner (xs : List P) := Ordered spec xs →
    (book : Book A T) → (idx : Tables r d) → (s : S) → Valid addresses book idx → agrees s book →
    Clocked book → spec.valid book → Ahead spec last xs s →
      {out : Outcome spec seeds agrees (xs.map spec.job) book // log_ out.carry=(out.opened.map receipt).reverse++log_ s}

private def step (pr : P) (xs : List P) (later : Runner spec seeds agrees addresses last log_ receipt xs) :
    Runner spec seeds agrees addresses last log_ receipt (pr::xs) := by
    intro ordered book idx s ok valid clock good ahead
    let i := spec.root (spec.job pr)
    have read : NativeArchiveIndex.enabled flags idx i=GraphForest.rootEnabled seeds book i.val := by
      rw [computed];exact NativeArchiveIndex.enabled_exact _ _ ok.1 _
    have sorted := List.pairwise_cons.mp ordered
    exact if enabled : NativeArchiveIndex.enabled flags idx i then by
      let got := serve pr book idx s ok valid (ahead pr (by simp)) (read.symm.trans enabled) good
      let e := got.val
      let delta := NativePatchedForestCost.update compare addresses book (spec.after_ e.entry) idx ok clock e.prefix_
      have ready : Ahead spec last xs e.store := by
        intro p seen
        rw [show last e.store=i.val from got.property.1]
        exact (sorted.1 p seen).le
      let record := later sorted.2 _ delta.index e.store delta.correct e.bank delta.clocked e.valid ready
      let tail := record.val
      have traced := NativeCappedRootAgenda.Trace.step e.entry tail.trace
      rw [e.job_eq,e.before_eq] at traced
      refine ⟨⟨⟨tail.book,e.entry::tail.opened,tail.checks+1,delta.serialChecks+tail.serialChecks,delta.writes+tail.writes,
        traced,congrArg (·+1) tail.tested,?_,?_,tail.final_valid⟩,tail.carry,tail.valid⟩,?_⟩
      · have h := delta.checks_le;have h' := tail.examined;simp only [List.length_cons];omega
      · have h := delta.archive_growth;have h' := tail.growth;omega
      · change log_ tail.carry=((e.entry::tail.opened).map receipt).reverse++log_ s
        rw [show log_ tail.carry=(tail.opened.map receipt).reverse++log_ e.store from record.property,got.property.2]
        simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,e]
    else by
      let record := later sorted.2 book idx s ok valid clock good (fun p seen => ahead p (List.mem_cons_of_mem pr seen))
      let tail := record.val
      exact ⟨⟨⟨tail.book,tail.opened,tail.checks+1,tail.serialChecks,tail.writes,
        .skip (spec.job pr) (Bool.eq_false_iff.mpr (fun yes => enabled (read.trans yes))) tail.trace,
        congrArg (·+1) tail.tested,tail.examined,tail.growth,tail.final_valid⟩,tail.carry,tail.valid⟩,record.property⟩


def loop (xs : List P) : Runner spec seeds agrees addresses last log_ receipt xs :=
  List.rec (motive:=fun ys => Runner spec seeds agrees addresses last log_ receipt ys)
    (fun _ book _ s _ valid _ good _ => ⟨⟨⟨book,[],0,0,0,.nil _,rfl,Nat.zero_le _,(Nat.zero_add _).symm,good⟩,s,valid⟩,rfl⟩)
    (fun pr ys later => step spec seeds agrees addresses last log_ receipt compare serve flags computed pr ys later) xs

def run (xs : List P) (order : Ordered spec xs) := loop spec seeds agrees addresses last log_ receipt compare serve
  (NativeArchiveIndex.seeds r seeds) rfl xs order

end UndirectedSSSP.NativeSoftBodyHomeOrdered
