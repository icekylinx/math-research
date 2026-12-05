import NativeSoftBodyRetainedAgenda

/-! Identify the final archive with the last root that was actually
enabled, even when disabled roots follow it. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyRetainedLast
open scoped NNReal
open NativeCappedObserverAgenda (Open)
open NativeCappedRootAgenda (Spec)
open NativePatchedForest (Clocked)
open IndexedRootForest (Valid)
open ClosedPhysicalRoot (Book)
open NativeArchiveIndex (Tables)
variable {A T P J E C : Type} [DecidableEq T]
variable (spec : Spec A T P J E r) (seeds : List Nat) (agrees : C → Book A T → Prop) (addresses : Vector Nat d)
variable (compare : DecidableLE ℝ) (openRoot : Open spec seeds agrees addresses) (result : E → C → Prop)
variable (atRoot : ∀pr book idx carry ok ready enabled good,
  let out := openRoot pr book idx carry ok ready enabled good
  result out.entry out.store)

omit [DecidableEq T] in
include atRoot in
theorem last (jobs : List P) (book : Book A T) (idx : Tables r d) (carry : C)
    (ok : Valid addresses book idx) (ready : agrees carry book) (clock : Clocked book) (good : spec.valid book) :
    let out := NativeSoftBodyRetainedAgenda.run spec seeds agrees addresses compare openRoot jobs book idx carry ok ready clock good
    (out.opened=[] ∧ out.carry=carry) ∨ ∃e,out.opened.getLast?=some e ∧ result e out.carry := by
  induction jobs generalizing book idx carry with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons pr tail ih =>
    unfold NativeSoftBodyRetainedAgenda.run
    dsimp only [List.rec,NativeSoftBodyRetainedAgenda.advance]
    split
    · rename_i enabled
      let flags := NativeArchiveIndex.seeds r seeds
      let i := spec.root (spec.job pr)
      have selected : GraphForest.rootEnabled seeds book i.val=true :=
        (NativeArchiveIndex.enabled_exact seeds book ok.1 i).symm.trans enabled
      let one := openRoot pr book idx carry ok ready selected good
      let delta := NativePatchedForestCost.update compare addresses book (spec.after_ one.entry) idx ok clock one.prefix_
      let rest := NativeSoftBodyRetainedAgenda.run spec seeds agrees addresses compare openRoot tail (spec.after_ one.entry)
        delta.index one.store delta.correct one.bank delta.clocked one.valid
      rcases ih _ _ _ delta.correct one.bank delta.clocked one.valid with ⟨nil,same⟩|⟨e,end_,known⟩
      · right
        refine ⟨one.entry,?_,?_⟩
        change (one.entry::rest.opened).getLast?=some one.entry
        change rest.opened=[] at nil
        rw [nil];rfl
        change result one.entry rest.carry
        change rest.carry=one.store at same
        rw [same];exact atRoot pr book idx carry ok ready selected good
      · right
        refine ⟨e,?_,known⟩
        change (one.entry::rest.opened).getLast?=some e
        change rest.opened.getLast?=some e at end_
        cases xs : rest.opened with
        | nil => rw [xs] at end_;contradiction
        | cons x xs => simpa only [xs,List.getLast?_cons_cons] using end_
    · exact ih _ _ _ ok ready clock good

end UndirectedSSSP.NativeSoftBodyRetainedLast
