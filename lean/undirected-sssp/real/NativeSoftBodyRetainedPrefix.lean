import NativeSoftBodyRetainedLast

/-! Each retained entry is the last selected root of an actual prefix of
the same execution. The prefix uses the original initial book, index,
carry and activation guards, so its final page is the one saved at that
root before any later entry reuses the archive. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyRetainedPrefix
open scoped NNReal
open NativeCappedObserverAgenda (Open)
open NativeCappedRootAgenda (Spec)
open NativePatchedForest (Clocked)
open IndexedRootForest (Valid)
open ClosedPhysicalRoot (Book)
open NativeArchiveIndex (Tables)
variable {A T P J E C : Type} [DecidableEq T]
variable (spec : Spec A T P J E r) (seeds : List Nat) (agrees : C → Book A T → Prop) (addresses : Vector Nat d)
variable (compare : DecidableLE ℝ) (openRoot : Open spec seeds agrees addresses)
local notation "walk" => NativeSoftBodyRetainedAgenda.run spec seeds agrees addresses compare openRoot

private theorem last_cons {xs : List E} (x : E) (seen : xs.getLast?=some e) : (x::xs).getLast?=some e := by
  cases xs with
  | nil => contradiction
  | cons a as => exact seen

omit [DecidableEq T] in
theorem found (jobs : List P) (book : Book A T) (idx : Tables r d) (carry : C)
    (ok : Valid addresses book idx) (ready : agrees carry book) (clock : Clocked book) (good : spec.valid book)
    (e : E) (seen : e∈(walk jobs book idx carry ok ready clock good).opened) :
    ∃front tail,jobs=front++tail ∧ (walk front book idx carry ok ready clock good).opened.getLast?=some e := by
  induction jobs generalizing book idx carry with
  | nil => contradiction
  | cons pr tail ih =>
    unfold NativeSoftBodyRetainedAgenda.run at seen
    dsimp only [List.rec,NativeSoftBodyRetainedAgenda.advance] at seen
    let flags := NativeArchiveIndex.seeds r seeds
    let i := spec.root (spec.job pr)
    by_cases entered : NativeArchiveIndex.enabled flags idx i=true
    · rw [dite_eq_left entered] at seen
      have selected : GraphForest.rootEnabled seeds book i.val=true := (NativeArchiveIndex.enabled_exact seeds book ok.1 i).symm.trans entered
      let one := openRoot pr book idx carry ok ready selected good
      let delta := NativePatchedForestCost.update compare addresses book (spec.after_ one.entry) idx ok clock one.prefix_
      let after_ := spec.after_ one.entry
      let rest := walk tail after_ delta.index one.store delta.correct one.bank delta.clocked one.valid
      change e∈one.entry::rest.opened at seen
      rcases List.mem_cons.mp seen with here|below
      · refine ⟨[pr],tail,rfl,?_⟩
        unfold NativeSoftBodyRetainedAgenda.run
        dsimp only [List.rec,NativeSoftBodyRetainedAgenda.advance]
        rw [dite_eq_left entered]
        exact congrArg some here.symm
      · obtain ⟨prefix_,suffix,split_,end_⟩ := ih after_ delta.index one.store delta.correct one.bank delta.clocked one.valid below
        refine ⟨pr::prefix_,suffix,congrArg (pr::·) split_,?_⟩
        unfold NativeSoftBodyRetainedAgenda.run
        dsimp only [List.rec,NativeSoftBodyRetainedAgenda.advance]
        rw [dite_eq_left entered]
        exact last_cons one.entry end_
    · rw [dite_eq_right entered] at seen
      obtain ⟨prefix_,suffix,split_,end_⟩ := ih book idx carry ok ready clock good seen
      refine ⟨pr::prefix_,suffix,congrArg (pr::·) split_,?_⟩
      unfold NativeSoftBodyRetainedAgenda.run
      dsimp only [List.rec,NativeSoftBodyRetainedAgenda.advance]
      rw [dite_eq_right entered]
      exact end_

omit [DecidableEq T] in
theorem archived (result : E → C → Prop) (atRoot : ∀pr book idx carry ok ready enabled good,
    let out := openRoot pr book idx carry ok ready enabled good
    result out.entry out.store)
    (jobs : List P) (book : Book A T) (idx : Tables r d) (carry : C)
    (ok : Valid addresses book idx) (ready : agrees carry book) (clock : Clocked book) (good : spec.valid book)
    (e : E) (seen : e∈(walk jobs book idx carry ok ready clock good).opened) :
    ∃front tail,jobs=front++tail ∧
      let out := walk front book idx carry ok ready clock good
      out.opened.getLast?=some e ∧ result e out.carry := by
  obtain ⟨front,tail,split_,end_⟩ := found spec seeds agrees addresses compare openRoot jobs book idx carry ok ready clock good e seen
  refine ⟨front,tail,split_,end_,?_⟩
  rcases NativeSoftBodyRetainedLast.last spec seeds agrees addresses compare openRoot result atRoot
    front book idx carry ok ready clock good with ⟨empty_,_⟩|⟨last,eq,cert⟩
  · rw [empty_] at end_;contradiction
  · exact Option.some.inj (eq.symm.trans end_) ▸ cert

end UndirectedSSSP.NativeSoftBodyRetainedPrefix
