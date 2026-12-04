import NativeSoftBodyEffects
import NativeCappedPassiveRun

/-! A protected physical path lives entirely in one soft body. Its
own callbacks complete the paid path. A callback in another body
preserves every retired price along the path while still making its
registered exterior writes. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyClosure
open scoped NNReal
open RawRetirement (Protected)
open NativeSoftBodyBusiness (scope atSite)
open NativePassiveReceipts (Program admits snapshot)
open NativePhysicalCalendar (Addressing Sample State)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open MarkTree (Site)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
variable {A T V I : Type} {g : Graph V ℝ≥0 I} {point : T→V} [DecidableEq A] [DecidableEq T]

omit [DecidableEq A] in
theorem unchanged (adm : T→ℝ≥0→Prop) [∀i z,Decidable (adm i z)] (edges : T→List (T×ℝ≥0)) (tickets : List T)
    (n : Nat) (bank : RawRetirement.Bank T ℝ≥0) {t : T} (absent : t∉tickets) :
    (RawRetirement.run adm edges tickets n bank).done t=bank.done t := by
  induction n generalizing bank with
  | zero => rfl
  | succ n ih =>
    rw [RawRetirement.run]
    cases picked : RawRetirement.minimum (RawRetirement.eligible bank adm) tickets with
    | none => rfl
    | some pair =>
      obtain ⟨v,w⟩ := pair
      have got := RawRetirement.minimum_spec (RawRetirement.eligible bank adm) tickets
      rw [picked] at got
      have diff : t≠v := fun same => absent (same ▸ got.1)
      rw [ih]
      simp [RawRetirement.retire,RawRetirement.mark,diff]

variable {b : Nat} {rows : GraphRows g point} {owner : T→Option (Fin b)} {src : V}
variable (idx : NativeSoftBodyBusiness.Index rows owner) (selected : Program rows src) (body : Fin b)
def Local := ∀t,Protected selected.seed selected.leg t → owner t=some body

variable (here : Local (owner:=owner) selected body)
include here in
omit [DecidableEq A] [DecidableEq T] in
def localProgram : Program (scope rows idx (some body)) src :=
  {selected with covered:=fun t path => (NativeSoftBodyBusiness.tickets rows idx body t).mpr ⟨selected.covered t path,here t path⟩}

variable (loc : Addressing A T full) (atHandle : A→Option (Fin b))
variable (adjust : ∀x,Monotone (loc.ports.adjust x))
include here adjust in
theorem callback (site : Site full) (a : A) (named : loc.handle site=some a) (cuts : Site full→NativeCuts.Cut ℝ)
    (f : ProxyCalendar.Fire) (st : State A T full) (prior : selected.Good st.book.physical) :
    let family := atSite loc rows idx atHandle site
    let obs := snapshot loc family site a cuts f st
    let out := NativePhysicalCalendar.act loc family site a cuts f st
    (atHandle a=some body → selected.Paid loc obs) →
      selected.Good out.book.physical ∧ (atHandle a=some body → selected.Complete loc obs) := by
  unfold atSite
  rw [named]
  simp only [Option.bind_some]
  let family := scope rows idx (atHandle a)
  let obs := snapshot loc family site a cuts f st
  let out := NativePhysicalCalendar.act loc family site a cuts f st
  change (atHandle a=some body → selected.Paid loc obs) → selected.Good out.book.physical ∧ (atHandle a=some body → selected.Complete loc obs)
  intro paid
  by_cases own : atHandle a=some body
  · let p := localProgram idx selected body here
    have hist : p.Good st.book.physical := prior
    have active := paid own
    have current : family=scope rows idx (some body) := congrArg (scope rows idx) own
    dsimp only [out,obs] at active ⊢
    rw [current] at active ⊢
    have result := NativePassiveReceipts.callback p loc adjust site a cuts f st hist ⟨active.entry,active.predecessors⟩
    exact ⟨result.1,fun _ => result.2⟩
  · let c := ClosedPhysicalRoot.event loc.ports a f.key st.book.next
    let cut := NativePhysicalCalendar.cutsFor loc cuts
    let gate := ClosedPhysicalRoot.gate loc.ports cut
    let front := fun y => cut (loc.ports.destination y)
    have apart (t : T) (path : Protected selected.seed selected.leg t) : t∉family.tickets := by
      cases h : atHandle a with
      | none => simp [family,h,scope,NativeSoftBodyBusiness.read]
      | some j =>
        intro mem
        change t∈(scope rows idx (atHandle a)).tickets at mem
        rw [h] at mem
        have same := (NativeSoftBodyBusiness.tickets rows idx j t).mp mem
        exact own (h.trans (same.2.symm.trans (here t path)))
    have froze := ReadyItems.business_frozen c obs.snapshot front family.batches (obs.snapshot,[])
    refine ⟨?_,fun eq => (own eq).elim⟩
    change selected.Good (NativePhysicalCalendar.act ..).book.physical
    rw [NativePhysicalCalendar.act_book]
    refine ⟨family.sound gate (fun _ => front) c st.book.physical prior.1,
      (NativeRoleRetirement.callback_relaxed loc.ports family cut a f.key st.book prior.2.1).1,?_⟩
    intro t z path retired
    change (family.deliver c front obs.snapshot).1.bank.done t=some z at retired
    rw [show (family.deliver c front obs.snapshot).1.bank.done=obs.snapshot.bank.done from froze] at retired
    let event : RawRetirement.Event T ℝ≥0 := ⟨[],gate c⟩
    have kept := unchanged (RawRetirement.InCut event) family.internal family.tickets family.tickets.length st.book.physical.bank (apart t path)
    change (RawRetirement.run (RawRetirement.InCut event) family.internal family.tickets family.tickets.length st.book.physical.bank).done t=some z at retired
    exact prior.2.2 path (kept ▸ retired)

end UndirectedSSSP.NativeSoftBodyClosure
