import NativeCappedAuxProgram
import NativeCappedCutSpans

/-! A real capped leaf advances the two passive priority indices using
the range patches along its current path. The preceding cut is the
first local sample in the newest-first log, or the root's opening cut
at the first callback. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeCappedPriorityLeaf
open scoped NNReal
open MarkTree (Site)
open NativeCuts (Cut)
open NativeCappedAuxSweep (Log Context Action log issued)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeCutPatches (Path)
open NativePendingPriority (Dual)
open NativePatchedCallback (Setup Good)
open NativePhysicalCalendar (Addressing Sample)
open NativeCappedCutSpans (Before)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T→V}
variable {loc : Addressing A T full} {rows : PhysicalBusiness.GraphRows G point}

def latest (floor : Cut ℝ) : List (Sample A T full) → Site full → Cut ℝ
  | [] => fun _ => floor
  | x::_ => x.reading.cut

def Ordered (floor : Cut ℝ) (xs : List (Sample A T full)) : Prop :=
  (∀x∈xs,∀site,floor.Included (x.reading.cut site)) ∧ xs.Pairwise (fun x y => Before y x)

omit [DecidableEq A] [DecidableEq T] in
theorem tail {x : Sample A T full} {xs : List (Sample A T full)} {floor : Cut ℝ}
    (good : Ordered floor (x::xs)) : Ordered floor xs :=
  ⟨fun y h => good.1 y (List.mem_cons_of_mem _ h),good.2.tail⟩

omit [DecidableEq A] [DecidableEq T] in
theorem previous {x : Sample A T full} {xs : List (Sample A T full)} {floor : Cut ℝ}
    (good : Ordered floor (x::xs)) (site : Site full) : (latest floor xs site).Included (x.reading.cut site) := by
  cases xs with
  | nil => exact good.1 _ List.mem_cons_self _
  | cons y ys => exact (List.pairwise_cons.mp good.2).1 y List.mem_cons_self site

variable (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (floor : Cut ℝ)
def context : Context (Log A T full) (Dual T n) where
  allowed := fun (xs,_) => Ordered floor xs
  ready := fun (xs,book) dual =>
    (∀fire,Good cfg compare (latest floor xs) fire dual) ∧ dual.raw.store.view cfg.addr=book.physical.bank

variable (slots : Handles A h) (writer : IndexedNativeCalendar.Dispatch loc.ports rows a r)
def apply (path : Path full) (handle : A) (z : ℝ) (s : State A T full h) (dual : Dual T n) : State A T full h × Dual T n :=
  let result := NativePatchedCallback.work cfg writer compare (latest floor s.samples) path dual handle z s.store.machine.body
  let snap := result.book.samples.head (by simp [result,NativePatchedCallback.work])
  let warm := {s.store with machine:={s.store.machine with body:=result.book,finished:=fun a => a==handle || s.store.machine.finished a}}
  (⟨result.offers.foldl (NativeColdOffers.deliver slots) warm,⟨handle,⟨snap.1,path.site,path.cuts⟩,s.store.machine.body.physical,snap.2⟩::s.samples⟩,result.dual)

def commit (path : Path full) (handle : A) (z : ℝ) (s : State A T full h) :
    Action (context cfg compare floor) (log s) log
      (NativeColdPhysical.callback slots loc rows path.site handle path.cuts (ClosedPhysicalRoot.event loc.ports handle z s.store.machine.body.next) s) := by
  let fire := ClosedPhysicalRoot.event loc.ports handle z s.store.machine.body.next
  let ref := NativeColdPhysical.callback slots loc rows path.site handle path.cuts fire s
  refine ⟨apply cfg compare floor slots writer path handle z s,fun good => tail good,?_⟩
  intro dual ready ordered
  let old := latest floor s.samples
  let result := NativePatchedCallback.work cfg writer compare old path dual handle z s.store.machine.body
  have monotone : ∀site,(old site).Included (path.cuts site) := fun site => previous ordered site
  have worked := NativePatchedCallback.work_exact cfg writer compare old path dual handle z s.store.machine.body
    (ready.1 fire) ready.2 (path.patch_advances old monotone)
  have transaction : (result.book,result.offers)=ClosedPhysicalRoot.work loc.ports rows (NativePhysicalCalendar.cutsFor loc path.cuts) handle z s.store.machine.body := worked.1
  have equality : (apply cfg compare floor slots writer path handle z s dual).1=ref := by
    let install (tx : ClosedPhysicalRoot.Book A T × List (WindowExhaustion.Offer A)) : State A T full h :=
      let snap := tx.1.samples.headD (fire,s.store.machine.body.physical)
      let warm := {s.store with machine:={s.store.machine with body:=tx.1,finished:=fun a => a==handle || s.store.machine.finished a}}
      ⟨tx.2.foldl (NativeColdOffers.deliver slots) warm,⟨handle,⟨snap.1,path.site,path.cuts⟩,s.store.machine.body.physical,snap.2⟩::s.samples⟩
    exact congrArg install transaction
  have book := NativePhysicalCalendar.act_book loc rows path.site handle path.cuts fire (NativeColdPhysical.physical s)
  rw [←NativeCappedKeyDrops.callback slots loc rows] at book
  have bank : result.dual.raw.store.view cfg.addr=ref.store.machine.body.physical.bank := by
    exact worked.2.2.trans ((congrArg (fun tx => tx.1.physical.bank) transaction).trans
      (congrArg (fun book => book.physical.bank) book.symm))
  exact ⟨equality,fun _ => worked.2.1,bank⟩

def leaf : NativeCappedAuxProgram.Leaf slots loc rows (context cfg compare floor) := by
  intro b w pos s
  let path := NativeCappedPatchedPaths.leaf pos w.2.hi
  let body := NativeColdProgram.fee s 1
  have atSite := NativeCappedPatchedPaths.leaf_site pos w.2.hi
  have atCuts := NativeCappedPatchedPaths.leaf_cuts pos w.2.hi
  change Action _ (log s) issued (NativeColdObservation.visit slots loc rows (pos.native.embed (.vertex b)) w.2 (pos.native.lift (fun _ => w.2.hi)) body)
  rw [←atSite,←atCuts]
  change Action _ (log s) issued (NativeColdObservation.visit slots loc rows path.site w.2 path.cuts body)
  unfold NativeColdObservation.visit
  cases loc.handle path.site with
  | none => exact NativeCappedAuxSweep.pure issued (body,none)
  | some a =>
    dsimp only
    split
    · exact NativeCappedAuxSweep.pure issued (body,none)
    · cases NativeColdObservation.selected w.2 (body.store.machine.key a) with
      | none => exact NativeCappedAuxSweep.pure issued (body,some ())
      | some z => exact NativeCappedAuxSweep.map (commit cfg compare floor slots writer path a z body) issued (fun out => (out,none)) (fun _ => rfl)

end UndirectedSSSP.NativeCappedPriorityLeaf
