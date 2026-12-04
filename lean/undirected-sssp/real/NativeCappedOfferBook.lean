import NativeCappedMemoryExhaustion
import NativeOfferDeadlines

/-! Scalar offers installed by the actual capped root, including those
issued by a forced leaf at its permanent cap. Both an incoming offer
and a subsequent physical callback contribute their archived, clamped
scalar directly to the receiving handle. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedOfferBook

open scoped NNReal
open NativeCuts (Clock Cut)
open NativePhysicalCalendar (Addressing State)
open NativeSchedule (Plan)
open MarkTree (Site)
open ProxyCalendar (Fire Offer)
open PhysicalBusiness (GraphRows)
open NativeRootForest (Job)
open ClosedPhysicalRoot (Book)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

private theorem decrease {B : Type*} (m : WindowExhaustion.Machine A B) (o : WindowExhaustion.Offer A) (a : A) :
    (WindowExhaustion.update m o).key a ≤ m.key a := by
  change (if a = o.destination then _ else m.key a) ≤ _
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem delivered {B : Type*} (m : WindowExhaustion.Machine A B) (os : List (WindowExhaustion.Offer A)) :
    let out := os.foldl WindowExhaustion.update m
    out.reached = m.reached ∧ (∀ a, out.key a ≤ m.key a) ∧
      (∀ o ∈ os, out.key o.destination ≤ max (m.reached o.destination) (max o.nativeFloor o.candidate)) := by
  induction os generalizing m with
  | nil => exact ⟨rfl,fun _ => le_rfl,fun _ h => by contradiction⟩
  | cons first rest ih =>
    have later := ih (WindowExhaustion.update m first)
    refine ⟨later.1,fun a => (later.2.1 a).trans (decrease m first a),?_⟩
    intro o present
    rcases List.mem_cons.mp present with rfl | tail
    · apply (later.2.1 o.destination).trans
      simp [WindowExhaustion.update]
    · exact later.2.2 o tail

def StateBound {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (opening : ℝ) (state : State A T tree) : Prop :=
  (∀ a, state.machine.reached a = opening) ∧
  ∀ o ∈ state.book.offers, o.targetRoot = loc.ports.root →
    ∀ a, o.destination = (loc.ports.template a).address → state.machine.key a ≤ max opening o.scalar

def Transition {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (opening : ℝ)
    (before after : State A T tree) : Prop :=
  after.book.next=before.book.next+1 ∧
  (∀o∈after.book.offers,o.sentAt<before.book.next → o∈before.book.offers) ∧
  (StateBound loc opening before → StateBound loc opening after)

theorem callback {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    (registered : NativePrices.Registered loc.ports rows)
    (injective : Function.Injective (fun a => (loc.ports.template a).address))
    (opening z : ℝ) (leaf : Site tree) (a : A) (cuts : Site tree → Cut ℝ) (before : State A T tree) :
    let f := ClosedPhysicalRoot.event loc.ports a z before.book.next
    Transition loc opening before (NativePhysicalCalendar.act loc rows leaf a cuts f before) := by
  let cut := NativePhysicalCalendar.cutsFor loc cuts
  let f := ClosedPhysicalRoot.event loc.ports a z before.book.next
  let gate := ClosedPhysicalRoot.gate loc.ports cut
  let snap := rows.passive gate f before.book.physical
  let sent := (rows.deliver f (fun y => cut (loc.ports.destination y)) snap).2
  let added := sent.map (ScalarExecution.Proposal.written f)
  let action := ClosedPhysicalRoot.work loc.ports rows cut a f.key before.book
  let middle := {before.machine with body := action.1, finished := fun h => h == a || before.machine.finished h}
  let after := NativePhysicalCalendar.act loc rows leaf a cuts f before
  have updates := delivered middle action.2
  have acted : after.book = action.1 := NativePhysicalCalendar.act_book loc rows leaf a cuts f before
  refine ⟨?_,?_,?_⟩
  · rw [acted]
    rfl
  · intro o present earlier
    rw [acted] at present
    change o ∈ added ++ before.book.offers at present
    rcases List.mem_append.mp present with fresh | old
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp fresh
      exact (Nat.lt_irrefl _ earlier).elim
    · exact old
  · intro old
    constructor
    · intro t
      change (action.2.foldl WindowExhaustion.update middle).reached t = opening
      rw [updates.1]
      exact old.1 t
    · intro o present root t addr
      rw [acted] at present
      change o ∈ added ++ before.book.offers at present
      rcases List.mem_append.mp present with fresh | known
      · obtain ⟨q,written,rfl⟩ := List.mem_map.mp fresh
        have localRoot : q.target.root = loc.ports.root := root
        have actualAddress := NativePrices.delivery_targets rows f snap (fun y => cut (loc.ports.destination y))
          (fun y => y.root = loc.ports.root → (loc.ports.template (loc.ports.destination y)).address = y.address)
          registered q written localRoot
        have same := injective (actualAddress.trans addr)
        have localOffer : (⟨loc.ports.destination q.target,q.scalar,q.frontier.endpoint⟩ : WindowExhaustion.Offer A) ∈
            action.2 := by
          apply List.mem_map.mpr
          exact ⟨q,List.mem_filter.mpr ⟨written,beq_iff_eq.mpr localRoot⟩,rfl⟩
        have received := updates.2.2 _ localOffer
        have clamped : (ScalarExecution.Proposal.written f q).scalar = max q.scalar q.frontier.endpoint := by
          change (if f.root=q.target.root then _ else _) = _
          have home : f.root = q.target.root := localRoot.symm
          rw [ite_eq_left home]
        subst t
        change (action.2.foldl WindowExhaustion.update middle).key (loc.ports.destination q.target) ≤ _
        change _ ≤ max (before.machine.reached _) (max q.frontier.endpoint q.scalar) at received
        simpa only [clamped, old.1, max_comm q.frontier.endpoint q.scalar] using received
      · exact (updates.2.1 t).trans (old.2 o known root t addr)

private theorem current_le (target : Nat) (force : ℝ) (os : List Offer) (o : Offer) (seen : o ∈ os)
    (addr : o.destination = target) : ScalarExecution.current target force os ≤ o.scalar := by
  induction os with
  | nil => contradiction
  | cons first rest ih =>
    rw [ScalarExecution.current]
    rcases List.mem_cons.mp seen with rfl | tail
    · rw [ite_eq_left addr]
      exact min_le_left _ _
    · split
      · exact (min_le_right _ _).trans (ih tail)
      · exact ih tail

omit [DecidableEq A] [DecidableEq T] in
theorem initial (job : Job A T) (book : Book A T) : StateBound job.location (job.opening book) (job.initial book) := by
  refine ⟨fun _ => rfl,?_⟩
  intro incoming present home a addr
  change ScalarExecution.current (job.location.ports.template a).address (job.force book a)
    (book.offers.filter (fun o => o.targetRoot == job.id))≤_
  have kept : incoming∈book.offers.filter (fun o => o.targetRoot == job.id) := List.mem_filter.mpr ⟨present,beq_iff_eq.mpr home⟩
  exact (current_le _ _ _ incoming kept addr).trans (le_max_right _ _)

end UndirectedSSSP.NativeCappedOfferBook
