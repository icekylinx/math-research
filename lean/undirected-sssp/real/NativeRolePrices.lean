import NativePhysicalCalendar
import NativePrices
import NativeRoles

/-! Calibrate actual per-node physical callbacks against the lower price of
each registered role. Scalar changes use the actual inherited cut and the
receiver's typed phase. -/

namespace UndirectedSSSP.NativeRolePrices

open scoped NNReal
open MarkTree (Site)
open NativeCuts (Clock Cut)
open ProxyCalendar (Fire)
open NativeSchedule (Plan Layout)
open NativePhysicalCalendar (Addressing State)
open PhysicalBusiness (GraphRows Sound)
open OriginalOutput (Graph IsDistance)
open RoleBaselines (Model)
open NativePrices (BookOK Registered Keys)

local instance : Clock ℝ := ProxyCalendar.realClock
variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : Graph V ℝ≥0 Id} {point : T → V} {src : V}
variable {tree : MarkTree.Tree ℝ}

def Priced (prices : Model V) (loc : Addressing A T tree) (state : State A T tree) : Prop :=
  BookOK prices g src point state.book ∧
    ∀ a, prices.baseline (loc.ports.template a).address ≤ state.machine.key a

theorem act_lower (prices : Model V) (loc : Addressing A T tree) (rows : GraphRows g point)
    (metric : ∀ v, IsDistance g src v (prices.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, prices.Typed r)
    (registered : Registered loc.ports rows)
    (site : Site tree) (handle : A) (cuts : Site tree → Cut ℝ) (fire : Fire)
    (state : State A T tree) (key : prices.baseline (loc.ports.template handle).address ≤ fire.key)
    (prior : Priced (g := g) (src := src) (point := point) prices loc state) :
    Priced (g := g) (src := src) (point := point) prices loc
      (NativePhysicalCalendar.act loc rows site handle cuts fire state) := by
  let ports := loc.ports
  let used := NativePhysicalCalendar.cutsFor loc cuts
  let c := ClosedPhysicalRoot.event ports handle fire.key state.book.next
  let gate := ClosedPhysicalRoot.gate ports used
  let snap := rows.passive gate c state.book.physical
  let front := fun y => used (ports.destination y)
  let result := ClosedPhysicalRoot.work ports rows used handle fire.key state.book
  let start := {state.machine with body := result.1, finished := fun a =>
    a == handle || state.machine.finished a}
  have paid : prices.baseline c.address ≤ c.key := key
  have book : BookOK prices g src point result.1 := by
    refine ⟨RoleBaselines.commit prices ports rows metric typed used handle fire.key state.book prior.1.1,?_⟩
    intro e member
    rcases List.mem_cons.mp member with rfl | past
    · exact paid
    · exact prior.1.2 e past
  have real : Sound g src point snap := by
    let rawEvent : RawRetirement.Event T ℝ≥0 := ⟨[],gate c⟩
    exact ⟨PhysicalBusiness.raw_runs (RawRetirement.InCut rawEvent) rows.internal rows.tickets
      rows.actual rows.tickets.length state.book.physical.bank prior.1.1.1.1,
      prior.1.1.1.2⟩
  have safe := RoleBaselines.typed_deliver prices rows metric typed c snap real front
  have targets := NativePrices.delivery_targets rows c snap front
      (fun y => y.root=ports.root → (ports.template (ports.destination y)).address=y.address) registered
  refine ⟨?_,?_⟩
  · rw [NativePhysicalCalendar.act_book]
    exact book
  · intro a
    apply NativePrices.apply_offers prices ports (.leaf a) start
      (fun b _ => prior.2 b) result.2 ?_ a rfl
    intro o member
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
    obtain ⟨inRows,inRoot⟩ := List.mem_filter.mp hq
    have eq : q.target.root = ports.root := by simpa using inRoot
    change prices.baseline (ports.template (ports.destination q.target)).address ≤ q.scalar
    rw [targets q inRows eq]
    exact safe q inRows

theorem act_priced (prices : Model V) (loc : Addressing A T tree) (rows : GraphRows g point)
    (metric : ∀ v, IsDistance g src v (prices.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, prices.Typed r)
    (registered : Registered loc.ports rows)
    (site : Site tree) (handle : A) (cuts : Site tree → Cut ℝ) (fire : Fire)
    (state : State A T tree) (key : fire.key = state.machine.key handle)
    (prior : Priced (g := g) (src := src) (point := point) prices loc state) :
    Priced (g := g) (src := src) (point := point) prices loc
      (NativePhysicalCalendar.act loc rows site handle cuts fire state) :=
  act_lower prices loc rows metric typed registered site handle cuts fire state (key ▸ prior.2 handle) prior

private theorem licensed {sub : MarkTree.Tree ℝ}
    (prices : Model V) (loc : Addressing A T tree) (rows : GraphRows g point)
    (metric : ∀ v, IsDistance g src v (prices.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, prices.Typed r)
    (registered : Registered loc.ports rows)
    {lo : ℝ} {hi : Cut ℝ} (plan : Plan (State A T tree) sub lo hi)
    (embed : Site sub → Site tree) (lift : (Site sub → Cut ℝ) → Site tree → Cut ℝ) :
    ScalarExecution.Licensed
      (fun before _ after => Priced (g := g) (src := src) (point := point) prices loc before →
        Priced (g := g) (src := src) (point := point) prices loc after)
      (NativePhysicalCalendar.decorate loc rows plan embed lift) := by
  induction plan with
  | skip => trivial
  | choose _ current ih => exact fun s => ih s embed lift
  | @leaf mark lo hi allowed previous =>
    cases connected : loc.handle (embed (.vertex mark)) with
    | none => simp only [NativePhysicalCalendar.decorate,connected,ScalarExecution.Licensed]
    | some a =>
      simp only [NativePhysicalCalendar.decorate,connected,ScalarExecution.Licensed,ScalarExecution.SoundAction]
      intro state f pending serial prior
      change (if state.machine.finished a then none else some
        (ClosedPhysicalRoot.event loc.ports a (state.machine.key a) state.book.next)) = some f at pending
      split at pending
      · contradiction
      · have make : ClosedPhysicalRoot.event loc.ports a (state.machine.key a) state.book.next = f :=
          Option.some.inj pending
        subst f
        exact act_priced prices loc rows metric typed registered _ a _ _ state rfl prior
  | cell _ _ _ il ir => exact ⟨il _ _,ir _ _⟩
  | within _ _ _ ih => exact ih embed lift
  | next _ _ _ il ir => exact ⟨il embed lift,ir embed lift⟩

private theorem preserve {σ : Type*} {I : σ → Prop} {n : Nat} {a b : σ} {events : List Fire}
      (history : ScalarExecution.Chain (fun x _ y => I x → I y) n a events b) (prior : I a) : I b := by
    induction history with
    | nil => exact prior
    | cons _ step _ ih => exact ih (step prior)

theorem run_priced (prices : Model V) (loc : Addressing A T tree) (rows : GraphRows g point)
    (metric : ∀ v, IsDistance g src v (prices.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, prices.Typed r)
    (registered : Registered loc.ports rows)
    (layout : Layout (State A T tree) tree) (lo : ℝ) (hi : Cut ℝ)
    (valid : (NativeSchedule.lowerCut lo).Included hi)
    (state : State A T tree) (prior : Priced (g := g) (src := src) (point := point) prices loc state) :
    Priced (g := g) (src := src) (point := point) prices loc
      (NativePhysicalCalendar.run loc rows layout lo hi valid state).1 := by
  let p := NativeSchedule.compile layout lo hi valid
  let q := NativePhysicalCalendar.decorate loc rows p id id
  let invariant := Priced (g := g) (src := src) (point := point) prices loc
  have history := ScalarExecution.executed (fun s _ t => invariant s → invariant t)
    q (licensed prices loc rows metric typed registered p id id) state.book.next state
  change invariant (NativeSchedule.run q state.book.next state).1
  exact preserve history prior

/-- The actual numbered role compiler discharges both row typing and target
registration at every callback of a calibrated root. -/
theorem compiled_priced {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} (input : HardeningPipeline.Geometry es p)
    (factor : ℝ≥0) (placed : NativeRoles.Placement n)
    (ready : NativeRoles.Operation (HardeningPipeline.edges es) → Option NativeRoles.ReadyPlacement)
    (root : Nat) (bottom : NativeRoles.Address n → ℝ)
    (distance : Fin n → ℝ≥0)
    (metric : ∀ v, IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (distance v))
    (loc : Addressing (NativeRoles.Address n) (NativeRoles.Address n) tree)
    (ports : loc.ports = NativeRoles.ports input placed root bottom)
    (layout : Layout (State (NativeRoles.Address n) (NativeRoles.Address n) tree) tree)
    (lo : ℝ) (hi : Cut ℝ) (valid : (NativeSchedule.lowerCut lo).Included hi)
    (state : State (NativeRoles.Address n) (NativeRoles.Address n) tree) :
    let prices := NativeRoles.baselines input distance metric
    let rows := NativeRoles.compile input factor placed ready
    Priced (g := OriginalRows.graph (HardeningPipeline.edges es)) (src := s)
        (point := NativeRoles.Address.site) prices loc state →
      Priced (g := OriginalRows.graph (HardeningPipeline.edges es)) (src := s)
        (point := NativeRoles.Address.site) prices loc
        (NativePhysicalCalendar.run loc rows layout lo hi valid state).1 := by
  intro prices rows prior
  apply run_priced prices loc rows metric _ _ layout lo hi valid state prior
  · exact NativeRoles.compile_typed input factor placed ready distance metric
  · rw [ports]
    exact NativeRoles.compile_registered input factor placed ready root bottom

end UndirectedSSSP.NativeRolePrices
