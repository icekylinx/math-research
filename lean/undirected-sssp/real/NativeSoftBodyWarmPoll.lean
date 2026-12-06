import NativeSoftBodyFusedRegions

/-! Repeated queries of the live warm master. A rejected tentative winner
updates one existing handled slot. Unrelated donors retain their queues.
The loop's initial fuel comes from the allocated slot count. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmPoll
open NativeWarmHook (Decision Exit)
open NativeWarmCharges (Store Good Action step balance energy reserve)
open NativeWarmResidency (Entry)
open NativeSoftBodyFusedRegions (Descriptor)
open NativeCutTable (Face)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

/-- A physical update selected by this loop can only be a rejection of a
live, still-uncorrected winner. -/
def enabled (s : Store n) (a : Action n) : Bool :=
  match a.op with
  | .reject _ _ => (s.slots.get a.group).any fun e => e.status.uncorrected
  | _ => false

structure Result (n : Nat) where
  state : Store n
  answer : Option (Decision n)
  polls : Nat
  repairs : Nat
  work : Nat

def loop (gate : Store n → Decision n) : Nat → Store n → Result n
  | 0,s => ⟨s,none,0,0,0⟩
  | fuel+1,s =>
    let next := gate s
    let done := ⟨s,some next,1,0,1⟩
    match next with
    | .update a =>
      if enabled s a then
        let write := step n s a
        let rest := loop gate fuel write.state
        {rest with polls:=rest.polls+1,repairs:=rest.repairs+1,work:=rest.work+write.work+1}
      else done
    | _ => done

def run (src : NativeSoftBodyEulerQueries.Index) (owner : Array Nat) (frames : Array Face)
    (whereAt : Nat) (key : ℝ) (exit : Option Exit) (dir : Vector Descriptor n) (s : Store n) :=
  loop (fun q => NativeSoftBodyFusedRegions.poll src owner frames whereAt key exit q dir) (3*n+1) s

theorem decreases (s : Store n) (good : Good s) (a : Action n) (live : enabled s a=true) :
    balance (step n s a).state+1≤balance s ∧ (step n s a).installs=0 := by
  obtain ⟨i,op⟩ := a
  cases op with
  | install | detach | offer => contradiction
  | reject base cut =>
    cases hit : s.slots.get i with
    | none => simp [enabled,hit] at live
    | some e =>
      have selected : e.status.uncorrected=true := by simpa [enabled,hit] using live
      have used := NativeWarmResidency.reject_credit e (good.sound i e hit) base cut selected
      have change := NativeWarmCharges.balance_change s ⟨i,.reject base cut⟩ n
      simp only [hit,NativeWarmCharges.choose,selected,ite_true,reserve] at change
      exact ⟨by omega,by simp [step,hit,NativeWarmCharges.choose,selected]⟩

theorem capacity (s : Store n) : balance s≤3*n := by
  have one (x : HandledHeap.Site n) : reserve (s.slots.get x)≤3 := by
    cases h : s.slots.get x with
    | none => exact Nat.zero_le _
    | some e => cases k : e.status <;> simp [reserve,k,NativeWarmResidency.Status.credit]
  calc balance s ≤ ∑ _ : HandledHeap.Site n,3 := Finset.sum_le_sum (fun x _ => one x)
       _ = _ := by simp [Nat.mul_comm,HandledHeap.Site]

/-- The capacity bound is used only as fuel. Billing uses the number of
actual failed comparisons and actual handled-heap changes. -/
structure Account (s : Store n) (out : Result n) : Prop where
  good : Good out.state
  credits : out.repairs+balance out.state≤balance s
  reads : out.polls≤out.repairs+1
  paid : out.work+energy n out.state≤energy n s+32*out.repairs+1

/-- Each call only needs the numerical validity of a rejection and
preservation of the static directory data. Event chronology is used
separately to rule out a previously corrected failed comparison. -/
theorem measured (gate : Store n → Decision n) (ready : Store n → Prop)
    (legal : ∀s,Good s → ready s → ∀a,gate s=.update a → enabled s a=true →
      NativeWarmCharges.Admissible (s.slots.get a.group) a.op ∧ ready (step n s a).state)
    (fuel : Nat) (s : Store n) (good : Good s) (start : ready s) :
    let out := loop gate fuel s
    Account s out ∧ ready out.state ∧ (balance s<fuel → out.answer.isSome=true) := by
  induction fuel generalizing s with
  | zero =>
    exact ⟨⟨good,by simp [loop],by simp [loop],by simp [loop]⟩,start,fun bad => by omega⟩
  | succ fuel ih =>
    cases chosen : gate s with
    | stop | release =>
      simp only [loop,chosen]
      exact ⟨⟨good,by simp,by simp,by dsimp;omega⟩,start,fun _ => rfl⟩
    | update a =>
      by_cases active : enabled s a=true
      · have admissible := legal s good start a chosen active
        have bound : (HandledHeap.liveSet s.master.forest).card≤n := by
          simpa [HandledHeap.Site] using Finset.card_le_univ (HandledHeap.liveSet s.master.forest)
        obtain ⟨next,charge⟩ := NativeWarmCharges.step_paid good a n bound admissible.1
        obtain ⟨debit,idle⟩ := decreases s good a active
        obtain ⟨acc,ok,ended⟩ := ih (step n s a).state next admissible.2
        simp only [loop,chosen,active,ite_true]
        rw [idle] at charge
        simp only [Nat.mul_zero,Nat.add_zero] at charge
        refine ⟨⟨acc.good,?_,?_,?_⟩,ok,fun available => ended (by omega)⟩
        · dsimp only;have := acc.credits;omega
        · dsimp only;have := acc.reads;omega
        · dsimp only;have := acc.paid;omega
      · simp only [loop,chosen,ite_eq_right active]
        exact ⟨⟨good,by simp,by simp,by dsimp;omega⟩,start,fun _ => rfl⟩

open NativeVirtualTree (View)
open NativeCutPatches (Path Visit Index)
open NativeGroupCuts (Group hanging)
open NativeWarmPaths (Spine)
open NativeWarmProjection (project projected)
open NativeSoftBodyRestrictedObservation (Tracks)
open NativeClockLCA (offset)
open MarkTree (Site)

def Described {g : MarkTree.Tree ℝ} (v : View g) (idx : Index g) (spine : Spine v.tree)
    (dir : Vector Descriptor n) (s : Store n) := ∀i e,s.slots.get i=some e →
    ∃(x : Site v.tree) (a : Group v.tree),hanging spine x=some a ∧
      dir.get i=NativeSoftBodyFusedRegions.describe v idx a x ∧
      e.left=NativeWarmHook.side a ∧ e.width=NativeWarmHook.pitch a

theorem described_step {g : MarkTree.Tree ℝ} {v : View g} {idx : Index g} {spine : Spine v.tree}
    {dir : Vector Descriptor n} {s : Store n} (before : Described v idx spine dir s)
    (a : Action n) (live : enabled s a=true) : Described v idx spine dir (step n s a).state := by
  obtain ⟨i,op⟩ := a
  cases op with
  | install | offer | detach => contradiction
  | reject base cut =>
    cases hit : s.slots.get i with
    | none => simp [enabled,hit] at live
    | some e =>
      have ok : e.status.uncorrected=true := by simpa [enabled,hit] using live
      intro j next current
      change (s.slots.set i.val (NativeWarmCharges.choose (s.slots.get i) (.reject base cut)).1 i.isLt).get j=some next at current
      by_cases same : j=i
      · subst j
        rw [show (s.slots.set i.val _ i.isLt).get i=_ from Vector.getElem_set_self i.isLt,hit] at current
        have eq : e.reject base cut=next := Option.some.inj (by simpa only [NativeWarmCharges.choose,ok,ite_true] using current)
        obtain ⟨x,grp,hang,record,side,width⟩ := before i e hit
        exact eq ▸ ⟨x,grp,hang,record,side,width⟩
      · apply before j next
        have atJ : (s.slots.set i.val (NativeWarmCharges.choose (s.slots.get i) (.reject base cut)).1 i.isLt).get j=s.slots.get j :=
          Vector.getElem_set_ne i.isLt j.isLt (fun h => same (Fin.ext h.symm))
        exact atJ.symm.trans current

theorem legal_at {g : MarkTree.Tree ℝ} (v : View g) (src : NativeSoftBodyActiveFrames.Source g)
    (idx : Index g) (spine : Spine v.tree) (physical : NativeColdGeometry.View A none g)
    (native : Path g) (local_ : Path v.tree) (track : Tracks v native local_)
    (data : Array Face) (live : NativeCappedFrameQuery.Live data physical native 0)
    (f : ProxyCalendar.Fire) {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ v.tree lo hi)
    (subidx : Index v.tree) (serial : Nat) (state : σ)
    (fired : (⟨f,local_⟩ : Visit v.tree)∈(NativeCutPatches.run plan subidx serial state).2)
    (s : Store n) (good : Good s) (dir : Vector Descriptor n) (described : Described v idx spine dir s)
    (site : Option Exit) (stored : site=NativeSoftBodyFusedRegions.exit v idx 0 spine local_.site 0)
    (a : Action n)
    (issued : NativeSoftBodyFusedRegions.poll src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g))
      data (offset native.site) f.key site s dir=.update a) :
    NativeWarmCharges.Admissible (s.slots.get a.group) a.op := by
  let owner := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
  let obs := project spine local_ f.key
  have current := NativeCappedFrameQuery.located owner data physical native 0 0
    (NativeCappedFrameOwners.valid physical (NativeCutPatches.index g)) live
  have aligned := NativeSoftBodyFusedRegions.observe_exact track idx 0 0 spine f.key _ current
  have zero : NativeWarmHook.shift obs 0=obs := by
    obtain ⟨c,r⟩ := obs
    cases r <;> simp [NativeWarmHook.shift]
  rw [←stored,zero] at aligned
  change (NativeSoftBodyFusedRegions.observe (NativeCappedFrameQuery.word owner data) f.key site).elim .stop
    (fun o => NativeSoftBodyFusedRegions.test src.index owner data (offset native.site) o s dir)=.update a at issued
  rw [aligned,Option.elim_some] at issued
  unfold NativeSoftBodyFusedRegions.test at issued
  split at issued
  · contradiction
  · rename_i i found
    split at issued
    · contradiction
    · rename_i e hit
      obtain ⟨x,grp,hang,record,side,width⟩ := described i e hit
      have actual := NativeSoftBodyFusedRegions.window_exact v src idx spine grp x hang physical native local_ track data live
      rw [←record] at actual
      rw [actual] at issued
      dsimp only at issued
      split at issued
      · contradiction
      · rename_i failed
        obtain rfl := Decision.update.inj issued
        change NativeWarmCharges.Admissible (s.slots.get i) (.reject _ _)
        rw [hit]
        intro fresh
        obtain ⟨_,key,read,pass⟩ := NativeWarmMaster.poll_some good.valid found
        have same : e.key=key := Option.some.inj (by simpa only [good.agrees i,hit,Option.map_some] using read)
        have tentative : e.key=NativeWarmKeys.tentativeKey (NativeWarmCorrection.tentative e.left e.width e.minimum) := by
          cases k : e.status <;> simp [NativeWarmResidency.Status.uncorrected,k] at fresh <;> simp [Entry.key,k]
        rw [←same,tentative] at pass
        let visit : Visit v.tree := ⟨f,local_⟩
        change NativeWarmKeys.tentativeKey _≤NativeWarmKeys.exactKey (projected spine visit) at pass
        cases atExit : NativeGroupLookup.localFrame grp local_ with
        | some win =>
          obtain ⟨r,seen,base,dispatch,sideOk,widthOk⟩ := NativeWarmHook.stack_frame spine local_ x grp hang win atExit
          have agrees := NativeGroupLookup.local_correct grp local_ atExit
          have occupied := NativeWarmCorrection.stack_located plan subidx spine serial state visit fired r seen
          have claim := NativeWarmResidency.reject_stack e occupied (side.trans sideOk.symm)
            (width.trans widthOk.symm) pass (by rwa [dispatch,agrees])
          simpa [atExit,base,dispatch,agrees] using claim
        | none =>
          have deep := NativeWarmHook.absent_deeper spine local_ x grp hang atExit
          have dispatch := NativeGroupCuts.deeper_dispatch spine local_ x grp hang deep
          have projected := NativeWarmCorrection.cold_cut spine visit x deep
          have claim := NativeWarmResidency.reject_deeper e spine visit x deep (good.sound i e hit).1 pass
            (by simpa [Visit.reading,visit,←dispatch] using failed)
          simpa [atExit,Visit.reading,visit,projected,dispatch] using claim

theorem physical {g : MarkTree.Tree ℝ} (v : View g) (src : NativeSoftBodyActiveFrames.Source g)
    (idx : Index g) (spine : Spine v.tree) (physical : NativeColdGeometry.View A none g)
    (native : Path g) (local_ : Path v.tree) (track : Tracks v native local_)
    (data : Array Face) (live : NativeCappedFrameQuery.Live data physical native 0)
    (f : ProxyCalendar.Fire) {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ v.tree lo hi)
    (subidx : Index v.tree) (serial : Nat) (state : σ)
    (fired : (⟨f,local_⟩ : Visit v.tree)∈(NativeCutPatches.run plan subidx serial state).2)
    (s : Store n) (good : Good s) (dir : Vector Descriptor n) (described : Described v idx spine dir s)
    (site : Option Exit) (stored : site=NativeSoftBodyFusedRegions.exit v idx 0 spine local_.site 0)
    :
    let owner := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
    let out := run src.index owner data (offset native.site) f.key site dir s
    Account s out ∧ Described v idx spine dir out.state ∧ out.answer.isSome=true := by
  intro owner out
  let gate := fun q => NativeSoftBodyFusedRegions.poll src.index owner data (offset native.site) f.key site q dir
  have rated := measured gate (Described v idx spine dir) (fun q valid fields a used allowed =>
    ⟨legal_at v src idx spine physical native local_ track data live f plan subidx serial state fired q valid dir fields
      site stored a used,described_step fields a allowed⟩) (3*n+1) s good described
  exact ⟨rated.1,rated.2.1,rated.2.2 (Nat.lt_succ_of_le (capacity s))⟩

end UndirectedSSSP.NativeSoftBodyWarmPoll
