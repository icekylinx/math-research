import NativeSoftBodyPending

/-! Real numbered exterior-row delivery updates the retained physical raw
store and one soft body's pending list. A later body hook reads only
that body's distinct handles, all at their latest physical prices. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyNotifications
open scoped NNReal
open NativeSoftBodyPending (Bank Good offer volume)
open IndexedPassiveRetirement (Addressing Storage)
open PhysicalBusiness (Body GraphRows)
open OriginalOutput (Graph)
open ClosedPhysicalRoot (Ports)
open NativeCuts (Cut)
variable {T A V I : Type} {G : Graph V ℝ≥0 I} {point : T→V}
variable (addr : Addressing T n) (owner : Fin n→Option (Fin b))

def collect (xs : List T) (s : Bank n b) : Bank n b := xs.foldl (fun tab x => offer owner tab (addr.slot x)) s

theorem collected (xs : List T) (s : Bank n b) (good : Good owner s) :
    Good owner (collect addr owner xs s) ∧ volume (collect addr owner xs s)≤volume s+xs.length ∧
      ∀i j,i∈(collect addr owner xs s).pending.get j ↔ i∈s.pending.get j ∨
        (∃t∈xs,addr.slot t=i) ∧ owner i=some j := by
  induction xs generalizing s with
  | nil => simp [collect,good]
  | cons x tail ih =>
    obtain ⟨ok,member⟩ := NativeSoftBodyPending.offered owner s good (addr.slot x)
    obtain ⟨later,bill,visible⟩ := ih _ ok
    refine ⟨later,?_,?_⟩
    · have first := NativeSoftBodyPending.offer_work owner s (addr.slot x)
      change volume (collect addr owner tail (offer owner s (addr.slot x)))≤_
      simp only [List.length_cons];omega
    · intro i j
      change i∈(collect addr owner tail (offer owner s (addr.slot x))).pending.get j ↔ _
      rw [visible,member]
      constructor
      · rintro ((⟨rfl,owned⟩|old)|⟨⟨t,use,loc⟩,own⟩)
        · exact .inr ⟨⟨x,List.mem_cons_self,rfl⟩,owned⟩
        · exact .inl old
        · exact .inr ⟨⟨t,List.mem_cons_of_mem _ use,loc⟩,own⟩
      · rintro (old|⟨⟨t,use,loc⟩,own⟩)
        · exact .inl (.inr old)
        · rcases List.mem_cons.mp use with rfl|tail
          · exact .inl (.inl ⟨loc.symm,loc.symm ▸ own⟩)
          · exact .inr ⟨⟨t,tail,loc⟩,own⟩

def flush (s : Bank n b) (j : Fin b) (raw : Storage n ℝ≥0) :=
  let next := NativeSoftBodyPending.take s j
  (next.1.filterMap (fun i => (raw.raw.get i).map (i,·)),next.2)

theorem price (s : Bank n b) (j : Fin b) (raw : Storage n ℝ≥0) (i : Fin n) (z : ℝ≥0) :
    (i,z)∈(flush s j raw).1 ↔ i∈s.pending.get j ∧ raw.raw.get i=some z := by
  constructor
  · intro use
    obtain ⟨a,found,equal⟩ := List.mem_filterMap.mp use
    obtain ⟨v,stored,same⟩ := Option.map_eq_some_iff.mp equal
    cases same;exact ⟨found,stored⟩
  · rintro ⟨found,stored⟩
    exact List.mem_filterMap.mpr ⟨i,found,by rw [stored];rfl⟩

variable [DecidableEq T] {ports : Ports A T} {rows : GraphRows G point}
variable (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)
def receive (handle : A) (key : ℝ) (serial : Nat) (snap : Body T) (front : ProxyCalendar.Fire→Cut ℝ)
    (store : Storage n ℝ≥0) (s : Bank n b) :=
  let fire := ClosedPhysicalRoot.event ports handle key serial
  let out := NativePassiveDeltas.deliver addr dispatch handle fire snap front store
  (out,collect addr owner out.receipts s)

theorem delivered (handle : A) (key : ℝ) (serial : Nat) (snap : Body T) (front : ProxyCalendar.Fire→Cut ℝ)
    (store : Storage n ℝ≥0) (sync : store.view addr=snap.bank) (s : Bank n b) (good : Good owner s) :
    let fire := ClosedPhysicalRoot.event ports handle key serial
    let out := receive addr owner dispatch handle key serial snap front store s
    let actual := (rows.deliver fire front snap).1
    Good owner out.2 ∧ out.1.storage.view addr=actual.bank ∧ volume out.2≤volume s+out.1.receipts.length ∧
      ∀x j,owner (addr.slot x)=some j → actual.bank.raw x≠snap.bank.raw x → addr.slot x∈out.2.pending.get j := by
  intro fire out actual
  have sent := NativePassiveDeltas.deliver_exact addr dispatch handle key serial snap front store sync
  have added := collected addr owner out.1.receipts s good
  refine ⟨added.1,sent.valid.trans (congrArg (fun b : Body T × List ScalarExecution.Proposal => b.1.bank) sent.physical),added.2.1,?_⟩
  intro x j owned changed
  apply (added.2.2 _ _).mpr
  apply Or.inr
  refine ⟨⟨x,?_,rfl⟩,owned⟩
  by_contra absent
  exact changed ((congrArg (fun b : Body T × List ScalarExecution.Proposal => b.1.bank.raw x) sent.physical).symm.trans (sent.raw x absent))

end UndirectedSSSP.NativeSoftBodyNotifications
