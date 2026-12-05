import NativeSoftBodyFirstProxy

/-! A presently warm, nonempty, positive-width bin with a recorded
header has a master proxy. At a suspended occurrence only its own bin
may be absent. -/
noncomputable section
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeSoftBodyWarmCoverage
open NativeSoftBodyFusedDonor (State Good)
open NativeSoftBodyFusedLedger (Sound)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyWarmOpenings (Header)
open NativeSoftBodyFusedIntake (GroupRow)
open NativeWarmResidency (Entry)
open NativeDonorBank (read_set)
open HandledHeap (liveSet)

variable (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (dir : Directory n m) (cur : WarmCursor.Cursor)

def Required (i : Fin m) : Prop :=
  (dir.rows.get i).depth≤cur.previous ∧ (0<(dir.rows.get i).width) ∧
    ∃h,NativeSoftBodyFusedIntake.read owners headers (dir.rows.get i)=some h

def Covered (locked : Option (Fin m)) (s : State n m) : Prop :=
  ∀i,locked≠some i → Required owners headers dir cur i → 0<(s.world.donors.bins.get i).count →
    (s.master.slots.get i).isSome=true

theorem initial (tree : MarkTree.Tree ℝ) (tickets : Fin n→MarkTree.Site tree) (base : Nat) :
    Covered owners headers dir cur none (NativeSoftBodyFusedIntake.initial tree tickets base m) := by
  intro i _ _ positive
  simp [NativeSoftBodyFusedIntake.initial,NativeBodyDonors.initial,NativeDonorBank.empty,Vector.get] at positive

theorem suspended (s : State n m) (ok : Covered owners headers dir cur none s) (i : Fin m) :
    Covered owners headers dir cur (some i) s := fun j _ => ok j (by simp)

private theorem preserved (s : NativeWarmCharges.Store m) (a : Fin m) (z : ℝ) (i : Fin m) :
    ((NativeWarmCharges.step m s ⟨a,.offer z⟩).state.slots.get i).isSome=(s.slots.get i).isSome := by
  change ((NativeDonorBank.set s.slots a (NativeWarmCharges.choose (s.slots.get a) (.offer z)).1).get i).isSome=_
  rw [read_set]
  by_cases eq : i=a
  · subst i;rw [if_pos rfl];cases s.slots.get a <;> rfl
  · rw [if_neg eq]

structure RawStep (s t : State n m) (x : Fin n) : Prop where
  master : ∀i,(t.master.slots.get i).isSome=(s.master.slots.get i).isSome
  counts : ∀i,(t.world.donors.bins.get i).count=(s.world.donors.bins.get i).count ∨
    t.world.donors.position.get x=some i

private theorem noop (s : State n m) (x : Fin n) : RawStep s s x :=
  ⟨fun _ => rfl,fun _ => .inl rfl⟩

private theorem binCount (bin : NativeDonorBank.Bin n ℝ) (x : Fin n) (z : ℝ) :
    (NativeSoftBodyPriorityUpdates.lower bin x z).1.count=bin.count := by
  unfold NativeSoftBodyPriorityUpdates.lower
  split
  · rfl
  · split <;> rfl

private theorem attach (s : State n m) (a : Fin m) (x : Fin n) (z : ℝ) :
    RawStep s (NativeSoftBodyFusedIntake.attach s a x z).state x := by
  by_cases yes : NativeDonorBank.allowed s.world.donors s.world.routes a x=true
  · simp only [NativeSoftBodyFusedIntake.attach,yes,ite_true]
    refine ⟨fun i => preserved s.master a z i,?_⟩
    intro i
    by_cases same : i=a
    · subst i;right
      simp [NativeBodyDonors.step,NativeDonorBank.attach,yes,read_set]
    · left
      simp [NativeBodyDonors.step,NativeDonorBank.attach,yes,read_set,same]
  · simpa only [NativeSoftBodyFusedIntake.attach,if_neg yes] using noop s x

theorem submit (s : State n m) (x : Fin n) (z : ℝ) :
    RawStep s (NativeSoftBodyFusedRoster.submit dir s x z).state x := by
  cases pos : s.world.donors.position.get x with
  | none =>
    simp only [NativeSoftBodyFusedRoster.submit,NativeSoftBodyFusedIntake.offer,NativeSoftBodyPriorityUpdates.offer,pos]
    cases at_ : dir.membership.get x with
    | none => exact noop s x
    | some i => exact attach s i x z
  | some a =>
    simp only [NativeSoftBodyFusedRoster.submit,NativeSoftBodyFusedIntake.offer,
      NativeSoftBodyPriorityUpdates.offer,pos,NativeSoftBodyPriorityUpdates.resident]
    refine ⟨fun i => preserved s.master a z i,?_⟩
    intro i
    left
    change ((NativeDonorBank.set s.world.donors.bins a (NativeSoftBodyPriorityUpdates.lower (s.world.donors.bins.get a) x z).1).get i).count=_
    rw [read_set]
    by_cases same : i=a
    · subst i;rw [if_pos rfl];exact binCount _ _ _
    · rw [if_neg same]

theorem installedWorld (s : State n m) (i : Fin m) :
    (NativeSoftBodyFusedIntake.install owners headers dir.rows s i).state.world=s.world := by
  cases hdr : NativeSoftBodyFusedIntake.read owners headers (dir.rows.get i) <;>
    cases val : NativeWarmInstall.minimum (s.world.donors.bins.get i) <;>
    by_cases wide : 0<(dir.rows.get i).width <;>
    simp only [NativeSoftBodyFusedIntake.install,hdr,val,wide,ite_true,ite_false] <;> rfl

theorem others (s : State n m) (i j : Fin m) (ne : j≠i) :
    ((NativeSoftBodyFusedIntake.install owners headers dir.rows s i).state.master.slots.get j)=s.master.slots.get j := by
  cases hdr : NativeSoftBodyFusedIntake.read owners headers (dir.rows.get i) <;>
    cases val : NativeWarmInstall.minimum (s.world.donors.bins.get i) <;>
    by_cases wide : 0<(dir.rows.get i).width <;>
    simp only [NativeSoftBodyFusedIntake.install,hdr,val,wide,ite_true,ite_false] <;> try rfl
  change (NativeDonorBank.set s.master.slots i _).get j=_
  rw [read_set,ite_eq_right ne]

theorem remains (s : State n m) (i j : Fin m) (prior : (s.master.slots.get j).isSome=true) :
    ((NativeSoftBodyFusedIntake.install owners headers dir.rows s i).state.master.slots.get j).isSome=true := by
  by_cases eq : j=i
  · subst j
    cases hdr : NativeSoftBodyFusedIntake.read owners headers (dir.rows.get i) <;>
      cases val : NativeWarmInstall.minimum (s.world.donors.bins.get i) <;>
      by_cases wide : 0<(dir.rows.get i).width <;>
      simp only [NativeSoftBodyFusedIntake.install,hdr,val,wide,ite_true,ite_false] <;> try exact prior
    change ((NativeDonorBank.set s.master.slots i (NativeWarmCharges.choose (s.master.slots.get i) _).1).get i).isSome=true
    rw [read_set,ite_eq_left rfl]
    cases stored : s.master.slots.get i with
    | none => simp [stored] at prior
    | some e => rfl
  · rw [others owners headers dir s i j eq]
    exact prior

private theorem minimum (s : State n m) (good : NativeBodyDonors.Good s.world) (i : Fin m) (stock : 0<(s.world.donors.bins.get i).count) :
    ∃v,NativeWarmInstall.minimum (s.world.donors.bins.get i)=some v := by
  let bin := s.world.donors.bins.get i
  have local_ := good.bank.local_ i
  have exists_ : ∃x,x∈liveSet bin.donor.forest := Finset.card_pos.mp (by rw [local_.count];exact stock)
  obtain ⟨x,live⟩ := exists_
  have on : bin.donor.forest.live.get x=true := by simpa [liveSet] using live
  obtain ⟨z,key⟩ := (local_.valid.keyLive x).mp on
  have least := local_.valid.minimum
  change HandledHeap.Minimum bin.donor.key bin.donor.minimum at least
  cases found : bin.donor.minimum with
  | none =>
    rw [found] at least
    have missing : bin.donor.key.get x=none := least x
    rw [missing] at key
    contradiction
  | some y =>
    rw [found] at least
    obtain ⟨v,hit,_⟩ := least
    exact ⟨v,by change bin.donor.minimum.bind _=some v;rw [found];exact hit⟩

theorem opened (s : State n m) (good : NativeBodyDonors.Good s.world) (i : Fin m) (request : Required owners headers dir cur i)
    (stock : 0<(s.world.donors.bins.get i).count) :
    ((NativeSoftBodyFusedIntake.install owners headers dir.rows s i).state.master.slots.get i).isSome=true := by
  obtain ⟨_,wide,h,saved⟩ := request
  obtain ⟨v,seen⟩ := minimum s good i stock
  simp only [NativeSoftBodyFusedIntake.install,saved,seen,wide,ite_true]
  change ((NativeDonorBank.set s.master.slots i (NativeWarmCharges.choose (s.master.slots.get i) _).1).get i).isSome=true
  rw [read_set,if_pos rfl]
  cases s.master.slots.get i <;> rfl

theorem offered (s : State n m) (good : Sound dir.rows s) (old : Covered owners headers dir cur none s)
    (x : Fin n) (z : ℝ) :
    Covered owners headers dir cur none (NativeSoftBodyFirstProxy.resting owners headers dir cur s x z).state := by
  let mid := (NativeSoftBodyFusedRoster.submit dir s x z).state
  have advanced := submit dir s x z
  have valid := (NativeSoftBodyFusedLedger.offer dir s good x z).1
  intro i quiet request occupied
  by_cases prior : 0<(s.world.donors.bins.get i).count
  · have existing := (advanced.master i).trans (old i quiet request prior)
    cases pick : (NativeSoftBodyFirstProxy.select dir cur s (NativeSoftBodyFusedRoster.submit dir s x z).state x).group with
    | none => simpa only [NativeSoftBodyFirstProxy.resting,pick] using existing
    | some j => simpa only [NativeSoftBodyFirstProxy.resting,pick] using remains owners headers dir mid j i existing
  · have empty : (s.world.donors.bins.get i).count=0 := Nat.eq_zero_of_not_pos prior
    have after : (NativeSoftBodyFirstProxy.resting owners headers dir cur s x z).state.world=mid.world := by
      cases pick : (NativeSoftBodyFirstProxy.select dir cur s (NativeSoftBodyFusedRoster.submit dir s x z).state x).group with
      | none => simp only [NativeSoftBodyFirstProxy.resting,pick,mid]
      | some j => simpa only [NativeSoftBodyFirstProxy.resting,pick] using installedWorld owners headers dir mid j
    rw [after] at occupied
    have arrived : mid.world.donors.position.get x=some i :=
      (advanced.counts i).resolve_left (fun eq => by
        change (mid.world.donors.bins.get i).count=(s.world.donors.bins.get i).count at eq
        omega)
    have born := NativeSoftBodyFirstProxy.first dir cur s good x z i empty arrived request.1
    change (NativeSoftBodyFirstProxy.select dir cur s (NativeSoftBodyFusedRoster.submit dir s x z).state x).group=some i at born
    simp only [NativeSoftBodyFirstProxy.resting,born]
    exact opened owners headers dir cur mid valid.good.world i request occupied

theorem expired (s : State n m) (sound : Sound dir.rows s) (i : Fin m) (cap : NativeCuts.Cut ℝ)
    (region : NativeOwnerLedger.Interval) (test : Fin n→ℝ→Bool) (xs : List (NativeSoftBodyLiveTransfer.Offer n))
    (kept : Covered owners headers dir cur (some i) s) :
    let active := NativeSoftBodyMatchedInbox.receive s i cap region test xs
    let final := NativeSoftBodyMatchedDonor.close owners headers dir.rows s i region active
    Covered owners headers dir cur none final.state := by
  let active := NativeSoftBodyMatchedInbox.receive s i cap region test xs
  let done_ := NativeSoftBodyLiveTransfer.finish s.world i region active.donor
  let mid : State n m := ⟨done_.world,active.detached.state⟩
  let final := NativeSoftBodyFusedIntake.install owners headers dir.rows mid i
  have valid : NativeBodyDonors.Good final.state.world :=
    (NativeSoftBodyMatchedDonor.paid owners headers dir.rows s sound i cap region test xs).1.good.world
  have after : final.state.world=mid.world := installedWorld owners headers dir mid i
  have detached : active.detached=NativeWarmCharges.step m s.master ⟨i,.detach⟩ := by
    unfold active NativeSoftBodyMatchedInbox.receive
    rw [NativeSoftBodyMatchedDonor.received];rfl
  change Covered owners headers dir cur none final.state
  intro j _ request stock
  rw [after] at stock valid
  by_cases eq : j=i
  · subst j
    exact opened owners headers dir cur mid valid i request stock
  · rw [show final.state.master.slots.get j=mid.master.slots.get j from others owners headers dir mid i j eq]
    have same : mid.master.slots.get j=s.master.slots.get j := by
      change active.detached.state.slots.get j=_
      rw [detached]
      change (NativeDonorBank.set s.master.slots i _).get j=_
      rw [read_set,if_neg eq]
    rw [same]
    apply kept j (fun e => eq (Option.some.inj e).symm) request
    have old : (mid.world.donors.bins.get j).count=(s.world.donors.bins.get j).count := by
      change ((NativeDonorBank.set s.world.donors.bins i _).get j).count=_
      rw [read_set,if_neg eq]
    exact old ▸ stock

end UndirectedSSSP.NativeSoftBodyWarmCoverage
