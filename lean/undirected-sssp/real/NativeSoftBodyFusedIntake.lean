import NativeSoftBodyFusedDonor

/-! Install proxies from the first physical clock header and the handled
donor's actual minimum. Resident decreases and attempted new registrations
operate on the same bank and master that the physical hook polls. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedIntake
open NativeSoftBodyFusedDonor (State Good Synced potential Page interval)
open NativeSoftBodyPriorityUpdates (Least)
open NativeWarmCharges (energy)
open NativeDonorBank (set read_set)
open NativeWarmPaths (Spine)
open MarkTree (Site)

def initial (tree : MarkTree.Tree ℝ) (ticket : Fin n → Site tree) (base m : Nat) : State n m :=
  ⟨NativeBodyDonors.initial (NativeCutPatches.index tree) ticket base m ℝ,NativeWarmCharges.empty m⟩

theorem started (tree : MarkTree.Tree ℝ) (ticket : Fin n → Site tree) (base m : Nat) :
    Good (initial tree ticket base m) ∧ Synced (initial tree ticket base m) := by
  refine ⟨⟨NativeBodyDonors.initial_good ..,NativeWarmCharges.empty_good m⟩,?_⟩
  intro i e seen
  simp [initial,NativeWarmCharges.empty,Vector.get] at seen

structure GroupRow where
  slot : Nat
  left : Bool
  depth : Nat
  width : ℝ

def row (v : NativeVirtualTree.View g) (p : Spine v.tree) (t : NativeSoftBodyFusedHook.Target p) :=
  let descriptor := NativeSoftBodyFusedRegions.describe v (NativeCutPatches.index g) t.group t.site
  (⟨descriptor.range.middle,NativeWarmHook.side t.group,p.position t.site,NativeWarmHook.pitch t.group⟩ : GroupRow)

def page (v : NativeVirtualTree.View g) (p : Spine v.tree) (targets : Vector (NativeSoftBodyFusedHook.Target p) m)
    (tickets : Vector (Site v.tree) n) (base : Nat) : Page n m :=
  ⟨targets.map (fun t => interval t.group (NativeCutPatches.index v.tree) base),
    tickets.map (fun t => NativeClockLCA.offset (v.site t))⟩

def read (dir : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (r : GroupRow) :=
  dir[r.slot]?.bind fun id => headers.headers.toArray[id]?.join

theorem read_exact (dir : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (r : GroupRow)
    (i : Fin room) (owner : dir[r.slot]?=some i.val) : read dir headers r=headers.headers.get i := by
  simp [read,owner,i.isLt,Vector.get]

structure Change (n m : Nat) where
  state : State n m
  work : Nat
  installs : Nat

def issue (s : State n m) (i : Fin m) (r : GroupRow) (h : NativeSoftBodyWarmOpenings.Header) (v : ℝ) : Change n m :=
  let entry := NativeSoftBodyWarmOpenings.resident h r.left r.depth r.width v .tentative
  let out := NativeWarmCharges.step m s.master ⟨i,.install entry⟩
  ⟨⟨s.world,out.state⟩,out.work+1,out.installs⟩

def install (dir : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (group : Vector GroupRow m)
    (s : State n m) (i : Fin m) : Change n m :=
  let r := group.get i
  match read dir headers r,NativeWarmInstall.minimum (s.world.donors.bins.get i) with
  | some h,some v => if 0<r.width then issue s i r h v else ⟨s,1,0⟩
  | _,_ => ⟨s,1,0⟩

theorem minimum (s : State n m) (good : Good s) (i : Fin m) (v : ℝ)
    (seen : NativeWarmInstall.minimum (s.world.donors.bins.get i)=some v) :
    Least (s.world.donors.bins.get i) v := by
  let bin := s.world.donors.bins.get i
  have least := (good.world.bank.local_ i).valid.minimum
  cases x : bin.donor.minimum with
  | none => simp [NativeWarmInstall.minimum,←show bin=s.world.donors.bins.get i from rfl,x] at seen
  | some t =>
    change HandledHeap.Minimum bin.donor.key bin.donor.minimum at least
    rw [x] at least
    obtain ⟨w,key,small⟩ := least
    have found : bin.donor.key.get t=some v := by
      change bin.donor.minimum.bind (fun y => bin.donor.key.get y)=some v at seen
      simpa [x] using seen
    obtain rfl := Option.some.inj (key.symm.trans found)
    exact ⟨⟨t,key⟩,small⟩

structure Paid (s : State n m) (out : Change n m) : Prop where
  valid : Good out.state
  matched : Synced out.state
  charged : out.work+potential out.state≤potential s+32+NativeWarmCharges.unit m*(3*out.installs)

private theorem issued (s : State n m) (good : Good s) (matched : Synced s) (i : Fin m)
    (r : GroupRow) (h : NativeSoftBodyWarmOpenings.Header) (v : ℝ) (small : Least (s.world.donors.bins.get i) v)
    (pos : 0<r.width) : Paid s (issue s i r h v) := by
  let entry := NativeSoftBodyWarmOpenings.resident h r.left r.depth r.width v .tentative
  let a : NativeWarmCharges.Action m := ⟨i,.install entry⟩
  let out := NativeWarmCharges.step m s.master a
  obtain ⟨ok,work⟩ := NativeWarmCharges.step_paid good.master a m
    (by simpa using Finset.card_le_univ (HandledHeap.liveSet s.master.master.forest))
    (by change NativeWarmCharges.Admissible (s.master.slots.get i) (.install entry)
        cases s.master.slots.get i <;> first | exact pos | trivial)
  refine ⟨⟨good.world,ok⟩,?_,?_⟩
  · intro j e seen
    change (set s.master.slots i (NativeWarmCharges.choose (s.master.slots.get i) (.install entry)).1).get j=some e at seen
    rw [read_set] at seen
    by_cases eq : j=i
    · subst j
      rw [ite_eq_left rfl] at seen
      cases old : s.master.slots.get i with
      | none => simp [old,NativeWarmCharges.choose] at seen; cases seen; exact small
      | some prev => simp [old,NativeWarmCharges.choose] at seen; cases seen; exact matched _ _ old
    · exact matched _ _ (by simpa [eq] using seen)
  · change out.work+energy m out.state≤energy m s.master+31+NativeWarmCharges.unit m*(3*out.installs) at work
    change out.work+1+(NativeDonorBank.potential s.world.donors+energy m out.state)≤
      NativeDonorBank.potential s.world.donors+energy m s.master+32+NativeWarmCharges.unit m*(3*out.installs)
    omega

theorem installed (dir : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (rows : Vector GroupRow m)
    (s : State n m) (good : Good s) (matched : Synced s) (i : Fin m) : Paid s (install dir headers rows s i) := by
  have keep : Paid s ⟨s,1,0⟩ := ⟨good,matched,by simp; omega⟩
  cases hdr : read dir headers (rows.get i) <;> cases val : NativeWarmInstall.minimum (s.world.donors.bins.get i) with
  | none => simpa only [install,hdr,val] using keep
  | some v =>
    simp only [install,hdr,val]
    first | exact keep | split <;> first | exact keep | exact issued s good matched i _ _ _ (minimum _ good _ _ val) (by assumption)

def attach (s : State n m) (i : Fin m) (x : Fin n) (v : ℝ) : Change n m :=
  if NativeDonorBank.allowed s.world.donors s.world.routes i x then
    let out := NativeBodyDonors.step s.world (.enter i x v)
    let update := NativeWarmCharges.step m s.master ⟨i,.offer v⟩
    ⟨⟨out.world,update.state⟩,out.work+update.work+1,0⟩
  else ⟨s,1,0⟩

private theorem smaller (e : NativeWarmResidency.Entry) (v : ℝ) :
    (e.reduce v).minimum=min v e.minimum := by
  by_cases cheap : v<e.minimum
  · simp [NativeWarmResidency.Entry.reduce,cheap,min_eq_left cheap.le]
  · simp [NativeWarmResidency.Entry.reduce,cheap,min_eq_right (le_of_not_gt cheap)]

private theorem inserted (bin : NativeDonorBank.Bin n ℝ) (x : Fin n) (v : ℝ) (fresh : bin.donor.key.get x=none)
    (p : ℝ) (low : Least bin p) (parent : Nat) :
    Least {bin with donor:=HandledHeap.insert bin.donor x v,count:=bin.count+1,parent:=parent} (min v p) := by
  have key (j : Fin n) : (HandledHeap.insert bin.donor x v).key.get j=if j=x then some v else bin.donor.key.get j :=
    read_set bin.donor.key x j (some v)
  refine ⟨?_,?_⟩
  · by_cases pick : v≤p
    · exact ⟨x,by rw [key,ite_eq_left rfl,min_eq_left pick]⟩
    · obtain ⟨y,hit⟩ := low.1
      have ne : y≠x := by intro eq; subst y; rw [fresh] at hit; contradiction
      exact ⟨y,by rw [key,ite_eq_right ne,min_eq_right (le_of_not_ge pick),hit]⟩
  · intro y k written
    change (HandledHeap.insert bin.donor x v).key.get y=some k at written
    rw [key] at written
    by_cases eq : y=x
    · rw [ite_eq_left eq] at written
      exact (Option.some.inj written) ▸ min_le_left _ _
    · exact (min_le_right _ _).trans (low.2 y k (by simpa [eq] using written))

theorem attached (s : State n m) (good : Good s) (matched : Synced s) (i : Fin m) (x : Fin n) (v : ℝ) :
    let out := attach s i x v
    Good out.state ∧ Synced out.state ∧ out.work+potential out.state≤potential s+47 ∧
      out.state.world.routes=s.world.routes := by
  by_cases accepted : NativeDonorBank.allowed s.world.donors s.world.routes i x=true
  · let bank := NativeDonorBank.attach s.world.donors s.world.routes i x v
    let update := NativeWarmCharges.step m s.master ⟨i,.offer v⟩
    obtain ⟨bankOK,bankPaid⟩ := NativeDonorBank.attach_valid good.world.bank i x v
    have free : s.world.donors.position.get x=none := by
      have cond := accepted
      simp [NativeDonorBank.allowed] at cond
      exact cond.1.1
    have fresh : (s.world.donors.bins.get i).donor.key.get x=none := by
      cases seen : (s.world.donors.bins.get i).donor.key.get x with
      | none => rfl
      | some w =>
        have live := ((good.world.bank.local_ i).valid.keyLive x).mpr ⟨w,seen⟩
        have placed := (good.world.bank.position i x).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,live⟩)
        simp [free] at placed
    have cost := NativeWarmCharges.step_paid good.master (⟨i,.offer v⟩ : NativeWarmCharges.Action m) m
      (by simpa using Finset.card_le_univ (HandledHeap.liveSet s.master.master.forest))
      (by cases s.master.slots.get i <;> trivial)
    have paid := cost.2
    have no : update.installs=0 := by
      change (NativeWarmCharges.choose (s.master.slots.get i) (.offer v)).2=0
      cases s.master.slots.get i <;> rfl
    change update.work+energy m update.state≤energy m s.master+31+NativeWarmCharges.unit m*(3*update.installs) at paid
    simp only [no,Nat.mul_zero,Nat.add_zero] at paid
    simp only [attach,accepted,ite_true]
    refine ⟨⟨⟨bankOK,good.world.names,good.world.counts⟩,cost.1⟩,?_,?_,rfl⟩
    · intro j e seen
      change (set s.master.slots i (NativeWarmCharges.choose (s.master.slots.get i) (.offer v)).1).get j=some e at seen
      change Least (bank.bins.get j) e.minimum
      simp only [bank,NativeDonorBank.attach,accepted,ite_true,read_set] at seen ⊢
      by_cases eq : j=i
      · subst j
        rw [ite_eq_left rfl] at seen ⊢
        cases old : s.master.slots.get i with
        | none => simp [old,NativeWarmCharges.choose] at seen
        | some prior =>
          obtain rfl : prior.reduce v=e := Option.some.inj (by simpa only [old,NativeWarmCharges.choose] using seen)
          rw [smaller]
          exact inserted _ x v fresh _ (matched _ _ old) _
      · rw [ite_eq_right eq]
        exact matched _ _ (by simpa only [ite_eq_right eq] using seen)
    · change 1+update.work+1+(NativeDonorBank.potential bank+energy m update.state)≤
        NativeDonorBank.potential s.world.donors+energy m s.master+47
      change NativeDonorBank.potential bank≤NativeDonorBank.potential s.world.donors+14 at bankPaid
      omega
  · simp only [attach,ite_eq_right accepted]
    exact ⟨good,matched,by omega,trivial⟩

def offer (s : State n m) (x : Fin n) (v : ℝ) :=
  let out := NativeSoftBodyPriorityUpdates.offer ⟨s.world.donors,s.master⟩ x v
  ((⟨{s.world with donors:=out.state.donors},out.state.warm⟩ : State n m),out.unplaced,out.work)

theorem offered (s : State n m) (good : Good s) (matched : Synced s) (x : Fin n) (v : ℝ) :
    let out := offer s x v
    Good out.1 ∧ Synced out.1 ∧ out.2.2+potential out.1≤potential s+90 := by
  let joint : NativeSoftBodyPriorityUpdates.State n m := ⟨s.world.donors,s.master⟩
  have ready : NativeSoftBodyPriorityUpdates.Good s.world.routes joint := ⟨good.world.bank,good.master⟩
  obtain ⟨valid,paid⟩ := NativeSoftBodyPriorityUpdates.offer_paid ready x v
  exact ⟨⟨⟨valid.1,good.world.names,good.world.counts⟩,valid.2⟩,
    NativeSoftBodyPriorityUpdates.offer_synced ready matched x v,paid⟩

end UndirectedSSSP.NativeSoftBodyFusedIntake
