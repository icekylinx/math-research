import NativePreparedQuotedCoordinates

/-! Read the passive port and price from the configured physical family.
Paid predecessor tests include roots outside the current job, whose
fallback addresses coincide. Coordinate separation is derived explicitly. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativePreparedQuotedPayments
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeOldRegistration (test)
open OrderedCuts (Location original)
open ProxyCalendar.ObservedForest (barrier)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (cfg : NativePreparedQuotedLayout.Configuration q p D)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "T" => NativeRoles.table (geometry q p)
local notation "point" => cfg.family.clock
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

theorem ticket (j : J) (listed : j∈(L).jobs) (a : H) :
    j.original.location.ports.ticket a=a := by
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,has,rfl⟩ := (NativeFiberJobs.shape ..).mp found
  rfl

theorem home (j : J) (listed : j∈(L).jobs) (a : H) :
    j.original.location.ports.ticketRoot a=(point a).tree := by
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,has,rfl⟩ := (NativeFiberJobs.shape ..).mp found
  rfl

theorem price (j : J) (listed : j∈(L).jobs) (a : H) (z : ℝ≥0) :
    j.original.location.ports.adjust a z=NativeCopiedRows.adjust T cfg.family.bottom a z := by
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,has,rfl⟩ := (NativeFiberJobs.shape ..).mp found
  rfl

private theorem zero {t : NativeCappedForest.ClockTree} (x : MarkTree.Site t) :
    barrier x x=0 := by
  induction x <;> simp_all [barrier]

theorem outside (j : J) (listed : j∈(L).jobs) (a b : H)
    (away : (point a).tree≠j.original.id) (other : (point b).tree≠j.original.id) :
    barrier (j.original.location.address a) (j.original.location.address b)=0 := by
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,has,rfl⟩ := (NativeFiberJobs.shape ..).mp found
  change (point a).tree≠i.val at away
  change (point b).tree≠i.val at other
  change barrier (NativeFiberJobs.address cfg.family i a) (NativeFiberJobs.address cfg.family i b)=0
  unfold NativeFiberJobs.address
  change barrier (if h : (point a).tree=i.val then _ else _)
    (if h : (point b).tree=i.val then _ else _)=0
  rw [dite_eq_right away,dite_eq_right other,zero]

theorem address_original (j : J) (listed : j∈(L).jobs) (a b : H)
    (atA : (point a).tree=j.original.id) (atB : (point b).tree=j.original.id)
    (equal : j.original.location.address a=j.original.location.address b) :
    original (point a)=original (point b) := by
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,has,rfl⟩ := (NativeFiberJobs.shape ..).mp found
  change (point a).tree=i.val at atA
  change (point b).tree=i.val at atB
  change NativeFiberJobs.address cfg.family i a=NativeFiberJobs.address cfg.family i b at equal
  unfold NativeFiberJobs.address at equal
  change (if h : (point a).tree=i.val then _ else _)=(if h : (point b).tree=i.val then _ else _) at equal
  rw [dite_eq_left atA,dite_eq_left atB] at equal
  have decode {ts : Nat→NativeCappedForest.ClockTree} (x y : Location ts) (i : Nat)
      (ax : x.tree=i) (bx : y.tree=i)
      (same : ((congrArg ts ax) ▸ x.site)=((congrArg ts bx) ▸ y.site)) : original x=original y := by
    rcases x with ⟨u,x⟩
    rcases y with ⟨v,y⟩
    change u=i at ax
    change v=i at bx
    subst u
    subst v
    change x=y at same
    subst y
    rfl
  exact decode _ _ _ atA atB equal

theorem apart (j : J) (listed : j∈(L).jobs) (a b : H)
    (atA : (point a).tree=j.original.id) (atB : (point b).tree=j.original.id)
    (different : original (point a)≠original (point b)) :
    j.original.location.address a≠j.original.location.address b :=
  fun eq => different (address_original q p D cfg j listed a b atA atB eq)

theorem predecessor (j : J) (listed : j∈(L).jobs) (a b : H) (pa pb : ℝ≥0)
    (fee : ℝ) (nonnegative : 0≤fee) (clock : test fee (point a) (point b)=true)
    (funded : NativeCopiedRows.adjust T cfg.family.bottom a pa+fee≤
      NativeCopiedRows.adjust T cfg.family.bottom b pb) :
    j.original.location.ports.ticketRoot a<j.original.location.ports.ticketRoot b ∨
      (j.original.location.ports.ticketRoot a=j.original.location.ports.ticketRoot b ∧
        j.original.location.ports.adjust a pa+
          barrier (j.original.location.address (j.original.location.ports.ticket a))
            (j.original.location.address (j.original.location.ports.ticket b))≤
          j.original.location.ports.adjust b pb) := by
  simp only [home q p D cfg j listed,price q p D cfg j listed,ticket q p D cfg j listed]
  by_cases same : (point a).tree=(point b).tree
  · right
    refine ⟨same,?_⟩
    have bound : barrier (j.original.location.address a) (j.original.location.address b)≤fee := by
      by_cases atRoot : (point a).tree=j.original.id
      · exact NativePreparedQuotedCoordinates.paid_at q p D cfg j listed a b atRoot
          (same.symm.trans atRoot) fee nonnegative clock
      · rw [outside q p D cfg j listed a b atRoot (fun h => atRoot (same.trans h))]
        exact nonnegative
    exact (add_le_add_right bound _).trans funded
  · left
    simpa only [test,dite_eq_right same,decide_eq_true_eq] using clock

end UndirectedSSSP.NativePreparedQuotedPayments
