import NativeBaseJobs
import NativeCopiedProxyTimes
import NativeOldFibers

/-! Build the calibrated paid-callback executor directly on a numbered
multi-copy forest. Each emitted root traverses its own tree to collect
the live real callbacks. Their dense names are checked against the
integer root and DFS rank of the actual fiber. Passive tickets keep
their own banks while referring to the corresponding base clock. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeFiberJobs
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeRoles (Address Table)
open NativeCopiedRows (Copy Placement)
open NativeOldRegistration (Fibers base)
open NativeCopiedSolve (Layout)
open NativeCopiedAdmission (Covers Ordered)
open MarkTree (Site)
open OrderedCuts (Location rank)
open WindowExhaustion (Sites)
open CompleteNativeGrid (PositiveWidths)

variable {n m b c r : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {p : Parameters}

structure Family (n c r : Nat) where
  trees : Nat → MarkTree.Tree ℝ
  fibers : Fibers n c trees
  live : Copy n c → Bool
  scope : Copy n c → Nat
  bottom : Copy n c → ℝ
  names : (i : Fin r) → Site (trees i.val) → Option (Copy n c)
  widths : ∀ i : Fin r, PositiveWidths (trees i.val)
  /-- The callback can move while its original registration anchor stays
  in the same physical tree. -/
  clock : Copy n c → Location trees := fun a => fibers.location (base a.role) a.slot

variable (D : Family n c r)

abbrev point (a : Copy n c) := D.clock a

def placement : Placement n c := ⟨D.live,fun a => (point D a).tree,D.scope⟩

def address (i : Nat) (a : Copy n c) : Site (D.trees i) :=
  if home : (point D a).tree = i then (congrArg D.trees home) ▸ (point D a).site else MarkTree.root _

def handle (data : Table n b) (i : Fin r) (u : Site (D.trees i.val)) : Option (Copy n c) :=
  (D.names i u).filter fun a => D.live a && NativeBaseJobs.real data a.role &&
    decide (OrderedCuts.original (point D a) = (i.val,rank u))

theorem handle_iff (data : Table n b) (i : Fin r) (u : Site (D.trees i.val)) (a : Copy n c) :
    handle D data i u = some a ↔ D.names i u = some a ∧ D.live a = true ∧ NativeBaseJobs.real data a.role = true ∧
      OrderedCuts.original (point D a) = (i.val,rank u) := by
  cases read : D.names i u with
  | none => simp [handle,read]
  | some x =>
    by_cases same : x = a
    · subst x
      simp [handle,read,and_assoc]
    · simp [handle,read,Option.filter,same]

theorem rank_injective (t : MarkTree.Tree ℝ) : Function.Injective (rank (g := t)) := by
  induction t with
  | vertex => intro x y _; cases x; cases y; rfl
  | join l h r il ir =>
    intro x y equal
    cases x with
    | left a =>
      cases y with
      | left b => exact congrArg Site.left (il equal)
      | right b =>
        have first := OrderedCuts.rank_lt a
        change rank a = rank.lpack l + rank b at equal
        omega
    | right a =>
      cases y with
      | left b =>
        have first := OrderedCuts.rank_lt b
        change rank.lpack l + rank a = rank b at equal
        omega
      | right b =>
        change rank.lpack l + rank a = rank.lpack l + rank b at equal
        exact congrArg Site.right (ir (Nat.add_left_cancel equal))

private theorem same_address (trees : Nat → MarkTree.Tree ℝ) (loc : Location trees) (i : Nat)
    (pos : Site (trees i)) (eq : OrderedCuts.original loc = (i,rank pos)) :
    (if h : loc.tree = i then (congrArg trees h) ▸ loc.site else MarkTree.root _) = pos := by
  obtain ⟨j,a⟩ := loc
  obtain ⟨root,atRank⟩ := Prod.mk.inj eq
  subst i
  simpa only [dite_true] using rank_injective _ atRank

theorem inverse (data : Table n b) (i : Fin r) (u : Site (D.trees i.val)) (a : Copy n c)
    (read : handle D data i u = some a) : address D i.val a = u :=
  same_address D.trees (point D a) i.val u ((handle_iff D data i u a).mp read).2.2.2

private def combine {A : Type*} : Option (Sites A) → Option (Sites A) → Option (Sites A)
  | none, r => r
  | l, none => l
  | some l, some r => some (.children l r)

private def contains {A : Type*} (o : Option (Sites A)) (a : A) := ∃ s, o=some s ∧ s.Owns a

private theorem combined {A : Type*} (l r : Option (Sites A)) (a : A) :
    contains (combine l r) a ↔ contains l a ∨ contains r a := by
  cases l <;> cases r <;> simp [combine,contains,Sites.Owns]

def roster {A : Type*} : (t : MarkTree.Tree ℝ) → (Site t → Option A) → Option (Sites A)
  | .vertex b, names => (names (.vertex b)).map Sites.leaf
  | .join l _ r, names => combine (roster l (fun x => names (.left x))) (roster r (fun x => names (.right x)))

private theorem roster_iff {A : Type*} (t : MarkTree.Tree ℝ) (names : Site t → Option A) (a : A) :
    contains (roster t names) a ↔ ∃ u, names u = some a := by
  induction t with
  | vertex b =>
    cases read : names (.vertex b) with
    | none =>
      constructor
      · simp [contains,roster,read]
      · rintro ⟨u,h⟩; cases u; simp [read] at h
    | some x =>
      constructor
      · intro owns
        have same : a=x := by simpa [contains,roster,read,Sites.Owns] using owns
        exact ⟨.vertex b,same ▸ read⟩
      · rintro ⟨u,h⟩; cases u
        have eq := Option.some.inj (read.symm.trans h)
        simp [contains,roster,read,Sites.Owns,eq]
  | join l h r il ir =>
    rw [roster,combined,il,ir]
    constructor
    · rintro (⟨u,atSite⟩ | ⟨u,atSite⟩)
      · exact ⟨.left u,atSite⟩
      · exact ⟨.right u,atSite⟩
    · rintro ⟨u,atSite⟩
      cases u with
      | left x => exact .inl ⟨x,atSite⟩
      | right x => exact .inr ⟨x,atSite⟩

abbrev bank (data : Table n b) (i : Fin r) := roster (D.trees i.val) (handle D data i)

def treeJob (data : Table n b) (fallback : Copy n c) (i : Fin r) (sites : Sites (Copy n c))
    (owns : bank D data i=some sites) : NativeCopiedForest.Job n c r := by
  let loc : NativePhysicalCalendar.Addressing (Copy n c) (Copy n c) (D.trees i.val) :=
    ⟨NativeCopiedRows.ports data (placement D) fallback i.val D.bottom,handle D data i,address D i.val⟩
  have present (u : Site (D.trees i.val)) (a : Copy n c) (atSite : loc.handle u=some a) : sites.Owns a := by
    obtain ⟨other,read,ins⟩ := (roster_iff _ (handle D data i) a).mpr ⟨u,atSite⟩
    exact Option.some.inj (read.symm.trans owns) ▸ ins
  let job : NativeRootForest.Job (Copy n c) (Copy n c) :=
    ⟨D.trees i.val,loc,sites,present,fun _ _ => 0,
      fun _ => CompleteNativeGrid.uniform 0 ⟨0,true⟩ (fun _ => ⟨fun _ => none,fun _ book => book⟩) (D.trees i.val) (D.widths i)⟩
  exact ⟨job,i,rfl⟩

def rootJob (data : Table n b) (fallback : Copy n c) (i : Fin r) : Option (NativeCopiedForest.Job n c r) :=
  match found : bank D data i with
  | none => none
  | some sites => some (treeJob D data fallback i sites found)

theorem shape (data : Table n b) (fallback : Copy n c) (i : Fin r) (j : NativeCopiedForest.Job n c r) :
    rootJob D data fallback i=some j ↔ ∃ (sites : Sites (Copy n c)) (h : bank D data i=some sites), j=treeJob D data fallback i sites h := by
  unfold rootJob
  split
  · rename_i read
    simp [read]
  · rename_i sites read
    simp [read,eq_comm]

abbrev source (q : mask.Quotient) (slot : Fin c) : Copy q.addresses.size c := ⟨⟨q.source,.hard⟩,slot⟩

variable (q : mask.Quotient) (p : Parameters) (X : Family q.addresses.size c r) (ε : ℝ) (slot : Fin c)

def raw : Layout q p c r where
  sourceSlot := slot
  placement := placement X
  permits := NativeOldRegistration.permits X.fibers ε p.guard (NativeRoles.table (geometry q p))
  seeds := [(point X (source q slot)).tree]
  jobs := (List.finRange r).filterMap (rootJob X (NativeRoles.table (geometry q p)) (source q slot))
  templates := by
    intro _ member
    obtain ⟨i,_,read⟩ := List.mem_filterMap.mp member
    obtain ⟨sites,h,rfl⟩ := (shape ..).mp read
    exact fun _ => rfl

theorem positive : ∀ j ∈ (raw q p X ε slot).jobs, PositiveWidths j.original.tree := by
  intro j mem
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp mem
  obtain ⟨sites,h,rfl⟩ := (shape ..).mp found
  exact X.widths i

def layout : Layout q p c r := NativeCopiedCalibration.calibrate (raw q p X ε slot) (positive q p X ε slot)

theorem ordered : Ordered (layout q p X ε slot) := by
  apply NativeCopiedCalibration.ordered
  apply (List.pairwise_map (f := IndexedRootForest.Job.original)).mpr
  apply (List.pairwise_filterMap (f := rootJob X (NativeRoles.table (geometry q p)) (source q slot))).mpr
  apply (List.pairwise_lt_finRange r).imp
  intro i j lt x atX y atY
  obtain ⟨sx,hx,rfl⟩ := (shape ..).mp atX
  obtain ⟨sy,hy,rfl⟩ := (shape ..).mp atY
  exact lt

/-- Every actual named, enabled callback is covered in its own calibrated
root, uniformly over all incoming raw and scalar histories. -/
theorem covers (a : Copy q.addresses.size c) (i : Fin r) (u : Site (X.trees i.val))
    (found : handle X (NativeRoles.table (geometry q p)) i u=some a) : Covers (layout q p X ε slot) a := by
  let data := NativeRoles.table (geometry q p)
  obtain ⟨sites,h,owns⟩ := (roster_iff _ (handle X data i) a).mpr ⟨u,found⟩
  let job := treeJob X data (source q slot) i sites h
  have mem : job ∈ (raw q p X ε slot).jobs :=
    List.mem_filterMap.mpr ⟨i,List.mem_finRange _,(shape ..).mpr ⟨sites,h,rfl⟩⟩
  have home : job.original.id=(placement X).root a := (congrArg Prod.fst ((handle_iff X data i u a).mp found).2.2.2).symm
  apply NativeCopiedCalibration.covers (raw q p X ε slot) _ job mem a home owns
  · exact inverse X data i
  · intro x ins
    obtain ⟨v,atSite⟩ := (roster_iff _ (handle X data i) x).mp ⟨sites,h,ins⟩
    change handle X data i (address X i.val x)=some x
    rw [inverse X data i _ _ atSite]
    exact atSite

theorem routing : NativeCopiedProxyTimes.Routing (layout q p X ε slot) := by
  apply NativeCopiedProxyTimes.calibrated_routing
  intro j mem
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp mem
  obtain ⟨sites,h,rfl⟩ := (shape ..).mp found
  exact inverse X _ i

theorem root_count : (layout q p X ε slot).jobs.length ≤ r := by
  change ((raw q p X ε slot).jobs.attach.map _).length ≤ r
  simp only [List.length_map,List.length_attach]
  exact (List.length_filterMap_le ..).trans (List.length_finRange (n := r)).le

end UndirectedSSSP.NativeFiberJobs
