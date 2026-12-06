import NativeAssignedRegularRegistration

/-! Real host-to-late hooks join the same assignment stream as numbered
original operations. Their live copied endpoints and accepted old tests
are read from the shared cursor directory, and their working price is
exactly the original wake's epsilon times beta. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularHooks
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativeMarkedFiberJobs (Anchors slots marks live location)
open NativeAssignedRegularRegistration (whereAt allowance direction key directory)
open NativeAssignedRegularRows (Input)
open NativeOldRegistration (test)
open OrderedCuts (Location)
variable {n m k count : Nat} {trees : Nat→ClockTree} {s : Fin n}
  {es : OriginalMarks.Original n m} {prepared : OriginalMarks.Prepared es s k}
  (A : Anchors n trees) (fallback : Location trees) (missing : Copy n (slots count A))
  (g : HardeningPipeline.Geometry es prepared) (ε : ℝ)

abbrev Entry := (({w : NativeRoles.Wake n // w∈NativeRoles.wakes (NativeRoles.table g)} × Fin (slots count A)) × Fin (slots count A))

def candidates : List (Entry (count:=count) A g) :=
  (((NativeRoles.wakes (NativeRoles.table g)).attach).product (List.finRange (slots count A))).product (List.finRange (slots count A))

def make (ep : 0≤ε) (wake : NativeRoles.Wake n) (generated : wake∈NativeRoles.wakes (NativeRoles.table g))
    (i j : Fin (slots count A)) (onX : live count A ⟨⟨wake.host,.hard⟩,i⟩=true)
    (old : test (NativeDelays.hook ε (NativeRoles.table g) wake).barrier
      (location count A fallback ⟨⟨wake.host,.hard⟩,i⟩) (location count A fallback ⟨⟨wake.guest,.late⟩,j⟩)=true) :
    Input (count:=count) (whereAt A fallback missing) (allowance A missing (NativeRoles.table g) ε) (direction A missing) := by
  let x : Copy n (slots count A) := ⟨⟨wake.host,.hard⟩,i⟩
  let y : Copy n (slots count A) := ⟨⟨wake.guest,.late⟩,j⟩
  have hard : ((NativeRoles.table g).get wake.host).hard=true := by
    rw [NativeRoles.table_read]
    exact (NativeRoles.wake_host g wake generated).1
  have zero := NativeDelays.hard_radius_zero g wake.host hard
  have nonnegative := NativeDelays.hook_work_nonneg ep g generated
  exact {
    tail := key A x
    head := key A y
    work := ε*wake.beta
    root_bound := by
      rw [NativeAssignedRegularRegistration.old_key]
      exact (NativeMarkedFiberJobs.actual_mark A count fallback x onX).1
    legal := by
      rw [NativeAssignedRegularRegistration.old_key,NativeAssignedRegularRegistration.old_key,
        NativeAssignedRegularRegistration.allowance_key,NativeAssignedRegularRegistration.allowance_key]
      simpa only [x,y,Copy.site,zero,NNReal.coe_zero,mul_zero,NativeDelays.hook,NativeDelays.Profile.barrier] using old
    tail_safe := by
      intro _
      rw [NativeAssignedRegularRegistration.allowance_key]
      simpa only [x,Copy.site,zero,NNReal.coe_zero,mul_zero] using (show 0≤ε*wake.beta from nonnegative)
    head_safe := by
      intro no
      have yes : direction A missing (key A y)=.rear := by rw [NativeAssignedRegularRegistration.direction_key];rfl
      exact False.elim (no yes) }

def select (ep : 0≤ε)
    (bank : NativeClockQueries.Bank (fun i : Fin count => trees i.val))
    (pointers : Vector (Vector (Nat×Nat) (slots count A)) (8*n)) (row : Entry (count:=count) A g)
    (saved : ∀a : Copy n (slots count A), (pointers.get (NativeOldRegistration.base a.role).index).get a.slot=NativeClockQueries.encode (location count A fallback a))
    (preparedBank : bank=NativeClockQueries.makeBank (fun i : Fin count => trees i.val)) : Option (Input (count:=count) (whereAt A fallback missing)
    (allowance A missing (NativeRoles.table g) ε) (direction A missing)) :=
    let wake := row.1.1.val
    let i := row.1.2
    let j := row.2
    let x : Copy n (slots count A) := ⟨⟨wake.host,.hard⟩,i⟩
    let y : Copy n (slots count A) := ⟨⟨wake.guest,.late⟩,j⟩
    if onX : live count A x=true then
      if onY : live count A y=true then
        if paid : NativeClockQueries.forestFee bank (NativeDelays.hook ε (NativeRoles.table g) wake).barrier
          ((pointers.get (NativeOldRegistration.base x.role).index).get i) ((pointers.get (NativeOldRegistration.base y.role).index).get j)=true then
          some (make A fallback missing g ε ep wake row.1.1.property i j onX (by
            rw [saved x,saved y,preparedBank] at paid
            exact (NativeClockQueries.forestFee_exact count _ _ _
              (NativeMarkedFiberJobs.actual_mark A count fallback x onX).1).symm.trans paid))
        else none
      else none
    else none

private theorem pointers_at (a : Copy n (slots count A)) :
    ((NativeClockOffsets.pointers count (marks A) fallback (slots count A)).get (NativeOldRegistration.base a.role).index).get a.slot=
      NativeClockQueries.encode (location count A fallback a) :=
  NativeClockOffsets.pointers_read count (marks A) fallback _ (NativeOldFibers.capacity_bound count (marks A)) _ _

/-- Both permission endpoints are read from the numerical book captured
outside the candidate loop. Its proof-side identity supplies the old
source-location obligation in the emitted row. -/
def cached (ep : 0≤ε) (B : NativeAssignedRegistrationBook.Book n (slots count A) count)
    (ready : B=NativeAssignedRegistrationBook.build count A fallback) (row : Entry (count:=count) A g) :
    Option (Input (count:=count) (whereAt A fallback missing)
      (allowance A missing (NativeRoles.table g) ε) (direction A missing)) :=
  let wake := row.1.1.val
  let x : Copy n (slots count A) := ⟨⟨wake.host,.hard⟩,row.1.2⟩
  let y : Copy n (slots count A) := ⟨⟨wake.guest,.late⟩,row.2⟩
  if ax : B.live x=true then
    if B.live y=true then
      if paid : B.fee (NativeDelays.hook ε (NativeRoles.table g) wake).barrier (B.point x) (B.point y)=true then
        some (make A fallback missing g ε ep wake row.1.1.property row.1.2 row.2
          (by simpa only [ready,NativeAssignedRegistrationBook.live_exact] using ax) (by
            have active : live count A x=true := by simpa only [ready,NativeAssignedRegistrationBook.live_exact] using ax
            simpa only [ready,NativeAssignedRegistrationBook.point_exact,
              NativeAssignedRegistrationBook.fee_exact count A fallback _ _ _ (NativeMarkedFiberJobs.actual_mark A count fallback x active).1] using paid))
      else none
    else none
  else none

def inputs (ep : 0≤ε) : List (Input (count:=count) (whereAt A fallback missing)
    (allowance A missing (NativeRoles.table g) ε) (direction A missing)) :=
  let B := NativeAssignedRegistrationBook.build count A fallback
  (candidates A g).filterMap (cached A fallback missing g ε ep B rfl)

theorem accepted (ep : 0≤ε) (wake : NativeRoles.Wake n) (generated : wake∈NativeRoles.wakes (NativeRoles.table g))
    (i j : Fin (slots count A)) (onX : live count A ⟨⟨wake.host,.hard⟩,i⟩=true)
    (onY : live count A ⟨⟨wake.guest,.late⟩,j⟩=true)
    (old : test (NativeDelays.hook ε (NativeRoles.table g) wake).barrier
      (location count A fallback ⟨⟨wake.host,.hard⟩,i⟩) (location count A fallback ⟨⟨wake.guest,.late⟩,j⟩)=true) :
    make A fallback missing g ε ep wake generated i j onX old∈inputs A fallback missing g ε ep := by
  let x : Copy n (slots count A) := ⟨⟨wake.host,.hard⟩,i⟩
  let y : Copy n (slots count A) := ⟨⟨wake.guest,.late⟩,j⟩
  let row : Entry (count:=count) A g := ((⟨wake,generated⟩,i),j)
  apply List.mem_filterMap.mpr
  refine ⟨row,?_,?_⟩
  · exact List.mem_product.mpr ⟨List.mem_product.mpr ⟨List.mem_attach ..,List.mem_finRange _⟩,List.mem_finRange _⟩
  · let B := NativeAssignedRegistrationBook.build count A fallback
    have ax : B.live x=true := (NativeAssignedRegistrationBook.live_exact count A fallback x).trans onX
    have ay : B.live y=true := (NativeAssignedRegistrationBook.live_exact count A fallback y).trans onY
    have paid : B.fee (NativeDelays.hook ε (NativeRoles.table g) wake).barrier (B.point x) (B.point y)=true := by
      dsimp only [B]
      rw [NativeAssignedRegistrationBook.point_exact,NativeAssignedRegistrationBook.point_exact,
        NativeAssignedRegistrationBook.fee_exact count A fallback _ _ _ (NativeMarkedFiberJobs.actual_mark A count fallback x onX).1]
      exact old
    let got := some (make A fallback missing g ε ep wake generated i j onX old)
    let fits := B.fee (NativeDelays.hook ε (NativeRoles.table g) wake).barrier (B.point x) (B.point y)=true
    let inner := dite fits (fun _=>got) (fun _=>none)
    let middle := ite (B.live y=true) inner none
    change dite (B.live x=true) (fun _=>middle) (fun _=>none)=got
    calc
      _=middle := dite_eq_left ax
      _=inner := ite_eq_left ay
      _=got := dite_eq_left paid

theorem input_count (ep : 0≤ε) :
    (inputs A fallback missing g ε ep).length≤n*(slots count A)^2 := by
  have size : (candidates (count:=count) A g).length≤n*(slots count A)^2 := by
    have wakes := NativeRoles.wakes_size (NativeRoles.table g)
    have bound := Nat.mul_le_mul_right (slots count A) (Nat.mul_le_mul_right (slots count A) wakes)
    have pairs : (candidates (count:=count) A g).length=(NativeRoles.wakes (NativeRoles.table g)).length*slots count A*slots count A := by
      unfold candidates
      change ((((NativeRoles.wakes (NativeRoles.table g)).attach ×ˢ List.finRange (slots count A)) ×ˢ List.finRange (slots count A))).length=_
      rw [List.length_product,List.length_product,List.length_attach,List.length_finRange]
    rw [pairs]
    simpa only [pow_two,Nat.mul_assoc] using bound
  exact (List.length_filterMap_le ..).trans size

def allInputs (factor : ℝ≥0) (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :=
  NativeAssignedRegularRegistration.inputs A fallback missing g ε factor inside ep large ++ inputs A fallback missing g ε ep

def issuedAt (factor : ℝ≥0) (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor)
    (B : NativeAssignedRegistrationBook.Book n (slots count A) count)
    (ready : B=NativeAssignedRegistrationBook.build count A fallback) :=
  NativeAssignedRegularRegistration.inputsAt A fallback missing g ε factor inside ep large B ready ++
    (candidates A g).filterMap (cached A fallback missing g ε ep B ready)

theorem issuedAt_eq (factor : ℝ≥0) (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :
    issuedAt A fallback missing g ε factor inside ep large (NativeAssignedRegistrationBook.build count A fallback) rfl=
      allInputs A fallback missing g ε factor inside ep large := rfl

def requestsAt (factor : ℝ≥0) (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor)
    (B : NativeAssignedRegistrationBook.Book n (slots count A) count)
    (ready : B=NativeAssignedRegistrationBook.build count A fallback) :=
  let entries := NativeAssignedRegularRegistration.directoryAt A fallback missing B ready
  NativeAssignedRegularRows.generated (whereAt A fallback missing) (allowance A missing (NativeRoles.table g) ε)
    (direction A missing) entries (issuedAt A fallback missing g ε factor inside ep large B ready)

def requests (factor : ℝ≥0) (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :=
  let B := NativeAssignedRegistrationBook.build count A fallback
  requestsAt A fallback missing g ε factor inside ep large B rfl

def compile (factor : ℝ≥0) (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :=
  NativeAssignedRegularScan.run (whereAt A fallback missing) (allowance A missing (NativeRoles.table g) ε)
    (requests A fallback missing g ε factor inside ep large)

theorem valid (factor : ℝ≥0) (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :
    NativeAssignedRegularScan.Valid (whereAt A fallback missing) (allowance A missing (NativeRoles.table g) ε)
      (compile A fallback missing g ε factor inside ep large).words :=
  NativeAssignedRegularScan.valid (whereAt A fallback missing) (allowance A missing (NativeRoles.table g) ε)
    (requests A fallback missing g ε factor inside ep large)

theorem volume (factor : ℝ≥0) (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :
    (allInputs A fallback missing g ε factor inside ep large).length≤64*m*(slots count A)^3+n*(slots count A)^2 := by
  rw [allInputs,List.length_append]
  exact Nat.add_le_add (NativeAssignedRegularRegistration.input_count A fallback missing g ε factor inside ep large)
    (input_count A fallback missing g ε ep)

theorem work (factor : ℝ≥0) (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :
    NativeAssignedRegularRows.work (whereAt A fallback missing) (allowance A missing (NativeRoles.table g) ε)
      (direction A missing) (directory A fallback missing) (allInputs A fallback missing g ε factor inside ep large)≤
      8*n*slots count A+11*(64*m*(slots count A)^3+n*(slots count A)^2) := by
  have charged := NativeAssignedRegularRows.work_bound (whereAt A fallback missing) (allowance A missing (NativeRoles.table g) ε)
    (direction A missing) (directory A fallback missing) (allInputs A fallback missing g ε factor inside ep large)
  exact charged.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 11 (volume A fallback missing g ε factor inside ep large)) _)

end UndirectedSSSP.NativeAssignedRegularHooks
