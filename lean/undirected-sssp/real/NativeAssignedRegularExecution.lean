import NativeAssignedRegularLocations
import NativeFiberPayments

/-! Install the shared assigned-LCA scan in the source-seeded copied job
constructor. The numerical tree constructor supplies each root's physical
tree. The old retained fiber anchors decide which operation instances enter
the register. Working-delay payments use the new job's clock. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeAssignedRegularExecution
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest)
open NativeMarkedFiberJobs (slots handles live table)
open NativeGroupedSolve (Parameters geometry)
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy Registered register)
open NativeOldRegistration (test)
open OrderedCuts (Location original)
open NativeRegularExtremes (Frame)
variable {n m : Nat} {src : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es src}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (ε : ℝ) (start : Fin (slots D.count D.names)) (inside : D.fallback.tree<D.count) (ep : 0≤ε) (large : 1≤p.guard)
local notation "c" => slots D.count D.names
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "H" => Copy q.addresses.size c
local notation "missing" => NativeFiberJobs.source q start
local notation "frames" => NativeAssignedRegularForest.frame D missing G ε p.guard inside ep large
local notation "moved" => NativeAssignedRegularPayments.actual frames D.names D.fallback missing G ε p.guard inside ep large
local notation "forest" => NativeExtremeAnchors.trees' frames

local notation "cache" => NativeAssignedRegularBank.compile D missing G ε p.guard inside ep large

def trees := NativeAssignedRegularLocations.trees (cache).roots forest

theorem tree_eq : trees q p D ε start inside ep large=forest := by
  funext i
  unfold trees NativeAssignedRegularLocations.trees
  split
  · rename_i validRoot
    change ((NativeAssignedRegularBank.pages D missing G ε p.guard inside ep large).get ⟨i,validRoot⟩).output.tree=_
    rw [NativeAssignedRegularBank.page_at]
    exact NativeAssignedRegularDirectory.tree ..
  · rfl

/-- Transport only proof-indexed fields to the numerically built trees. -/
def install {nn cc rr : Nat} (numeric : Nat→ClockTree) (semantic : NativeFiberJobs.Family nn cc rr)
    (same : numeric=semantic.trees) : NativeFiberJobs.Family nn cc rr where
  trees := numeric
  fibers := same.symm ▸ semantic.fibers
  live := semantic.live
  scope := semantic.scope
  bottom := semantic.bottom
  names := same.symm ▸ semantic.names
  widths := same.symm ▸ semantic.widths
  clock := same.symm ▸ semantic.clock

theorem install_eq {nn cc rr : Nat} (numeric : Nat→ClockTree) (semantic : NativeFiberJobs.Family nn cc rr)
    (same : numeric=semantic.trees) : install numeric semantic same=semantic := by cases same;rfl

def semantic (scopes : H→Nat) (bottoms : H→ℝ) : NativeFiberJobs.Family q.addresses.size c D.count where
  trees := forest
  fibers := NativeExtremeAnchors.fibers frames (table D.count D.names D.fallback)
  live := live D.count D.names
  scope := scopes
  bottom := bottoms
  names := NativeFiberNameIndex.inverse forest D.count (fun a => original (moved a)) (handles T D.count D.names)
  widths := fun i => (frames i.val).positive (D.positive i)
  clock := moved

variable (scope : Copy q.addresses.size (slots D.count D.names)→Nat) (bottom : Copy q.addresses.size (slots D.count D.names)→ℝ)

local notation "S" => semantic q p D ε start inside ep large scope bottom
local notation "prior" => install (trees q p D ε start inside ep large) S (tree_eq q p D ε start inside ep large)

private theorem old_coordinate {nn cc rr : Nat} (numeric : Nat→ClockTree) (old : NativeFiberJobs.Family nn cc rr)
    (same : numeric=old.trees) (a : Copy nn cc) :
    original ((install numeric old same).clock a)=original (old.clock a) := by cases same;rfl

private theorem old_names {nn cc rr : Nat} (numeric : Nat→ClockTree) (old : NativeFiberJobs.Family nn cc rr)
    (same : numeric=old.trees) (coords : Copy nn cc→Nat×Nat) (xs : List (Copy nn cc))
    (h : old.names=NativeFiberNameIndex.inverse old.trees rr coords xs) :
    (install numeric old same).names=NativeFiberNameIndex.inverse numeric rr coords xs := by cases same;exact h

private def update {nn cc rr : Nat} (old : NativeFiberJobs.Family nn cc rr)
    (point : Copy nn cc→Location old.trees) (names : (i : Fin rr)→MarkTree.Site (old.trees i.val)→Option (Copy nn cc)) :=
  {old with clock := point, names := names}

private theorem choose_point {rr : Nat} (pages : Vector NativeAssignedRegularBank.Page rr) (outside : Nat→ClockTree)
    (point : Unit→Location (NativeAssignedRegularLocations.trees pages outside))
    (xy : Nat×Nat) (active : Bool) (saved : active=true→xy=original (point ())) :
    (if active then NativeAssignedRegularLocations.locate pages outside xy point else point ())=point () := by
  cases active with
  | false => rfl
  | true => exact NativeAssignedRegularLocations.exact_location _ _ _ _ (saved rfl)

def family : NativeFiberJobs.Family q.addresses.size c D.count :=
  let bank := cache
  let numeric := NativeAssignedRegularLocations.trees bank.roots forest
  let old := install numeric S (tree_eq q p D ε start inside ep large)
  let coords := fun a : H => if live D.count D.names a then bank.addresses.get (NativeAssignedRegularRegistration.key D.names a)
    else original (old.clock a)
  let point := fun a : H => if live D.count D.names a then
      NativeAssignedRegularLocations.locate bank.roots forest (bank.addresses.get (NativeAssignedRegularRegistration.key D.names a))
        (fun _ => old.clock a)
    else old.clock a
  update old point (NativeFiberNameIndex.inverse numeric D.count coords (handles T D.count D.names))
local notation "X" => family q p D ε start inside ep large scope bottom

theorem installed : X=S := by
  let known (a : H) := (cache).addresses.get (NativeAssignedRegularRegistration.key D.names a)
  have old (a : H) : original ((prior).clock a)=original (moved a) := old_coordinate _ S _ a
  have actual (a : H) (on : live D.count D.names a=true) : known a=original ((prior).clock a) := by
    rw [old]
    exact (NativeAssignedRegularBank.cached ..).trans (NativeAssignedRegularBank.exact_coordinate D missing G ε p.guard inside ep large a on)
  have coords : (fun a : H => if live D.count D.names a then known a else original ((prior).clock a))=
      fun a => original (moved a) := by
    funext a
    split
    · rename_i on;exact (actual a on).trans (old a)
    · exact old a
  have points : (fun a : H => if live D.count D.names a then
      NativeAssignedRegularLocations.locate (cache).roots forest (known a) (fun _ => (prior).clock a) else (prior).clock a)=(prior).clock := by
    funext a
    exact choose_point (cache).roots forest (fun _ => (prior).clock a) (known a) (live D.count D.names a) (actual a)
  have named := old_names _ S (tree_eq q p D ε start inside ep large) (fun a => original (moved a)) (handles T D.count D.names) rfl
  have names := (congrArg (fun cfun => NativeFiberNameIndex.inverse (trees q p D ε start inside ep large) D.count cfun
    (handles T D.count D.names)) coords).trans named.symm
  exact (congrArg₂ (update prior) points names).trans (install_eq (trees q p D ε start inside ep large) S (tree_eq q p D ε start inside ep large))

def program := NativeFiberJobs.layout q p X ε start
local notation "L" => program q p D ε start inside ep large scope bottom

theorem registered (row : Registered (HardeningPipeline.edges q.numerical) c) :
    (L).permits row=NativeOldRegistration.permits (table D.count D.names D.fallback) ε p.guard T row := by
  unfold program
  rw [installed]
  exact NativeExtremeAnchors.permits_exact frames _ _ _ _ row

theorem operation (row : Registered (HardeningPipeline.edges q.numerical) c)
    (issued : row∈register (NativeRoles.operations _ T p.guard) (L).placement (L).permits) :
    test (NativeDelays.operation ε p.guard T row.op).work (NativeFiberJobs.point X row.tail) (NativeFiberJobs.point X row.head)=true := by
  have accepted := (NativeCopiedRows.register_exact _ _ _ row).mp issued
  have old := (registered q p D ε start inside ep large scope bottom row).symm.trans accepted.2.2.2.2
  rw [installed]
  apply NativeAssignedRegularPayments.operation frames D.names D.fallback missing G ε p.guard inside ep large D.shapes
  rw [NativeAssignedRegularRegistration.rows_exact D.names D.fallback G ε p.guard inside]
  apply (NativeCopiedRows.register_exact _ _ _ row).mpr
  refine ⟨accepted.1,?_,?_,accepted.2.2.2.1,old⟩
  · have on := accepted.2.1
    change (X).live row.tail=true at on
    rw [installed] at on
    exact on
  · have on := accepted.2.2.1
    change (X).live row.head=true at on
    rw [installed] at on
    exact on

theorem hook (wake : NativeRoles.Wake q.addresses.size) (generated : wake∈NativeRoles.wakes T)
    (i j : Fin c) (onX : live D.count D.names ⟨⟨wake.host,.hard⟩,i⟩=true)
    (onY : live D.count D.names ⟨⟨wake.guest,.late⟩,j⟩=true)
    (old : test (NativeDelays.hook ε T wake).barrier
      (NativeMarkedFiberJobs.location D.count D.names D.fallback ⟨⟨wake.host,.hard⟩,i⟩)
      (NativeMarkedFiberJobs.location D.count D.names D.fallback ⟨⟨wake.guest,.late⟩,j⟩)=true) :
    test (ε*wake.beta) (NativeFiberJobs.point X ⟨⟨wake.host,.hard⟩,i⟩)
      (NativeFiberJobs.point X ⟨⟨wake.guest,.late⟩,j⟩)=true := by
  rw [installed]
  exact NativeAssignedRegularPayments.hook frames D.names D.fallback missing G ε p.guard inside ep large D.shapes
    wake generated i j onX onY old

theorem observed (row : Registered (HardeningPipeline.edges q.numerical) c)
    (issued : row∈register (NativeRoles.operations _ T p.guard) (L).placement (L).permits)
    (x : NativeCopiedAdmission.Seen L row.tail) (y : NativeCopiedAdmission.Seen L row.head)
    (gap : x.record.1.key+(NativeDelays.operation ε p.guard T row.op).work<
      (NativeRoles.baselines G (NativeCopiedBoundary.label q) (NativeCopiedBoundary.metric q)).baseline row.head.role.index.val) :
    NativeCopiedAdmission.Paid x y :=
  NativeFiberPayments.paid q p X ε start x y _
    (NativeDelays.row_work_nonneg ep p.guard _ _ _ _ _ (NativeDelays.cached_beta_nonneg G row.op.tail.site))
    (operation q p D ε start inside ep large scope bottom row issued) gap

end UndirectedSSSP.NativeAssignedRegularExecution
