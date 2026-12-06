import NativeAssignedRegularBank
import NativeAssignedTreeVolume
import NativeMemoryNumericalSetup

/-! Counts permission tests before filtering, including parallel operations
and repeated wakes, on the first calibrated adjustment. The row scanner,
per-root numerical index, payload cache, and emitted physical pages are the
ones used by the assigned regular builder. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedFirstScanBudget
open scoped NNReal
open NativeCopiedRows (Placement Registered)
open NativeRoles (Address Edges Operation)
open NativeMarkedFiberJobs (slots)
open NativeAssignedRegularRegistration (layout whereAt allowance direction directory)
open NativeMemoryJobs (capacity)
open OrderedCuts (rank)
open ExecutableFrontend (InputEdges SourceMask)

def probes {edges : Edges n m} (ops : List (Operation edges)) (where_ : Placement n c) :=
  ops.zipIdx.flatMap fun row => NativeCopiedRows.physicalCandidates where_ row.1 row.2

theorem registered {edges : Edges n m} (ops : List (Operation edges)) (where_ : Placement n c)
    (permits : Registered edges c → Bool) :
    NativeCopiedRows.register ops where_ permits=(probes ops where_).filter permits := by
  simp only [NativeCopiedRows.register,probes,List.filter_flatMap]

private theorem flat (xs : List α) (f : α→List β) (k : Nat) (each : ∀x∈xs,(f x).length≤k) :
    (xs.flatMap f).length≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have first := each x (by simp)
    have rest := ih (fun y hy => each y (List.mem_cons_of_mem x hy))
    omega

theorem tested {edges : Edges n m} (ops : List (Operation edges)) (where_ : Placement n c)
    (small : c≤32) : (probes ops where_).length≤(ops).length*32768 := by
  have live (a : Address n) : (NativeCopiedRows.liveSlots where_ a).length≤32 := by
    apply Nat.le_trans _ small
    simpa only [NativeCopiedRows.liveSlots,List.length_finRange] using
      List.length_filter_le (fun i : Fin c => where_.live ⟨a,i⟩) (List.finRange c)
  unfold probes
  apply Nat.le_trans (flat _ _ 32768 ?_) (by rw [List.length_zipIdx])
  intro row _
  rw [NativeCopiedRows.physicalCandidates_count]
  have last : (match row.1.dispatch with | .direct _ | .passive => 1 | .terminal _ | .ready => c)≤32 := by
    cases row.1.dispatch <;> dsimp only <;> omega
  exact Nat.mul_le_mul (Nat.mul_le_mul (live _) (live _)) last

section Builder
variable {v e k : Nat} {src : Fin v} {ed : OriginalMarks.Original v e} {prep : OriginalMarks.Prepared ed src k}
  (forest : NativeMemoryJobs.Forest v) (missing : NativeCopiedRows.Copy v (slots forest.count forest.names))
  (geom : HardeningPipeline.Geometry ed prep) (fee : ℝ) (factor : ℝ≥0)
  (inside : forest.fallback.tree<forest.count) (ep : 0≤fee) (large : 1≤factor)

def compiledPages :=
  let cached := NativeAssignedRegularBank.pages forest missing geom fee factor inside ep large
  ((List.finRange forest.count).map fun i =>
    let page := (cached.get i).output
    page.visits+page.reads+page.nodes).sum

private theorem compiledPages_bound (cap : slots forest.count forest.names≤32)
    (volume : ((List.finRange forest.count).map (fun i=>rank.lpack (forest.trees i.val))).sum≤324*v) :
    compiledPages forest missing geom fee factor inside ep large≤10*(324*v)+4*(8*v*32) := by
  have pay : compiledPages forest missing geom fee factor inside ep large≤
      10*((List.finRange forest.count).map (fun i=>rank.lpack (forest.trees i.val))).sum+4*(8*v*slots forest.count forest.names) :=
    NativeAssignedRegularBank.builder_work forest missing geom fee factor inside ep large
  exact pay.trans (Nat.add_le_add (Nat.mul_le_mul_left 10 volume)
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (8*v) cap)))

end Builder

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) (C : Nat) (cp : 0<C) (δ : ℝ≥0)
local notation "F" => NativeGraftedClocks.run q limit ε
local notation "out" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q ε)
local notation "old" => NativeMemoryGraft.run q limit ε eps
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => NativeGroupedSolve.geometry q P
local notation "A" => (D).names
local notation "Z" => NativeFiberJobs.source q (0 : Fin (capacity q D))
local notation "T" => NativeRoles.table G
local notation "ops" => NativeRoles.operations (HardeningPipeline.edges q.numerical) T (P).guard
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "ent" => directory A (D).fallback Z
local notation "rows" => NativeAssignedRegularHooks.allInputs A (D).fallback Z G (δ : ℝ) (P).guard good δ.coe_nonneg large

def permissionTests :=
  (probes ops (layout (count:=(D).count) A)).length+
    (NativeAssignedRegularHooks.candidates (count:=(D).count) A G).length

/-- Both endpoint live-slot filters run over the full finite slot range once
per operation. All repeated operation occurrences participate. -/
def liveReads := (ops).length*(2*capacity q D)

def scan :=
  NativeAssignedRegularRows.work (whereAt A (D).fallback Z) (allowance A Z T δ) (direction A Z) ent rows

def pages := compiledPages D Z G (δ:ℝ) (P).guard good δ.coe_nonneg large

def indexSetup := NativeMemoryNumericalSetup.work (NativeMemoryNumericalSetup.bank (D).count (D).trees)

theorem index_read (i : Fin (D).count) :
    ((NativeMemoryNumericalSetup.bank (D).count (D).trees).get i).index=(ent).roots.get i := by
  rw [NativeMemoryNumericalSetup.row,NativeNumericalIndexCost.exact,(ent).roots_exact]

def measured :=
  permissionTests q limit ε eps C cp+liveReads q limit ε eps C cp+
    scan q limit ε eps C cp δ+pages q limit ε eps C cp δ+
    NativeAssignedRegularRows.payloadSetup (D).trees (D).count+indexSetup q limit ε eps C cp

theorem population :
    NativeMemoryCallbackVolume.population D≤324*q.addresses.size := by
  have eqPop : NativeMemoryCallbackVolume.population D=NativeMemoryCallbackVolume.population old := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have h := congrArg List.length (NativeForestRetime.leaves_at (NativePreplacementGraft.fits C cp out eps i))
    change rank.lpack (NativePreplacementGraft.trees out C cp i)=rank.lpack (((out).forest eps).trees i)
    simpa only [NativeMemoryTreeVolume.leaf_length,List.length_map] using h
  rw [eqPop]
  exact NativeMemoryCallbackVolume.actual q limit ε eps

private theorem arithmetic (n m : Nat) :
    (64*m*32768+n*1024)+(64*m*64)+(8*n*32+11*(64*m*32768+n*1024))+
    (10*(324*n)+4*(8*n*32))+14*(324*n)+280*(324*n)≤112064*n+25169920*m := by omega

local notation "sizeN" => q.addresses.size
local notation "sizeM" => q.packed.size
local notation "capN" => capacity q D

private theorem cap_bound : capN≤32 :=
  (NativePreplacementGraft.capacity_kept C cp out eps).le.trans (NativeMemoryCapacity.run_capacity q limit ε eps)

private theorem physical_roots (D' : NativeMemoryJobs.Forest v) :
    ((List.finRange D'.count).map (fun i=>rank.lpack (D'.trees i.val))).sum=NativeMemoryCallbackVolume.population D' := by
  unfold NativeMemoryCallbackVolume.population
  rw [←NativeGraftInventory.range_indices]
  simp only [List.map_map,Function.comp_def]

private theorem leaves_bound :
    ((List.finRange (D).count).map (fun i=>rank.lpack ((D).trees i.val))).sum≤324*sizeN :=
  (physical_roots D).le.trans (population q limit ε eps C cp)

private theorem operation_count : (ops).length≤64*sizeM :=
  NativeRoles.operations_size (edges:=HardeningPipeline.edges q.numerical) T (P).guard

private theorem hook_count : (NativeAssignedRegularHooks.candidates (count:=(D).count) A G).length≤sizeN*1024 := by
  have cap:=cap_bound q limit ε eps C cp
  have pairs : (NativeAssignedRegularHooks.candidates (count:=(D).count) A G).length=
      (NativeRoles.wakes T).length*capN*capN := by
    change ((((NativeRoles.wakes T).attach ×ˢ List.finRange capN) ×ˢ List.finRange capN)).length=_
    rw [List.length_product,List.length_product,List.length_attach,List.length_finRange]
  exact pairs.le.trans ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul (NativeRoles.wakes_size T) (Nat.mul_le_mul cap cap)))

private theorem tested_bound : permissionTests q limit ε eps C cp≤(64*sizeM)*32768+sizeN*1024 := by
  let h:=tested ops (layout (count:=(D).count) A) (cap_bound q limit ε eps C cp)
  exact Nat.add_le_add (h.trans (Nat.mul_le_mul_right 32768 (operation_count q))) (hook_count q limit ε eps C cp)

private theorem read_bound : liveReads q limit ε eps C cp≤(64*sizeM)*64 :=
  Nat.mul_le_mul (operation_count q) (Nat.mul_le_mul_left 2 (cap_bound q limit ε eps C cp))

private theorem powers {x : Nat} (h : x≤32) : x^2≤1024 ∧ x^3≤32768 := by
  have sq : x^2≤32*32 := by simpa only [pow_two] using Nat.mul_le_mul h h
  exact ⟨sq,show x^2*x≤(32*32)*32 from Nat.mul_le_mul sq h⟩

private theorem scan_bound :
    scan q limit ε eps C cp δ≤8*sizeN*32+11*(64*sizeM*32768+sizeN*1024) := by
  have cap:=cap_bound q limit ε eps C cp
  have bits:=powers cap
  have base : scan q limit ε eps C cp δ≤8*sizeN*capN+11*(64*sizeM*capN^3+sizeN*capN^2) :=
    NativeAssignedRegularHooks.work A (D).fallback Z G (δ:ℝ) (P).guard good δ.coe_nonneg large
  exact base.trans (Nat.add_le_add (Nat.mul_le_mul_left (8*sizeN) cap)
    (Nat.mul_le_mul_left 11 (Nat.add_le_add (Nat.mul_le_mul_left (64*sizeM) bits.2) (Nat.mul_le_mul_left sizeN bits.1))))

private theorem page_bound :
    pages q limit ε eps C cp δ≤10*(324*sizeN)+4*(8*sizeN*32) :=
  compiledPages_bound D Z G (δ:ℝ) (P).guard good δ.coe_nonneg large
    (cap_bound q limit ε eps C cp) (leaves_bound q limit ε eps C cp)

private theorem payload_bound :
    NativeAssignedRegularRows.payloadSetup (D).trees (D).count≤14*(324*sizeN) :=
  (NativeAssignedRegularRows.setup_bound (D).trees (D).count).trans (Nat.mul_le_mul_left 14 (leaves_bound q limit ε eps C cp))

private theorem index_bound : indexSetup q limit ε eps C cp≤280*(324*sizeN) :=
  (NativeMemoryNumericalSetup.bound (D).count (D).trees).trans (Nat.mul_le_mul_left 280 (population q limit ε eps C cp))

theorem actual : measured q limit ε eps C cp δ≤112064*sizeN+25169920*sizeM :=
  (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (tested_bound q limit ε eps C cp) (read_bound q limit ε eps C cp))
    (scan_bound q limit ε eps C cp δ)) (page_bound q limit ε eps C cp δ))
    (payload_bound q limit ε eps C cp)) (index_bound q limit ε eps C cp)).trans (arithmetic sizeN sizeM)

theorem input : measured q limit ε eps C cp δ≤112064*n+25169920*m :=
  (actual q limit ε eps C cp δ).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ q.addresses.size_le) (Nat.mul_le_mul_left _ q.packed.size_le))

end UndirectedSSSP.NativeAssignedFirstScanBudget
