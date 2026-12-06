import NativeMountedMemoryWords
import NativeGraftSlots
import NativeMemoryRegistration
import NativeFiberSelectedPaths

/-! Bounded protected word lifting for the actual forest produced from
the input quotient. The common selection fixes its hard source at slot
zero and installs original requests and genuine host hooks in the real
first-adjustment program. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftWords
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRoles (Address)
open NativeMarkedFiberJobs (table marks live)
open NativeOldRegistration (Rows test InstalledAt base)
open NativeMemoryJobs (capacity firstFibers)
open NativeMemoryRegistration (prior)
open NativeFiberSelectedPaths (active path)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Output Fees)
section Legacy
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {b : NativeAtomBank.Bank q limit p idx ε}
  {f : Forest b} {d : Directory b f} {fees : Fees q ε} (out : Output f d fees) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => out.forest eps
local notation "F" => table (D).count (D).names (D).fallback
local notation "chosen" => active q P
local notation "E" => NativeWideRows.edges q 4

theorem bounded {src dst : Address N} (word : Addresses.Word (Rows F ε (P).guard T chosen) src dst) :
    ∃ i≤NativeOldRegistration.capacity F src dst,Addresses.Lift 0 word i := by
  let dist := NativeCopiedBoundary.label q
  obtain ⟨_,_,tr,spells⟩ := NativeWideWordLifts.reify q F 4 ε dist chosen (fun _ held => held) word
  obtain ⟨last,ids,_,_,lift,faithful⟩ := NativeWideTrace.lift q 4 (NativeCopiedBoundary.metric q) tr
  obtain ⟨_,j,_,valid⟩ := NativeNumberedLifts.interpret F ε (P).guard T chosen E (NativeWideWordLifts.label q)
    (fun c => NativeGraftSlots.slot out eps (NativeWideBlocks.index c)) (NativeGraftSlots.numbered out eps)
    (NativeGraftSlots.switch out eps) lift (spells ids faithful)
  apply NativeDemandWords.source_cap G dist ε (P).guard F (NativeGroupedSolve.positive q) (fun _ held => held) word
  refine ⟨min j ((F).last dst).val,Nat.min_le_right ..,?_⟩
  cases word with
  | nil =>
    change j=0 at valid
    simp [valid,Addresses.Lift]
  | snoc previous r mem atTail =>
    obtain ⟨e,_,rfl⟩ := mem
    obtain ⟨i,old,paid⟩ := valid
    refine ⟨i,old,?_⟩
    change OrderedCuts.PairLe _ (OrderedCuts.contracted _ ((F).old e.head (min j ((F).last e.head).val)))
    simpa only [NativeOldRegistration.Demand.row,OrderedCuts.forestRow,NativeOldRegistration.Fibers.old,
      NativeOldRegistration.Fibers.slot,Nat.min_assoc,Nat.min_self] using paid

end Legacy

set_option maxHeartbeats 300000
/-- The same admission proof runs on both installed forests. Numeric
limits select the original callback forest for existing callers. -/
inductive ServiceForest where
  | original (limit : Nat)
  | mounted (limit : Nat)
deriving DecidableEq

instance : Coe Nat ServiceForest := ⟨.original⟩
instance (n : Nat) : OfNat ServiceForest n := ⟨.original n⟩


variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (choice : ServiceForest) (ε : ℝ≥0) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
local notation "chosen" => active q P
abbrev forest : NativeMemoryJobs.Forest q.addresses.size :=
  match choice with
  | .original k => NativeMemoryGraft.run q k ε eps
  | .mounted k => NativeMountedCopyMemory.run q k ε eps
local notation "realD" => forest q choice ε eps
local notation "old" => table (realD).count (realD).names (realD).fallback

theorem actual {src dst : Address N} (word : Addresses.Word (Rows old ε (P).guard T chosen) src dst) :
    ∃i≤NativeOldRegistration.capacity old src dst,Addresses.Lift 0 word i := by
  cases choice with
  | original k => exact bounded (NativeMemoryGraft.compile _ _ _) eps word
  | mounted k => exact NativeMountedMemoryWords.bounded (NativeMemoryGraft.prices q ε) (NativeGraftedClocks.run q k ε) eps word

attribute [local irreducible] OrderedCuts.Hierarchy

theorem all_shapes (i : Nat) : OrderedCuts.Hierarchy ((realD).trees i) := by
  cases choice with
  | original k => exact NativeGraftLocations.shapes (NativeMemoryGraft.compile _ _ _) eps i
  | mounted k =>
    simp only [forest,NativeMountedCopyMemory.run]
    let prep := NativeVariableCenters.prepare q (NativeShadowSeeds.seed q k) (NativeShadowSeeds.back q k)
    let cap := NativeAtomCapIndex.build q k
    let bk := NativeAtomBank.build q k prep cap ε
    exact @NativeMountedMemoryWords.shapes n m es s mask q k prep cap ε bk
      (NativeMemoryGraft.prices q ε) (NativeGraftedClocks.run q k ε) eps i

theorem occupied (a : Address N) : 0<(NativeOldFibers.fiber (realD).count (marks (realD).names) (base a)).size := by
  have all_ : ∃(i : Fin (realD).count) (u : MarkTree.Site ((realD).trees i.val)),(realD).names i.val u=some a := by
    cases choice with
    | original k => exact NativeMemoryGraft.all q k ε eps a
    | mounted k => exact NativeMountedMemoryCoverage.role_covered (NativeMemoryGraft.prices q ε) (NativeGraftedClocks.run q k ε) eps a
  obtain ⟨i,u,named⟩ := all_
  have hit := (NativeOldFibers.fiber_exact (realD).count (marks (realD).names) (base a) ⟨i.val,u⟩).mpr
    ⟨i.val,i.isLt,u,a,by simp only [marks,named,Option.toList_some,List.mem_singleton],rfl,rfl⟩
  obtain ⟨j,bound,_⟩ := List.mem_iff_getElem.mp hit
  exact Nat.zero_lt_of_lt bound

local notation "src" => (⟨q.source,.hard⟩ : Address N)
local notation "srcSlot" => (0 : Fin (capacity q realD))
local notation "L" => prior q P realD ε srcSlot
local notation "first" => firstFibers q P realD ε

theorem live_slot (pick : Address N→Fin (capacity q realD)) (below : ∀v,pick v≤(old).last v) (a : Address N) :
    live (realD).count (realD).names ⟨a,pick (base a)⟩=true := by
  let size := (NativeOldFibers.fiber (realD).count (marks (realD).names) (base a)).size
  have positive : 0<size := occupied q choice ε eps a
  have small : (pick (base a)).val≤size-1 := below (base a)
  apply decide_eq_true
  change (pick (base a)).val<size
  omega

theorem common :
    ∃pick : Address N→Fin (capacity q realD),pick src=srcSlot ∧
      (∀v,pick v≤(old).last v) ∧
      ∀e,chosen e → Nonempty (path q P old ε e.tail) →
        test (e.fee ε (P).guard T) ((old).location e.tail (pick e.tail)) ((old).location e.head (pick e.head))=true ∧
        InstalledAt first (L).placement ε (P).guard T pick e := by
  obtain ⟨pick,initial,below,registered⟩ := NativeOldRegistration.common_installed old (all_shapes q choice ε eps)
    (fun _ => 0) ε (P).guard T chosen (fun _ held => held.1) src (fun word => actual q choice ε eps word)
  refine ⟨pick,Fin.ext initial,below,?_⟩
  intro e selected reached
  have paid := (registered e selected reached).1
  refine ⟨paid,NativeOldRegistration.installed_at first (L).placement ε (P).guard T pick e selected.1 ?_ ?_ ?_⟩
  · cases e <;> exact live_slot q choice ε eps pick below _
  · cases e <;> exact live_slot q choice ε eps pick below _
  · exact (NativeExtremeAnchors.test_exact (NativeMemoryJobs.first q P realD ε) _ _ _).trans paid

end UndirectedSSSP.NativeGraftWords
