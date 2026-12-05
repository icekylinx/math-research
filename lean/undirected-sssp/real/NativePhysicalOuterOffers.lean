import NativeRetimeMixedService
import NativeBufferedHostOwners
import NativeForestLCA

/-! Generate exterior discovery alternatives for the consecutive live
names of the actual registered jobs. The LCA in the owner-tagged buffered
forest identifies a catalogue group by its integer address. The two child
memberships certify the entry and exit portals of the stored DFS walk. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativePhysicalOuterOffers
open scoped NNReal
open NativeCertificateRouter (Quote)
open NativeRetimeMixedService (Offer)
open NativeMergeHierarchy (Tree Link)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {prep : Prepared q (seed q limit) (back q limit)}
  {cap : NativeAtomCapIndex.Compiled q limit} {bank : Bank q limit prep cap ε}
  {f : Forest bank} {d : Directory bank f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q (out.forest eps)
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativeCappedMemory.anchors q P D
local notation "src" => NativeMemoryCertificateOrigins.origin out eps
local notation "rows" => NativeShadowMerge.records q limit
local notation "cat" => NativeCatalogBoundaries.catalog rows
local notation "live" => NativeMemoryJobs.enabled q P D

private def pairwise {A : Type*} (xs : List A) := xs.zip xs.tail

def label {N : Nat} (t : NativeBufferedHostOwners.Tagged N) : Tree N Unit Nat :=
  NativeGraftSourceMap.map id (fun _ => ()) (fun e => e.height.2) t

def parents (q : mask.Quotient) (limit : Nat) :=
  let tagged := (NativeBufferedHostOwners.run q limit).map label
  NativeForestLCA.prepare tagged.toArray.toVector

private def child {A : Type*} [DecidableEq A] {k : Nat} (members : Fin k→List A) (x : A) :
    Option {i : Fin k // x∈members i} :=
  (List.finRange k).findSome? (fun i => if atI : x∈members i then some ⟨i,atI⟩ else none)

variable (idx : NativeRosterDirectory.Compiled (NativeShadowMerge.records q limit))
  (group : Member (NativeShadowMerge.records q limit))
  (l r : NativeRecordLegs.Outer q) (e : NativeGraftCombinedForest.Edge q) (fork : group.val.tree=.join l e r)
local notation "plan" => NativeShadowFinish.build q limit idx group l r e fork
local notation "layout" => NativeRosterFinish.directory rows idx group l r e fork
local notation "arity" => (idx.data.get (address rows group)).size
local notation "region" => (fun i => ((layout).children ((plan).order.get i).1).tree.leaves)

private def crossed (x y : H) (onX : live x=true) (onY : live y=true) (i j : Fin (arity-1+1))
    (before : i<j) (inX : src x∈region i) (inY : src y∈region j) : Quote G pts x y := by
  let keep (v : Fin 2) : Fin (arity-1+1) := if v=0 then i else j
  let names : Vector H 2 := #v[x,y]
  have two (u : Fin 2) : u=0 ∨ u=1 := by
    by_cases h : u.val=0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by have small := u.isLt;change u.val=1;omega))
  have asc : StrictMono keep := by
    intro u v lt
    rcases two u with rfl|rfl <;> rcases two v with rfl|rfl <;> simp_all [keep]
  have selected (v : Fin 2) : live (names.get v)=true := by
    rcases two v with rfl|rfl <;> first | exact onX | exact onY
  have held (v : Fin 2) : src (names.get v)∈region (keep v) := by
    rcases two v with rfl|rfl <;> first | exact inX | exact inY
  exact NativeGraftMixedBoundaries.packet out eps idx group l r e fork keep asc names selected held 0

private def reversed {A V J : Type*} {g : OriginalOutput.Graph V ℝ≥0 J} {p : NativeClockGaps.Anchors A V}
    {x y : A} (price : Quote g p x y) : Quote g p y x := ⟨price.amount,⟨price.leg.back,price.priced⟩⟩

private def priceAt (x y : H) (onX : live x=true) (onY : live y=true) : Option (Quote G pts x y) := do
  let i ← child region (src x)
  let j ← child region (src y)
  if fwd : i.val<j.val then
    return crossed out eps idx group l r e fork x y onX onY i.val j.val fwd i.property j.property
  else if back : j.val<i.val then
    return reversed (crossed out eps idx group l r e fork y x onY onX j.val i.val back j.property i.property)
  else none

private def groupQuote (x y : H) (onX : live x=true) (onY : live y=true) : Option (Quote G pts x y) :=
  match stored : group.val.tree with
  | .leaf _ => none
  | .join l z r => if z.height=0 then none else priceAt out eps idx group l r z stored x y onX onY

private def groups (q : mask.Quotient) (limit : Nat) :=
  NativeMergePointers.scatter ((NativeCatalogBoundaries.catalog (NativeShadowMerge.records q limit)).entries.attach.map
    (fun a => (address (NativeShadowMerge.records q limit) a,a)))

private def select (owner : Fin (NativeGraftSourceProgram.oldCount q)→ Fin (NativeGraftSourceProgram.oldCount q)→Option Nat)
    (table : Vector (Option (Member (NativeShadowMerge.records q limit))) ((cat).slots+1))
    (pair : H×H) : Option (Offer G pts) := do
  if first : live pair.1=true then
    if last : live pair.2=true then
      let id ← owner (src pair.1) (src pair.2)
      let group ← table.toArray[id]?.join
      let price ← groupQuote out eps idx group pair.1 pair.2 first last
      return ⟨pair.1,pair.2,price⟩
    else none
  else none

variable (δ η : ℝ)
local notation "F" => NativeMemoryJobs.family q P D δ η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)

def inventory : List (Offer G pts) :=
  let ids := parents q limit
  let table := groups q limit
  let finish := NativeRosterDirectory.build rows
  let names := NativeRetimeItineraryIndex.roots F T
  names.toList.flatMap (fun row => (pairwise (row.filterMap id)).filterMap
    (select out eps finish (NativeForestLCA.query ids) table))

theorem volume : (inventory out eps δ η).length≤((NativeRetimeItineraryIndex.roots F T).toList.map List.length).sum := by
  let choose := select out eps (NativeRosterDirectory.build rows) (NativeForestLCA.query (parents q limit)) (groups q limit)
  have coarse (xs : List (List (Option H))) :
      (xs.flatMap (fun row => (pairwise (row.filterMap id)).filterMap choose)).length≤(xs.map List.length).sum := by
    induction xs with
    | nil => rfl
    | cons row xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      refine Nat.add_le_add (List.length_filterMap_le .. |>.trans ?_) ih
      unfold pairwise
      rw [List.length_zip]
      exact (Nat.min_le_left ..).trans (List.length_filterMap_le ..)
  exact coarse _

variable (slot : Fin (NativeMemoryJobs.capacity q (out.forest eps)))
  (j : NativeCopiedForest.Job q.addresses.size (2*NativeMemoryJobs.capacity q (out.forest eps)) (out.forest eps).count)
  (listed : j∈(NativeMemoryRegistration.raw q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) δ η slot).jobs)

def compile := NativeRetimeMixedService.compile q P D δ η slot (inventory out eps δ η) j listed

theorem normalized :
    let code := compile out eps δ η slot j listed
    NativeCappedGridResidency.Normal code.depth code.program none :=
  NativeRetimeMixedService.normalized q P D δ η slot (inventory out eps δ η) j listed

end UndirectedSSSP.NativePhysicalOuterOffers
