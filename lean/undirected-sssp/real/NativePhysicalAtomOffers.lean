import NativePhysicalOuterOffers
import NativeAtomOrdinaryOffers
import NativeAtomOrdinaryWord

/-! Install ordinary strict-discovery fares on literal consecutive
memory names. Every occupied atom is visited once when making the
port-fare directory. Only the two actual original-vertex addresses
are compared when a physical pair reads its destination bucket. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativePhysicalAtomOffers
open scoped NNReal
open NativeCertificateRouter (Quote Fits transfer)
open NativeRetimeMixedService (Offer)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {prep : Prepared q (seed q limit) (back q limit)}
  {cap : NativeAtomCapIndex.Compiled q limit} {bank : Bank q limit prep cap ε}
  {f : Forest bank} {d : Directory bank f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q (out.forest eps)
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "ss" => NativePlanningLegs.points q
local notation "pts" => NativeCappedMemory.anchors q P D
local notation "src" => NativeMemoryCertificateOrigins.origin out eps
local notation "on" => NativeMemoryJobs.enabled q P D

noncomputable def portName (e : Entry q limit prep cap ε) (i : Fin e.out.piece.block.size) :=
  NativeShadowGroups.embed q (e.out.piece.block.names.get i)

private theorem fits (e : Entry q limit prep cap ε) (i : Fin e.out.piece.block.size) :
    Fits (source:=NativeAtomReserves.hosts e) (points:=ss) (portName e i) i :=
  let a := NativePlanningLegs.at_target q (e.out.piece.block.names.get i)
  ⟨a.1.symm,a.2.symm⟩

noncomputable def embed (e : Entry q limit prep cap ε) (r : NativeClippedBoundaryTape.Row G (NativeAtomReserves.hosts e)) :
    Offer G ss := ⟨portName e r.src,portName e r.dst,⟨r.road.amount,⟨transfer r.road.leg (fits e _) (fits e _),r.road.priced⟩⟩⟩

noncomputable def ports (e : Entry q limit prep cap ε) : List (Offer G ss) :=
  if pos : 0<e.out.value then
    (NativeAtomOrdinaryOffers.offers e (NativeAtomOrdinaryWord.scale q).rank 4 (by decide) pos eps).map (embed e)
  else []

noncomputable def directory (b : Bank q limit prep cap ε) :=
  BusinessIndex.bucketed (fun r : Offer G ss => some r.dst) ((b.rows.toList.filterMap id).flatMap (ports eps))

theorem stored (e : Entry q limit prep cap ε) (actual : some e∈bank.rows.toList)
    (r : Offer G ss) (issued : r∈ports eps e) : r∈(directory eps bank).get r.dst := by
  rw [directory,BusinessIndex.bucketed_at]
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨e,List.mem_filterMap.mpr ⟨some e,actual,rfl⟩,issued⟩,by simp⟩

noncomputable def lift (x y : H) (hx : on x=true) (hy : on y=true) (r : Offer G ss)
    (left : r.src=src x) (right : r.dst=src y) : Offer G pts := by
  have a := NativeMemoryCertificateOrigins.projection out eps x hx
  have b := NativeMemoryCertificateOrigins.projection out eps y hy
  rw [←left] at a
  rw [←right] at b
  exact ⟨x,y,⟨r.road.amount,⟨transfer r.road.leg a b,r.road.priced⟩⟩⟩

noncomputable def pair (index : Vector (List (Offer G ss)) (NativeGraftSourceProgram.oldCount q)) (x y : H) :
    List (Offer G pts) :=
  if hx : on x=true then if hy : on y=true then
    (index.get (src y)).filterMap fun r =>
      if l : r.src=src x then if h : r.dst=src y then some (lift out eps x y hx hy r l h) else none else none
  else [] else []

theorem present (x y : H) (hx : on x=true) (hy : on y=true)
    (r : Offer G ss) (inTable : r∈(directory eps bank).get (src y)) (left : r.src=src x) (right : r.dst=src y) :
    lift out eps x y hx hy r left right∈pair out eps (directory eps bank) x y := by
  unfold pair
  simp only [dite_eq_left hx,dite_eq_left hy]
  exact List.mem_filterMap.mpr ⟨r,inTable,by simp only [dite_eq_left left,dite_eq_left right]⟩

theorem origin (x y : H) (r : Offer G pts) (obtained : r∈pair out eps (directory eps bank) x y) :
    ∃ (e : Entry q limit prep cap ε),some e∈bank.rows.toList ∧
      ∃ b∈ports eps e,b.road.amount=r.road.amount ∧ r.src=x ∧ r.dst=y := by
  unfold pair at obtained
  split at obtained
  · split at obtained
    · obtain ⟨b,found,ok⟩ := List.mem_filterMap.mp obtained
      split at ok
      · split at ok
        · obtain rfl := Option.some.inj ok
          rw [directory,BusinessIndex.bucketed_at] at found
          obtain ⟨e,listed,kept⟩ := List.mem_flatMap.mp (List.mem_filter.mp found).1
          obtain ⟨op,saved,actual⟩ := List.mem_filterMap.mp listed
          change op=some e at actual
          exact ⟨e,actual ▸ saved,b,kept,rfl,rfl,rfl⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

variable (δ η : ℝ)
local notation "F" => NativeMemoryJobs.family q P D δ η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)

noncomputable def inventory : List (Offer G pts) :=
  let index := directory eps bank
  let names := NativeRetimeItineraryIndex.roots F T
  names.toList.flatMap fun row =>
    let xs := row.filterMap id
    (xs.zip xs.tail).flatMap (fun p => pair out eps index p.1 p.2)

noncomputable def all := NativePhysicalOuterOffers.inventory out eps δ η ++ inventory out eps δ η

variable (slot : Fin (NativeMemoryJobs.capacity q (out.forest eps)))
  (j : NativeCopiedForest.Job q.addresses.size (2*NativeMemoryJobs.capacity q (out.forest eps)) (out.forest eps).count)
  (listed : j∈(NativeMemoryRegistration.raw q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) δ η slot).jobs)

noncomputable def compile := NativeRetimeMixedService.compile q P D δ η slot (all out eps δ η) j listed

theorem normalized :
    let code := compile out eps δ η slot j listed
    NativeCappedGridResidency.Normal code.depth code.program none :=
  NativeRetimeMixedService.normalized q P D δ η slot (all out eps δ η) j listed

end UndirectedSSSP.NativePhysicalAtomOffers
