import NativeMountedMemorySegments

/-! Group just the coupled short occurrences of the same active pocket. Each
separator sends from the true digit of the preceding group. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryBlocks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared Operation)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeWideDefining (Vertex role)
open NativeZeroGraft (plain item)
open NativeOrdinaryGraftedService (field address)
open NativeMountedCopyMemory (Piece pieces atRoot)
open NativeGraftMoves (Port)
open NativeMountedMemoryCoverage (Routed)
open NativeMountedMemoryDirectory (Paid copy)
open NativeMountedMemorySlotBounds (label)
open NativeOldRegistration (Demand)
open OrderedCuts (rank permits)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option Elab.async false

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "par" => NativeRadialCompiler.parameters N
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q par)
local notation "roads" => NativeMountedExteriorInstall.install f eps
local notation "geom" => NativeGroupedSolve.geometry q par
local notation "G" => NativeWideRows.edges q 4
local notation "whole" => NativeWideBlocks.bank G (NativeWideRows.mesh q 4) (NativeWideRows.macroRow q)

local notation "Request_" => Demand (HardeningPipeline.edges q.numerical)
local notation "Place" => (i : Fin f.roots.size) × Site (plain f.roots[i].shell)
local notation "cell" => fun a : Place => item f.roots[a.1].shell a.2

def place (u : Vertex q) : Place := ⟨(NativeGraftMoves.place f u).root,(NativeGraftMoves.place f u).pocket⟩

structure Patch where
  spot : Place
  atom : Entry q limit p index ε
  present : (cell spot).cell=some atom
  positive : 0<atom.out.value
  mode : NativeLocalModes.mode (NativeAtomServiceGraph.block atom.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive

theorem Patch.unique {a b : Patch f} (same : a.spot=b.spot) : a=b := by
  rcases a with ⟨i,a,ha,pa,ma⟩
  rcases b with ⟨j,b,hb,pb,mb⟩
  obtain rfl : i=j := same
  obtain rfl : a=b := Option.some.inj (ha.symm.trans hb)
  rfl

def Legal (u : Vertex q) (d : Fin 4) := d∈(field (cell (place f u))).digits u

theorem native (u : Vertex q) : Legal f u 0 := NativeMountedMemoryCoverage.native _ _

variable (η : ℝ) (dist : Fin q.addresses.size→ℝ≥0)
local notation "path" => NativeMountedMemoryRoutes.Route fees f eps η

def Jump (u v : Vertex q) (ops : List Request_) : Prop := ∀d,Legal f u d→path (u,d) (v,0) ops

inductive Chunks : Bool→Vertex q→Vertex q→List Request_→Prop where
  | nil (u) : Chunks true u u []
  | jump {start u v ds es flag} (prior : Chunks flag start u ds) (exit_ : Jump fees f eps η u v es) :
      Chunks true start v (ds++es)
  | group {start u v ds es} (prior : Chunks true start u ds) (atom : Patch f)
      (left : atom.spot=place f u) (right : atom.spot=place f v) (block : NativeMountedMemorySegments.Block atom.atom dist u v es) :
      Chunks false start v (ds++es)

local notation "chunks" => Chunks fees f eps η dist
local notation "sel" => NativeDemandWords.Selected geom dist (par).guard

theorem add_short {first u v ops flag} (prior : chunks flag first u ops) (a : Patch f)
    (left : a.spot=place f u) (right : a.spot=place f v)
    (k : Fin a.atom.out.base.cache.short.length) (tail : a.atom.out.piece.block.names.get (a.atom.out.base.cache.short.get k).fromPort=u)
    (head : a.atom.out.piece.block.names.get (a.atom.out.base.cache.short.get k).toPort=v)
    (chosen : sel (a.atom.out.base.cache.short.get k).demand) :
    chunks false first v (ops++[(a.atom.out.base.cache.short.get k).demand]) := by
  cases flag with
  | true =>
    have block := NativeMountedMemorySegments.single a.atom dist k chosen
    exact .group prior a left right (tail ▸ head ▸ block)
  | false =>
    cases prior with
    | group prefix_ b l r old =>
      obtain rfl : b=a := Patch.unique f (r.trans left.symm)
      have next := NativeMountedMemorySegments.snoc b.atom dist old k chosen tail
      rw [head] at next
      simpa only [List.append_assoc] using (Chunks.group prefix_ b l right next)

variable (metric : ∀x,OriginalOutput.IsDistance (NativeSelectedPaths.graph q.numerical) q.source x (dist x)) (nonnegative : 0≤η)
include metric nonnegative in
theorem realize {flag u v ops} (parts : chunks flag u v ops) :
    ∃d,Legal f v d ∧ (flag=true→d=0) ∧ path (u,0) (v,d) ops := by
  induction parts with
  | nil => exact ⟨0,native f _,fun _ => rfl,.nil _⟩
  | jump prior jump ih =>
    obtain ⟨d,legal,_,route⟩ := ih
    exact ⟨0,native f _,fun _ => rfl,NativeMountedMemoryRoutes.append fees f eps η route (jump d legal)⟩
  | group prior a l r block ih =>
    obtain ⟨d,_,reset,route⟩ := ih
    obtain rfl : d=0 := reset rfl
    obtain ⟨j,legal,run⟩ := NativeMountedMemorySegments.realize fees f eps η a.atom dist metric a.spot.1 a.spot.2
      a.present a.positive a.mode nonnegative block
    refine ⟨j,?_,by simp,NativeMountedMemoryRoutes.append fees f eps η route run⟩
    unfold Legal
    rw [←r]
    exact legal

end UndirectedSSSP.NativeMountedMemoryBlocks
