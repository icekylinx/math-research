import NativeGraftSourceState
import NativeGraftSourceMap
import NativeGraftHostAttachment
import NativeAtomReserves
import NativeBufferedWidths
import NativePhysicalPreorder
import NativeShadowGroups

/-! Construct the common positive-inner and outer physical certificate
from the atomic input bank. These executable definitions precede the
callback forest and can therefore supply its source order directly. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeWideDefining (Vertex)
open NativeLocalCenters (decode)
open NativeGraftHostAttachment (owner)
open NativeShadowGroups (embed)
open NativeMergeHierarchy (Tree Link)
open NativeShadowMerge (unnumber)
open NativeCertificateOrder (start)
open NativeRecordLegs (Outer)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
namespace NativeGraftSourceProgram
abbrev oldCount := (NativeRadialCompiler.referenceGraph q).reference.index.size+4*(8*q.addresses.size)+4*(8*q.addresses.size)
end NativeGraftSourceProgram
namespace NativeGraftCombinedNames
abbrev Count := NativeGraftSourceProgram.oldCount q+(4*(8*q.addresses.size)+4*(8*q.addresses.size))
abbrev Key := Fin (NativeGraftSourceProgram.oldCount q) ⊕ (Vertex q ⊕ Vertex q)
def encode (k : Key q) : Fin (Count q) := finSumFinEquiv (k.map id finSumFinEquiv)
def uncode (k : Fin (Count q)) : Key q := (finSumFinEquiv.symm k).map id finSumFinEquiv.symm

variable {q} {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0}
variable (e : Entry q limit p index ε)
local notation "c" => e.out.base.cache
local notation "names" => e.out.piece.block.names.get
def localKey (x : Fin (e.out.piece.block.size+e.out.piece.block.size)) : Key q :=
  match owner (c) x with
  | some i => .inl (embed q ((names) i))
  | none => .inr ((decode x).map (names) (names))

def source (x : Fin (e.out.piece.block.size+e.out.piece.block.size)) := encode q (localKey e x)

end NativeGraftCombinedNames
open NativeGraftCombinedNames (Count encode uncode source)
namespace NativeGraftInnerSources
def projection (x : Fin (Count q)) : Fin (NativeGraftSourceProgram.oldCount q) :=
  match uncode q x with
  | .inl v => v
  | .inr (.inl v) | .inr (.inr v) => embed q v
def old (x : Fin (NativeGraftSourceProgram.oldCount q)) := encode q (.inl x)
abbrev Shape := Tree (Count q) ℝ≥0 ℝ
variable {q} {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0}
variable (e : Entry q limit p index ε)
local notation "c" => e.out.base.cache
local notation "tree" => NativeAtomRoot.tree (c)
def localFee (f : NativeLocalSelected.Edge e.out.piece.block.size) : ℝ≥0 :=
  ((335:ℝ≥0)/ε)*min f.height.toNNReal e.out.value
def shape : Shape q := NativeGraftSourceMap.map (source e) (localFee e) (NativeAtomReserves.fee e) (tree)

end NativeGraftInnerSources
open NativeGraftInnerSources (Shape old)
variable {q} {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0}
variable (b : Bank q limit p index ε)
namespace NativeGraftCutLookup
def lookup (x : Fin (NativeGraftSourceProgram.oldCount q)) : Option (Entry q limit p index ε) :=
  match unnumber q x with
  | .inl _ => none
  | .inr v => if index.values.get v=0 then none else b.atSite v

end NativeGraftCutLookup
namespace NativeGraftCombinedPockets
def residual (z : Outer q) : Shape q := NativeGraftSourceMap.map (old q) (fun _ => (0:ℝ≥0)) (fun _ => (0:ℝ)) z
def build (z : Outer q) : Shape q :=
  match NativeGraftCutLookup.lookup b (start z).val with
  | none => residual z
  | some e => NativeGraftInnerSources.shape e

end NativeGraftCombinedPockets
namespace NativeGraftCombinedForest
local notation "native" => NativeMergeHierarchy.forest (NativeIntegerRouting.state (NativeShadowMerge.records q limit))
abbrev Edge (q : mask.Quotient) := Link (NativeGraftSourceProgram.oldCount q) (NativeShadowMerge.Id q) Nat

def outer (z : Edge q) : Link (Count q) ℝ≥0 ℝ :=
  ⟨old q z.tail,old q z.head,NativeRecordLegs.cost q z.id,NativeBufferedWidths.width index ε z.height⟩

def tree : Outer q→Shape q
  | .leaf x => NativeGraftCombinedPockets.build b (.leaf x)
  | .join l z r => if z.height=0 then NativeGraftCombinedPockets.build b (.join l z r)
    else .join (tree l) (outer (index:=index) (ε:=ε) z) (tree r)

def forest := (native).map (tree b)

end NativeGraftCombinedForest
namespace NativeGraftCombinedRoster
variable {N : Nat} {I W : Type*}
local notation "parts" => NativeGraftCombinedForest.forest b
def scan : Tree N I W→List (Fin N)→List (Fin N)
  | .leaf x,more => x::more
  | .join l _ r,more => scan l (scan r more)

def names (ts : List (Tree N I W)) := ts.foldr scan []
def missing (ts : List (Tree N I W)) : List (Fin N) :=
  let bits := MSTTreeBuilder.flagIds N (names ts)
  (List.finRange N).filter (fun x => !bits.get x)
def complete (ts : List (Tree N I W)) := ts++(missing ts).map Tree.leaf

def state := NativeGraftSourceState.build (complete (parts))
end NativeGraftCombinedRoster
end UndirectedSSSP
