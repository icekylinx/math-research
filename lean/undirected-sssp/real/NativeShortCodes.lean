import NativeShortProgram
import Mathlib.Logic.Equiv.Fin.Basic

/-! Contiguous arithmetic addresses for the short-price forest. The
maximum-row and fine-lift fields use the already compacted populations.
All other fields use the physical site or hard-host ordinal directly. -/
noncomputable section
namespace UndirectedSSSP.NativeShortCodes
open NativeShortProgram (Shape Node)
variable {n h e l : Nat}
abbrev Suite (n h e l : Nat) := Fin n ⊕ Fin 1 ⊕ Fin h ⊕ Fin e ⊕ Fin l ⊕ Fin h ⊕ Fin h ⊕ Fin n ⊕ Fin n

def forward : Shape n h e l → Suite n h e l
  | .old x => .inl x
  | .floor => .inr (.inl 0)
  | .exceptional x => .inr (.inr (.inl x))
  | .maximum i => .inr (.inr (.inr (.inl i)))
  | .lift i => .inr (.inr (.inr (.inr (.inl i))))
  | .coarse x => .inr (.inr (.inr (.inr (.inr (.inl x)))))
  | .arm x => .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))
  | .fixed x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))
  | .wide x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))

def backward : Suite n h e l → Shape n h e l
  | .inl x => .old x
  | .inr (.inl _) => .floor
  | .inr (.inr (.inl x)) => .exceptional x
  | .inr (.inr (.inr (.inl i))) => .maximum i
  | .inr (.inr (.inr (.inr (.inl i)))) => .lift i
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .coarse x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => .arm x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => .fixed x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x))))))) => .wide x

def suite : Shape n h e l ≃ Suite n h e l where
  toFun := forward
  invFun := backward
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a|a|a|a|a|a|a|a|a <;> try rfl
    obtain rfl : a=0 := Subsingleton.elim _ _
    rfl

def cons {A : Type*} {m : Nat} (t : A ≃ Fin m) : (Fin n ⊕ A) ≃ Fin (n+m) :=
  (Equiv.sumCongr (Equiv.refl _) t).trans finSumFinEquiv

abbrev total (n h e l : Nat) := n+(1+(h+(e+(l+(h+(h+(n+n)))))))
def code : Shape n h e l ≃ Fin (total n h e l) := suite.trans (cons (cons (cons (cons (cons (cons (cons finSumFinEquiv)))))))

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRadialCompiler (parameters referenceGraph)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "O" => referenceGraph q
abbrev size := total N (O).reference.index.size (NativeShortProgram.sparse q).size (NativeRadialStarts.liftCount q)
abbrev address : Node q ≃ Fin (size q) := code

theorem cells : size q≤45*(N+2) := by
  let p := (O).selection.pivots.length
  let k := (parameters N).block
  have high := (NativePaidSlots.size (NativeCoarseNames.names (O))).trans (NativeRadialStarts.high_count q)
  change (NativeShortProgram.sparse q).size≤p+N/k at high
  have fine := ReferenceFineScales.dense_count (O) (NativeRadialCompiler.radial N).eta (NativeGroupedSolve.positive q) k (parameters N).blockPositive
  change NativeRadialStarts.liftCount q≤1+(N+1)/k+p at fine
  have pivots := (O).pivot_bound
  change p≤17*(1+N/ReferencePivots.cap N) at pivots
  have divP := Nat.div_le_self N (ReferencePivots.cap N)
  have divK := Nat.div_le_self N k
  have divF := Nat.div_le_self (N+1) k
  have hosts := (O).reference.index.size_le
  unfold size total
  omega

end UndirectedSSSP.NativeShortCodes
