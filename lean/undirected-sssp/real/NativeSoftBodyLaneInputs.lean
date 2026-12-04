import NativeSoftBodyLaneTicks
import NativeSoftBodyPhysicalRanks
import NativePassiveForest

/-! Encode a request directly from its old leaf rank, selected placement
tick and movement direction. The sixteen-lane lift never inspects a
typed root path in the encoder. -/
namespace UndirectedSSSP.NativeSoftBodyLaneInputs
open NativeSoftBodyPhysicalRanks (Input reference)
open NativeSoftBodyPortKeys (group rear)
open NativeSoftBodyPassivePorts (banked)
open NativePhysicalExtremes (Position fixed)
open NativeFiberRefinement (port)
open NativeCappedForest (ClockTree)
open NativeLaneAnchors (tree point lift code)
open NativeScopedPlacements (anchor)
open AffordablePlacement (span)
open OrderedCuts (rank)
open MarkTree (Site)

def direction : Position t → Option Bool
  | .original _ => none
  | .first _ => some true
  | .last _ => some false
  | .left p | .right p => direction p

private theorem fixed_bits (x : Site t) : banked (fixed x)=false ∧ rear (fixed x)=false := by
  induction x with
  | vertex => exact ⟨rfl,rfl⟩
  | left x ih | right x ih => exact ih

private theorem bits (ν : ℝ) (p : Position t) (k : Fin 16) :
    banked (lift ν p k)=(direction p).isSome ∧ rear (lift ν p k)=((direction p)==some false) := by
  induction p generalizing ν with
  | original m => exact fixed_bits _
  | @first t x => cases t <;> exact ⟨rfl,rfl⟩
  | @last t x => cases t <;> exact ⟨rfl,rfl⟩
  | left p ih | right p ih => exact ih _

structure Seed (n : Nat) where
  oldRank : Fin n
  tick : Nat
  move : Option Bool
  lane : Fin 16
  real : Bool

structure Words where
  id : Nat
  tick : Nat
  rearReal : Bool
  moved : Bool
deriving DecidableEq

def encode (ticks : Array NativeSoftBodyLaneTicks.Word) (s : Seed n) : Words :=
  ⟨16*s.oldRank.val+s.lane.val,NativeSoftBodyLaneTicks.lookup ticks s.tick s.lane,
    (s.move==some false) && s.real,s.move.isSome⟩

def erase (x : Input n w) : Words := ⟨x.id.val,x.tick.val,x.rearReal,x.banked⟩

theorem actual {t : ClockTree} (ν : ℝ) (p : Position t) (a : NativeCopiedRows.Copy n (2*c)) :
    let seed : Seed (rank.lpack t) := ⟨⟨rank (anchor p),OrderedCuts.rank_lt _⟩,p.tick,direction p,code a,a.role.role.real⟩
    encode (NativeSoftBodyLaneTicks.table t) seed=
      erase (reference (fun x => NativePassiveForest.virtual (rank x)) (lift ν p (code a))) := by
  intro seed
  obtain ⟨active,atRear⟩ := bits ν p (code a)
  simp [seed,encode,erase,reference,group,active,atRear,NativeSoftBodyLaneTicks.actual t ν,
    NativeLaneAnchors.lift_anchor,NativeLaneAnchors.rank_point,NativePassiveForest.virtual_code]

end UndirectedSSSP.NativeSoftBodyLaneInputs
