import NativeSubatomWindowOrigins
import NativeLargeSubatomVolume

/-! Every strict subradius physical component avoids the postorder
pivots of the actual local MST. Thus at most four copies of fewer than
b physical vertices can participate in its exact-price edge sort. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomTinyGeometry
open scoped NNReal
open OriginalSSSP (Edges)
open NativeSubatomGateGeometry (radius)
open NativeLocalArmBounds (forest)
open NativeWideBlocks (decode)
open LocalArms (Uses)
open Bottleneck (Path)
open TruncatedPrim (Connected)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
set_option quotPrecheck false
local notation "pivot" => (NativeLocalPivots.bits es conn s).get
local notation "f" => forest es conn s
local notation "rad" => radius es conn s

theorem unmarked (x : Fin n) (pos : 0<rad x) : pivot x=false := by
  cases yes : pivot x with
  | false => rfl
  | true =>
    have mini : LocalAdmission.RootMinimal es f := by
      change LocalAdmission.RootMinimal es (NativeLocalEntrance.ownerTree es conn s)
      rw [NativeLocalEntrance.owner_exact]
      exact OwnerForest.minimal (OriginalLocal.covered es) _
    have zero := mini x x 0 ((NativeLocalArmBounds.rooted es conn s x).mpr yes) le_rfl (.nil _)
    exact False.elim ((not_le_of_gt pos) (by exact_mod_cast zero))

theorem constant {x y : Fin n} {i : Fin m} (edge : Uses es x i y) (cheap : (es.get i).weight<rad x) :
    rad x=rad y := by
  have covers : OwnerForest.Covers es (NativeLocalEntrance.keep es conn).get := by
    rw [NativeLocalEntrance.keep_exact];exact OriginalLocal.covered es
  have strict : LocalArms.Price es i<(LocalArms.data es f x).radius := by exact_mod_cast cheap
  have same := congrArg Prod.snd (OwnerForest.strict_same covers pivot edge strict)
  exact Subtype.ext same

def Raw (limit : ℝ≥0) (x y : Fin n) := ∃i,Uses es x i y ∧ (es.get i).weight<limit

theorem deleted {x y : Fin n} (bound : ℝ≥0) (walk : Path (Raw es bound) x y) (initial : bound≤rad x) :
    Path (NativeLocalPivots.Step es conn s) x y ∧ rad x=rad y := by
  have via := (HandledSpanningForest.threshold es (·<bound) (fun h ok => h.trans_lt ok)).mpr walk
  clear walk
  induction via with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons u v w e _ ih =>
    obtain ⟨i,mem,edge,less⟩ := e
    have eq := constant es conn s edge (less.trans_le initial)
    have atV := initial.trans_eq eq
    obtain ⟨after,same⟩ := ih atV
    refine ⟨.cons ?_ after,eq.trans same⟩
    have uok := unmarked es conn s u ((es.get i).weight.property.trans_lt (less.trans_le initial))
    have vok := unmarked es conn s v ((es.get i).weight.property.trans_lt (less.trans_le atV))
    rw [←NativeTwoPass.same_handles] at mem
    obtain ⟨r,read,_,ways⟩ := edge
    obtain rfl := Option.some.inj read
    rcases ways with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨(i,false),mem,l,r,uok,vok⟩
    · exact ⟨(i,true),mem,r,l,uok,vok⟩

theorem small (x : Fin n) (bound : ℝ≥0) (positive : 0<rad x) (initial : bound≤rad x)
    (copies : List (Fin (4*n))) (unique : copies.Nodup)
    (paths : ∀c∈copies,Path (Raw es bound) x (decode c).site) :
    copies.length<4*NativeLocalPivots.limit n := by
  obtain ⟨G,short,all⟩ := NativeLocalPivots.deleted es conn s x (unmarked es conn s x positive)
  have cap := NativeLargeSubatomVolume.copy_count copies unique G (fun c mem => all _ (deleted es conn s bound (paths c mem) initial).1)
  exact cap.trans_lt (Nat.mul_lt_mul_of_pos_left short (by decide))

end UndirectedSSSP.NativeSubatomTinyGeometry
