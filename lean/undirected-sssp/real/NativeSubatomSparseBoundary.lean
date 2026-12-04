import NativeSubatomSparseStationary
import NativeSubatomSparseRoot
import NativeSubatomSparseQueries

/-! At a returned LCA, each of the two incident strict children has
a constant true name and the names differ. The same local interface
holds at the external boundary via the actual root partition. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomSparseBoundary
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Class)
open NativeSubatomSparseDivergence (combined)
open NativeSubatomMergeEdges (real)
open NativeScaleDivergence (Diverges)
open NativeLocalGatePass (Price)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "base" => NativeSubatomPhysicalForest.forest es conn s j
local notation "H" => NativeSubatomPricedForest.fee es conn s j
local notation "P" => NativeSubatomSparseInput.price es conn s j
local notation "K" => NativeSubatomZeroNames.cell es conn s j
local notation "L" => NativeSubatomPositiveProjection.length es conn s j
local notation "stage" => combined K P L none
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "F" => NativeSubatomSparseInput.forest es conn s j
local notation "E" => NativeSubatomSparseInput.rows es conn s j
local notation "at_" => NativeSubatomSparseInput.place es conn s j
local notation "label" => NativeSubatomCutOrder.name es conn s j

theorem reverse {V : Nat} {I W : Type*} {x y : Fin V} {t : Tree V I W} {e} (cross : Diverges x y t e) : Diverges y x t e := by
  induction cross with
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | across a b => exact .back b a
  | back a b => exact .across b a

theorem coherent (t : NativeSubatomPhysicalForest.Branch es conn s j) (mem : t∈base) (x y w : Fin (4*n)) (e)
    (d : Diverges (at_ x) (at_ y) (stage t) e) (inside : Class (NativeIntegerRouting.state E) (·<e.height.val) (at_ x) (at_ w)) :
    label (NativeSubatomStrictReplay.cut (P e.height)) x=label (NativeSubatomStrictReplay.cut (P e.height)) w := by
  let h := e.height.val
  have member : stage t∈F := NativeSubatomSparseDivergence.forest es conn s j ▸ List.mem_map.mpr ⟨t,mem,rfl⟩
  obtain ⟨v,inV,cut⟩ := (NativeSubatomMeetingCuts.replay F (NativeSubatomSparseInput.joined es conn s j)
    (NativeSubatomSparseInput.ordered es conn s j) (NativeSubatomSparseInput.names es conn s j) h _ _).mp inside
  have unique := (NativeSubatomSparseInput.names es conn s j).nodup_iff.mpr (List.nodup_finRange _)
  have eq := NativeSubatomSparseDivergence.only F Tree.leaves unique inV member (Tree.cut_inside _ _ cut).1 (NativeSubatomMeetingCuts.ends d).1
  subst v
  have both := Tree.cut_inside _ _ cut
  apply NativeSubatomSparseStationary.localCut es conn s j none t (NativeSubatomSparseBranches.actual es conn s j t mem) x y w
    (NativeSubatomSparseDivergence.raw es conn s j t mem (real x) both.1) (NativeSubatomSparseDivergence.raw es conn s j t mem (real w) both.2) e d cut

def allow (k : Fin (B+1)) (w : Price) := decide (w<NativeSubatomSparseInput.height es conn s j k)

theorem down (k : Fin (B+1)) {a b : Price} (le : a≤b) (low : allow es conn s j k b=true) : allow es conn s j k a=true :=
  decide_eq_true (le.trans_lt (of_decide_eq_true low))

theorem finite (k : Fin (B+1)) : allow es conn s j k ⊤=false := decide_eq_false not_top_lt

theorem opening (i : Fin B) : allow es conn s j i.castSucc=NativeSubatomStrictReplay.cut (P i) := by
  funext z
  unfold allow NativeSubatomSparseInput.height
  rw [dite_eq_left (show i.castSucc.val<B from i.isLt)]
  rfl

theorem exterior : allow es conn s j (Fin.last B)=NativeSubatomSparseRoot.all := by
  funext z
  simp only [allow,NativeSubatomSparseInput.height,Fin.val_last,lt_irrefl,dite_false,NativeSubatomSparseRoot.all]

def Joined (k : Fin (B+1)) (x w : Fin (4*n)) := Class (NativeIntegerRouting.state E) (·<k.val) (at_ x) (at_ w)

theorem trueNames (k : Fin (B+1)) (x y : Fin (4*n)) (apart : at_ x≠at_ y)
    (observed : (∃i : Fin B,NativeIntegerRouting.locate E (at_ x) (at_ y)=some i.val ∧ k=i.castSucc) ∨
      (NativeIntegerRouting.locate E (at_ x) (at_ y)=none ∧ k=Fin.last B)) :
    let name := label (allow es conn s j k)
    name x≠name y ∧ (∀w,Joined es conn s j k x w → name x=name w) ∧ (∀w,Joined es conn s j k y w → name y=name w) := by
  dsimp only
  rcases observed with ⟨i,found,rfl⟩|⟨found,rfl⟩
  · rw [opening]
    obtain ⟨t,inside,e,d,eq⟩ := NativeSubatomSparseSeparation.landing es conn s j x y apart found
    have ksame : e.height=i := Fin.ext eq
    refine ⟨NativeSubatomSparseSeparation.separates es conn s j x y apart i found,?_,?_⟩
    · intro w same
      rw [←ksame] at same ⊢
      exact coherent es conn s j t inside x y w e d same
    · intro w same
      rw [←ksame] at same ⊢
      exact coherent es conn s j t inside y x w e (reverse d) same
  · rw [exterior]
    exact ⟨fun equal => NativeIntegerRouting.outside E (·<B) (fun a b => a.trans_lt b) _ _ apart found
      ((NativeSubatomSparseRoot.classes es conn s j x y).mpr equal),fun w h => (NativeSubatomSparseRoot.classes es conn s j x w).mp h,
      fun w h => (NativeSubatomSparseRoot.classes es conn s j y w).mp h⟩

end UndirectedSSSP.NativeSubatomSparseBoundary
