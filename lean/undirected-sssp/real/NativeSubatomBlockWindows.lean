import NativeSubatomBlockRadii
import NativeSubatomInternalForest

/-! Classify ordinary blocks by their measured maximum internal edge H
and actual minimum gate T. When 2H < T, the entire internal mesh finishes
before even the first rounded attachment. Otherwise σ ≤ T ≤ 2H ≤ 2K⁴s
and s ≤ T ≤ K⁴n³σ for the attaining gate's actual corridor name.
No median cut, division of a real input, or per-block n¹⁰ product is
needed. Zero-base blocks have only zero-price internal links. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomBlockWindows
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomGateRows (E edges ranks originals)
open NativeSubatomGateThreshold (theta)
open NativeSubatomBlockRadii (Block owner roster base choose)
open NativeSubatomMacroSpread (factor)
open NativeSubatomGateGeometry (radius)
open NativeLocalGatePass (Price)
open NativeWideBlocks (decode index price)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "net" => edges es conn s j
local notation "rank" => ranks es conn s j
local notation "B" => Block es conn s j
local notation "own" => owner es conn s j
local notation "K" => factor es conn s j
local notation "ro" => roster es conn s j
local notation "sparse" => NativeSubatomInternalForest.selected es conn s j
local notation "values" => theta es conn s j
local notation "fees" => NativeSubatomCorridorNames.rows es conn s

def bundles :=
  let rows := net
  let homes := (NativeBareComponents.partition net (NativeGateBlockSweep.flags net rank)).2.owner
  BusinessIndex.bucketed (fun i => some (homes.get (rows.get i).left)) sparse

theorem grouped (c : B) (i : Fin (E es conn s j)) : i∈(bundles es conn s j).get c ↔
    i∈sparse ∧ own ((net).get i).left=c := by simp [bundles,BusinessIndex.bucketed_at,NativeSubatomBlockRadii.owner,NativeGateBlockSweep.owner,NativeBareComponents.block]

theorem tied {i : Fin (E es conn s j)} (kept : i∈sparse) : own ((net).get i).left=own ((net).get i).right := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp kept
  apply (NativeBareComponents.connected ..).mpr
  refine .cons ⟨_,⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩,?_⟩ (.nil _)
  have hit := (NativeSubatomInternalForest.named es conn s j _).mp ⟨k,rfl⟩
  exact (Vector.getElem_map _ _).trans (decide_eq_true hit)

theorem fee (c : B) (i : Fin (E es conn s j)) (mem : i∈(bundles es conn s j).get c) :
    ((net).get i).weight≤K^4*(base es conn s j).get c := by
  obtain ⟨kept,src⟩ := (grouped es conn s j c i).mp mem
  let e := (net).get i
  let a := (originals es conn s j).get i
  have dst := (tied es conn s j kept).symm.trans src
  have l := (NativeSubatomBlockRadii.span es conn s j e.left).2
  have r := (NativeSubatomBlockRadii.span es conn s j e.right).2
  rw [show own e.left=c from src] at l
  rw [show own e.right=c from dst] at r
  have small := NativeSubatomWindowOrigins.guard es conn s j a (List.get_mem _ i)
  have el : e.left=index a.tail := by rw [show e=_ from NativeSubatomGateRows.get es conn s j i]
  have er : e.right=index a.head := by rw [show e=_ from NativeSubatomGateRows.get es conn s j i]
  rw [el,NativeWideBlocks.decode_index] at l
  rw [er,NativeWideBlocks.decode_index] at r
  rw [NativeSubatomGateRows.get]
  exact small.trans ((mul_le_mul_of_nonneg_left (max_le l r) (by positivity)).trans_eq (by ring))

def bankMax {A : Type*} (score : A→ℝ≥0) (xs : List A) := xs.foldl (fun old i => max old (score i)) 0

theorem below {A : Type*} (score : A→ℝ≥0) (xs : List A) (b : ℝ≥0) :
    bankMax score xs≤b ↔ ∀i∈xs,score i≤b := by
  have fold (ls : List A) (r : ℝ≥0) : ls.foldl (fun w i => max w (score i)) r≤b ↔ r≤b ∧ ∀i∈ls,score i≤b := by
    induction ls generalizing r with
    | nil => simp
    | cons a as ih => simp only [List.foldl_cons,ih,max_le_iff,List.mem_cons,forall_eq_or_imp];tauto
  rw [bankMax,fold]
  simp

def maxima := let g := net
  (bundles es conn s j).map (bankMax (fun i => (g.get i).weight))
def minima := choose es conn s j values

theorem upper (c : B) : (maxima es conn s j).get c≤K^4*(base es conn s j).get c := by
  rw [show (maxima es conn s j).get c=_ from Vector.getElem_map _ c.isLt,below]
  exact fee es conn s j c

theorem lower (c : B) :
    let x := (minima es conn s j).get c
    own x=c ∧ (base es conn s j).get c≤radius es conn s (decode x).site ∧
      ∀v,own v=c → (values).get x≤(values).get v := by
  obtain ⟨o,minimum⟩ := NativeSubatomBlockRadii.chosen es conn s j values c
  refine ⟨o,?_,minimum⟩
  have b := (NativeSubatomBlockRadii.span es conn s j ((choose es conn s j values).get c)).1
  rw [o] at b
  exact b

inductive Mode (k : Nat) where
  | zero | isolated | aligned (name : Fin k)
  deriving DecidableEq

def modes :=
  let base_ := base es conn s j
  let highest := maxima es conn s j
  let who := minima es conn s j
  let gate := values
  let tags := NativeSubatomWindowOrigins.feeNames es conn s j
  Vector.ofFn (fun c : B => if base_.get c=0 then Mode.zero else
    let h := highest.get c
    let x := who.get c
    if (↑(h+h):Price)<gate.get x then .isolated else
      (tags.get x).elim .isolated Mode.aligned)

private theorem modeAt (c : B) : (modes es conn s j).get c=
    let h := (maxima es conn s j).get c
    let x := (minima es conn s j).get c
    if (base es conn s j).get c=0 then Mode.zero else if (↑(h+h):Price)<(values).get x then .isolated
        else ((NativeSubatomWindowOrigins.feeNames es conn s j).get x).elim .isolated Mode.aligned := by
  rw [modes,show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt]

theorem zero (c : B) (h : (modes es conn s j).get c=.zero) :
    (base es conn s j).get c=0 ∧ (maxima es conn s j).get c=0 := by
  rw [modeAt] at h
  by_cases z : (base es conn s j).get c=0
  · exact ⟨z,nonpos_iff_eq_zero.mp (by simpa [z] using upper es conn s j c)⟩
  · simp only [z,↓reduceIte] at h
    split at h
    · contradiction
    · cases t : (NativeSubatomWindowOrigins.feeNames es conn s j).get ((minima es conn s j).get c) <;> simp [t] at h

theorem isolated (c : B) (tag : (modes es conn s j).get c=.isolated) :
    let h := (maxima es conn s j).get c
    ∀v,own v=c → (↑(h+h):Price)<(values).get v := by
  let x := (minima es conn s j).get c
  let h := (maxima es conn s j).get c
  have least := (lower es conn s j c).2.2
  suffices low : (↑(h+h):Price)<(values).get x from fun v mem => low.trans_le (least _ mem)
  by_contra! bad
  have read := tag
  rw [modeAt] at read
  cases value : (values).get x with
  | none => exact (WithTop.coe_lt_top (h+h)).not_ge (show (⊤:Price)≤↑(h+h) from (by rwa [value] at bad))
  | some t =>
    obtain ⟨i,hit,_⟩ := NativeSubatomWindowOrigins.complete es conn s j x value
    by_cases z : (base es conn s j).get c=0
    · simp [z] at read
    · have no : ¬(↑(h+h):Price)<(values).get x := not_lt_of_ge bad
      simp only [show (minima es conn s j).get c=x from rfl,show (maxima es conn s j).get c=h from rfl,z,↓reduceIte,no,hit,Option.elim_some] at read
      contradiction

theorem aligned (c : B) (i : NativeSubatomCorridorNames.Slot es conn s) (tag : (modes es conn s j).get c=.aligned i) :
    let z := (base es conn s j).get c
    let H := (maxima es conn s j).get c
    let σ := ((fees).get i).height
    0<z ∧ 0<σ ∧ σ≤2*(K:ℝ)^4*z ∧ (z:ℝ)≤(K:ℝ)^4*(n:ℝ)^3*σ ∧ (H:ℝ)≤(K:ℝ)^8*(n:ℝ)^3*σ := by
  let x := (minima es conn s j).get c
  let z := (base es conn s j).get c
  let h := (maxima es conn s j).get c
  let σ := ((fees).get i).height
  change 0<z ∧ 0<σ ∧ σ≤2*(K:ℝ)^4*z ∧ (z:ℝ)≤(K:ℝ)^4*(n:ℝ)^3*σ ∧ (h:ℝ)≤(K:ℝ)^8*(n:ℝ)^3*σ
  rw [modeAt] at tag
  by_cases zz : z=0
  · simp only [show (base es conn s j).get c=z from rfl,zz,↓reduceIte] at tag;contradiction
  have zp : 0<z := bot_lt_iff_ne_bot.mpr zz
  have modeEq : (if (↑(h+h):Price)<(values).get x then Mode.isolated else
      ((NativeSubatomWindowOrigins.feeNames es conn s j).get x).elim .isolated Mode.aligned)=.aligned i := by
    simpa only [show (base es conn s j).get c=z from rfl,zz,↓reduceIte] using tag
  by_cases low : (↑(h+h):Price)<(values).get x
  · rw [ite_eq_left low] at modeEq
    contradiction
  have maxH : (values).get x≤(↑(h+h):Price) := le_of_not_gt low
  cases value : (values).get x with
  | none => exact False.elim ((WithTop.coe_lt_top (h+h)).not_ge (show (⊤:Price)≤↑(h+h) from (by rwa [value] at maxH)))
  | some t =>
    obtain ⟨k,hit,bottom,top⟩ := NativeSubatomWindowOrigins.complete es conn s j x value
    have ki : k=i := by simpa only [ite_eq_right low,hit,Option.elim_some,Mode.aligned.injEq] using modeEq
    subst k
    have hb : (h:ℝ)≤(K:ℝ)^4*z := by exact_mod_cast upper es conn s j c
    have minR : z≤t := by
      have link := (lower es conn s j c).2.1
      have pay := NativeSubatomGateGeometry.pays es conn s j x
      rw [value] at pay
      exact link.trans (WithTop.coe_le_coe.mp pay)
    have zt : (z:ℝ)≤t := by exact_mod_cast minR
    have lim := zt.trans top
    have pos : 0<σ := by
      by_contra! np
      have zeroBound := mul_nonpos_of_nonneg_of_nonpos (show 0≤(K:ℝ)^4*(n:ℝ)^3 by positivity) np
      exact (not_le_of_gt (show (0:ℝ)<z by exact_mod_cast zp)) (lim.trans zeroBound)
    rw [value] at maxH
    have th : (t:ℝ)≤h+h := by exact_mod_cast (WithTop.coe_le_coe.mp maxH)
    refine ⟨zp,pos,bottom.trans (th.trans (by linarith)),lim,?_⟩
    exact hb.trans ((mul_le_mul_of_nonneg_left lim (by positivity)).trans_eq (by ring))

end UndirectedSSSP.NativeSubatomBlockWindows
