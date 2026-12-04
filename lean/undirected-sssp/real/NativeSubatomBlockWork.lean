import NativeSubatomBlockWindows

/-! Instrument the three per-component folds for the local price-window
classifier. Each argmin and argmax compares one pair of real prices per
visited record. The zero-base exit skips the second comparison and the
real addition used by the positive-base test. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomBlockWork
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomGateRows (edges ranks)
open NativeSubatomBlockRadii (Block owner roster roots least costRadius choose base)
open NativeSubatomBlockWindows (bankMax maxima minima bundles modes Mode)
open NativeSubatomGateThreshold (theta)
open NativeLocalGatePass (Price)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "net" => edges es conn s j
local notation "rank" => ranks es conn s j
local notation "B" => Block es conn s j
local notation "V" => roster es conn s j
local notation "I" => bundles es conn s j

def tally {A D : Type*} (select : D→A→D) (init : D) (xs : List A) : D × Nat :=
  xs.foldl (fun acc a => (select acc.1 a,acc.2+1)) (init,0)

theorem tally_eq {A D : Type*} (select : D→A→D) (init : D) (xs : List A) :
    tally select init xs=(xs.foldl select init,xs.length) := by
  have aux (rs : List A) (u : D) (k : Nat) :
      rs.foldl (fun acc a => (select acc.1 a,acc.2+1)) (u,k)=(rs.foldl select u,k+rs.length) := by
    induction rs generalizing u k with
    | nil => simp
    | cons _ _ ih => simp only [List.foldl_cons,List.length_cons,ih]; congr 1; omega
  simpa only [tally,Nat.zero_add] using aux xs init 0

def evaluate :=
  let rad := costRadius es conn s
  let gate := theta es conn s j
  let tags := NativeSubatomWindowOrigins.feeNames es conn s j
  let rows := net
  let groups := V
  let arcs := I
  let initial := roots es conn s j
  Vector.ofFn fun c : B =>
    let members := groups.get c
    let root := initial.get c
    let minRadius := tally (fun a b => if rad.get b<rad.get a then b else a) root members
    let minGate := tally (fun a b => if gate.get b<gate.get a then b else a) root members
    let top := tally (fun (old : ℝ≥0) i => max old (rows.get i).weight) 0 (arcs.get c)
    let scans := minRadius.2+minGate.2+top.2
    if rad.get minRadius.1=0 then (Mode.zero,scans+1) else
      (if (↑(top.1+top.1):Price)<gate.get minGate.1 then Mode.isolated
       else (tags.get minGate.1).elim .isolated Mode.aligned,scans+3)

theorem read (c : B) : ((evaluate es conn s j).get c).1=(modes es conn s j).get c ∧
    ((evaluate es conn s j).get c).2≤2*((V).get c).length+((I).get c).length+3 := by
  let scores := costRadius es conn s
  let gates := theta es conn s j
  let root := (roots es conn s j).get c
  let group := (V).get c
  let es_ := (I).get c
  let z := scores.get (least scores.get root group)
  let t := least gates.get root group
  let h := bankMax (fun i => ((net).get i).weight) es_
  have zval : (base es conn s j).get c=z :=
    (Vector.getElem_map _ c.isLt).trans (congrArg scores.get (Vector.getElem_ofFn c.isLt))
  have tval : (minima es conn s j).get c=t := Vector.getElem_ofFn c.isLt
  have hval : (maxima es conn s j).get c=h := Vector.getElem_map _ c.isLt
  unfold evaluate modes
  rw [show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt,show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt]
  simp only [tally_eq,zval,tval,hval]
  let fee := if (↑(h+h):Price)<gates.get t then Mode.isolated else
      ((NativeSubatomWindowOrigins.feeNames es conn s j).get t).elim .isolated Mode.aligned
  let scanned := group.length+group.length+es_.length
  change (if z=0 then (Mode.zero,scanned+1) else (fee,scanned+3)).1=(if z=0 then .zero else fee) ∧
    (if z=0 then (Mode.zero,scanned+1) else (fee,scanned+3)).2≤2*group.length+es_.length+3
  by_cases zero : z=0 <;> simp only [zero,↓reduceIte,true_and,scanned] <;> omega

theorem vertices : (∑ c : B,((V).get c).length)≤4*n :=
  (NativeGroupedSlots.bucket_mass _ (List.finRange (4*n))).trans_eq List.length_finRange

theorem pieces : Fintype.card (Block es conn s j)≤4*n := by
  have eq (c : B) : owner es conn s j ((roots es conn s j).get c)=c := (NativeRadialSCC.valid _).root c
  have inj : Function.Injective (roots es conn s j).get := by
    intro a b h
    exact (eq a).symm.trans ((congrArg (owner es conn s j) h).trans (eq b))
  exact (Fintype.card_le_of_injective _ inj).trans_eq (Fintype.card_fin _)

theorem paid : (∑ c : B,((evaluate es conn s j).get c).2)≤24*n := by
  have sedges : (∑ c : B,((I).get c).length)≤4*n :=
    (NativeGroupedSlots.bucket_mass _ _).trans (NativeSubatomInternalForest.count es conn s j)
  have per := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => (read es conn s j c).2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul] at per
  have vs := vertices es conn s j
  have cs := pieces es conn s j
  omega

end UndirectedSSSP.NativeSubatomBlockWork
