import NativeRetimeMixedService
import NativePreparedSiteRoutes

/-! Purchase an ordinary prefix from a prepared physical sheet. Numerical
evaluation reads two times when both endpoints agree with their cached
physical handles. The witnessing walk retains the original graph edges. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedPrefixPurchase
open scoped NNReal
open OriginalOutput (Graph)
open NativeClockGaps (Anchors Leg)
open NativeCertificateRouter (Quote)
open NativeRetimeMixedService (Sheet)
variable {A B V J : Type*} [DecidableEq V] {G : Graph V ℝ≥0 J} {pts : Anchors A V} {old : Anchors B V}

def interval (S : Sheet G old) (i j : Fin (S.length+1)) : ℝ≥0 :=
  ⟨|S.times.get i-S.times.get j|,abs_nonneg _⟩

def granted (S : Sheet G old) (i j : Fin (S.length+1)) (x y : A)
    (left : (pts.site x,pts.offset x)=(old.site (S.labels.get i),old.offset (S.labels.get i)))
    (right : (pts.site y,pts.offset y)=(old.site (S.labels.get j),old.offset (S.labels.get j))) :
    Quote G pts x y :=
  ⟨interval S i j,by
    let bid := S.roads i j
    let leg := bid.leg
    have lx := congrArg Prod.fst left
    have rx := congrArg Prod.fst right
    have ly := congrArg Prod.snd left
    have ry := congrArg Prod.snd right
    let path : Leg G pts x y :=
      ⟨leg.horizontal,by
          change NativeClockGaps.Route G (pts.site x) (pts.site y) leg.horizontal
          rw [show pts.site x=old.site (S.labels.get i) from lx,show pts.site y=old.site (S.labels.get j) from rx]
          exact leg.path,
        leg.vertical,by
          change |pts.offset y-pts.offset x|≤(leg.vertical:ℝ)
          rw [show pts.offset x=old.offset (S.labels.get i) from ly,show pts.offset y=old.offset (S.labels.get j) from ry]
          exact leg.shift⟩
    exact ⟨path,bid.priced.trans (S.prices i j)⟩⟩

variable (view : A→V×ℝ) (actual : ∀a,view a=(pts.site a,pts.offset a))
  (prior : B→V×ℝ) (source : ∀b,prior b=(old.site b,old.offset b))
variable (base : ∀x y,Quote G pts x y)

def choose (start bid : Quote G pts x y) := if bid.amount<start.amount then bid else start

theorem floor (start bid : Quote G pts x y) : (choose start bid).amount=min start.amount bid.amount := by
  by_cases less : bid.amount<start.amount
  · simp [choose,less,min_eq_right less.le]
  · simp [choose,less,min_eq_left (le_of_not_gt less)]

def readWithTime (S : Sheet G old) (i j : Fin (S.length+1)) (x y : A) : Quote G pts x y×Nat :=
  let original := base x y
  if left : view x=prior (S.labels.get i) then
    if right : view y=prior (S.labels.get j) then
      (choose original (granted S i j x y ((actual x).symm.trans (left.trans (source _)))
        ((actual y).symm.trans (right.trans (source _)))),2)
    else (original,0)
  else (original,0)

def read (S : Sheet G old) (i j : Fin (S.length+1)) (x y : A) : Quote G pts x y :=
  (readWithTime view actual prior source base S i j x y).1

theorem reads (S : Sheet G old) (i j : Fin (S.length+1)) (x y : A) :
    (readWithTime view actual prior source base S i j x y).2≤2 := by
  unfold readWithTime
  split
  · split <;> decide
  · decide

theorem cheaper (S : Sheet G old) (i j : Fin (S.length+1)) (x y : A) :
    (read view actual prior source base S i j x y).amount≤(base x y).amount := by
  unfold read readWithTime
  split
  · split
    · rw [floor];exact min_le_left .. 
    · exact le_rfl
  · exact le_rfl

theorem bought (S : Sheet G old) (i j : Fin (S.length+1)) (x y : A)
    (left : view x=prior (S.labels.get i)) (right : view y=prior (S.labels.get j)) :
    (read view actual prior source base S i j x y).amount≤interval S i j := by
  unfold read readWithTime
  rw [dite_eq_left left,dite_eq_left right,floor]
  exact min_le_right .. 

structure Index (G : Graph V ℝ≥0 J) (points : Anchors B V) (roots : Nat) where
  sheets : Vector (Sheet G points) roots

def position (S : Sheet G old) (rank : Nat) : Fin (S.length+1) :=
  ⟨min (rank+1) S.length,Nat.lt_succ_of_le (min_le_right ..)⟩

def runWithTime (I : Index G old roots) (address : A→Nat×Nat) (x y : A) : Quote G pts x y×Nat :=
  let a := address x
  let b := address y
  if a.1=b.1 then
    if valid : a.1<roots then
      let S := I.sheets.get ⟨a.1,valid⟩
      readWithTime view actual prior source base S (position S a.2) (position S b.2) x y
    else (base x y,0)
  else (base x y,0)

def run (I : Index G old roots) (address : A→Nat×Nat) (x y : A) : Quote G pts x y :=
  (runWithTime view actual prior source base I address x y).1

theorem times (I : Index G old roots) (address : A→Nat×Nat) (x y : A) :
    (runWithTime view actual prior source base I address x y).2≤2 := by
  unfold runWithTime
  split
  · split
    · exact reads ..
    · decide
  · decide

theorem bounded (I : Index G old roots) (address : A→Nat×Nat) (x y : A) :
    (run view actual prior source base I address x y).amount≤(base x y).amount := by
  unfold run runWithTime
  split
  · split
    · exact cheaper .. 
    · exact le_rfl
  · exact le_rfl

theorem atRoot (I : Index G old roots) (address : A→Nat×Nat) (x y : A) (r : Fin roots) (a b : Nat)
    (first : address x=(r.val,a)) (last : address y=(r.val,b)) :
    run view actual prior source base I address x y=
      read view actual prior source base (I.sheets.get r) (position (I.sheets.get r) a) (position (I.sheets.get r) b) x y := by
  unfold run runWithTime
  rw [first,last]
  simp only [ite_true,dite_eq_left r.isLt] <;> rfl

end UndirectedSSSP.NativeAssignedPrefixPurchase
