import NativePassiveFrames

/-! Direct-address keys for the passive placement banks. The selected
pool depends only on a placement's absolute tick and its rear-bank
classification. Subtree recursion below specifies the order of the
original physical assembler. -/
namespace UndirectedSSSP.NativeSoftBodyPortKeys
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position)
open NativeScopedPlacements (anchor fronts backs lefts rights)
open AffordablePlacement (span)
open MarkTree (Site)
open OrderedCuts (rank)

def rear : Position t → Bool
  | .original _ | .first _ => false
  | .last _ => true
  | .left p | .right p => rear p

def group (virt : Site t → Bool) (p : Position t) : Nat × Bool :=
  (p.tick,rear p && !virt (anchor p))

def select (virt : Site t → Bool) (key : Nat × Bool) (xs : List (Position t)) :=
  xs.filter (fun q => decide (group virt q=key))

private theorem filtered {α β : Type*} (xs : List α) (f : α→Option β) (embed : β→α)
    (test : α→Bool) (pred : β→Bool)
    (agree : ∀x,(if test x then some x else none)=((f x).filter pred).map embed) :
    xs.filter test=((xs.filterMap f).filter pred).map embed := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    have key := agree q
    cases proj : f q with
    | none =>
      have no : test q=false := by cases on : test q <;> simp_all
      simp [proj,no,ih]
    | some y =>
      cases yes : pred y <;> cases on : test q <;> simp_all

private theorem innerL {l r : ClockTree} {w : ℝ} (p : Position l) :
    0<(Position.left (r:=r) (w:=w) p).tick ∧ (Position.left (r:=r) (w:=w) p).tick<span (.join l w r) := by
  have bound := p.fits
  simp only [Position.tick,span];omega

private theorem innerR {l r : ClockTree} {w : ℝ} (p : Position r) :
    span l+1<(Position.right (l:=l) (w:=w) p).tick ∧ (Position.right (l:=l) (w:=w) p).tick<span (.join l w r) := by
  have bound := p.fits
  simp only [Position.tick,span];omega

theorem first {l r : ClockTree} {w : ℝ} (virt : Site (.join l w r)→Bool) (xs : List (Position (.join l w r))) :
    select virt (0,false) xs=(xs.filterMap fronts).map Position.first := by
  apply (filtered xs fronts Position.first _ (fun _ => true) ?_).trans
  · simp
  · intro p
    cases p with
    | first x => simp [group,fronts,rear,Position.tick]
    | last x => simp [group,fronts,rear,Position.tick,span]
    | left p => simp [group,fronts,Position.tick]
    | right p => simp [group,fronts,Position.tick]

theorem last {l r : ClockTree} {w : ℝ} (virt : Site (.join l w r)→Bool) (xs : List (Position (.join l w r))) (real : Bool) :
    select virt (span (.join l w r),real) xs=
      ((xs.filterMap backs).filter (fun x => decide ((!virt x)=real))).map Position.last := by
  apply filtered xs backs Position.last _ (fun x => decide ((!virt x)=real))
  intro p
  cases p with
  | first x => simp [group,Position.tick,span,backs]
  | last x => cases real <;> cases atX : virt x <;> simp [group,rear,anchor,backs,atX,Position.tick]
  | left p => simp [group,backs,(innerL (r:=r) (w:=w) p).2.ne]
  | right p => simp [group,backs,(innerR (l:=l) (w:=w) p).2.ne]

theorem left {l r : ClockTree} {w : ℝ} (virt : Site (.join l w r)→Bool) (xs : List (Position (.join l w r))) (p : Position l) (real : Bool) :
    select virt ((Position.left (r:=r) (w:=w) p).tick,real) xs=
      (select (fun x => virt (.left x)) (p.tick,real) (xs.filterMap lefts)).map Position.left := by
  apply filtered xs lefts Position.left
  intro q
  have pL := innerL (r:=r) (w:=w) p
  cases q with
  | first _ => simp [group,Position.tick,lefts]
  | last _ => simp [group,Position.tick,lefts] at pL ⊢; omega
  | left q => simp [group,Position.tick,lefts,anchor,rear];split <;> simp_all
  | right q =>
    have bound := p.fits
    have diff : q.tick+span l+2≠p.tick+1 := by omega
    simp [group,Position.tick,lefts,diff]

theorem right {l r : ClockTree} {w : ℝ} (virt : Site (.join l w r)→Bool) (xs : List (Position (.join l w r))) (p : Position r) (real : Bool) :
    select virt ((Position.right (l:=l) (w:=w) p).tick,real) xs=
      (select (fun x => virt (.right x)) (p.tick,real) (xs.filterMap rights)).map Position.right := by
  apply filtered xs rights Position.right
  intro q
  have pR := innerR (l:=l) (w:=w) p
  cases q with
  | first _ => simp [group,Position.tick,rights]
  | last _ => simp [group,Position.tick,rights] at pR ⊢; omega
  | left q =>
    have bound := q.fits
    have diff : q.tick≠p.tick+span l+1 := by omega
    simp [group,Position.tick,rights,diff]
  | right q => simp [group,Position.tick,rights,anchor,rear];split <;> simp_all

end UndirectedSSSP.NativeSoftBodyPortKeys
