import NativeCappedLimits

/-! Cold records correspond exactly to contiguous blocks of original
child ordinals, including the silent padding at both ends. Both actual
residual formulas retain this representation. In the inclusive cap
frame, a live unopened block always produces a real pivot. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedBands

open scoped NNReal
open NativeColdIntervals (Range Within)
open NativeColdBands (Children)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeSplitBlocks (Index)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)

variable {A T V I : Type}
variable {r : Range h} (c : Children r m)

theorem members (i j k : Fin (m+1)) (order : i.val≤j.val) : Within (c.span i j order) (c.row k) ↔ i.val≤k.val ∧ k.val≤j.val := by
  constructor
  · rintro ⟨left,right⟩
    change (c.row i).first.val≤(c.row k).first.val at left
    change (c.row k).last.val≤(c.row j).last.val at right
    constructor
    · by_contra! back
      exact (not_lt_of_ge (left.trans (c.row k).ordered)) (c.separated back)
    · by_contra! back
      exact (not_lt_of_ge ((c.row k).ordered.trans right)) (c.separated back)
  · rintro ⟨lower,upper⟩
    constructor
    · rcases lt_or_eq_of_le lower with early|eq
      · exact (c.row i).ordered.trans (c.separated early).le
      · exact (Fin.ext eq) ▸ le_rfl
    · rcases lt_or_eq_of_le upper with early|eq
      · exact (c.separated early).le.trans (c.row j).ordered
      · exact (Fin.ext eq) ▸ le_rfl

private theorem same (a b : Range h) (left : a.first.val=b.first.val) (right : a.last.val=b.last.val) : a=b := by
  cases a;cases b;simp_all only [Fin.val_inj]

theorem left (i k j : Fin (m+1)) (lower : i.val≤k.val) (upper : k.val≤j.val)
    (before : (c.span i j (lower.trans upper)).first.val<(c.row k).first.val) :
    ∃(u : Fin (m+1)) (order : i.val≤u.val),u.val+1=k.val ∧
      NativeColdIntervals.left (c.span i j (lower.trans upper)) (c.row k) before=c.span i u order := by
  have strict := ((c.residuals i k j lower upper).1).mp before
  let u : Fin m := ⟨k.val-1,by have := k.isLt;omega⟩
  have next : u.succ=k := Fin.ext (by change k.val-1+1=k.val;omega)
  have prior : i.val≤u.castSucc.val := by change i.val≤k.val-1;omega
  have adj := c.adjacent u
  rw [next] at adj
  refine ⟨u.castSucc,prior,congrArg Fin.val next,same _ _ rfl ?_⟩
  change (c.row k).first.val-1=(c.row u.castSucc).last.val
  omega

theorem right (i k j : Fin (m+1)) (lower : i.val≤k.val) (upper : k.val≤j.val)
    (after : (c.row k).last.val<(c.span i j (lower.trans upper)).last.val) :
    ∃(u : Fin (m+1)) (order : u.val≤j.val),u.val=k.val+1 ∧
      NativeColdIntervals.right (c.span i j (lower.trans upper)) (c.row k) after=c.span u j order := by
  have strict := ((c.residuals i k j lower upper).2.1).mp after
  let v : Fin m := ⟨k.val,by have := j.isLt;omega⟩
  have who : v.castSucc=k := Fin.ext rfl
  have later : v.succ.val≤j.val := strict
  have adj := c.adjacent v
  rw [who] at adj
  exact ⟨v.succ,later,rfl,same _ _ adj rfl⟩

theorem full :
    c.span (0 : Fin (m+1)) (Fin.last m) (Nat.zero_le _)=r := by
  apply same
  · simp [NativeColdBands.Children.span,NativeColdBands.Children.row,NativeColdBands.Children.lower]
  · simp [NativeColdBands.Children.span,NativeColdBands.Children.row,NativeColdBands.Children.upper]

structure Located (slots : Handles A h) (leaders : Array (Index h)) (d : Directory h m) where
  names : Fin (m+1) → A
  indexed : ∀i,d.bounds.get i=c.row i
  leader : leaders[d.sentinel]?=some (c.first.get 0)
  present : ∀i,slots.names.get (c.first.get i)=some (names i)
  cached : ∀i,NativeColdPivot.child d (c.first.get i)=some i

theorem responds [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
    (slots : Handles A h) (leaders : Array (Index h)) (paths : NativeGapRelease.Children G pts m) (d : Directory h m)
    (real : Located c slots leaders d) (f : Frame w) (atEnd : NativeColdForce.finalCell f=true)
    (i j : Fin (m+1)) (order : i.val≤j.val) (tags : Vector Bool (m+1)) (s : State A T g h)
    (unused : tags.get i=false) (pending : s.store.machine.finished (real.names i)=false) :
    (NativeColdForce.step slots leaders paths d f (c.span i j order) tags s).pivot.isSome := by
  let b := c.span i j order
  have begin_ : (d.bounds.get 0).first=r.first := by
    rw [real.indexed];simp [NativeColdBands.Children.row,NativeColdBands.Children.lower]
  have start : NativeColdForce.head (d.bounds.get 0).first (leaders[d.sentinel]?.getD b.first) b=c.first.get i := by
    rw [begin_,real.leader,Option.getD_some];exact NativeColdForce.boundary c i j order
  apply NativeColdForceLaw.responds slots leaders paths d f atEnd b tags s (real.names i) i
  · rw [start];exact real.present i
  · rw [start];exact real.cached i
  · exact pending
  · exact unused
  · rw [real.indexed];exact (members c i j i order).mpr ⟨le_rfl,order⟩

end UndirectedSSSP.NativeCappedBands
