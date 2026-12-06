import NativeCappedEffects

/-! In the final inclusive frame an unopened contiguous block is
exhausted in physical child order. Earlier child visits may update the
shared book, but cannot discard a later child's pending observation.
No cold range or hot cache from the block remains in the reverse list. -/

noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeCappedClosure

open scoped NNReal
open NativeColdIntervals (Range Within)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeColdOrder (Acc Service hot length)
open NativeCappedEffects (Effect Band One None_ Ready Finishes)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T M V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

private theorem relabel {owns : Fin (m+1) → A → Prop} {a b : Acc A T g h m M} {p q r z : (Fin (m+1)) → Prop}
    (old : Effect owns p q a b) (opens : ∀x,r x ↔ p x) (runs : ∀x,z x ↔ q x) : Effect owns r z a b := by
  have one : r=p := funext fun i => propext (opens i)
  have two : z=q := funext fun i => propext (runs i)
  rwa [one,two]

def Before (i k x : Fin (m+1)) := i.val≤x.val ∧ x.val<k.val
def After (k j x : Fin (m+1)) := k.val<x.val ∧ x.val≤j.val

variable [DecidableEq A] {zone : Range h} (bands : NativeColdBands.Children zone m)
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m)
variable (d : Directory h m) (places : NativeCappedBands.Located bands slots leaders d) (f : Frame w) (end_ : NativeColdForce.finalCell f=true)
variable (owns : Fin (m+1) → A → Prop) (named : ∀i,owns i (places.names i))
variable (service : Service A T g h m M)
variable (requirement : Fin (m+1) → (A → Bool) → Prop)
variable (local_ : ∀i (u v : A → Bool),(∀x,owns i x → v x=u x) → requirement i u → requirement i v)
variable (onFresh : ∀p : Pivot A h m,f.slice.Contains p.key → ∀s,requirement p.index s.store.machine.finished → Finishes owns service p s)
include end_ named onFresh local_

omit [DecidableEq A] end_ named onFresh in
private theorem carried {a b : Acc A T g h m M} {opened retired : Fin (m+1) → Prop}
    (effect : Effect owns opened retired a b) (i : Fin (m+1)) (untouched : ¬ retired i) :
    requirement i a.state.store.machine.finished → requirement i b.state.store.machine.finished := by
  apply local_ i
  intro x home
  exact (effect.leaves i x home).trans (NativeCappedEffects.no untouched _)


theorem scanFrom (fuel : Nat) (i j : Fin (m+1)) (order : i.val≤j.val) (a : Acc A T g h m M)
    (ready : Ready places.names (Band i j) a)
    (fresh_ : ∀x,Band i j x → requirement x a.state.store.machine.finished) (enough : length (bands.span i j order)≤fuel) :
    Effect owns (Band i j) (Band i j) a
      (NativeCappedSweep.scan (NativeColdForce.step slots leaders gaps d f) d service fuel (bands.span i j order) a) := by
  induction fuel generalizing i j a with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let r := bands.span i j order
    change length r ≤ fuel+1 at enough
    let step : NativeCappedSweep.Step A T g h m := NativeColdForce.step slots leaders gaps d f
    let out := step r a.opened a.state
    have init := ready i ⟨le_rfl,order⟩
    obtain ⟨p,chosen⟩ := Option.isSome_iff_exists.mp (NativeCappedBands.responds bands slots leaders gaps d places f end_ i j order
      a.opened a.state init.1 init.2)
    have yes : out.pivot=some p := chosen
    let k := p.index
    let sub := d.bounds.get k
    have atK : sub=bands.row k := places.indexed k
    have base : Within r sub := NativeColdForce.position slots leaders gaps d f r a.opened a.state yes
    obtain ⟨ik,kj⟩ := (NativeCappedBands.members bands i j k order).mp (atK ▸ base)
    change i.val≤k.val at ik
    change k.val≤j.val at kj
    have smaller : (∀h : r.first.val<sub.first.val,length (NativeColdIntervals.left r sub h)<length r) ∧ (∀h : sub.last.val<r.last.val,length (NativeColdIntervals.right r sub h)<length r) := NativeColdOrder.excludes r sub base
    let start := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
    have open_ : Effect owns (One k) None_ a start := NativeCappedEffects.splitting owns slots leaders gaps d f r a p yes
    let left := if before : r.first.val<sub.first.val then NativeCappedSweep.scan step d service fuel (NativeColdIntervals.left r sub before) start else start
    have left_ : Effect owns (Before i k) (Before i k) start left := by
      dsimp only [left];split
      · rename_i before
        have fit : r.first.val<(bands.row k).first.val := atK ▸ before
        obtain ⟨u,iu,atU,eq⟩ := NativeCappedBands.left bands i k j ik kj fit
        have scope : NativeColdIntervals.left r sub before=bands.span i u iu := by simpa only [sub,places.indexed] using eq
        rw [scope]
        have pending : Ready places.names (Band i u) start := by
          apply NativeCappedEffects.preserved owns places.names named open_ ready
          intro x hx
          refine ⟨⟨hx.1,hx.2.trans (by omega)⟩,?_,id⟩
          intro equal
          have same : x.val=k.val := congrArg Fin.val equal
          have high := hx.2
          omega
        have shorter := smaller.1 before
        rw [scope] at shorter
        have valid (x) (hx : Band i u x) : requirement x start.state.store.machine.finished :=
          carried owns requirement local_ open_ x id (fresh_ x ⟨hx.1,hx.2.trans (by omega)⟩)
        apply relabel (ih i u iu start pending valid (by omega)) <;> intro x <;> simp only [Before,Band] <;> omega
      · rename_i missing
        have none : ¬i.val<k.val := by
          intro lt;apply missing;rw [atK];exact ((bands.residuals i k j ik kj).1).mpr lt
        apply relabel (NativeCappedEffects.empty owns start) <;> exact fun x => ⟨fun h => none (h.1.trans_lt h.2),False.elim⟩
    have before : Effect owns (Band i k) (Before i k) a left := by
      apply NativeCappedEffects.join owns open_ left_
      · intro x;simp only [Band,NativeCappedEffects.One,Before,Fin.ext_iff];omega
      · intro x;simp [None_]
    let mid := hot service k (service.first p) left
    have pendingK : requirement k left.state.store.machine.finished :=
      carried owns requirement local_ before k (fun hx => lt_irrefl k.val hx.2) (fresh_ k ⟨ik,kj⟩)
    have middle := NativeCappedEffects.served owns service p left
      (onFresh p (NativeCappedMarks.admitted slots gaps d f leaders r a.opened a.state yes) left.state pendingK)
    have first : Effect owns (Band i k) (Band i k) a mid := by
      apply NativeCappedEffects.join owns before middle
      · intro x;simp [None_]
      · intro x;simp only [Band,NativeCappedEffects.One,Before,Fin.ext_iff];change _ ↔ _ ∨ x.val=k.val;omega
    let right := if after_ : sub.last.val<r.last.val then NativeCappedSweep.scan step d service fuel (NativeColdIntervals.right r sub after_) mid else mid
    have right_ : Effect owns (After k j) (After k j) mid right := by
      dsimp only [right];split
      · rename_i after_
        have fit : (bands.row k).last.val<r.last.val := atK ▸ after_
        obtain ⟨u,uj,atU,eq⟩ := NativeCappedBands.right bands i k j ik kj fit
        have scope : NativeColdIntervals.right r sub after_=bands.span u j uj := by simpa only [sub,places.indexed] using eq
        rw [scope]
        have pending : Ready places.names (Band u j) mid := by
          apply NativeCappedEffects.preserved owns places.names named first ready
          intro x hx;simp only [Band] at hx ⊢;omega
        have shorter := smaller.2 after_
        rw [scope] at shorter
        have valid (x) (hx : Band u j x) : requirement x mid.state.store.machine.finished := by
          have later : k.val<x.val := (show k.val<u.val by omega).trans_le hx.1
          exact carried owns requirement local_ first x (fun h => later.not_ge h.2) (fresh_ x ⟨ik.trans later.le,hx.2⟩)
        apply relabel (ih u j uj mid pending valid (by omega)) <;> intro x <;> simp only [After,Band] <;> omega
      · rename_i missing
        have none : ¬k.val<j.val := by
          intro lt;apply missing;rw [atK];exact ((bands.residuals i k j ik kj).2.1).mpr lt
        apply relabel (NativeCappedEffects.empty owns mid) <;> exact fun x => ⟨fun h => none (h.1.trans_le h.2),False.elim⟩
    have total : Effect owns (Band i j) (Band i j) a right := by
      apply NativeCappedEffects.join owns first right_ <;> intro x <;> simp only [After,Band] <;> omega
    simp only [NativeCappedSweep.scan,chosen];exact total

omit onFresh local_ in
theorem scan (visit : ∀p : Pivot A h m,f.slice.Contains p.key → ∀s,Finishes owns service p s)
    (fuel : Nat) (i j : Fin (m+1)) (order : i.val≤j.val) (a : Acc A T g h m M)
    (ready : Ready places.names (Band i j) a) (enough : length (bands.span i j order)≤fuel) :
    Effect owns (Band i j) (Band i j) a
      (NativeCappedSweep.scan (NativeColdForce.step slots leaders gaps d f) d service fuel (bands.span i j order) a) :=
  scanFrom bands slots leaders gaps d places f end_ owns named service (fun _ _ => True)
    (fun _ _ _ _ h => h) (fun p right s _ => visit p right s) fuel i j order a ready (fun _ _ => trivial) enough

end UndirectedSSSP.NativeCappedClosure
