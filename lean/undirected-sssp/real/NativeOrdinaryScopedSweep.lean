import NativeOrdinaryWorldCalls

/-! Propagate a packet's physical range, the live world and child invariants together through the real split scan. -/
namespace UndirectedSSSP.NativeOrdinaryScopedSweep
open NativeOrdinaryWorldSweep (Driver Acc hot scan sweep)
open NativeColdOrder (Item)
open NativeColdIntervals (Range Within)
variable {A S M : Type} {h k : Nat}
variable (d : Driver A S M h k) (area : Range h) (prior later : M→Prop) (ok : S→Prop)

def ItemOK (x : Item M h k) := match x with
  | .cold r => Within area r
  | .hot _ m => prior m
def Items (xs : List (Item M h k)) := ∀x∈xs,ItemOK area prior x
def Ready (s : Acc S M h k) := ok s.state ∧ Items area later s.reverse

theorem add {x : Item M h k} {xs : List (Item M h k)} (head : ItemOK area prior x) (tail : Items area prior xs) :
    Items area prior (x::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|rest
  · exact head
  · exact tail y rest

variable (test : ∀r bits s,Within area r → ok s→
  let out := d.probe r bits s
  ok out.1 ∧ ∀p,out.2.2=some p→Within r (d.child.bounds.get p.index) ∧ prior (d.start p))
variable (visit : ∀i m s,prior m → ok s→
  let out := d.visit i m s
  ok out.1 ∧ ∀z,out.2=some z → later z)

include visit in
theorem warm (i : Fin (k+1)) (m : M) (s : Acc S M h k) (licensed : prior m) (old : Ready area later ok s) :
    Ready area later ok (hot d i m s) := by
  obtain ⟨valid,next⟩ := visit i m s.state licensed old.1
  refine ⟨valid,?_⟩
  change Items area later (match (d.visit i m s.state).2 with | none => s.reverse | some v => .hot i v::s.reverse)
  cases kept : (d.visit i m s.state).2 with
  | none => exact old.2
  | some z => exact add area later (x:=.hot i z) (next z kept) old.2

theorem left {r c : Range h} (rIn : Within area r) (cIn : Within r c) (pre : r.first.val<c.first.val) :
    Within area (NativeColdIntervals.left r c pre) := by
  refine ⟨rIn.1,?_⟩
  change c.first.val-1≤area.last.val
  exact (Nat.sub_le ..).trans (c.ordered.trans (cIn.2.trans rIn.2))

theorem right {r c : Range h} (rIn : Within area r) (cIn : Within r c) (post : c.last.val<r.last.val) :
    Within area (NativeColdIntervals.right r c post) := by
  refine ⟨?_,rIn.2⟩
  change area.first.val≤c.last.val+1
  exact (rIn.1.trans (cIn.1.trans c.ordered)).trans (Nat.le_succ _)

include test visit in
theorem scanned (fuel : Nat) (r : Range h) (s : Acc S M h k) (inside : Within area r)
    (old : Ready area later ok s) : Ready area later ok (scan d fuel r s) := by
  induction fuel generalizing r s with
  | zero => exact ⟨old.1,add area later (x:=.cold r) inside old.2⟩
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    obtain ⟨done_,selected⟩ := test r s.opened s.state inside old.1
    cases hit : out.2.2 with
    | none =>
      simp only [scan,show (d.probe r s.opened s.state).2.2=none from hit]
      exact ⟨done_,add area later (x:=.cold r) inside old.2⟩
    | some p =>
      let c := d.child.bounds.get p.index
      let start := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let first := if b : r.first.val<c.first.val then scan d fuel (NativeColdIntervals.left r c b) start else start
      let mid := hot d p.index (d.start p) first
      obtain ⟨sub,paid⟩ := selected p hit
      have initial : Ready area later ok start := ⟨done_,old.2⟩
      have early : Ready area later ok first := by
        dsimp only [first]
        split
        · exact ih _ start (left area inside sub _) initial
        · exact initial
      have middle := warm d area prior later ok visit p.index (d.start p) first paid early
      simp only [scan,show (d.probe r s.opened s.state).2.2=some p from hit]
      split
      · exact ih _ mid (right area inside sub _) middle
      · exact middle

include test visit in
theorem swept (xs : List (Item M h k)) (s : Acc S M h k) (items : Items area prior xs)
    (old : Ready area later ok s) : Ready area later ok (sweep d xs s) := by
  induction xs generalizing s with
  | nil => exact old
  | cons x xs ih =>
    have head := items x List.mem_cons_self
    have tail : Items area prior xs := fun z hz => items z (List.mem_cons_of_mem _ hz)
    cases x with
    | hot i m => exact ih _ tail (warm d area prior later ok visit i m s head old)
    | cold r => exact ih _ tail (scanned d area prior later ok test visit _ r s head old)

end UndirectedSSSP.NativeOrdinaryScopedSweep
