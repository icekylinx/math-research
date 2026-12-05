import NativeCappedCutSpans
import NativeCappedFenceSweep

/-! A sparse frame's actual scan visits settled offsets in increasing
directory order. Its returned hot and cold cache has the same ordering,
so the statement also applies after arbitrary resume operations. -/
namespace UndirectedSSSP.NativeCappedOrderedSweep
open NativeColdPivot (Directory Pivot)
open NativeColdIntervals (Range)
open NativeColdOrder (Item Acc Service hot)
open NativeCappedFenceSweep (Inside Following area)
open NativeCappedCutSpans (Span Separated)
open NativePhysicalCalendar (Sample)
open NativeColdPhysical (State)
open NativeCappedSweep (Step)
variable {A T M : Type} {t : NativeCappedForest.ClockTree}
variable (d : Directory h m) (good : Fin (m+1)→M→Prop) (P : Fin (m+1)→Sample A T t→Prop)

def Memo : Item M h m→Prop
  | .cold _ => True
  | .hot i v => good i v

structure Ready (lo hi : Nat) (xs : List (Item M h m)) : Prop where
  sorted : xs.Pairwise (fun a b => Following (area d a) (area d b))
  valid : ∀p∈xs,Inside lo hi (area d p) ∧ Memo good p

def InArea (lo hi : Nat) (x : Sample A T t) := ∃i,Inside lo hi (d.bounds.get i) ∧ P i x

structure Result (lo hi : Nat) (a b : Acc A T t h m M) : Prop where
  items : ∃xs,b.reverse=xs.reverse++a.reverse ∧ Ready d good lo hi xs
  log : Span (InArea d P lo hi) a.state.samples b.state.samples

theorem same (lo hi : Nat) (a b : Acc A T t h m M) (xs : List (Item M h m)) (rs : b.reverse=xs.reverse++a.reverse)
    (cache : Ready d good lo hi xs) (equal : b.state.samples=a.state.samples) : Result d good P lo hi a b :=
  ⟨⟨xs,rs,cache⟩,equal ▸ NativeCappedCutSpans.idle _ _⟩

theorem skip (lo hi : Nat) (a : Acc A T t h m M) : Result d good P lo hi a a :=
  same d good P lo hi a a [] rfl ⟨.nil,by simp⟩ rfl

variable (earlier : ∀i j,Following (d.bounds.get i) (d.bounds.get j) → ∀x y,P i x→P j y→Separated x y)

include earlier
theorem join {lo mid hi : Nat} (lower : lo≤mid) (upper : mid≤hi) {a b c : Acc A T t h m M}
    (first : Result d good P lo mid a b) (second : Result d good P mid hi b c) : Result d good P lo hi a c := by
  obtain ⟨xs,rx,xsok⟩ := first.items
  obtain ⟨ys,ry,ysok⟩ := second.items
  have l {r : Range h} (h : Inside lo mid r) : Inside lo hi r := ⟨h.1,h.2.trans_le upper⟩
  have r {r : Range h} (h : Inside mid hi r) : Inside lo hi r := ⟨lower.trans h.1,h.2⟩
  refine ⟨⟨xs++ys,by rw [List.reverse_append,List.append_assoc,←rx,ry],?_,?_⟩,?_⟩
  · exact List.pairwise_append.mpr ⟨xsok.sorted,ysok.sorted,fun x hx y hy => (xsok.valid x hx).1.2.trans_le (ysok.valid y hy).1.1⟩
  · intro x member
    rcases List.mem_append.mp member with hx|hy
    · exact ⟨l (xsok.valid _ hx).1,(xsok.valid _ hx).2⟩
    · exact ⟨r (ysok.valid _ hy).1,(ysok.valid _ hy).2⟩
  · apply NativeCappedCutSpans.join first.log second.log
    · rintro x ⟨i,hi,at_⟩;exact ⟨i,l hi,at_⟩
    · rintro x ⟨i,hi,at_⟩;exact ⟨i,r hi,at_⟩
    · rintro x y ⟨i,hi,hx⟩ ⟨j,hj,hy⟩
      exact earlier i j (hi.2.trans_le hj.1) x y hx hy

omit earlier
variable (step : Step A T t h m) (serve : Service A T t h m M)

def Serves (i : Fin (m+1)) (v : M) (s : State A T t h) :=
  let result := serve.visit i v s
  Span (P i) s.samples result.1.samples ∧ ∀v',result.2=some v'→good i v'

theorem visit (i : Fin (m+1)) (v : M) (a : Acc A T t h m M)
    (processed : Serves good P serve i v a.state) :
    let region := d.bounds.get i
    Result d good P region.first.val (region.last.val+1) a (hot serve i v a) := by
  intro region
  have fits : Inside region.first.val (region.last.val+1) region := ⟨le_rfl,Nat.lt_succ_self _⟩
  refine ⟨?_,NativeCappedCutSpans.map processed.1 (fun x hx => ⟨i,fits,hx⟩)⟩
  cases stored : (serve.visit i v a.state).2 with
  | none => exact ⟨[],by simp [hot,stored],.nil,by simp⟩
  | some v' =>
    refine ⟨[.hot i v'],by simp [hot,stored],by simp,?_⟩
    intro p hp;obtain rfl := List.mem_singleton.mp hp
    exact ⟨fits,processed.2 _ stored⟩

variable (fit : NativeCappedSweep.Positioned step d) (untouched : ∀r bits s,(step r bits s).physical.samples=s.samples)
variable (fresh : ∀(p : Pivot A h m) s,Serves good P serve p.index (serve.first p) s)
variable (warm : ∀i v s,good i v→Serves good P serve i v s)

theorem cold (d : Directory h m) (good : Fin (m+1)→M→Prop) (r : Range h) : Ready d good r.first.val (r.last.val+1) [.cold r] :=
  ⟨by simp,by intro x hx;obtain rfl:=List.mem_singleton.mp hx;exact ⟨⟨le_rfl,Nat.lt_succ_self _⟩,trivial⟩⟩

include earlier fit untouched fresh
theorem scan (fuel : Nat) (r : Range h) (a : Acc A T t h m M) :
    Result d good P r.first.val (r.last.val+1) a (NativeCappedSweep.scan step d serve fuel r a) := by
  induction fuel generalizing r a with
  | zero => exact same d good P _ _ _ _ [.cold r] rfl (cold d good r) rfl
  | succ fuel ih =>
    let out := step r a.opened a.state
    cases chosen : out.pivot with
    | none =>
      simp only [NativeCappedSweep.scan,show (step r a.opened a.state).pivot=none from chosen]
      exact same d good P _ _ _ _ [.cold r] rfl (cold d good r) (untouched ..)
    | some p =>
      let child := d.bounds.get p.index
      let next := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      have inside := fit r a.opened a.state p chosen
      let left := if h : r.first.val<child.first.val then NativeCappedSweep.scan step d serve fuel (NativeColdIntervals.left r child h) next else next
      have l : Result d good P r.first.val child.first.val next left := by
        dsimp only [left];split
        · rename_i lt
          let region := NativeColdIntervals.left r child lt
          have end_ : region.last.val+1=child.first.val := by change child.first.val-1+1=child.first.val;omega
          rw [←end_];exact ih region next
        · exact skip ..
      let middle := hot serve p.index (serve.first p) left
      have center := visit d good P serve p.index (serve.first p) left (fresh p _)
      have lc := join d good P earlier inside.1 (show child.first.val≤child.last.val+1 from child.ordered.trans (Nat.le_succ _)) l center
      let last := if h : child.last.val<r.last.val then NativeCappedSweep.scan step d serve fuel (NativeColdIntervals.right r child h) middle else middle
      have right : Result d good P (child.last.val+1) (r.last.val+1) middle last := by
        dsimp only [last];split
        · rename_i lt;exact ih (NativeColdIntervals.right r child lt) middle
        · exact skip ..
      have entire := join d good P earlier (inside.1.trans (child.ordered.trans (Nat.le_succ _))) (Nat.add_le_add_right inside.2 1) lc right
      simp only [NativeCappedSweep.scan,show (step r a.opened a.state).pivot=some p from chosen]
      refine ⟨entire.items,?_⟩
      have clear : next.state.samples=a.state.samples := untouched ..
      exact clear ▸ entire.log

include warm
theorem sweep (xs : List (Item M h m)) (lo hi : Nat) (bound : lo≤hi)
    (ready : Ready d good lo hi xs) (a : Acc A T t h m M) : Result d good P lo hi a (NativeCappedSweep.sweep step d serve xs a) := by
  induction xs generalizing lo a with
  | nil => exact skip ..
  | cons p ps ih =>
    let rect := area d p
    let middle := match p with
      | .cold r => NativeCappedSweep.scan step d serve (NativeColdOrder.length r) r a
      | .hot i v => hot serve i v a
    have first : Result d good P rect.first.val (rect.last.val+1) a middle := by
      cases p with
      | cold r => exact scan d good P earlier step serve fit untouched fresh _ _ _
      | hot i v => exact visit d good P serve i v a (warm i v _ (ready.valid _ List.mem_cons_self).2)
    have here := (ready.valid _ List.mem_cons_self).1
    have pre := join d good P earlier here.1 (rect.ordered.trans (Nat.le_succ _)) (skip d good P lo rect.first.val a) first
    have tail : Ready d good (rect.last.val+1) hi ps := by
      refine ⟨(List.pairwise_cons.mp ready.sorted).2,?_⟩
      intro x hx
      have rest := ready.valid x (List.mem_cons_of_mem _ hx)
      exact ⟨⟨(List.pairwise_cons.mp ready.sorted).1 x hx,rest.1.2⟩,rest.2⟩
    have end_ := ih (rect.last.val+1) here.2 tail middle
    have all := join d good P earlier (here.1.trans (rect.ordered.trans (Nat.le_succ _))) here.2 pre end_
    cases p <;> exact all

end UndirectedSSSP.NativeCappedOrderedSweep
