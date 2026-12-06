import NativeColdFrontier
import NativeColdBands

/-! Real direct-child rosters, their physical intervals, and lookup
coverage. A shared binary node composes disjoint adjacent physical
subranges. Every real rank belongs to a unique emitted child's extent;
both endpoints of each extent have actual registered handles. -/

noncomputable section
namespace UndirectedSSSP.NativeColdRanks

open NativeColdGeometry (Tree View Segment Fits)
open NativeColdRegistration (Valid)
open NativeColdFrontier (Head Child emit children)
open NativeColdTerminal (Route)
open OrderedCuts (rank)
open NativeClockBlueprint (size)

structure Roster (seg : B → Segment) (read : Nat → Option A) (lo hi : Nat) (xs : List B) : Prop where
  each : ∀b∈xs,lo≤(seg b).first ∧ (seg b).first≤(seg b).last ∧ (seg b).last<hi ∧
    (read (seg b).first).isSome ∧ (read (seg b).last).isSome
  sorted : xs.Pairwise (fun a b => (seg a).last<(seg b).first)
  cover : ∀i,lo≤i → i<hi → (read i).isSome → ∃b∈xs,(seg b).first≤i ∧ i≤(seg b).last

private theorem empty {seg : B → Segment} {read : Nat → Option A} {lo hi : Nat} (bounds : Fits read lo hi none) :
    Roster seg read lo hi [] := by
  refine ⟨by simp,.nil,?_⟩
  intro j l r named
  rw [bounds j l r] at named;contradiction

private theorem one {seg : B → Segment} {read : Nat → Option A} {lo hi : Nat} (b : B)
    (bounds : Fits read lo hi (some (seg b))) : Roster seg read lo hi [b] := by
  obtain ⟨l,order,r,first,last,cover⟩ := bounds
  refine ⟨?_,by simp,?_⟩
  · intro a h;obtain rfl := List.mem_singleton.mp h;exact ⟨l,order,r,first,last⟩
  · intro i low high named;exact ⟨b,List.mem_singleton_self _,cover i low high named⟩

private theorem append {seg : B → Segment} {read : Nat → Option A} {lo mid hi : Nat} {xs ys : List B}
    (left : Roster seg read lo mid xs) (right : Roster seg read mid hi ys) (lm : lo≤mid) (mh : mid≤hi) :
    Roster seg read lo hi (xs++ys) := by
  constructor
  · intro b mem
    rcases List.mem_append.mp mem with before|after_
    · obtain ⟨l,o,r,f,e⟩ := left.each b before;exact ⟨l,o,r.trans_le mh,f,e⟩
    · obtain ⟨l,o,r,f,e⟩ := right.each b after_;exact ⟨lm.trans l,o,r,f,e⟩
  · exact List.pairwise_append.mpr ⟨left.sorted,right.sorted,fun a ha b hb =>
      (left.each a ha).2.2.1.trans_le (right.each b hb).1⟩
  · intro i low high named
    by_cases early : i<mid
    · obtain ⟨b,hit,inside⟩ := left.cover i low early named
      exact ⟨b,List.mem_append_left _ hit,inside⟩
    · obtain ⟨b,hit,inside⟩ := right.cover i (Nat.le_of_not_gt early) high named
      exact ⟨b,List.mem_append_right _ hit,inside⟩

def segment (c : Child A w t) := c.head.segment

theorem emitted {read : Nat → Option A} {reserve : Nat → ℝ} {id i : Nat} {w : ℝ} {t : Tree}
    (v : View A (some w) t) (route : Route w root t) (valid : Valid read reserve id i v) :
    Roster segment read i (i+rank.lpack t) (emit v route []) := by
  induction t generalizing id i with
  | vertex b =>
    cases v with
    | quiet => rw [emit];exact empty valid
    | real b n j a =>
      rw [emit]
      exact one _ (NativeColdRegistration.bounds valid)
  | join l u r il ir =>
    cases v with
    | quiet => rw [emit];exact empty valid
    | clock v pos s n b left right =>
      rw [emit];exact one _ valid.2.2.2.1
    | share w id_ b left right =>
      rw [emit]
      rw [←List.nil_append (emit right (.right route) []),NativeColdFrontier.suffix]
      have l := il left (.left route) valid.2.2.1
      have r := ir right (.right route) valid.2.2.2
      simpa only [rank.lpack,Nat.add_assoc] using append l r (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem direct {read : Nat → Option A} {reserve : Nat → ℝ} {id i : Nat} {w : ℝ} {l r : Tree}
    (left : View A (some w) l) (right : View A (some w) r)
    (before : Valid read reserve (id+1) i left) (after_ : Valid read reserve (id+1+size l) (i+rank.lpack l) right) :
    Roster segment read i (i+rank.lpack (.join l w r)) (children left right) := by
  let top := Route.here (w:=w) (.join l w r)
  have a := emitted left (.left top) before
  have b := emitted right (.right top) after_
  have both := append a b (Nat.le_add_right ..) (Nat.le_add_right ..)
  change Roster segment read i _ (emit left (.left top) (emit right (.right top) []))
  rw [←List.nil_append (emit right (.right top) []),NativeColdFrontier.suffix]
  simpa only [rank.lpack,Nat.add_assoc] using both

theorem unique {seg : B → Segment} {read : Nat → Option A} {xs : List B} {lo hi : Nat}
    (roster : Roster seg read lo hi xs) (i j : Fin xs.length) (x : Nat)
    (a : (seg (xs.get i)).first≤x ∧ x≤(seg (xs.get i)).last)
    (b : (seg (xs.get j)).first≤x ∧ x≤(seg (xs.get j)).last) : i=j := by
  apply Fin.ext
  by_contra diff
  rcases lt_or_gt_of_ne diff with first | last
  · have less := List.pairwise_iff_getElem.mp roster.sorted i.val j.val i.isLt j.isLt first
    exact (Nat.not_lt_of_ge (b.1.trans a.2)) less
  · have less := List.pairwise_iff_getElem.mp roster.sorted j.val i.val j.isLt i.isLt last
    exact (Nat.not_lt_of_ge (a.1.trans b.2)) less

end UndirectedSSSP.NativeColdRanks
