import NativeCappedContacts

/-! Fresh and resumed group calls both enter one concrete cursor advance.
When a successor survives, its nominal coordinate is no later than the
upper endpoint of this visit, and the permanent cap is still ahead of
that endpoint. A spent successor supplies an actual inclusive frame. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedPause

open NativeCuts (Cut)
open NativeClockMachine (Frame Parent Memo)
open NativeLocalCursor (Grid scan resume)
open NativeColdIntervals (Range)
open NativeColdPhysical (State)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem seek_le (w : ℝ) (pos : 0<w) (z b : ℝ) : (NativeWarmFrames.seek w pos z b).1≤z := by
  rw [NativeWarmFrames.seek.eq_def];split
  · assumption
  · exact seek_le w pos z (b-w)
termination_by ArchiveRoot.budget (-b) (-z) w pos
decreasing_by
  have move := ArchiveRoot.advances (-b) (-z) w pos (by linarith)
  rwa [show -(b-w)= -b+w by ring]

theorem start_le (w : ℝ) (pos : 0<w) (p : Parent tag) (z reserve : ℝ) : (p.start w pos z reserve).1≤z := by
  cases p with
  | root => exact le_rfl
  | localCell f =>
    simp only [Parent.start];split
    · exact le_rfl
    · exact seek_le .. 

theorem below (p : Parent tag) {z : ℝ} (inside : NativeSchedule.Contains p.lo p.hi z) : z≤p.cap := by
  cases p with
  | root => exact NativeSchedule.accepted_le inside.2
  | localCell f => exact ((NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp inside).2.2.2.2

structure Opening (w : ℝ) (pos : 0<w) (p : Parent tag) (visit : NativeClockMachine.Visit w) where
  entry : Memo
  at_ : ℝ
  tests : Nat
  setup : Nat
  chosen : visit=NativeClockMachine.advance w pos p entry tests setup
  cursor : entry.next=some at_
  cap : entry.cap≤p.cap
  fits : max at_ p.lo≤min p.hi.endpoint entry.cap

theorem first (w : ℝ) (pos : 0<w) (p : Parent tag) (r : Range h) (prior reserve : ℝ) (s : State A T g h)
    (can : NativeSchedule.Contains p.lo p.hi prior) (nonneg : 0≤reserve) :
    let z := (NativeCappedProgram.refresh r none prior p.lo s).1
    Nonempty (Opening w pos p (NativeClockMachine.enter w pos reserve p none (fun _ => some z))) := by
  intro z
  have current := (NativeCappedLimits.reread r p prior can s).1
  change NativeSchedule.Contains p.lo p.hi z at current
  let start := p.start w pos z reserve
  let cap := min (z+reserve) p.cap
  have covers : z≤cap := le_min (le_add_of_nonneg_right nonneg) (below p current)
  let begin_ : Memo := ⟨z,start.1,cap,some start.1⟩
  refine ⟨⟨begin_,start.1,1,start.2,?_,rfl,min_le_right ..,?_⟩⟩
  · simp only [NativeClockMachine.enter,show p.lo≤z ∧ p.hi.Admits z from current,true_and,↓reduceIte]
    rfl
  · exact (max_le (start_le ..) current.1).trans (le_min (NativeSchedule.accepted_le current.2) covers)

structure Resident (bound parent : ℝ) (entry : Memo) : Prop where
  next : ∃a,entry.next=some a ∧ a≤bound
  current : bound≤entry.cap
  cap : entry.cap≤parent

theorem resumed (w : ℝ) (pos : 0<w) (p : Parent tag) (m : Memo) (valid : Resident p.lo p.cap m)
    (span : ℝ) (quote : Unit → Option ℝ) (inside : p.lo≤p.hi.endpoint) :
    ∃o : Opening w pos p (NativeClockMachine.enter w pos span p (some m) quote),o.entry=m ∧ max o.at_ p.lo=p.lo := by
  obtain ⟨a,saved,lo⟩ := valid.next
  exact ⟨⟨m,a,0,0,rfl,saved,valid.cap,max_le (lo.trans (le_min inside valid.current)) (le_min inside valid.current)⟩,rfl,max_eq_right lo⟩

theorem cursor_le (g : Grid) (a lo : ℝ) (hi : Cut ℝ) {b : ℝ}
    (first : a≤hi.endpoint) (after_ : (scan g lo hi a).next=some b) : b≤hi.endpoint := by
  rw [scan.eq_def] at after_
  split at after_
  · contradiction
  · split at after_
    · exact Option.some.inj after_ ▸ first
    · split at after_
      · rename_i fit;exact cursor_le g (a+g.width) lo hi fit.2 after_
      · split at after_
        · contradiction
        · exact Option.some.inj after_ ▸ first
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have fit : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,fit.1]

theorem outcome {w : ℝ} {pos : 0<w} {p : Parent tag} {v : NativeClockMachine.Visit w}
    (o : Opening w pos p v) :
    (NativeColdProgram.retain v.saved=false ∧ ∃f∈v.frames,NativeColdForce.finalCell f=true) ∨
      (∃m,v.saved=some m ∧ NativeColdProgram.retain v.saved=true ∧ m.cap=o.entry.cap ∧
        Resident p.hi.endpoint p.cap m ∧ ¬p.hi.Admits m.cap) := by
  obtain ⟨m,a,test,setup,rfl,at_,parent,fits⟩ := o
  have before := (le_max_left a p.lo).trans (fits.trans (min_le_right ..))
  have lo := (le_max_right a p.lo).trans (fits.trans (min_le_right ..))
  by_cases closed : p.hi.Admits m.cap
  · obtain ⟨⟨f,mem,_,last⟩,done_⟩ := NativeCappedLimits.final w pos p m test setup a at_ before ⟨lo,closed⟩
    exact .inl ⟨done_,f,mem,last⟩
  · obtain ⟨b,found,bound⟩ := NativeLocalCursor.retained (⟨w,pos,m.cap⟩ : Grid) p.lo p.hi a m.cap before lo closed le_rfl
    let grid : Grid := ⟨w,pos,m.cap⟩
    let next := {m with next := (resume grid p.lo p.hi m.next).next}
    have saved : next.next=some b := by change (resume grid p.lo p.hi m.next).next=_;rw [at_];exact found
    have byEnd := cursor_le grid a p.lo p.hi ((le_max_left ..).trans (fits.trans (min_le_left ..))) found
    have pending : p.hi.endpoint≤m.cap := by
      by_contra! earlier
      cases c : p.hi.closed <;> simp [Cut.Admits,c,earlier.le,not_le_of_gt earlier] at closed
    exact .inr ⟨next,rfl,by change next.next.isSome=true;rw [saved];rfl,rfl,⟨⟨b,saved,byEnd⟩,pending,parent⟩,closed⟩

end UndirectedSSSP.NativeCappedPause
