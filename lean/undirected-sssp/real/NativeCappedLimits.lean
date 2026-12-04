import NativeCappedRoots

/-! A permanent cap is visited by the real resumed cursor. A parent
ending before the cap preserves a live successor. When its right cut
admits the cap there is an actual inclusive cap frame and the successor
is spent. A delayed first service's reread remains in its parent cell. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedLimits

open NativeLocalCursor (Grid scan resume)
open NativeClockMachine (Frame Parent Memo)
open NativeColdIntervals (Range)
open NativeColdPhysical (State)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem closed (g : Grid) (lo : ℝ) (hi : Cut ℝ) (a : ℝ) (end_ : hi.Admits g.cap) : (scan g lo hi a).next=none := by
  rw [scan.eq_def]
  split
  · rfl
  · rename_i live
    have admitted := hi.downward (le_of_not_gt live) end_
    simp only [admitted,not_true_eq_false,↓reduceIte]
    split
    · exact closed g lo hi (a+g.width) end_
    · simp
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have fit : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,fit.1]

theorem reread (r : Range h) (p : Parent tag) (prior : ℝ) (eligible : NativeSchedule.Contains p.lo p.hi prior)
    (s : State A T g h) :
    let q := (NativeCappedProgram.refresh r none prior p.lo s).1
    NativeSchedule.Contains p.lo p.hi q ∧ q≤prior := by
  have earlier : (NativeCappedProgram.refresh r none prior p.lo s).1≤prior := max_le eligible.1 (min_le_left ..)
  exact ⟨⟨le_max_left ..,p.hi.downward earlier eligible.2⟩,earlier⟩

theorem emitted (w : ℝ) (pos : 0<w) (p : Parent tag) (m : Memo) (tested setup : Nat) (a z : ℝ)
    (saved : m.next=some a) (origin : a≤z) (inside : NativeSchedule.Contains p.lo p.hi z) (below : z≤m.cap) :
    let visit := NativeClockMachine.advance w pos p m tested setup
    ∃f∈visit.frames,f.cap=m.cap ∧ f.slice.Contains z := by
  let g : Grid := ⟨w,pos,m.cap⟩
  obtain ⟨cell,member,valid⟩ := NativeLocalCursor.covers g p.lo p.hi a z origin inside.1 inside.2 below
  have ran : cell∈(resume g p.lo p.hi m.next).cells := by rw [saved];exact member
  obtain ⟨_,_,actual⟩ := (NativeCursorPlan.geometry g p.lo p.hi m.next).1 cell ran
  let f : Frame w := ⟨pos,m.cap,cell.nominal,p.lo,p.hi⟩
  refine ⟨f,List.mem_map_of_mem (f:=fun c : NativeCuts.Slice ℝ => (⟨pos,m.cap,c.nominal,p.lo,p.hi⟩ : Frame w)) ran,rfl,?_⟩
  have same : cell=f.slice := actual.actual
  exact same ▸ valid

theorem pending (w : ℝ) (pos : 0<w) (p : Parent tag) (m : Memo) (tested setup : Nat) (a z : ℝ)
    (saved : m.next=some a) (origin : a≤z) (lower : p.lo≤z) (later : ¬p.hi.Admits z) (below : z≤m.cap) :
    let visit := NativeClockMachine.advance w pos p m tested setup
    ∃next b,visit.saved=some next ∧ next.first=m.first ∧ next.cap=m.cap ∧ next.origin=m.origin ∧ next.next=some b ∧ b≤z := by
  let g : Grid := ⟨w,pos,m.cap⟩
  obtain ⟨b,current,earlier⟩ := NativeLocalCursor.retained g p.lo p.hi a z origin lower later below
  exact ⟨{m with next := (resume g p.lo p.hi m.next).next},b,rfl,rfl,rfl,rfl,by rw [saved];exact current,earlier⟩

theorem final (w : ℝ) (pos : 0<w) (p : Parent tag) (m : Memo) (tested setup : Nat) (a : ℝ)
    (saved : m.next=some a) (origin : a≤m.cap) (inside : NativeSchedule.Contains p.lo p.hi m.cap) :
    let visit := NativeClockMachine.advance w pos p m tested setup
    (∃f∈visit.frames,f.cap=m.cap ∧ NativeColdForce.finalCell f=true) ∧ NativeColdProgram.retain visit.saved=false := by
  obtain ⟨f,in_,cap,hit⟩ := emitted w pos p m tested setup a m.cap saved origin inside le_rfl
  refine ⟨⟨f,in_,cap,by simpa [NativeColdForce.finalCell,cap] using hit⟩,?_⟩
  change (resume ⟨w,pos,m.cap⟩ p.lo p.hi m.next).next.isSome=false
  rw [saved,NativeLocalCursor.resume,closed _ _ _ _ inside.2];rfl

theorem first (r : Range h) (w : ℝ) (pos : 0<w) (p : Parent tag) (span prior : ℝ) (s : State A T g h)
    (inside : NativeSchedule.Contains p.lo p.hi prior) (nonnegative : 0≤span)
    (alignment : ∀v,tag=some v → (∃m : Nat,v=(m:ℝ)*w) ∨ 2*span<v) :
    let z := (NativeCappedProgram.refresh r none prior p.lo s).1
    let cap := min (z+span) p.cap
    let visit := NativeClockMachine.enter w pos span p none (fun _ => some z)
    NativeSchedule.Contains p.lo p.hi cap → (∃f∈visit.frames,f.cap=cap ∧ NativeColdForce.finalCell f=true) ∧
      NativeColdProgram.retain visit.saved=false := by
  intro z cap visit late
  have accepted := (reread r p prior inside s).1
  have start := (NativeClockMachine.initialized w pos z span nonnegative p accepted alignment).1
  have windowCap : p.hi.Admits z → z≤p.cap := by
    intro admitted
    cases p with
    | root lo hi => exact NativeSchedule.accepted_le admitted
    | localCell f => exact ((NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp accepted).2.2.2.2
  let launch := p.start w pos z span
  let m : Memo := ⟨z,launch.1,cap,some launch.1⟩
  have origin : launch.1≤cap := start.trans (le_min (le_add_of_nonneg_right nonnegative) (windowCap accepted.2))
  change (∃f∈(NativeClockMachine.enter w pos span p none (fun _ => some z)).frames,f.cap=cap ∧ NativeColdForce.finalCell f=true) ∧ _
  simpa only [visit,NativeClockMachine.enter,show p.lo≤z ∧ p.hi.Admits z from accepted,true_and,↓reduceIte] using
    final w pos p m 1 launch.2 launch.1 rfl origin late

end UndirectedSSSP.NativeCappedLimits
