import NativeCappedRetainedDebits

/-! The regular right-cut property is closed under the actual nested
minimum of tagged cuts. Every emitted and retained nominal coordinate
is on the runtime entry grid. At initialization a crossing child
inherits later parent boundaries throughout its true lifetime. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedClockRegular
open NativeCuts (Cut)
open NativeClockMachine (Frame Parent Memo)
open NativeLocalCursor (Grid cell scan)
open NativeAlignment (OnGrid)
open NativeCursorAlignment (ParentCut)
open NativeCappedPause (Opening)
open NativeSchedule (meet lowerCut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem successor {x w a : ℝ} (grid : OnGrid x w a) : OnGrid x w (a+w) := by
  obtain ⟨i,rfl⟩ := grid
  exact ⟨i+1,by push_cast;ring⟩

theorem subtract_grid {x w a b : ℝ} (pos : 0<w) (first : OnGrid x w a) (last : OnGrid x w b) (order : a≤b) : OnGrid a w b := by
  obtain ⟨i,rfl⟩ := first
  obtain ⟨j,rfl⟩ := last
  have ij : i≤j := by
    by_contra! rev
    have rev' : (j:ℝ)<(i:ℝ) := by exact_mod_cast rev
    linarith [mul_lt_mul_of_pos_right rev' pos]
  exact ⟨j-i,by rw [Nat.cast_sub ij];ring⟩

theorem meet_regular (g : Grid) (origin : ℝ) (a b : Cut ℝ) (ha : ParentCut g origin a) (hb : ParentCut g origin b) :
    ParentCut g origin (meet a b) := by
  unfold meet
  split
  · exact ha
  · split
    · exact hb
    · rename_i order
      have eq : a.endpoint=b.endpoint := le_antisymm (le_of_not_gt order) (le_of_not_gt (by assumption))
      rcases ha with ha|⟨oa,ga⟩
      · rcases hb with hb|⟨ob,gb⟩
        · apply Or.inl
          cases atag : a.closed <;> cases btag : b.closed <;> simp [Cut.Admits,atag,btag,eq] at ha hb ⊢ <;> assumption
        · exact .inr ⟨by simp [ob],eq.symm ▸ gb⟩
      · exact .inr ⟨by simp [oa],ga⟩

theorem scan_grid (g : Grid) (origin lo : ℝ) (hi : Cut ℝ) (a : ℝ) (grid : OnGrid origin g.width a) :
    (∀b,(scan g lo hi a).next=some b→OnGrid origin g.width b) ∧
      ∀s∈(scan g lo hi a).cells,OnGrid origin g.width s.nominal := by
  have coord : (cell g a lo hi).nominal=a := by simp [cell,NativeSchedule.clipped]
  rw [scan.eq_def];split
  · exact ⟨(fun _ saved => by cases saved),by simp⟩
  · split
    · exact ⟨fun b saved => Option.some.inj saved ▸ grid,by simp⟩
    · split
      · obtain ⟨next,each⟩ := scan_grid g origin lo hi (a+g.width) (successor grid)
        refine ⟨next,?_⟩
        intro s mem
        unfold NativeLocalCursor.prepend at mem
        split at mem
        · rcases List.mem_cons.mp mem with rfl|tail
          · simpa only [coord] using grid
          · exact each s tail
        · exact each s mem
      · refine ⟨?_,?_⟩
        · intro b saved
          split at saved
          · cases saved
          · exact Option.some.inj saved ▸ grid
        · intro s mem
          obtain rfl := List.mem_singleton.mp mem
          simpa only [coord] using grid
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have fit : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,fit.1]

theorem regular_frames {w : ℝ} {pos : 0<w} {p : Parent tag} {v : NativeClockMachine.Visit w} (o : Opening w pos p v)
    (on : OnGrid o.entry.origin w o.at_) (fit : ParentCut ⟨w,pos,o.entry.cap⟩ o.entry.origin p.hi) :
    (∀m,v.saved=some m→∀a,m.next=some a→OnGrid o.entry.origin w a) ∧
    ∀f∈v.frames,OnGrid o.entry.origin w f.nominal ∧ ParentCut ⟨w,pos,f.cap⟩ o.entry.origin f.slice.rightCut := by
  let g : Grid := ⟨w,pos,o.entry.cap⟩
  have steps := scan_grid g o.entry.origin p.lo p.hi o.at_ on
  constructor
  · intro m saved a next
    rw [o.chosen] at saved
    obtain rfl := Option.some.inj saved
    change (NativeLocalCursor.resume g p.lo p.hi o.entry.next).next=some a at next
    rw [o.cursor] at next
    exact steps.1 _ next
  · intro f member
    rw [o.chosen] at member
    obtain ⟨s,listed,rfl⟩ := List.mem_map.mp member
    change s∈(NativeLocalCursor.resume g p.lo p.hi o.entry.next).cells at listed
    rw [o.cursor] at listed
    have here := steps.2 s listed
    refine ⟨here,?_⟩
    change ParentCut g _ (meet (lowerCut (s.nominal+0*w+w)) (meet p.hi ⟨o.entry.cap,true⟩))
    rw [zero_mul,add_zero]
    exact meet_regular g _ _ _ (.inr ⟨rfl,successor here⟩) (meet_regular g _ _ _ fit (.inl le_rfl))

def Inherits (parentOrigin parentWidth unit : ℝ) (m : Memo) := ∀x,OnGrid parentOrigin parentWidth x →
  m.first<x → x≤m.cap → OnGrid m.origin unit x

theorem child (f : Frame v) (parentOrigin w : ℝ) (on : OnGrid parentOrigin v f.nominal) (pos : 0<w) (z span : ℝ)
    (inside : f.slice.Contains z) (normal : (∃i:Nat,v=(i:ℝ)*w) ∨ 2*span<v) :
    let start := (Parent.localCell f).start w pos z span
    Inherits parentOrigin v w ⟨z,start.1,min (z+span) f.cap,some start.1⟩ := by
  let o := NativeClockMachine.opening f w pos z span inside normal
  have boundary : o.boundary=f.nominal+v := by simp [o,NativeClockMachine.opening,NativeWarmFrames.Opening.boundary,NativeSchedule.clipped]
  have agreement : (Parent.localCell f).start w pos z span=(o.initialize.1.origin,o.initialize.2) := by
    simp only [Parent.start,NativeWarmFrames.Opening.initialize,boundary]
    by_cases short : z+span<f.nominal+v <;> simp [short,o,NativeClockMachine.opening]
  intro start x grid past visible
  have near := ((NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp inside).1
  have hits := NativeWarmFrames.inherit_grid o (subtract_grid f.positive on grid (near.trans past.le)) past (visible.trans (min_le_left ..))
  change OnGrid start.1 w x
  rw [show start.1=o.initialize.1.origin from congrArg Prod.fst agreement]
  have unit : o.grid.width=w := by
    unfold NativeWarmFrames.Opening.grid NativeWarmFrames.Opening.initialize
    split <;> rfl
  rw [unit] at hits
  exact hits

theorem parent {w parentOrigin parentWidth : ℝ} {pos : 0<w} {m : Memo} {g : Grid} {cut : Cut ℝ}
    (exactWidth : g.width=parentWidth) (chain : Inherits parentOrigin parentWidth w m) (cap : m.cap≤g.cap)
    (current : ParentCut g parentOrigin cut) (first : cut.Admits m.first) :
    ParentCut ⟨w,pos,m.cap⟩ m.origin cut := by
  rcases current with done_|⟨tag,grid⟩
  · exact .inl (cut.downward cap done_)
  · by_cases complete : cut.Admits m.cap
    · exact .inl complete
    · have earlier : m.first<cut.endpoint := by simpa [Cut.Admits,tag] using first
      have visible : cut.endpoint≤m.cap := by simpa [Cut.Admits,tag] using complete
      exact .inr ⟨tag,chain cut.endpoint (exactWidth ▸ grid) earlier visible⟩

end UndirectedSSSP.NativeCappedClockRegular
