import NativeCappedGroupWaiting
import NativeCursorAlignment

/-! A retained cursor records the next nominal left boundary. For an
aligned parent cut, every emitted nominal right boundary lies at or
before that cursor. For a clipped parent the only possible exception
is precisely the last cell's own retained left boundary. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedRetainedDebits
open NativeClockMachine (Parent Frame)
open NativeLocalCursor (Grid cell scan)
open NativeAlignment (OnGrid)
open NativeCursorAlignment (ParentCut)
open NativeCuts (Cut)
open NativeCappedPause (Opening)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

private theorem succ_grid {x w a : ℝ} (on : OnGrid x w a) : OnGrid x w (a+w) := by
  obtain ⟨i,rfl⟩ := on
  exact ⟨i+1,by push_cast;ring⟩

theorem scan_next (g : Grid) (origin lo : ℝ) (hi : Cut ℝ) (a : ℝ) (grid : OnGrid origin g.width a) :
    ∀ b,(scan g lo hi a).next=some b → a≤b ∧ ∀f∈(scan g lo hi a).cells,
      f.nominal+g.width≤b ∨ (f.nominal=b ∧ ¬ParentCut g origin hi) := by
  have here_ : (cell g a lo hi).nominal=a := by simp [cell,NativeSchedule.clipped]
  rw [scan.eq_def];split
  · intro b saved;cases saved
  · split
    · rintro b saved
      obtain rfl := Option.some.inj saved
      exact ⟨le_rfl,by simp⟩
    · rename_i visible
      have admitted : hi.Admits (max a lo) := not_not.mp visible
      split
      · intro b saved
        obtain ⟨adv,each⟩ := scan_next g origin lo hi (a+g.width) (succ_grid grid) b saved
        refine ⟨(le_add_of_nonneg_right g.positive.le).trans adv,?_⟩
        intro f used
        unfold NativeLocalCursor.prepend at used
        split at used
        · rcases List.mem_cons.mp used with rfl|tail
          · exact .inl (by simpa only [here_] using adv)
          · exact each f tail
        · exact each f used
      · rename_i last
        intro b saved
        by_cases cap : hi.Admits g.cap
        · simp [cap] at saved
        · have eq : a=b := Option.some.inj (by simpa only [cap,↓reduceIte] using saved)
          subst b
          refine ⟨le_rfl,?_⟩
          intro f used
          obtain rfl := List.mem_singleton.mp used
          refine .inr ⟨here_,?_⟩
          rintro (yes|⟨open_,right⟩)
          · exact cap yes
          · obtain ⟨i,where_⟩ := grid
            have early : a<hi.endpoint := (le_max_left ..).trans_lt (lt_of_not_ge (by simpa [Cut.Admits,open_] using admitted))
            have across := NativeWarmKeys.no_interior g.positive i right
            rw [←where_] at across
            have enough := across.resolve_left (not_le_of_gt early)
            have below : g.cap<a+g.width := lt_of_not_ge (fun h => last ⟨h,enough⟩)
            apply cap
            simpa [Cut.Admits,open_] using not_le.mpr (below.trans_le enough)
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have fit : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,fit.1]

theorem retained {w : ℝ} {pos : 0<w} {p : Parent tag} {v : NativeClockMachine.Visit w}
    (o : Opening w pos p v) (grid : OnGrid o.entry.origin w o.at_)
    (next : NativeClockMachine.Memo) (b : ℝ) (saved : v.saved=some next) (continues : next.next=some b) :
    o.at_≤b ∧ ∀f∈v.frames,f.nominal+w≤b ∨
      (f.nominal=b ∧ ¬ParentCut ⟨w,pos,o.entry.cap⟩ o.entry.origin p.hi) := by
  rw [o.chosen] at saved
  obtain rfl := Option.some.inj saved
  change (NativeLocalCursor.resume ⟨w,pos,o.entry.cap⟩ p.lo p.hi o.entry.next).next=some b at continues
  rw [o.cursor] at continues
  have progress := scan_next ⟨w,pos,o.entry.cap⟩ o.entry.origin p.lo p.hi o.at_ grid b continues
  refine ⟨progress.1,?_⟩
  intro f used
  rw [o.chosen] at used
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp used
  change s∈(NativeLocalCursor.resume ⟨w,pos,o.entry.cap⟩ p.lo p.hi o.entry.next).cells at mem
  rw [o.cursor] at mem
  exact progress.2 s mem

theorem closes {w : ℝ} {pos : 0<w} {p : Parent tag} {v : NativeClockMachine.Visit w} (o : Opening w pos p v)
    (grid : OnGrid o.entry.origin w o.at_) (next : NativeClockMachine.Memo) (b : ℝ) (saved : v.saved=some next) (live : next.next=some b)
    (regular : ParentCut ⟨w,pos,o.entry.cap⟩ o.entry.origin p.hi) :
    NativeCappedGroupWaiting.close w o.at_ v.frames≤b := by
  have later := retained o grid next b saved live
  exact NativeCappedGroupWaiting.close_le _ _ _ _ later.1 (fun f used =>
    (later.2 f used).elim id (fun repeated => (repeated.2 regular).elim))

end UndirectedSSSP.NativeCappedRetainedDebits
