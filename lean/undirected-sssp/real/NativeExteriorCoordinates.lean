import NativeExteriorResidency
import NativeCappedRetainedDebits

/-! Reserve-accounting coordinates for a cursor paused on one exterior
grid. The two possible visits to one nominal cell receive disjoint
half-widths, even when a retained descendant is resumed many levels
below the exterior clock. Coordinates are proof data only. -/
noncomputable section
namespace UndirectedSSSP.NativeExteriorCoordinates
open NativeAlignment (OnGrid)
open NativeCuts (Cut)
open NativeClockMachine (Frame Parent)
open NativeLocalCursor (Grid cell scan)
open NativeCappedPause (Opening)
open NativeExteriorCursor (Admissible)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def phase (w origin q t a : ℝ) : ℝ := by
  classical
  exact if ∃x,OnGrid origin q x ∧ a<x ∧ x<a+w ∧ x≤t then a+w/2 else a

def splitAt (w origin q a cap : ℝ) (hi : Cut ℝ) : Prop :=
  hi.closed=false ∧ OnGrid origin q hi.endpoint ∧ a<hi.endpoint ∧ hi.endpoint<a+w ∧ ¬hi.Admits cap

def finish (origin q : ℝ) (f : Frame w) : ℝ := by
  classical
  exact if splitAt w origin q f.nominal f.cap f.hi then f.nominal+w/2 else f.nominal+w

theorem phase_bounds (w origin q t a : ℝ) (pos : 0<w) : a≤phase w origin q t a ∧ phase w origin q t a≤a+w/2 := by
  unfold phase;split <;> constructor <;> linarith

theorem monotone (w origin q a x y : ℝ) (pos : 0<w) (le : x≤y) : phase w origin q x a≤phase w origin q y a := by
  classical
  unfold phase
  split
  next yes =>
    obtain ⟨z,g,lo,hi,bound⟩ := yes
    rw [ite_eq_left (Exists.intro z ⟨g,lo,hi,bound.trans le⟩)]
  next => split <;> linarith

theorem window (origin q : ℝ) (f : Frame w) (wide : w≤q) (seen : f.hi.Admits (max f.nominal f.lo)) :
    f.nominal≤phase w origin q f.lo f.nominal ∧ w/2≤finish origin q f-phase w origin q f.lo f.nominal ∧
    finish origin q f≤f.nominal+w := by
  classical
  have both := phase_bounds w origin q f.lo f.nominal f.positive
  refine ⟨both.1,?_⟩
  unfold finish
  split
  next cut =>
    have lt : f.lo<f.hi.endpoint := (le_max_right ..).trans_lt (lt_of_not_ge (by simpa [Cut.Admits,cut.1] using seen))
    have empty : ¬∃x,OnGrid origin q x ∧ f.nominal<x ∧ x<f.nominal+w ∧ x≤f.lo := by
      rintro ⟨x,grid,lower,_,early⟩
      have apart := NativeExteriorCursor.separated (f.positive.trans_le wide) grid cut.2.1 (early.trans_lt lt)
      linarith [cut.2.2.2.1]
    rw [phase,ite_eq_right empty]
    constructor <;> linarith [f.positive]
  next => constructor <;> linarith [both.2]

theorem successive {origin q : ℝ} {f g : Frame w} (advance : f.nominal+w≤g.nominal) :
    finish origin q f≤phase w origin q g.lo g.nominal := by
  have bound := (phase_bounds w origin q g.lo g.nominal g.positive).1
  unfold finish
  split <;> linarith [f.positive]

theorem saved (g : Grid) (native origin q lo : ℝ) (hi : Cut ℝ) (a : ℝ) (on : OnGrid native g.width a)
    (accepted : Admissible g native origin q hi) :
    ∀b,(scan g lo hi a).next=some b → a≤b ∧ ∀s∈(scan g lo hi a).cells,
      s.nominal+g.width≤b ∨ (s.nominal=b ∧ splitAt g.width origin q b g.cap hi) := by
  have start : (cell g a lo hi).nominal=a := by simp [cell,NativeSchedule.clipped]
  rw [scan.eq_def];split
  · intro _ impossible;cases impossible
  · split
    · rintro b eq
      obtain rfl := Option.some.inj eq
      exact ⟨le_rfl,by simp⟩
    next present =>
      have seen := not_not.mp present
      split
      · intro b next
        obtain ⟨adv,tail⟩ := saved g native origin q lo hi (a+g.width) (NativeCappedClockRegular.successor on) accepted b next
        refine ⟨(le_add_of_nonneg_right g.positive.le).trans adv,?_⟩
        intro s used
        unfold NativeLocalCursor.prepend at used
        split at used
        · rcases List.mem_cons.mp used with rfl|later
          · exact .inl (by simpa only [start] using adv)
          · exact tail s later
        · exact tail s used
      next last =>
        intro b next
        by_cases done : hi.Admits g.cap
        · simp [done] at next
        obtain rfl := Option.some.inj (show some a=some b by simpa only [done,↓reduceIte] using next)
        have ext : hi.closed=false ∧ OnGrid origin q hi.endpoint := by
          rcases accepted with (yes|⟨tag,grid⟩)|extra
          · exact (done yes).elim
          · obtain ⟨i,loc⟩ := on
            have early : a<hi.endpoint := (le_max_left ..).trans_lt (lt_of_not_ge (by simpa [Cut.Admits,tag] using seen))
            have fit := NativeWarmKeys.no_interior g.positive i grid
            rw [←loc] at fit
            have after_ := fit.resolve_left early.not_ge
            have small : g.cap<a+g.width := lt_of_not_ge (fun h => last ⟨h,after_⟩)
            exact (done (by simpa [Cut.Admits,tag] using not_le.mpr (small.trans_le after_))).elim
          · exact extra
        have before : a<hi.endpoint := (le_max_left ..).trans_lt (lt_of_not_ge (by simpa [Cut.Admits,ext.1] using seen))
        have bound : hi.endpoint≤g.cap := le_of_not_gt (fun h => done (by simpa [Cut.Admits,ext.1] using not_le.mpr h))
        have end_ : hi.endpoint<a+g.width := lt_of_not_ge (fun h => last ⟨h.trans bound,h⟩)
        exact ⟨le_rfl,fun s mem => List.mem_singleton.mp mem ▸ .inr ⟨start,ext.1,ext.2,before,end_,done⟩⟩
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have fit : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,fit.1]

theorem resume {w : ℝ} {pos : 0<w} {p : Parent tag} {v : NativeClockMachine.Visit w} (o : Opening w pos p v)
    (origin q : ℝ) (grid : OnGrid o.entry.origin w o.at_) (cut : Admissible ⟨w,pos,o.entry.cap⟩ o.entry.origin origin q p.hi)
    (next : NativeClockMachine.Memo) (b : ℝ) (record : v.saved=some next) (live : next.next=some b) :
    o.at_≤b ∧ ∀f∈v.frames,finish origin q f≤phase w origin q p.hi.endpoint b := by
  classical
  rw [o.chosen] at record
  obtain rfl := Option.some.inj record
  let g : Grid := ⟨w,pos,o.entry.cap⟩
  change (NativeLocalCursor.resume g p.lo p.hi o.entry.next).next=some b at live
  rw [o.cursor] at live
  have step := saved g o.entry.origin origin q p.lo p.hi o.at_ grid cut b live
  refine ⟨step.1,?_⟩
  intro f used
  rw [o.chosen] at used
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp used
  change s∈(NativeLocalCursor.resume g p.lo p.hi o.entry.next).cells at mem
  rw [o.cursor] at mem
  rcases step.2 s mem with early|⟨eq,paused⟩
  · have base := (phase_bounds w origin q p.hi.endpoint b pos).1
    change s.nominal+w≤b at early
    unfold finish
    split <;> change s.nominal+_≤_ <;> linarith
  · have past : ∃x,OnGrid origin q x ∧ b<x ∧ x<b+w ∧ x≤p.hi.endpoint := ⟨_,paused.2.1,paused.2.2.1,paused.2.2.2.1,le_rfl⟩
    change (if splitAt w origin q s.nominal o.entry.cap p.hi then s.nominal+w/2 else s.nominal+w)≤_
    rw [eq,ite_eq_left paused,phase,ite_eq_left past]

end UndirectedSSSP.NativeExteriorCoordinates
