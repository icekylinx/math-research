import NativeLocalCursor
import NativeWarmKeys

/-! In an aligned open ancestor cell, any nonempty local slice either
exhausts the permanent cap or advances the nominal cursor. Consequently
the total number of emitted slices has no additive term per parent pause. -/

noncomputable section
namespace UndirectedSSSP.NativeCursorAlignment

open NativeCuts (Cut)
open NativeSchedule (lowerCut)
open NativeAlignment (OnGrid)
open NativeLocalCursor (Grid Cursor Scan scan resume credit visit)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def ParentCut (g : Grid) (origin : ℝ) (c : Cut ℝ) : Prop :=
  c.Admits g.cap ∨ c.closed=false ∧ OnGrid origin g.width c.endpoint

private theorem next_grid {o w x : ℝ} (on : OnGrid o w x) : OnGrid o w (x+w) := by
  obtain ⟨j,rfl⟩ := on
  exact ⟨j+1,by push_cast;ring⟩

private theorem scan_cells (g : Grid) (o lo : ℝ) (hi : Cut ℝ) (parent : ParentCut g o hi)
    (a : ℝ) (on : OnGrid o g.width a) :
    (scan g lo hi a).cells.length+credit g (scan g lo hi a).next≤credit g (some a) ∧
      (∀ b, (scan g lo hi a).next=some b → OnGrid o g.width b) := by
  rw [scan.eq_def]
  split
  · simp [credit]
  split
  · exact ⟨by simp,by simpa using on⟩
  · rename_i visible
    have visible_ : hi.Admits (max a lo) := not_not.mp visible
    split
    · rename_i more
      obtain ⟨paid,stored⟩ := scan_cells g o lo hi parent (a+g.width) (next_grid on)
      have less := ArchiveRoot.advances a g.cap g.width g.positive (not_le.mpr (lt_of_lt_of_le (lt_add_of_pos_right _ g.positive) more.1))
      refine ⟨?_,stored⟩
      simp only [NativeLocalCursor.prepend,credit] at paid ⊢
      split <;> (try simp only [List.length_cons]) <;> omega
    · rename_i last
      have cap : hi.Admits g.cap := by
        rcases parent with cap|⟨tag,grid⟩
        · exact cap
        · obtain ⟨i,eq⟩ := on
          have early : a<hi.endpoint := by
            have below : max a lo<hi.endpoint := lt_of_not_ge (by simpa [Cut.Admits,tag] using visible_)
            exact (le_max_left ..).trans_lt below
          have aligned := NativeWarmKeys.no_interior g.positive i grid
          rw [←eq] at aligned
          have reaches := aligned.resolve_left (not_le_of_gt early)
          have done : g.cap<a+g.width := lt_of_not_ge (fun h => last ⟨h,reaches⟩)
          simpa [Cut.Admits,tag] using not_le.mpr (done.trans_le reaches)
      simp [cap,credit]
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have h : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,h.1]

def Stored (g : Grid) (origin : ℝ) (c : Cursor) : Prop := ∀ b,c=some b → OnGrid origin g.width b

theorem lifetime_cells (g : Grid) (origin : ℝ) (parents : List (ℝ×Cut ℝ)) (c : Cursor)
    (well : Stored g origin c) (ordinary : ∀ p∈parents, ParentCut g origin p.2) :
    let out := visit g parents c
    out.emitted+credit g out.next≤credit g c ∧ Stored g origin out.next := by
  induction parents generalizing c with
  | nil => simp [visit,well]
  | cons head tail ih =>
    obtain ⟨lo,hi⟩ := head
    have paid : (resume g lo hi c).cells.length+credit g (resume g lo hi c).next≤credit g c ∧
        Stored g origin (resume g lo hi c).next := by
      cases c with
      | none => simp [resume,Stored,credit]
      | some a => exact scan_cells g origin lo hi (ordinary _ List.mem_cons_self) a (well _ rfl)
    obtain ⟨total,retained⟩ := ih (resume g lo hi c).next paid.2 (fun p mem => ordinary p (List.mem_cons_of_mem _ mem))
    refine ⟨?_,retained⟩
    change (resume g lo hi c).cells.length+(visit g tail (resume g lo hi c).next).emitted+
      credit g (visit g tail (resume g lo hi c).next).next≤credit g c
    omega

/-- The rank is used only for amortization. The initialization and resume
code never divide two real machine inputs. -/
theorem credit_width (g : Grid) {a : ℝ} (before : a≤g.cap) :
    (credit g (some a):ℝ)*g.width≤g.cap-a+2*g.width := by
  let k := ArchiveRoot.budget a g.cap g.width g.positive
  have rank : credit g (some a)=k+1 := rfl
  rw [rank]
  cases eq : k with
  | zero => simp; linarith [g.positive]
  | succ n =>
    have low : n<ArchiveRoot.budget a g.cap g.width g.positive := by change n<k;omega
    have scarce := Nat.find_min (WindowExhaustion.budget_exists a g.cap g.width g.positive) low
    change ¬g.cap≤a+(n:ℝ)*g.width at scarce
    push_cast
    nlinarith [lt_of_not_ge scarce]

private theorem seek_bounds (w : ℝ) (positive : 0<w) (z b : ℝ) (near : z<b+w) :
    (NativeWarmFrames.seek w positive z b).1≤z ∧ z<(NativeWarmFrames.seek w positive z b).1+w := by
  rw [NativeWarmFrames.seek.eq_def]
  split
  · exact ⟨by assumption,near⟩
  · rename_i next
    exact seek_bounds w positive z (b-w) (by linarith)
termination_by ArchiveRoot.budget (-b) (-z) w positive
decreasing_by
  rw [show -(b-w) = -b+w by ring]
  apply ArchiveRoot.advances
  linarith

def localGrid {parent : NativeWarmFrames.Grid} (o : NativeWarmFrames.Opening parent) (inheritedCap : ℝ) : Grid :=
  ⟨o.width,o.positive,min (o.first+o.span) inheritedCap⟩

/-- The first real child price and its current parent slice determine the
persistent anchor and bounded lifetime. Both setup and subsequent cursor
credit are paid by that child's own span. -/
theorem opening {parent : NativeWarmFrames.Grid} (o : NativeWarmFrames.Opening parent)
    (inherited : ℝ) (nonnegative : 0≤o.span) (inside : o.first≤inherited) :
    let g := localGrid o inherited
    let start := o.initialize.1.origin
    start≤o.first ∧ o.first<start+g.width ∧
      (credit g (some start):ℝ)*g.width≤o.span+3*g.width ∧
      (o.initialize.2:ℝ)*g.width≤o.span+3*g.width := by
  let g := localGrid o inherited
  have near : o.first<o.boundary := ((NativeSchedule.clipped_contains ..).mp o.inside).1.2
  have bounds : o.initialize.1.origin≤o.first ∧ o.first<o.initialize.1.origin+o.width := by
    rw [NativeWarmFrames.Opening.initialize]
    split
    · exact ⟨le_rfl,lt_add_of_pos_right _ o.positive⟩
    · exact seek_bounds _ o.positive _ _ (by linarith [o.positive])
  have cap : o.first≤g.cap := le_min (by linarith) inside
  have ub : g.cap≤o.first+o.span := min_le_left ..
  have cost := credit_width g (bounds.1.trans cap)
  exact ⟨bounds.1,bounds.2,by change _≤o.span+3*o.width;change _≤g.cap-o.initialize.1.origin+2*o.width at cost;linarith [bounds.2],NativeWarmFrames.opening_work o nonnegative⟩

end UndirectedSSSP.NativeCursorAlignment
