import NativeCursorAlignment

/-! Compile each list emitted by a persistent local cursor to ordinary native
cell instructions. Every emitted slice is inhabited, has its own exact width
and belongs to the original parent interval. The interpreter therefore uses
its usual typed child ordering, physical reads and tagged LCA cuts. -/

noncomputable section
namespace UndirectedSSSP.NativeCursorPlan

open NativeCuts (Cut Slice)
open NativeSchedule (Plan lowerCut open_le)
open NativeLocalCursor (Grid Cursor Scan scan resume cell)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Fit (g : Grid) (lo : ℝ) (hi : Cut ℝ) (a : ℝ) (j : Slice ℝ) : Prop where
  width : j.width=g.width
  nominal : a≤j.nominal
  lower : lo≤j.lower
  upper : j.rightCut.Included hi
  inhabited : j.rightCut.Admits j.lower
  actual : j=cell g j.nominal lo hi

def Before (i j : Slice ℝ) := i.rightCut.Included (lowerCut j.lower)

private theorem fits (g : Grid) {a lo : ℝ} {hi : Cut ℝ} (past : max a lo≤g.cap)
    (present : hi.Admits (max a lo)) (genuine : max a lo<a+g.width) : Fit g lo hi a (cell g a lo hi) := by
  have pos : (cell g a lo hi).Contains (max a lo) :=
    (NativeLocalCursor.cell_exact ..).mpr ⟨le_max_left ..,genuine,le_max_right ..,present,past⟩
  have at_ : (cell g a lo hi).lower=max a lo := by simp [cell,NativeSchedule.clipped]
  refine ⟨rfl,by simp [cell,NativeSchedule.clipped],by simp [at_],?_,at_ ▸ pos.2,by simp [cell,NativeSchedule.clipped]⟩
  intro z used
  exact ((NativeSchedule.meet_iff ..).mp ((NativeSchedule.meet_iff ..).mp used).2).1

private theorem scan_fit (g : Grid) (lo : ℝ) (hi : Cut ℝ) (a : ℝ) :
    (∀ j∈(scan g lo hi a).cells, Fit g lo hi a j) ∧ (scan g lo hi a).cells.Pairwise Before := by
  rw [scan.eq_def]
  split
  · simp
  · rename_i cap
    split
    · simp
    · rename_i available
      have present := not_not.mp available
      split
      · obtain ⟨tail,order⟩ := scan_fit g lo hi (a+g.width)
        have later (j) (h : j∈(scan g lo hi (a+g.width)).cells) : Fit g lo hi a j := by
          have p := tail j h
          exact {p with nominal := (le_add_of_nonneg_right g.positive.le).trans p.nominal}
        by_cases actual : max a lo<a+g.width
        · simp only [NativeLocalCursor.prepend,actual,decide_true,↓reduceIte,List.pairwise_cons,List.mem_cons]
          refine ⟨fun j h => h.elim (fun eq => eq ▸ fits g (le_of_not_gt cap) present actual) (later j),?_,order⟩
          intro j mem z pass
          have low := (tail j mem).nominal.trans j.start_le
          have high := (cell g a lo hi).below_nominal_end pass
          have edge : (cell g a lo hi).nominal+ (cell g a lo hi).width=a+g.width := by simp [cell,NativeSchedule.clipped]
          rw [edge] at high
          exact fun after => high (low.trans after)
        · simpa [NativeLocalCursor.prepend,actual] using And.intro later order
      · rename_i terminal
        have genuine : max a lo<a+g.width := lt_of_not_ge fun no =>
          terminal ⟨no.trans (le_of_not_gt cap),no.trans (NativeSchedule.accepted_le present)⟩
        simpa using fits g (le_of_not_gt cap) present genuine
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have h : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,h.1]

theorem geometry (g : Grid) (lo : ℝ) (hi : Cut ℝ) (c : Cursor) :
    (∀ j∈(resume g lo hi c).cells, ∃ a,c=some a ∧ Fit g lo hi a j) ∧
      (resume g lo hi c).cells.Pairwise Before := by
  cases c with
  | none => simp [resume]
  | some a => simpa [resume] using scan_fit g lo hi a

private theorem ordered_lower {i j : Slice ℝ} (inhabited : i.rightCut.Admits i.lower)
    (sep : Before i j) : i.lower≤j.lower :=
  (lt_of_not_ge (sep (v:=i.lower) inhabited)).le

/-- Sequence the emitted cells using only their stored endpoints. Shape
proofs are erased. Neither the compiler nor its output scans skipped indices. -/
def chain {g : MarkTree.Tree ℝ} {σ : Type*} {lo : ℝ} {hi : Cut ℝ} (bounds : (lowerCut lo).Included hi)
    (cells : List (Slice ℝ)) (good : ∀ j∈cells, lo≤j.lower ∧ j.rightCut.Included hi ∧ j.rightCut.Admits j.lower)
    (order : cells.Pairwise Before) (body : ∀ j,j∈cells → Plan σ g j.lower j.rightCut) : Plan σ g lo hi :=
  match cells with
  | [] => .skip bounds
  | [h] =>
    let first := good h List.mem_cons_self
    .within (open_le first.1) (body h List.mem_cons_self) first.2.1
  | h::j::rest => by
    have first := good h List.mem_cons_self
    have tail := (List.pairwise_cons.mp order).2
    have head := good j (List.mem_cons_of_mem h List.mem_cons_self)
    have bound : (lowerCut j.lower).Included hi := (NativeSchedule.openBelow head.2.2).inc_trans head.2.1
    have valid (f) (mem : f∈j::rest) : j.lower≤f.lower ∧ f.rightCut.Included hi ∧ f.rightCut.Admits f.lower := by
      refine ⟨?_,(good f (List.mem_cons_of_mem h mem)).2⟩
      rcases List.mem_cons.mp mem with eq|later
      · rw [eq]
      · exact ordered_lower head.2.2 ((List.pairwise_cons.mp tail).1 _ later)
    exact .within (open_le first.1) (.next (body h List.mem_cons_self)
      ((List.pairwise_cons.mp order).1 _ List.mem_cons_self) (chain bound (j::rest) valid tail
        (fun f mem => body f (List.mem_cons_of_mem h mem)))) (Cut.inc_refl _)
termination_by cells.length

/-- The next pointer and work counter accompany the typed plan used for
this visit. The two subplans receive the actual clipped slice of their join. -/
def compile {σ : Type*} {l r : MarkTree.Tree ℝ} (g : Grid) (lo : ℝ) (hi : Cut ℝ)
    (bounds : (lowerCut lo).Included hi) (c : Cursor)
    (left : ∀ j : Slice ℝ,j.rightCut.Admits j.lower → Plan σ l j.lower j.rightCut)
    (right : ∀ j : Slice ℝ,j.rightCut.Admits j.lower → Plan σ r j.lower j.rightCut) :
    Plan σ (.join l g.width r) lo hi :=
  let geom := geometry g lo hi c
  chain bounds (resume g lo hi c).cells
    (fun j mem => by
      obtain ⟨a,_,fit⟩ := geom.1 j mem
      exact ⟨fit.lower,fit.upper,fit.inhabited⟩)
    geom.2 (fun j mem => by
      have fit := (geom.1 j mem).choose_spec.2
      have row := Plan.cell j (left j fit.inhabited) (right j fit.inhabited)
      rw [fit.width] at row
      exact row)

end UndirectedSSSP.NativeCursorPlan
