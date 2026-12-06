import NativeWarmBrackets

/-! At one entry to a native grid, a right-child callback preceding a
left-child callback must cross a cell boundary. Both projected endpoints
are ordinary open boundaries of the actual unrounded grid. -/

noncomputable section

namespace UndirectedSSSP.NativeWarmGrid

open MarkTree (Site)
open NativeCuts (Cut Slice)
open NativeSchedule (Plan Layout Window lowerCut clipped scanGrid)
open NativeCutPatches (Path Visit Index)
open NativeWarmPaths (Spine)
open NativeWarmProjection (projected)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {l r : MarkTree.Tree ℝ} {w : ℝ}

abbrev Mark := Bool × Cut ℝ

/-- True is a right-child exit, false a left-child exit. -/
def mark (v : Visit (.join l w r)) : Mark :=
  match v.path with
  | .left cell _ _ _ => (false,lowerCut cell.lower)
  | .right cell _ _ _ => (true,cell.rightCut)

def Ordinary (origin width : ℝ) (m : Mark) : Prop :=
  ∃ i : Nat, m.2 = lowerCut (origin+(i:ℝ)*width)

def Crosses (origin width : ℝ) (a b : Mark) : Prop :=
  a.1 = true → b.1 = false → Ordinary origin width a ∧ Ordinary origin width b

private structure Cell (cell : Slice ℝ) (xs : List Mark) : Prop where
  phase : xs.Pairwise (fun a b => a.1 = true → b.1 ≠ false)
  actual : ∀ m ∈ xs, m = (false,lowerCut cell.lower) ∨ m = (true,cell.rightCut)

private theorem blocks (cell : Slice ℝ) (a : List α) (b : List β) :
    Cell cell (a.map (fun _ => (false,lowerCut cell.lower)) ++ b.map (fun _ => (true,cell.rightCut))) := by
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (List.pairwise_of_forall (fun _ _ h => by contradiction)),
      List.pairwise_map.mpr (List.pairwise_of_forall (fun _ _ _ h => by contradiction)),?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    simp
  · intro m h
    rcases List.mem_append.mp h with before | after
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp before
      exact .inl rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp after
      exact .inr rfl

private theorem cell_trace {σ : Type*} (cell : Slice ℝ) (left : Plan σ l cell.lower cell.rightCut)
    (right : Plan σ r cell.lower cell.rightCut) (idx : Index (.join l cell.width r)) (serial : Nat) (state : σ) :
    Cell cell ((NativeCutPatches.run (.cell cell left right) idx serial state).2.map mark) := by
  cases idx with
  | node lw rw li ri =>
    let early := NativeCutPatches.run left li serial state
    let late := NativeCutPatches.run right ri (serial+early.2.length) early.1
    simpa only [NativeCutPatches.run,List.map_append,List.map_map,Function.comp_def,Visit.left,Visit.right,mark,
      early,late] using blocks cell early.2 late.2

private structure Scanned (origin width : ℝ) (i : Nat) (lo : ℝ) (xs : List Mark) : Prop where
  ordered : xs.Pairwise (Crosses origin width)
  aligned : lo ≤ origin+(i:ℝ)*width → ∀ m ∈ xs, m.1 = false → Ordinary origin width m

private theorem single {xs : List Mark} (origin width : ℝ) (hi cap : Cut ℝ) (i : Nat) (lo : ℝ)
    (info : Cell (clipped origin width i lo hi cap) xs) : Scanned origin width i lo xs := by
  refine ⟨info.phase.imp (fun h right left => (h right left).elim),?_⟩
  intro starts m found inLeft
  rcases info.actual m found with rfl | rfl
  · refine ⟨i,?_⟩
    change lowerCut (max (origin+(i:ℝ)*width) lo) = _
    rw [max_eq_left starts]
  · contradiction

abbrev Fill (σ : Type*) (sub : MarkTree.Tree ℝ) (origin width : ℝ) (hi cap : Cut ℝ) :=
  ∀ (i : Nat) (lo : ℝ), let j := clipped origin width i lo hi cap
    (lowerCut j.lower).Included j.rightCut → Plan σ sub j.lower j.rightCut

def cells {σ : Type*} {origin width : ℝ} {hi cap : Cut ℝ}
    (left : Fill σ l origin width hi cap) (right : Fill σ r origin width hi cap)
    (i : Nat) (lo : ℝ) (valid : (lowerCut (clipped origin width i lo hi cap).lower).Included
      (clipped origin width i lo hi cap).rightCut) :
    Plan σ (.join l width r) (clipped origin width i lo hi cap).lower (clipped origin width i lo hi cap).rightCut :=
  Plan.cell (clipped origin width i lo hi cap) (left i lo valid) (right i lo valid)

private theorem scanned {σ : Type*} (origin width : ℝ) (positive : 0 ≤ width) (hi cap : Cut ℝ)
    (left : Fill σ l origin width hi cap) (right : Fill σ r origin width hi cap)
    (idx : Index (.join l width r)) (fuel i : Nat) (lo : ℝ) (bounds : (lowerCut lo).Included hi)
    (serial : Nat) (state : σ) :
    Scanned origin width i lo ((NativeCutPatches.run (scanGrid origin width hi cap (cells left right)
      fuel i lo bounds) idx serial state).2.map mark) := by
  classical
  induction fuel generalizing i lo serial state with
  | zero => exact ⟨.nil,by simp [scanGrid,NativeCutPatches.run]⟩
  | succ fuel ih =>
    let j := clipped origin width i lo hi cap
    let next := origin+(i:ℝ)*width+width
    have boundary : origin+((i+1:Nat):ℝ)*width = next := by
      dsimp [next]; push_cast; ring
    rw [scanGrid]
    split
    · rename_i opens
      let ok := NativeSchedule.openBelow opens
      let current := NativeCutPatches.run (cells left right i lo ok) idx serial state
      have info : Cell j (current.2.map mark) := cell_trace j (left i lo ok) (right i lo ok) idx serial state
      have part := single origin width hi cap i lo info
      split
      · rename_i more
        have nextBounds := NativeSchedule.openBelow ((NativeSchedule.meet_iff ..).mp more).1
        let tail := NativeCutPatches.run (scanGrid origin width hi cap (cells left right) fuel (i+1) next nextBounds)
          idx (serial+current.2.length) current.1
        have later : Scanned origin width (i+1) next (tail.2.map mark) :=
          ih (i+1) next nextBounds (serial+current.2.length) current.1
        have leftAligned := later.aligned boundary.ge
        change Scanned origin width i lo ((current.2++tail.2).map mark)
        rw [List.map_append]
        constructor
        · apply List.pairwise_append.mpr
          refine ⟨part.ordered,later.ordered,?_⟩
          intro a ha b hb onRight onLeft
          refine ⟨?_,leftAligned b hb onLeft⟩
          rcases info.actual a ha with rfl | rfl
          · contradiction
          · exact ⟨i+1,(CompleteNativeGrid.clip_crosses (lo := lo) more).trans (congrArg lowerCut boundary.symm)⟩
        · intro aligned m found onLeft
          exact (List.mem_append.mp found).elim (fun h => part.aligned aligned m h onLeft)
            (fun h => leftAligned m h onLeft)
      · exact part
    · have later := ih (i+1) lo bounds serial state
      refine ⟨later.ordered,fun aligned => later.aligned ?_⟩
      rw [boundary]
      dsimp [next]
      linarith

/-- In a single actual scan, a right exit followed (possibly much later)
by a left exit gives two ordinary open cuts, with actual nominal indices.
Skipped cells and a terminal singleton are both covered. -/
theorem scan_boundaries {σ : Type*} (origin width : ℝ) (positive : 0 ≤ width) (hi cap : Cut ℝ)
    (left : Fill σ l origin width hi cap) (right : Fill σ r origin width hi cap)
    (idx : Index (.join l width r)) (fuel i : Nat) (lo : ℝ) (bounds : (lowerCut lo).Included hi)
    (serial : Nat) (state : σ) :
    (NativeCutPatches.run (scanGrid origin width hi cap (cells left right) fuel i lo bounds) idx serial state).2.Pairwise
      (fun a b => Crosses origin width (mark a) (mark b)) :=
  List.pairwise_map.mp (scanned origin width positive hi cap left right idx fuel i lo bounds serial state).ordered

/-- The window comes from the live state at entry to this actual native node.
Both children's layout programs and callback sequences remain arbitrary. -/
theorem compile_boundaries {σ : Type*} (width : ℝ) (positive : 0 < width) (window : σ → Option Window)
    (left : Layout σ l) (right : Layout σ r) (idx : Index (.join l width r))
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi) (serial : Nat) (state : σ)
    (frame : Window) (opened : window state = some frame) :
    (NativeCutPatches.run (NativeSchedule.compile (.node width positive window left right) lo hi bounds)
      idx serial state).2.Pairwise (fun a b => Crosses frame.origin width (mark a) (mark b)) := by
  simp only [NativeSchedule.compile,NativeCutPatches.run,opened]
  exact scan_boundaries frame.origin width positive.le hi frame.cap
    (fun i start valid => NativeSchedule.compile left _ _ valid)
    (fun i start valid => NativeSchedule.compile right _ _ valid) idx frame.count frame.first lo bounds serial state

private theorem position_positive {g : MarkTree.Tree ℝ} (p : Spine g) (x : Site g) : 0 < p.position x := by
  cases p <;> cases x <;> simp [Spine.position]

/-- The hanging child is on the right when the left continuation is heavy. -/
private def hangingRight : Spine (.join l w r) → Bool
  | .left _ => true
  | .right _ => false

private theorem shallow (p : Spine (.join l w r)) (v : Visit (.join l w r)) (atRoot : p.position v.path.site = 1) :
    (mark v).1 = hangingRight p ∧ (projected p v).cut = (mark v).2 := by
  obtain ⟨f,path⟩ := v
  cases p with
  | left p =>
    cases path with
    | left _ _ _ child =>
      have pos := position_positive p child.site
      change p.position child.site+1 = 1 at atRoot
      omega
    | right => exact ⟨rfl,rfl⟩
  | right p =>
    cases path with
    | left => exact ⟨rfl,rfl⟩
    | right _ _ _ child =>
      have pos := position_positive p child.site
      change p.position child.site+1 = 1 at atRoot
      omega

private theorem deep (p : Spine (.join l w r)) (v : Visit (.join l w r)) (inside : 1 < p.position v.path.site) :
    (mark v).1 = !hangingRight p := by
  obtain ⟨f,path⟩ := v
  cases p <;> cases path <;> first | rfl | exact (Nat.lt_irrefl _ inside).elim

/-- At the current grid root, an actual shallower exit bracketed by two
deeper callbacks is a nominal boundary of the opened parent frame. -/
theorem bracketed_boundary {σ : Type*} (width : ℝ) (positive : 0 < width) (window : σ → Option Window)
    (left : Layout σ l) (right : Layout σ r) (idx : Index (.join l width r)) (p : Spine (.join l width r))
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi) (serial : Nat) (state : σ)
    (frame : Window) (opened : window state = some frame) {before middle after : Visit (.join l width r)}
    (fired : [before,middle,after].Sublist (NativeCutPatches.run
      (NativeSchedule.compile (.node width positive window left right) lo hi bounds) idx serial state).2)
    (past : 1 < p.position before.path.site) (atRoot : p.position middle.path.site = 1)
    (future : 1 < p.position after.path.site) :
    ∃ i : Nat, (projected p middle).cut = lowerCut (frame.origin+(i:ℝ)*width) := by
  have trace := (compile_boundaries width positive window left right idx lo hi bounds serial state frame opened).sublist fired
  have front := (List.pairwise_cons.mp trace).1 middle List.mem_cons_self
  have rear := (List.pairwise_cons.mp (List.pairwise_cons.mp trace).2).1 after List.mem_cons_self
  obtain ⟨side,cut⟩ := shallow p middle atRoot
  rw [cut]
  cases which : hangingRight p with
  | true =>
    exact (rear (side.trans which) (by simpa [which] using deep p after future)).1
  | false =>
    exact (front (by simpa [which] using deep p before past) (side.trans which)).2

/-- Pass that literal bracketed parent boundary down to the child lattice
built at its first subsequent parent boundary. The first and last
observations witness that the child's lifetime straddles this boundary. -/
theorem child_alignment {σ : Type*} (width : ℝ) (positive : 0 < width) (window : σ → Option Window)
    (left : Layout σ l) (right : Layout σ r) (idx : Index (.join l width r)) (p : Spine (.join l width r))
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi) (serial : Nat) (state : σ)
    (frame : Window) (opened : window state = some frame) {before middle after : Visit (.join l width r)}
    (fired : [before,middle,after].Sublist (NativeCutPatches.run
      (NativeSchedule.compile (.node width positive window left right) lo hi bounds) idx serial state).2)
    (past : 1 < p.position before.path.site) (atRoot : p.position middle.path.site = 1)
    (future : 1 < p.position after.path.site)
    (z span child : ℝ) (n fuel : Nat) (began : z ≤ before.event.key) (live : after.event.key ≤ z+span)
    (first : z < frame.origin+(n:ℝ)*width) (near : frame.origin+(n:ℝ)*width ≤ z+width)
    (childPos : 0 < child) (capacity : frame.origin+(n:ℝ)*width-(fuel:ℝ)*child ≤ z)
    (normalized : (∃ m : Nat, width=(m:ℝ)*child) ∨ 2*span<width) :
    NativeAlignment.OnGrid (NativeAlignment.origin z span (frame.origin+(n:ℝ)*width) child fuel)
      child (projected p middle).cut.endpoint := by
  let plan := NativeSchedule.compile (.node width positive window left right) lo hi bounds
  have earlier : p.position middle.path.site < p.position before.path.site := atRoot ▸ past
  have later : p.position middle.path.site < p.position after.path.site := atRoot ▸ future
  obtain ⟨i,tag⟩ := bracketed_boundary width positive window left right idx p lo hi bounds serial state frame
    opened fired past atRoot future
  have seen := (NativeWarmBrackets.bracketed_keys plan idx p serial state fired earlier later).1
  rw [tag] at seen
  have beyond : z < frame.origin+(i:ℝ)*width := began.trans_lt (lt_of_not_ge seen)
  have order : n ≤ i := by
    by_contra! less
    have next : (i:ℝ)+1 ≤ n := by exact_mod_cast less
    linarith [mul_le_mul_of_nonneg_right next positive.le]
  have splitIndex : (i:ℝ) = (n:ℝ) + ((i-n:Nat):ℝ) := by
    exact_mod_cast (show i = n+(i-n) by omega)
  apply NativeWarmBrackets.bracketed_child_grid plan idx p serial state fired earlier later fuel (i-n)
    first childPos positive capacity normalized _ live
  rw [tag]
  change frame.origin+(i:ℝ)*width = _
  rw [splitIndex]
  ring

end UndirectedSSSP.NativeWarmGrid
