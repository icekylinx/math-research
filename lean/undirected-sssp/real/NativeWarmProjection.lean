import NativeWarmPaths

/-! Chronological order of the physical heavy-path projections (§9,
alignment and order). The projected tag retains the endpoint, its open or
closed bit, the exit side, and the depth of the hanging child. -/

noncomputable section

namespace UndirectedSSSP.NativeWarmProjection

open MarkTree (Site)
open NativeCuts (Cut)
open NativeSchedule (Plan lowerCut)
open NativeCutPatches (Path Visit Index)
open NativeWarmPaths (Spine)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

inductive Region where
  | left (depth : Nat)
  | right (depth : Nat)
  | central
  deriving DecidableEq, Repr

def Region.deeper : Region → Region
  | .left d => .left (d+1)
  | .right d => .right (d+1)
  | .central => .central

/-- At an identical cut, right exits come first in decreasing depth, then
left exits in increasing depth, then the central callback. There is one
hanging child per branching depth of a binary native tree. -/
def Region.TieLE : Region → Region → Prop
  | .right d,.right e => e ≤ d
  | .right _,_ => True
  | .left _,.right _ => False
  | .left d,.left e => d ≤ e
  | .left _,.central => True
  | .central,.central => True
  | .central,_ => False

structure Position where
  cut : Cut ℝ
  region : Region

def Position.left (z : ℝ) := (⟨lowerCut z,.left 1⟩ : Position)
def Position.right (c : Cut ℝ) := (⟨c,.right 1⟩ : Position)
def Position.central (z : ℝ) := (⟨lowerCut z,.central⟩ : Position)

def Position.deeper (p : Position) : Position := {p with region := p.region.deeper}

/-- Cut inclusion orders the real coordinate and its boundary bit. The
static tag is consulted only when both of those fields agree. -/
def Ordered (p q : Position) : Prop :=
  p.cut.Included q.cut ∧ (p.cut = q.cut → p.region.TieLE q.region)

private theorem ordered_refl (p : Position) : Ordered p p := by
  refine ⟨Cut.inc_refl _,fun _ => ?_⟩
  cases p.region <;> simp [Region.TieLE]

private theorem cut_antisymm {a b : Cut ℝ} (ab : a.Included b) (ba : b.Included a) : a = b := by
  have coord := le_antisymm (ProxyCalendar.endpoint_mono ab) (ProxyCalendar.endpoint_mono ba)
  obtain ⟨x,tag⟩ := a
  obtain ⟨y,tag'⟩ := b
  change x = y at coord
  subst y
  cases tag <;> cases tag'
  · rfl
  · exact ((ba (v := x) le_rfl) le_rfl).elim
  · exact ((ab (v := x) le_rfl) le_rfl).elim
  · rfl

private theorem Region.tie_antisymm {a b : Region} (ab : a.TieLE b) (ba : b.TieLE a) : a = b := by
  cases a <;> cases b <;> simp_all [TieLE] <;> omega

theorem Ordered.antisymm {p q : Position} (pq : Ordered p q) (qp : Ordered q p) : p = q := by
  have cut := cut_antisymm pq.1 qp.1
  have tag := Region.tie_antisymm (pq.2 cut) (qp.2 cut.symm)
  cases p; cases q; congr

private theorem ordered_deeper {p q : Position} (h : Ordered p q) : Ordered p.deeper q.deeper := by
  refine ⟨h.1,fun equal => ?_⟩
  have tie := h.2 equal
  change p.region.deeper.TieLE q.region.deeper
  cases hp : p.region <;> cases hq : q.region <;> simp [hp,hq,Region.TieLE,Region.deeper] at tie ⊢ <;> assumption

/-- The exit's own cell supplies a witness of nonemptiness. A right exit
admits the window's lower endpoint. For a left or central exit its numeric
position is admitted by the window's actual upper cut. -/
private def Inside (lo : ℝ) (hi : Cut ℝ) (p : Position) : Prop :=
  match p.region with
  | .right _ => p.cut.Admits lo ∧ p.cut.Included hi
  | _ => lo ≤ p.cut.endpoint ∧ hi.Admits p.cut.endpoint ∧ p.cut = lowerCut p.cut.endpoint

private theorem Inside.lower {lo hi p} (h : Inside lo hi p) : (lowerCut lo).Included p.cut := by
  cases tag : p.region <;> simp only [Inside,tag] at h
  · rw [h.2.2]; exact NativeSchedule.open_le h.1
  · exact NativeSchedule.openBelow h.1
  · rw [h.2.2]; exact NativeSchedule.open_le h.1

private theorem Inside.upper {lo hi p} (h : Inside lo hi p) : p.cut.Included hi := by
  cases tag : p.region <;> simp only [Inside,tag] at h
  · rw [h.2.2]; exact NativeSchedule.openBelow h.2.1
  · exact h.2
  · rw [h.2.2]; exact NativeSchedule.openBelow h.2.1

private theorem Inside.nonempty {lo hi p} (h : Inside lo hi p) : hi.Admits lo := by
  cases tag : p.region <;> simp only [Inside,tag] at h
  · exact hi.downward h.1 h.2.1
  · exact h.2 h.1
  · exact hi.downward h.1 h.2.1

private theorem Inside.enclose {lo hi a b p} (h : Inside a b p)
    (first : (lowerCut lo).Included (lowerCut a)) (last : b.Included hi) : Inside lo hi p := by
  have earlier : lo ≤ a := ProxyCalendar.endpoint_mono first
  cases tag : p.region <;> simp only [Inside,tag] at h ⊢
  · exact ⟨earlier.trans h.1,last h.2.1,h.2.2⟩
  · exact ⟨p.cut.downward earlier h.1,h.2.inc_trans last⟩
  · exact ⟨earlier.trans h.1,last h.2.1,h.2.2⟩

private theorem Inside.deeper {lo hi p} (h : Inside lo hi p) : Inside lo hi p.deeper := by
  cases tag : p.region <;> simpa only [Inside,Position.deeper,tag,Region.deeper] using h

private theorem inside_left {lo hi} (inhabited : hi.Admits lo) : Inside lo hi (.left lo) :=
  ⟨le_rfl,inhabited,rfl⟩

private theorem inside_right {lo hi} (inhabited : hi.Admits lo) : Inside lo hi (.right hi) :=
  ⟨inhabited,Cut.inc_refl _⟩

private theorem left_before {lo hi p} (h : Inside lo hi p) : Ordered (.left lo) p.deeper := by
  refine ⟨h.lower,fun same => ?_⟩
  change lowerCut lo = p.cut at same
  change (Region.left 1).TieLE p.region.deeper
  cases tag : p.region with
  | left d => simp [Region.deeper,Region.TieLE]
  | central => trivial
  | right d =>
    have occupied : p.cut.Admits lo := (show p.cut.Admits lo ∧ _ by simpa only [Inside,tag] using h).1
    rw [← same] at occupied
    exact (occupied le_rfl).elim

private theorem before_right {lo hi p} (h : Inside lo hi p) : Ordered p.deeper (.right hi) := by
  refine ⟨h.upper,fun same => ?_⟩
  change p.cut = hi at same
  change p.region.deeper.TieLE (.right 1)
  cases tag : p.region with
  | right d => simp [Region.deeper,Region.TieLE]
  | left d | central =>
    unfold Inside at h
    rw [tag] at h
    have occupied := h.2.1
    rw [← same,h.2.2] at occupied
    exact (occupied le_rfl).elim

private theorem temporal {lo mid : ℝ} {last finish : Cut ℝ} {p q : Position}
    (early : Inside lo last p) (late : Inside mid finish q)
    (separated : last.Included (lowerCut mid)) : Ordered p q := by
  refine ⟨early.upper.inc_trans (separated.inc_trans late.lower),fun same => ?_⟩
  have past := early.upper.inc_trans separated
  have begins : mid ≤ q.cut.endpoint := ProxyCalendar.endpoint_mono late.lower
  rw [← same] at begins
  cases a : p.region with
  | left _ | central =>
    unfold Inside at early; rw [a] at early
    exact ((separated early.2.1) begins).elim
  | right d =>
    cases b : q.region with
    | left _ | central => trivial
    | right e =>
      unfold Inside at late; rw [b] at late
      have admitted := late.1
      rw [← same] at admitted
      exact ((past admitted) le_rfl).elim

private structure Trace (lo : ℝ) (hi : Cut ℝ) (xs : List Position) : Prop where
  ordered : xs.Pairwise Ordered
  inside : ∀ p ∈ xs, Inside lo hi p

private theorem Trace.map {lo hi xs} (trace : Trace lo hi xs) (f : Position → Position)
    (mono : ∀ p q, Ordered p q → Ordered (f p) (f q))
    (good : ∀ p, Inside lo hi p → Inside lo hi (f p)) : Trace lo hi (xs.map f) := by
  refine ⟨List.pairwise_map.mpr (trace.ordered.imp (fun h => mono _ _ h)),?_⟩
  rintro _ member
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp member
  exact good p (trace.inside p h)

private theorem Trace.append {lo hi xs ys} (a : Trace lo hi xs) (b : Trace lo hi ys)
    (cross : ∀ p ∈ xs, ∀ q ∈ ys, Ordered p q) : Trace lo hi (xs++ys) := by
  exact ⟨List.pairwise_append.mpr ⟨a.ordered,b.ordered,cross⟩,
    fun p found => (List.mem_append.mp found).elim (a.inside p) (b.inside p)⟩

private theorem Trace.enclose {lo hi a b xs} (trace : Trace a b xs)
    (first : (lowerCut lo).Included (lowerCut a)) (last : b.Included hi) : Trace lo hi xs :=
  ⟨trace.ordered,fun p h => (trace.inside p h).enclose first last⟩

variable {tree : MarkTree.Tree ℝ}

/-- Project the actual exit from the current heavy path. A callback that
stays on the spine uses its physical key at the open central position. -/
def project : {g : MarkTree.Tree ℝ} → Spine g → Path g → ℝ → Position
  | _,.leaf _,.leaf _ _,key => .central key
  | _,.left p,.left _ _ _ child,key => (project p child key).deeper
  | _,.left _,.right cell _ _ _,_ => .right cell.rightCut
  | _,.right _,.left cell _ _ _,_ => .left cell.lower
  | _,.right p,.right _ _ _ child,key => (project p child key).deeper

def projected (p : Spine tree) (v : Visit tree) := project p v.path v.event.key

/-- The hanging child is determined by the native address, independently of
the visit's real key or temporal occurrences along the path. -/
def region : {g : MarkTree.Tree ℝ} → Spine g → Site g → Region
  | _,.leaf _,.vertex _ => .central
  | _,.left p,.left x => (region p x).deeper
  | _,.left _,.right _ => .right 1
  | _,.right _,.left _ => .left 1
  | _,.right p,.right x => (region p x).deeper

theorem project_region (p : Spine tree) (path : Path tree) (key : ℝ) :
    (project p path key).region = region p path.site := by
  induction p with
  | leaf m => cases path; rfl
  | left p ih =>
    cases path with
    | left _ _ _ child => exact congrArg Region.deeper (ih child)
    | right => rfl
  | right p ih =>
    cases path with
    | left => rfl
    | right _ _ _ child => exact congrArg Region.deeper (ih child)

def Position.exitCut (p : Position) : Option (Cut ℝ) :=
  match p.region with
  | .central => none
  | _ => some p.cut

private theorem exitCut_deeper (p : Position) : p.deeper.exitCut = p.exitCut := by
  cases h : p.region <;> simp [Position.exitCut,Position.deeper,Region.deeper,h]

theorem project_cut (p : Spine tree) (path : Path tree) (key : ℝ) :
    (project p path key).exitCut = p.suffixCut path := by
  induction p with
  | leaf m => cases path; rfl
  | left p ih =>
    cases path with
    | left _ _ _ child => exact (exitCut_deeper _).trans (ih child)
    | right => rfl
  | right p ih =>
    cases path with
    | left => rfl
    | right _ _ _ child => exact (exitCut_deeper _).trans (ih child)

private theorem chronological {σ : Type*} {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ tree lo hi)
    (idx : Index tree) (p : Spine tree) (serial : Nat) (state : σ) :
    Trace lo hi ((NativeCutPatches.run plan idx serial state).2.map (projected p)) := by
  classical
  induction plan generalizing serial state with
  | skip => exact ⟨.nil,by simp [NativeCutPatches.run]⟩
  | choose _ _ ih => exact ih state idx p serial state
  | @leaf m lo hi bounds action =>
    cases p
    cases fired : action.pending state with
    | none => simp only [NativeCutPatches.run,fired,List.map_nil]; exact ⟨.nil,by simp⟩
    | some f =>
      by_cases inWindow : NativeSchedule.Contains lo hi f.key
      · simp only [NativeCutPatches.run,fired,inWindow,ite_true,List.map_cons,List.map_nil]
        refine ⟨by simp,?_⟩
        intro x found
        obtain rfl := List.mem_singleton.mp found
        exact ⟨inWindow.1,inWindow.2,rfl⟩
      · simp only [NativeCutPatches.run,fired,inWindow,ite_false,List.map_nil]
        exact ⟨.nil,by simp⟩
  | @cell l r j left right hl hr =>
    cases idx with
    | node lw rw li ri =>
      let early := NativeCutPatches.run left li serial state
      let late := NativeCutPatches.run right ri (serial+early.2.length) early.1
      cases p with
      | left path =>
        let xs := early.2.map (projected path)
        let ys := late.2.map (projected (NativeWarmPaths.spine ri))
        have a : Trace _ _ xs := hl li path serial state
        have b : Trace _ _ ys := hr ri _ _ _
        have first := a.map Position.deeper (fun _ _ h => ordered_deeper h) (fun _ h => h.deeper)
        have last := b.map (fun _ => Position.right j.rightCut) (fun _ _ _ => ordered_refl _)
          (fun _ h => inside_right h.nonempty)
        have joined := first.append last (by
          intro x hx y hy
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
          exact before_right (a.inside u hu))
        simpa only [NativeCutPatches.run,early,late,xs,ys,List.map_append,List.map_map,
          Function.comp_def,projected,Visit.left,Visit.right,project] using joined
      | right path =>
        let xs := early.2.map (projected (NativeWarmPaths.spine li))
        let ys := late.2.map (projected path)
        have a : Trace _ _ xs := hl li _ serial state
        have b : Trace _ _ ys := hr ri path _ _
        have first := a.map (fun _ => Position.left j.lower) (fun _ _ _ => ordered_refl _)
          (fun _ h => inside_left h.nonempty)
        have last := b.map Position.deeper (fun _ _ h => ordered_deeper h) (fun _ h => h.deeper)
        have joined := first.append last (by
          intro x hx y hy
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
          exact left_before (b.inside v hv))
        simpa only [NativeCutPatches.run,early,late,xs,ys,List.map_append,List.map_map,
          Function.comp_def,projected,Visit.left,Visit.right,project] using joined
  | within first _ last ih => exact (ih idx p serial state).enclose first last
  | next left separated right hl hr =>
    let early := NativeCutPatches.run left idx serial state
    have a := hl idx p serial state
    have b := hr idx p (serial+early.2.length) early.1
    have joined := (a.enclose (Cut.inc_refl _) (separated.inc_trans right.bounds)).append
      (b.enclose (left.bounds.inc_trans separated) (Cut.inc_refl _)) (fun x hx y hy =>
        temporal (a.inside x hx) (b.inside y hy) separated)
    simpa only [NativeCutPatches.run,List.map_append,early] using joined

/-- The actual sequence of projected positions is in tagged chronological
order, including equal numerical endpoints on nested and repeated cells. -/
theorem run_ordered {σ : Type*} {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ tree lo hi)
    (idx : Index tree) (p : Spine tree) (serial : Nat) (state : σ) :
    ((NativeCutPatches.run plan idx serial state).2.map (projected p)).Pairwise Ordered :=
  (chronological plan idx p serial state).ordered

/-- Every actual projection lies between the native entry and exit cuts of
the plan that issued it. -/
theorem run_bounds {σ : Type*} {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ tree lo hi)
    (idx : Index tree) (p : Spine tree) (serial : Nat) (state : σ)
    (v : Visit tree) (fired : v ∈ (NativeCutPatches.run plan idx serial state).2) :
    (lowerCut lo).Included (projected p v).cut ∧ (projected p v).cut.Included hi := by
  have inside := (chronological plan idx p serial state).inside _ (List.mem_map_of_mem fired)
  exact ⟨inside.lower,inside.upper⟩

/-- Distinct hanging regions occur in strict projected order in the emitted
log. Equal numeric coordinates are distinguished by the native cut and
the static side/depth rule. -/
theorem distinct_exit_order {σ : Type*} {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ tree lo hi)
    (idx : Index tree) (p : Spine tree) (serial : Nat) (state : σ) :
    (NativeCutPatches.run plan idx serial state).2.Pairwise (fun a b =>
      region p a.path.site ≠ region p b.path.site →
        Ordered (projected p a) (projected p b) ∧ ¬ Ordered (projected p b) (projected p a)) := by
  have order := List.pairwise_map.mp (run_ordered plan idx p serial state)
  apply order.imp
  intro a b earlier apart
  refine ⟨earlier,fun later => apart ?_⟩
  exact (project_region p a.path a.event.key).symm.trans
    ((congrArg Position.region (Ordered.antisymm earlier later)).trans (project_region p b.path b.event.key))

/-- A projected visit inside one physical slice has a right cut admitting the
slice's lower endpoint, or an open left/central position admitted by its upper
cut. The tags matter when comparing adjacent slices at an equal coordinate. -/
def Windowed (lo : ℝ) (hi : Cut ℝ) (p : Position) := Inside lo hi p

theorem windowed_actual {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ tree lo hi) (idx : Index tree)
    (p : Spine tree) (serial : Nat) (state : σ) (v : Visit tree)
    (fired : v ∈ (NativeCutPatches.run plan idx serial state).2) : Windowed lo hi (projected p v) :=
  (chronological plan idx p serial state).inside _ (List.mem_map_of_mem fired)

theorem Windowed.deeper {lo hi p} (h : Windowed lo hi p) : Windowed lo hi p.deeper := Inside.deeper h

theorem Windowed.nonempty {lo hi p} (h : Windowed lo hi p) : hi.Admits lo := Inside.nonempty h

theorem Windowed.left {lo hi} (live : hi.Admits lo) : Windowed lo hi (.left lo) := inside_left live

theorem Windowed.right {lo hi} (live : hi.Admits lo) : Windowed lo hi (.right hi) := inside_right live

theorem Windowed.between {lo hi p} (h : Windowed lo hi p) :
    Ordered (.left lo) p.deeper ∧ Ordered p.deeper (.right hi) := ⟨left_before h,before_right h⟩

theorem Ordered.deeper {p q : Position} (h : Ordered p q) : Ordered p.deeper q.deeper := ordered_deeper h

/-- Even if two neighboring temporal cells have the same numeric boundary,
their projected positions differ. A right endpoint at that boundary precedes
every subsequent left or central endpoint there. -/
theorem Windowed.separated {a b : ℝ} {c d : Cut ℝ} {p q : Position}
    (first : Windowed a c p) (next : Windowed b d q) (apart : c.Included (lowerCut b)) :
    Ordered p q ∧ p≠q := by
  refine ⟨temporal first next apart,?_⟩
  rintro rfl
  have starts : b≤p.cut.endpoint := ProxyCalendar.endpoint_mono (Inside.lower next)
  cases side : p.region with
  | left _ | central =>
    unfold Windowed Inside at first
    rw [side] at first
    exact (apart first.2.1) starts
  | right _ =>
    have before := (Inside.upper first).inc_trans apart
    unfold Windowed Inside at next
    rw [side] at next
    exact (before next.1) le_rfl

end UndirectedSSSP.NativeWarmProjection
