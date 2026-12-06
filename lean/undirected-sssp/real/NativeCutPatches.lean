import NativeCalendarCoverage
import NativePendingPriority

/-! Produce the contiguous uniform cut assignments of a real native
callback while traversing the original typed plan. One sibling interval
per ancestor and the active leaf describe its entire inherited cut. -/

noncomputable section

namespace UndirectedSSSP.NativeCutPatches

open MarkTree (Site)
open NativeCuts (Cut Clock Slice)
open NativeSchedule (Plan Reading lowerCut)
open NativeCalendarCoverage (View)
open NativePassiveDeltas (leaves ordinal ordinal_lt position rangeTags)

local instance : Clock ℝ := ProxyCalendar.realClock

structure Patch where
  lower : Nat
  upper : Nat
  cut : Cut ℝ

def Patch.Contains (p : Patch) (i : Nat) : Prop := p.lower ≤ i ∧ i < p.upper

instance (p : Patch) (i : Nat) : Decidable (p.Contains i) :=
  inferInstanceAs (Decidable (p.lower≤i ∧ i<p.upper))

/-- Cache the number of leaves at each subtree of the static layout.
The count proof is discarded; dynamic visits just read these widths. -/
structure Width (tree : MarkTree.Tree ℝ) where
  count : Nat
  exact_count : count = leaves tree

inductive Index : MarkTree.Tree ℝ → Type where
  | leaf (marked : Bool) : Index (.vertex marked)
  | node {l r w} (leftWidth : Width l) (rightWidth : Width r)
      (left : Index l) (right : Index r) : Index (.join l w r)

def Index.width {tree : MarkTree.Tree ℝ} : Index tree → Width tree
  | .leaf _ => ⟨1,rfl⟩
  | .node l r _ _ => ⟨l.count+r.count,by rw [l.exact_count,r.exact_count]; rfl⟩

def index : (tree : MarkTree.Tree ℝ) → Index tree
  | .vertex marked => .leaf marked
  | .join l _ r =>
    let left := index l
    let right := index r
    .node left.width right.width left right

/-- Record the literal slices along a selected leaf without recording any
inactive subtree's internal cells. -/
inductive Path : MarkTree.Tree ℝ → Type where
  | leaf (m : Bool) (cut : Cut ℝ) : Path (.vertex m)
  | left {l r} (cell : Slice ℝ) (lwidth : Width l) (rwidth : Width r)
      (child : Path l) : Path (.join l cell.width r)
  | right {l r} (cell : Slice ℝ) (lwidth : Width l) (rwidth : Width r)
      (child : Path r) : Path (.join l cell.width r)

def Path.site {tree : MarkTree.Tree ℝ} : Path tree → Site tree
  | .leaf m _ => .vertex m
  | .left _ _ _ child => .left child.site
  | .right _ _ _ child => .right child.site

def Path.depth {tree : MarkTree.Tree ℝ} : Path tree → Nat
  | .leaf _ _ => 0
  | .left _ _ _ child => child.depth+1
  | .right _ _ _ child => child.depth+1

def Path.cuts {tree : MarkTree.Tree ℝ} : Path tree → Site tree → Cut ℝ
  | .leaf _ c => fun _ => c
  | .left cell _ _ child => (View.left (cell := cell) (View.identity _)).cuts child.cuts
  | .right cell _ _ child => (View.right (cell := cell) (View.identity _)).cuts child.cuts

theorem Path.left_unchanged {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (before after : Path l) (site : Site (.join l cell.width r))
    (outside : position site ∉ rangeTags (leaves (.join l cell.width r)) 0 (leaves l)
      (Nat.le_add_right _ _)) :
    (Path.left cell lw rw before).cuts site = (Path.left cell lw rw after).cuts site :=
  NativePassiveDeltas.left_local cell before.cuts after.cuts site outside

theorem Path.right_unchanged {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (before after : Path r) (site : Site (.join l cell.width r))
    (outside : position site ∉ rangeTags (leaves (.join l cell.width r)) (leaves l)
      (leaves (.join l cell.width r)) le_rfl) :
    (Path.right cell lw rw before).cuts site = (Path.right cell lw rw after).cuts site :=
  NativePassiveDeltas.right_local cell before.cuts after.cuts site outside

/-- Generate ranges using a tail accumulator, with no concatenation of
the previously generated prefix. -/
def Path.emit {tree : MarkTree.Tree ℝ} (start : Nat) (tail : List Patch) : Path tree → List Patch
  | .leaf _ c => ⟨start,start+1,c⟩::tail
  | .left cell l r child =>
    child.emit start (⟨start+l.count,start+l.count+r.count,lowerCut cell.lower⟩::tail)
  | .right cell l _ child =>
    ⟨start,start+l.count,cell.rightCut⟩::child.emit (start+l.count) tail

def Path.patches {tree : MarkTree.Tree ℝ} (path : Path tree) : List Patch :=
  path.emit 0 []

theorem Path.emit_append {tree : MarkTree.Tree ℝ} (path : Path tree) (start : Nat) (tail : List Patch) :
    path.emit start tail = path.emit start [] ++ tail := by
  induction path generalizing start tail with
  | leaf => rfl
  | left cell l r child ih =>
    let p : Patch := ⟨start+l.count,start+l.count+r.count,lowerCut cell.lower⟩
    change child.emit start (p::tail) = child.emit start [p] ++ tail
    rw [ih start (p::tail),ih start [p],List.append_assoc,List.singleton_append]
  | right cell l _ child ih =>
    let p : Patch := ⟨start,start+l.count,cell.rightCut⟩
    exact congrArg (p::·) (ih (start+l.count) tail)

private theorem Path.emit_length {tree : MarkTree.Tree ℝ} (path : Path tree) (start : Nat) (tail : List Patch) :
    (path.emit start tail).length = path.depth+1+tail.length := by
  induction path generalizing start tail with
  | leaf => simp [Path.emit,Path.depth,Nat.add_comm]
  | left _ _ _ child ih => simp only [Path.emit,Path.depth,ih,List.length_cons]; omega
  | right _ _ _ child ih => simp only [Path.emit,Path.depth,List.length_cons,ih]; omega

theorem Path.patch_count {tree : MarkTree.Tree ℝ} (path : Path tree) :
    path.patches.length = path.depth+1 := by
  simpa only [Path.patches,List.length_nil,Nat.add_zero] using path.emit_length 0 []

/-- Patch ranges are increasing, with no overlap or hole. -/
inductive Tiled : Nat → List Patch → Nat → Prop
  | empty (point : Nat) : Tiled point [] point
  | cons {lo hi endAt c tail} : lo < hi → Tiled hi tail endAt →
      Tiled lo (⟨lo,hi,c⟩::tail) endAt

theorem Tiled.append {lo mid hi : Nat} {first rest : List Patch} (early : Tiled lo first mid)
    (late : Tiled mid rest hi) : Tiled lo (first++rest) hi := by
  induction early with
  | empty => exact late
  | cons width tail ih => exact .cons width (ih late)

theorem Tiled.span {lo hi : Nat} {patches : List Patch} (tiled : Tiled lo patches hi) : lo ≤ hi := by
  induction tiled with
  | empty => exact le_rfl
  | cons width tail ih => exact width.le.trans ih

theorem Tiled.bounds {lo hi : Nat} {patches : List Patch} (tiled : Tiled lo patches hi)
    (p : Patch) (found : p∈patches) : lo≤p.lower ∧ p.lower<p.upper ∧ p.upper≤hi := by
  induction tiled with
  | empty => contradiction
  | cons width tail ih =>
    rcases List.mem_cons.mp found with rfl | after
    · exact ⟨le_rfl,width,tail.span⟩
    · obtain ⟨early,nonempty,endAt⟩ := ih after
      exact ⟨width.le.trans early,nonempty,endAt⟩

theorem Tiled.disjoint {lo hi : Nat} {patches : List Patch} (tiled : Tiled lo patches hi) :
    patches.Pairwise (fun a b => a.upper≤b.lower) := by
  induction tiled with
  | empty => exact .nil
  | cons _ tail ih => exact .cons (fun p found => (tail.bounds p found).1) ih

theorem Tiled.covers {lo hi : Nat} {patches : List Patch} (tiled : Tiled lo patches hi) (i : Nat)
    (within : lo≤i ∧ i<hi) : ∃ p∈patches, p.Contains i := by
  induction tiled with
  | empty => omega
  | @cons lo mid hi c tail width _ ih =>
    by_cases early : i<mid
    · exact ⟨⟨lo,mid,c⟩,List.mem_cons_self,within.1,early⟩
    · obtain ⟨p,found,contains⟩ := ih ⟨Nat.le_of_not_lt early,within.2⟩
      exact ⟨p,List.mem_cons_of_mem _ found,contains⟩

private theorem leaves_pos (tree : MarkTree.Tree ℝ) : 0<leaves tree := by
  exact (Nat.zero_le _).trans_lt (ordinal_lt (MarkTree.root tree))

theorem Path.tiled {tree : MarkTree.Tree ℝ} (path : Path tree) (start : Nat) :
    Tiled start (path.emit start []) (start+leaves tree) := by
  induction path generalizing start with
  | leaf => exact .cons (by omega) (.empty _)
  | @left l r cell lw rw child ih =>
    change Tiled start (child.emit start [⟨start+lw.count,start+lw.count+rw.count,lowerCut cell.lower⟩]) _
    rw [child.emit_append,lw.exact_count,rw.exact_count,show leaves (.join l cell.width r) = leaves l+leaves r from rfl,
      ← Nat.add_assoc]
    apply (ih start).append
    exact .cons (Nat.lt_add_of_pos_right (leaves_pos r)) (.empty _)
  | @right l r cell lw rw child ih =>
    change Tiled start (⟨start,start+lw.count,cell.rightCut⟩::child.emit (start+lw.count) []) _
    rw [lw.exact_count,show leaves (.join l cell.width r) = leaves l+leaves r from rfl,← Nat.add_assoc]
    exact .cons (Nat.lt_add_of_pos_right (leaves_pos l)) (ih _)

theorem Path.literal {tree : MarkTree.Tree ℝ} (path : Path tree) (start : Nat) (p : Patch)
    (found : p∈path.emit start []) (site : Site tree) (within : p.Contains (start+ordinal site)) :
    p.cut = path.cuts site := by
  induction path generalizing start with
  | leaf m value =>
    cases site
    simp only [Path.emit,List.mem_singleton] at found
    exact congrArg Patch.cut found
  | @left l r cell lw rw child ih =>
    change p∈child.emit start [⟨start+lw.count,start+lw.count+rw.count,lowerCut cell.lower⟩] at found
    rw [child.emit_append,lw.exact_count,rw.exact_count] at found
    rcases List.mem_append.mp found with active | inactive
    · cases site with
      | left localSite => exact ih start active localSite within
      | right localSite =>
        have bound := ((child.tiled start).bounds p active).2.2
        change _ ∧ start+(leaves l+ordinal localSite)<p.upper at within
        omega
    · have eq := List.mem_singleton.mp inactive
      subst p
      cases site with
      | left localSite =>
        have bound := ordinal_lt localSite
        change start+leaves l≤start+ordinal localSite ∧ _ at within
        omega
      | right _ => rfl
  | @right l r cell lw rw child ih =>
    change p∈⟨start,start+lw.count,cell.rightCut⟩::child.emit (start+lw.count) [] at found
    rw [lw.exact_count] at found
    rcases List.mem_cons.mp found with prior | active
    · subst p
      cases site with
      | left _ => rfl
      | right localSite =>
        change _ ∧ start+(leaves l+ordinal localSite)<start+leaves l at within
        omega
    · cases site with
      | left localSite =>
        have bound := ((child.tiled (start+leaves l)).bounds p active).1
        have localBound := ordinal_lt localSite
        change p.lower ≤ start+ordinal localSite ∧ _ at within
        omega
      | right localSite =>
        have inside : p.Contains (start+leaves l+ordinal localSite) := by
          simpa only [ordinal,Nat.add_assoc] using within
        exact ih _ active localSite inside


structure Visit (tree : MarkTree.Tree ℝ) where
  event : ProxyCalendar.Fire
  path : Path tree

def Visit.reading {tree : MarkTree.Tree ℝ} (v : Visit tree) : Reading tree :=
  ⟨v.event,v.path.site,v.path.cuts⟩

def Visit.left {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (v : Visit l) : Visit (.join l cell.width r) :=
  ⟨v.event,.left cell lw rw v.path⟩

def Visit.right {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (v : Visit r) : Visit (.join l cell.width r) :=
  ⟨v.event,.right cell lw rw v.path⟩

@[simp] theorem Visit.left_reading {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (v : Visit l) : (v.left cell lw rw).reading = NativeSchedule.fromLeft cell v.reading := rfl

@[simp] theorem Visit.right_reading {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (v : Visit r) : (v.right cell lw rw).reading = NativeSchedule.fromRight cell v.reading := rfl

/-- Enrich the native traversal with literal cell cuts along each fired
leaf. Pending probes, serial allocation, state changes, and choices are
the ones executed by the original plan. -/
def run {σ : Type*} : {tree : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} →
    Plan σ tree lo hi → Index tree → Nat → σ → σ × List (Visit tree)
  | _,_,_,.skip _,_,_,state => (state,[])
  | _,_,_,.choose _ choose,idx,serial,state => run (choose state) idx serial state
  | _,lo,hi,.leaf marked _ action,_,serial,state => by
    classical
    exact match action.pending state with
    | none => (state,[])
    | some fire =>
      if NativeSchedule.Contains lo hi fire.key then
        let issued := {fire with serial := serial}
        (action.business issued state,[⟨issued,.leaf marked hi⟩])
      else (state,[])
  | _,_,_,.cell cell left right,.node lw rw li ri,serial,state =>
    let first := run left li serial state
    let later := run right ri (serial+first.2.length) first.1
    (later.1,first.2.map (Visit.left cell lw rw) ++ later.2.map (Visit.right cell lw rw))
  | _,_,_,.within _ child _,idx,serial,state => run child idx serial state
  | _,_,_,.next before _ after,idx,serial,state =>
    let early := run before idx serial state
    let late := run after idx (serial+early.2.length) early.1
    (late.1,early.2++late.2)

theorem run_exact {σ : Type*} {tree : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ tree lo hi) (idx : Index tree) (serial : Nat) (state : σ) :
    let out := run plan idx serial state
    (out.1,out.2.map Visit.reading) = NativeSchedule.run plan serial state := by
  classical
  induction plan generalizing serial state with
  | skip => rfl
  | choose bounds current ih => exact ih state idx serial state
  | @leaf marked lo hi bounds action =>
    cases found : action.pending state with
    | none => simp only [run,NativeSchedule.run,found,List.map_nil]
    | some fire =>
      by_cases inside : NativeSchedule.Contains lo hi fire.key
      · simp only [run,NativeSchedule.run,found,inside,ite_true,List.map_cons,List.map_nil]
        rfl
      · simp only [run,NativeSchedule.run,found,inside,ite_false,List.map_nil]
  | @cell l r cell left right il ir =>
    cases idx with
    | node lw rw li ri =>
      let early := run left li serial state
      let late := run right ri (serial+early.2.length) early.1
      have first := il li serial state
      have last := ir ri (serial+early.2.length) early.1
      simp only [run,NativeSchedule.run,List.map_append,List.map_map,Function.comp_def,Visit.left_reading,Visit.right_reading]
      rw [← first]
      simp only [List.length_map]
      rw [← last]
      simp only [List.map_map,Function.comp_def]
      rfl
  | within low child high ih => exact ih idx serial state
  | next before separate after ib ia =>
    let first := run before idx serial state
    have previous := ib idx serial state
    have next := ia idx (serial+first.2.length) first.1
    simp only [run,NativeSchedule.run,List.map_append]
    rw [← previous]
    simp only [List.length_map]
    rw [← next]

private theorem pairwise_all {X Y : Type*} {events : List X} {relation : Y → X → X → Prop}
    (positionwise : ∀ y, events.Pairwise (relation y)) :
    events.Pairwise (fun a b => ∀ y, relation y a b) := by
  induction events with
  | nil => exact .nil
  | cons first rest ih =>
    exact .cons (fun b found y => (List.pairwise_cons.mp (positionwise y)).1 b found)
      (ih (fun y => (List.pairwise_cons.mp (positionwise y)).2))

theorem ordered {σ : Type*} {tree : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ tree lo hi) (idx : Index tree) (serial : Nat) (state : σ) :
    (run plan idx serial state).2.Pairwise (fun a b => ∀ site,
      (a.path.cuts site).Included (b.path.cuts site)) := by
  apply pairwise_all
  intro site
  have project := congrArg Prod.snd (run_exact plan idx serial state)
  have native := (NativeSchedule.occurrences plan site serial state).chronological
  rw [← project,List.map_map,List.pairwise_map] at native
  exact native

theorem entered_after_start {σ : Type*} {tree : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ tree lo hi) (idx : Index tree) (serial : Nat) (state : σ)
    (visit : Visit tree) (fired : visit∈(run plan idx serial state).2) :
    ∀ site, (lowerCut lo).Included (visit.path.cuts site) := by
  intro site
  have project := congrArg Prod.snd (run_exact plan idx serial state)
  have seen : visit.path.cuts site ∈ (run plan idx serial state).2.map (fun v => v.reading.cut site) :=
    List.mem_map.mpr ⟨visit,fired,rfl⟩
  have native := (NativeSchedule.occurrences plan site serial state).bounds (visit.path.cuts site)
  rw [← project,List.map_map] at native
  exact (native seen).1


section Replay

variable {tree : MarkTree.Tree ℝ}

def applyPatch (p : Patch) (before : Site tree → Cut ℝ) (site : Site tree) : Cut ℝ :=
  if p.Contains (ordinal site) then p.cut else before site

/-- Interpret patch commands as uniform range assignments, leaving every
other native cut in place. -/
def replay : List Patch → (Site tree → Cut ℝ) → (Site tree → Cut ℝ)
  | [],before => before
  | p::rest,before => replay rest (applyPatch p before)

private theorem replay_at (commands : List Patch) (before next : Site tree → Cut ℝ)
    (names : ∀ p∈commands, ∀ site, p.Contains (ordinal site) → p.cut = next site)
    (site : Site tree) (covered : ∃ p∈commands, p.Contains (ordinal site)) :
    replay commands before site = next site := by
  induction commands generalizing before with
  | nil => obtain ⟨p,found,_⟩ := covered; contradiction
  | cons p rest ih =>
    have namesRest := fun q found => names q (List.mem_cons_of_mem _ found)
    by_cases further : ∃ q∈rest, q.Contains (ordinal site)
    · exact ih (applyPatch p before) namesRest further
    · have hit : p.Contains (ordinal site) := by
        obtain ⟨q,mem,within⟩ := covered
        rcases List.mem_cons.mp mem with rfl | later
        · exact within
        · exact False.elim (further ⟨q,later,within⟩)
      have restUnchanged (current : Site tree → Cut ℝ) :
          replay rest current site = current site := by
        clear ih names namesRest covered
        induction rest generalizing current with
        | nil => rfl
        | cons q others step =>
          have off : ¬ q.Contains (ordinal site) :=
            fun h => further ⟨q,List.mem_cons_self,h⟩
          have inherited : ¬ ∃ q∈others, q.Contains (ordinal site) :=
            fun ⟨q,h,due⟩ => further ⟨q,List.mem_cons_of_mem _ h,due⟩
          have keep := step inherited (applyPatch q current)
          change replay others (applyPatch q current) site = _
          exact keep.trans (ite_eq_right off)
      change replay rest (applyPatch p before) site = next site
      rw [restUnchanged]
      exact (ite_eq_left hit).trans (names p List.mem_cons_self site hit)

/-- Every individual patch is a monotone local assignment, even when
several disjoint sibling blocks are needed to reach the next callback. -/
inductive Advances : (Site tree → Cut ℝ) → List Patch → (Site tree → Cut ℝ) → Prop
  | empty (before : Site tree → Cut ℝ) : Advances before [] before
  | next {before p tail after} :
      (∀ site, p.Contains (ordinal site) → (before site).Included p.cut) →
      Advances (applyPatch p before) tail after →
      Advances before (p::tail) after

private theorem replay_advances (commands : List Patch) (before next : Site tree → Cut ℝ)
    (names : ∀ p∈commands, ∀ site, p.Contains (ordinal site) → p.cut = next site)
    (ordered : ∀ site, (before site).Included (next site)) :
    Advances before commands (replay commands before) := by
  induction commands generalizing before with
  | nil => exact .empty _
  | cons p tail ih =>
    apply Advances.next
    · intro site hit
      rw [names p List.mem_cons_self site hit]
      exact ordered site
    · apply ih (applyPatch p before) (fun q found => names q (List.mem_cons_of_mem _ found))
      intro site
      by_cases hit : p.Contains (ordinal site)
      · unfold applyPatch
        rw [ite_eq_left hit,names p List.mem_cons_self site hit]
        exact Cut.inc_refl _
      · unfold applyPatch
        rw [ite_eq_right hit]
        exact ordered site

theorem Path.replay_exact (path : Path tree) (before : Site tree → Cut ℝ) :
    replay path.patches before = path.cuts := by
  funext site
  apply replay_at path.patches before path.cuts
  · intro p mem atSite inside
    exact path.literal 0 p mem atSite (by simpa only [Nat.zero_add] using inside)
  · exact (path.tiled 0).covers _ ⟨Nat.zero_le _,by simpa only [Nat.zero_add] using ordinal_lt site⟩

theorem Path.patch_advances (path : Path tree) (before : Site tree → Cut ℝ)
    (ordered : ∀ site, (before site).Included (path.cuts site)) :
    Advances before path.patches path.cuts := by
  have literal (p : Patch) (mem : p∈path.patches) (site : Site tree) (inside : p.Contains (ordinal site)) :=
    path.literal 0 p mem site (by simpa only [Nat.zero_add] using inside)
  exact path.replay_exact before ▸ replay_advances path.patches before path.cuts literal ordered

private theorem pairwise_imp {X : Type*} {events : List X} {f g : X → X → Prop}
    (known : events.Pairwise f) (map : ∀ a b, f a b → g a b) : events.Pairwise g :=
  known.imp (fun h => map _ _ h)

/-- All consecutive actual readings, as well as later readings across
skipped plan branches, are connected by the compiled patch program. -/
theorem run_advances {σ : Type*} {tree : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ tree lo hi) (idx : Index tree) (serial : Nat) (state : σ) :
    (run plan idx serial state).2.Pairwise (fun a b =>
      Advances a.path.cuts b.path.patches b.path.cuts) :=
  pairwise_imp (ordered plan idx serial state) (fun a b steps => b.path.patch_advances a.path.cuts steps)

theorem first_advances {σ : Type*} {tree : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ tree lo hi) (idx : Index tree) (serial : Nat) (state : σ)
    (visit : Visit tree) (fired : visit∈(run plan idx serial state).2) :
    Advances (fun _ => lowerCut lo) visit.path.patches visit.path.cuts :=
  visit.path.patch_advances _ (entered_after_start plan idx serial state visit fired)

end Replay

section NativeRoles

open IndexedPassiveRetirement (Addressing)
open NativePendingPriority (Scope compileTags)
open NativePhysicalCalendar (cutsFor)

variable {tree : MarkTree.Tree ℝ} {n : Nat} {A T : Type*}

/-- The pending tournament can apply the command through two direct
offset reads for the job's static tag coordinates. -/
theorem scope_of_patch (addr : Addressing T n)
    (loc : NativePhysicalCalendar.Addressing A T tree)
    (tickets : List T) (present : ∀ x, loc.ports.ticketRoot x = loc.ports.root → x∈tickets)
    (before : Site tree → Cut ℝ) (p : Patch) (nonempty : p.lower<p.upper) (inside : p.upper≤leaves tree)
    (advance : ∀ site, p.Contains (ordinal site) → (before site).Included p.cut) :
    let tag := fun x => position (loc.address (loc.ports.ticket x))
    let table := compileTags addr tag tickets
    let interval := table.window ⟨p.lower,by omega⟩ ⟨p.upper,by omega⟩
    Scope loc.ports table.order (cutsFor loc before) (cutsFor loc (applyPatch p before))
      p.cut interval.1 interval.2 := by
  apply NativePendingPriority.compileScope _ _ _ _ _ _ _ _ _ present
  · intro x _ low high
    change applyPatch p before (loc.address (loc.ports.ticket x)) = p.cut
    exact ite_eq_left ⟨low,high⟩
  · intro x _ away
    change before (loc.address (loc.ports.ticket x)) = applyPatch p before (loc.address (loc.ports.ticket x))
    exact (ite_eq_right away).symm
  · intro a
    let s := loc.address a
    change (before s).Included (applyPatch p before s)
    by_cases hit : p.Contains (ordinal s)
    · simpa only [applyPatch,ite_eq_left hit] using advance s hit
    · simpa only [applyPatch,ite_eq_right hit] using Cut.inc_refl (before s)

end NativeRoles

end UndirectedSSSP.NativeCutPatches
