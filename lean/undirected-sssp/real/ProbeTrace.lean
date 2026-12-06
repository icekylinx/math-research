import WindowExhaustion

/-! Log every actual native leaf probe, including a cold, empty, or already
exhausted leaf. Their cuts place the pricing floor of each sender above
every earlier target-probe boundary. -/
noncomputable section
namespace UndirectedSSSP.ProbeTrace
open ProxyCalendar (Fire)
open MarkTree (Site)
open NativeCuts (Cut Clock)
open NativeSchedule (Plan Reading lowerCut)
local instance : Clock ℝ := ProxyCalendar.realClock

structure Trial (g : MarkTree.Tree ℝ) where
  address : Site g
  lower : ℝ
  upper : Cut ℝ
  cuts : Site g → Cut ℝ
  fired : Option Fire

def Trial.actual {g : MarkTree.Tree ℝ} (t : Trial g) : Option (Reading g) :=
  t.fired.map (fun f => ⟨f,t.address,t.cuts⟩)

def left {l r : MarkTree.Tree ℝ} (j : NativeCuts.Slice ℝ) (t : Trial l) :
    Trial (.join l j.width r) :=
  ⟨.left t.address,t.lower,t.upper,fun i => match i with | .left a => t.cuts a | .right _ => lowerCut j.lower,t.fired⟩

def right {l r : MarkTree.Tree ℝ} (j : NativeCuts.Slice ℝ) (t : Trial r) :
    Trial (.join l j.width r) :=
  ⟨.right t.address,t.lower,t.upper,fun i => match i with | .left _ => j.rightCut | .right a => t.cuts a,t.fired⟩

/-- Read-only instrumentation of the exact state-dependent native program.
Its next child sees the same committed state and actual serial as in run. -/
def trials {σ : Type*} : {g : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} → Plan σ g lo hi → Nat → σ → List (Trial g)
  | _, _, _, .skip _, _, _ => []
  | _, _, _, .choose _ k, n, s => trials (k s) n s
  | _, lo, hi, .leaf m bounds act, n, s =>
    [⟨.vertex m,lo,hi,fun _ => hi,((NativeSchedule.run (.leaf m bounds act) n s).2.head?).map Reading.event⟩]
  | _, _, _, .cell j a b, n, s =>
    let prev := NativeSchedule.run a n s
    (trials a n s).map (left j) ++ (trials b (n+prev.2.length) prev.1).map (right j)
  | _, _, _, .within _ a _, n, s => trials a n s
  | _, _, _, .next a _ b, n, s =>
    let prev := NativeSchedule.run a n s
    trials a n s ++ trials b (n+prev.2.length) prev.1

theorem left_actual {l r : MarkTree.Tree ℝ} (j : NativeCuts.Slice ℝ) (t : Trial l) :
    (left (r:=r) j t).actual = t.actual.map (NativeSchedule.fromLeft j) := by
  cases h : t.fired <;> simp [left,Trial.actual,h,NativeSchedule.fromLeft]
  funext i; cases i <;> rfl

theorem right_actual {l r : MarkTree.Tree ℝ} (j : NativeCuts.Slice ℝ) (t : Trial r) :
    (right (l:=l) j t).actual = t.actual.map (NativeSchedule.fromRight j) := by
  cases h : t.fired <;> simp [right,Trial.actual,h,NativeSchedule.fromRight]
  funext i; cases i <;> rfl

/-- Deleting unsuccessful probes recovers the original output events,
with their actual computed cuts, addresses, and numbers. -/
theorem real_events {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (n : Nat) (s : σ) :
    (trials p n s).filterMap Trial.actual = (NativeSchedule.run p n s).2 := by
  classical
  induction p generalizing n s with
  | skip _ => rfl
  | choose _ _ ih => exact ih s n s
  | @leaf m lo hi bounds work =>
    cases found : work.pending s with
    | none => simp [trials,NativeSchedule.run,found,Trial.actual]
    | some f =>
      by_cases accepted : NativeSchedule.Contains lo hi f.key <;>
        simp [trials,NativeSchedule.run,found,accepted,Trial.actual]
  | cell j a b ia ib =>
    let prev := NativeSchedule.run a n s
    have h1 := ia n s
    have h2 := ib (n+prev.2.length) prev.1
    simp only [trials,NativeSchedule.run,List.filterMap_append,List.filterMap_map,Function.comp_def,
      left_actual,right_actual]
    rw [← List.map_filterMap,←List.map_filterMap,h1,h2]
  | within _ _ _ ih => exact ih n s
  | next a _ b ia ib =>
    simp only [trials,NativeSchedule.run,List.filterMap_append,ia,ib]

theorem occurrences {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (target : Site g) (n : Nat) (s : σ) :
    NativeCuts.Occurrences (lowerCut lo) hi ((trials p n s).map fun t => t.cuts target) := by
  induction p generalizing n s with
  | skip well => exact .silent well
  | choose _ _ ih => exact ih s target n s
  | @leaf m lo hi well act => exact .nested well (.observed hi) (Cut.inc_refl _)
  | cell j a b ia ib =>
    let prev := NativeSchedule.run a n s
    cases target with
    | left i =>
      have early := ia i n s
      have late := NativeSchedule.repeats (trials b (n+prev.2.length) prev.1) j.rightCut
      simpa [trials,prev,Function.comp_def,left,right] using
        NativeCuts.Occurrences.sequence early (Cut.inc_refl _) late
    | right i =>
      have early := NativeSchedule.repeats (trials a n s) (lowerCut j.lower)
      have late := ib i (n+prev.2.length) prev.1
      simpa [trials,prev,Function.comp_def,left,right,lowerCut] using
        NativeCuts.Occurrences.sequence early (Cut.inc_refl _) late
  | within l _ r ih => exact .nested l (ih target n s) r
  | next a sep b ia ib =>
    have early := ia target n s
    have late := ib target (n+(NativeSchedule.run a n s).2.length) (NativeSchedule.run a n s).1
    simpa [trials] using NativeCuts.Occurrences.sequence early sep late

theorem own_cut {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (n : Nat) (s : σ) :
    ∀ t ∈ trials p n s, t.cuts t.address=t.upper := by
  induction p generalizing n s with
  | skip _ => simp [trials]
  | choose _ _ ih => exact ih s n s
  | leaf m _ act => simp [trials]
  | cell j a b ia ib =>
    intro t ht
    rcases List.mem_append.mp ht with early | late
    · obtain ⟨old,recorded,rfl⟩ := List.mem_map.mp early
      exact ia n s old recorded
    · obtain ⟨old,recorded,rfl⟩ := List.mem_map.mp late
      exact ib _ _ old recorded
  | within _ _ _ ih => exact ih n s
  | next a _ b ia ib =>
    intro t ht
    rcases List.mem_append.mp ht with early | late
    · exact ia n s t early
    · exact ib _ _ t late

def floorAfter {g : MarkTree.Tree ℝ} (lo : ℝ) (i : Site g) : List (Trial g) → ℝ
  | [] => lo
  | t::rest => by
    classical
    exact if t.address=i then max t.upper.endpoint (floorAfter lo i rest) else floorAfter lo i rest

theorem floor_bound {g : MarkTree.Tree ℝ} (prior : List (Trial g)) (lo bound : ℝ) (i : Site g)
    (opening : lo ≤ bound) (cuts : ∀ r ∈ prior, r.address=i → r.upper.endpoint ≤ bound) :
    floorAfter lo i prior ≤ bound := by
  classical
  induction prior with
  | nil => exact opening
  | cons t tail ih =>
    have later := ih (fun r hr => cuts r (List.mem_cons_of_mem _ hr))
    by_cases same : t.address=i
    · simpa [floorAfter,same] using And.intro (cuts t (List.mem_cons_self ..) same) later
    · simpa [floorAfter,same] using later

/-- Include every unsuccessful native probe in the cut-order proof.
Therefore an older checked target's high endpoint bounds every succeeding
actual sender's required floor from below, including exact boundary ties. -/
theorem native_floor {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (n : Nat) (s : σ) (target : Site g) (past : List (Trial g))
    (now : Trial g) (future : List (Trial g)) (chron : trials p n s = past++now::future) :
    floorAfter lo target past ≤ (now.cuts target).endpoint := by
  have trace := occurrences p target n s
  have present : now ∈ trials p n s := by rw [chron]; simp
  have aperture := (trace.bounds _ (List.mem_map.mpr ⟨now,present,rfl⟩)).1
  have order : (trials p n s).Pairwise (fun a b => (a.cuts target).Included (b.cuts target)) :=
    List.pairwise_map.mp trace.chronological
  rw [chron] at order
  apply floor_bound past lo _ target (ProxyCalendar.endpoint_mono aperture)
  intro r hr same
  have before := (List.pairwise_append.mp order).2.2 r hr now (List.mem_cons_self ..)
  have seen : r ∈ trials p n s := by rw [chron]; exact List.mem_append_left _ hr
  have own := own_cut p n s r seen
  rw [same] at own
  rw [← own]
  exact ProxyCalendar.endpoint_mono before

theorem floor_bounds {g : MarkTree.Tree ℝ} (past : List (Trial g)) (lo : ℝ) (target : Site g) :
    lo ≤ floorAfter lo target past ∧
    ∀ t ∈ past, t.address=target → t.upper.endpoint ≤ floorAfter lo target past := by
  classical
  induction past with
  | nil => exact ⟨le_refl _,fun _ h => by simp at h⟩
  | cons t rest ih =>
    by_cases same : t.address=target
    · rw [floorAfter,if_pos same]
      refine ⟨ih.1.trans (le_max_right ..),?_⟩
      intro r hr eq
      rcases List.mem_cons.mp hr with rfl | later
      · exact le_max_left ..
      · exact (ih.2 _ later eq).trans (le_max_right ..)
    · rw [floorAfter,if_neg same]
      refine ⟨ih.1,?_⟩
      intro r hr eq
      rcases List.mem_cons.mp hr with rfl | later
      · exact False.elim (same eq)
      · exact ih.2 _ later eq

open WindowExhaustion (Probe Machine Offer)

theorem delivery_same {A B : Type*} [DecidableEq A] (rows : List (Offer A)) (st : Machine A B) :
    (rows.foldl WindowExhaustion.update st).reached=st.reached := by
  induction rows generalizing st with
  | nil => rfl
  | cons o tail ih => exact ih (WindowExhaustion.update st o)

theorem visit_floor {A B : Type*} [DecidableEq A] (work : A → ℝ → B → B × List (Offer A))
    (p : Probe A) (m : Machine A B) (a : A) (limit : ℝ) (base : m.reached a ≤ limit)
    (own : p.address=a → p.hi ≤ limit) : (WindowExhaustion.probe work p m).reached a ≤ limit := by
  classical
  unfold WindowExhaustion.probe
  split
  · exact base
  · split
    · rw [delivery_same]
      exact base
    · change (if a=p.address then max (m.reached a) p.hi else m.reached a) ≤ limit
      by_cases eq : a=p.address
      · simpa [eq] using (max_le base (own eq.symm))
      · simpa [eq] using base

def Trial.probe {g : MarkTree.Tree ℝ} (t : Trial g) : Probe (Site g) :=
  ⟨t.address,t.lower,t.upper.endpoint,t.upper.closed⟩

def replay {B : Type*} {g : MarkTree.Tree ℝ} (work : Site g → ℝ → B → B × List (Offer (Site g))) :
    List (Trial g) → Machine (Site g) B → Machine (Site g) B
  | [], st => st
  | t::later, st => by
    classical
    exact replay work later (WindowExhaustion.probe work t.probe st)

theorem replay_bound {B : Type*} {g : MarkTree.Tree ℝ} (work : Site g → ℝ → B → B × List (Offer (Site g)))
    (past : List (Trial g)) (m : Machine (Site g) B) (a : Site g) (limit : ℝ) (beginAt : m.reached a ≤ limit)
    (each : ∀ t ∈ past, t.address=a → t.upper.endpoint ≤ limit) :
    (replay work past m).reached a ≤ limit := by
  classical
  induction past generalizing m with
  | nil => exact beginAt
  | cons t rest ih =>
    apply ih
    · exact visit_floor work t.probe m a limit beginAt (each t (List.mem_cons_self ..))
    · exact fun t h => each t (List.mem_cons_of_mem _ h)

/-- The explicit frontier retained by the cap-exhaustion proof is below
the actual sender's computed native frontier, even across failed probes.
Hence the additional max in its reference handle is numerically redundant
on every real row from the original native program. -/
theorem same_decrease {σ B : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (n : Nat) (s : σ) (target : Site g) (past : List (Trial g))
    (now : Trial g) (future : List (Trial g)) (order : trials p n s = past++now::future)
    (work : Site g → ℝ → B → B × List (Offer (Site g))) (start : Machine (Site g) B)
    (initial : start.reached target ≤ lo) (candidate : ℝ) :
    let m := replay work past start
    let raw : Offer (Site g) := ⟨target,candidate,(now.cuts target).endpoint⟩
    @WindowExhaustion.update (Site g) B (Classical.decEq _) m raw |>.key target =
      min (m.key target) (max (now.cuts target).endpoint candidate) := by
  classical
  have bounds := floor_bounds past lo target
  have memory := replay_bound work past start target (floorAfter lo target past) (initial.trans bounds.1) bounds.2
  exact WindowExhaustion.match_native _ _ (memory.trans (native_floor p n s target past now future order))

end UndirectedSSSP.ProbeTrace
