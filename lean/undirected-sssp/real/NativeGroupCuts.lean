import NativeWarmResidency

/-! Dispatch cuts for a fixed hanging child in the actual native execution.
A matching child admits its whole current parent slice. An earlier child admits
the right face and a later child uses the open left face. These coarser cuts remain
monotone even when repeated observations in the matching child have different
finer LCAs. -/

noncomputable section
namespace UndirectedSSSP.NativeGroupCuts

open NativeCuts (Cut)
open NativeSchedule (Plan lowerCut)
open NativeCutPatches (Index Path Visit)
open MarkTree (Site)
open NativeWarmPaths (Spine)
open NativeWarmCorrection (Record)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

inductive Group : MarkTree.Tree ℝ → Type where
  | first {l r w} : Group (.join l w r)
  | last {l r w} : Group (.join l w r)
  | left {l r w} (child : Group l) : Group (.join l w r)
  | right {l r w} (child : Group r) : Group (.join l w r)

def Group.dispatch : {g : MarkTree.Tree ℝ} → Group g → Path g → Cut ℝ
  | _,.first,.left cell .. | _,.first,.right cell .. => cell.rightCut
  | _,.last,.left cell .. => lowerCut cell.lower
  | _,.last,.right cell .. => cell.rightCut
  | _,.left child,.left _ _ _ path => child.dispatch path
  | _,.left _,.right cell .. => cell.rightCut
  | _,.right _,.left cell .. => lowerCut cell.lower
  | _,.right child,.right _ _ _ path => child.dispatch path

def hanging : {g : MarkTree.Tree ℝ} → Spine g → Site g → Option (Group g)
  | _,.leaf _,.vertex _ => none
  | _,.left p,.left x => (hanging p x).map .left
  | _,.left _,.right _ => some .last
  | _,.right _,.left _ => some .first
  | _,.right p,.right x => (hanging p x).map .right

private structure Trace (lo hi : Cut ℝ) (xs : List (Cut ℝ)) : Prop where
  order : xs.Pairwise Cut.Included
  inside : ∀ c ∈ xs, lo.Included c ∧ c.Included hi

private theorem constant (xs : List α) (lo hi c : Cut ℝ) (a : lo.Included c) (b : c.Included hi) :
    Trace lo hi (xs.map fun _ => c) :=
  ⟨List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => Cut.inc_refl c),by
    intro d member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    exact ⟨a,b⟩⟩

private theorem Trace.append {lo hi xs ys} (a : Trace lo hi xs) (b : Trace lo hi ys)
    (cross : ∀ u ∈ xs, ∀ v ∈ ys, u.Included v) : Trace lo hi (xs++ys) :=
  ⟨List.pairwise_append.mpr ⟨a.order,b.order,cross⟩,fun c seen =>
    (List.mem_append.mp seen).elim (a.inside c) (b.inside c)⟩

private theorem Trace.enclose {lo hi a b xs} (trace : Trace a b xs)
    (lower : lo.Included a) (upper : b.Included hi) : Trace lo hi xs :=
  ⟨trace.order,fun c seen => ⟨lower.inc_trans (trace.inside c seen).1,(trace.inside c seen).2.inc_trans upper⟩⟩

private theorem trace {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ g lo hi) (idx : Index g) (group : Group g) (serial : Nat) (state : σ) :
    Trace (lowerCut lo) hi ((NativeCutPatches.run plan idx serial state).2.map fun v => group.dispatch v.path) := by
  induction plan generalizing serial state with
  | skip => exact ⟨.nil,by simp [NativeCutPatches.run]⟩
  | choose _ _ ih => exact ih state idx group serial state
  | leaf => cases group
  | @cell l r cell left right il ir =>
    cases idx with
    | node lw rw li ri =>
      let early := NativeCutPatches.run left li serial state
      let late := NativeCutPatches.run right ri (serial+early.2.length) early.1
      let low := lowerCut cell.lower
      let high := cell.rightCut
      have inside : low.Included high := left.bounds
      have earlyLow := constant early.2 low high low (Cut.inc_refl _) inside
      have earlyHigh := constant early.2 low high high inside (Cut.inc_refl _)
      have lateHigh := constant late.2 low high high inside (Cut.inc_refl _)
      cases group with
      | first =>
        exact (by simpa only [NativeCutPatches.run,early,late,List.map_append,List.map_map,Function.comp_def,
          Visit.left,Visit.right,Group.dispatch,high] using earlyHigh.append lateHigh (by simp [Cut.inc_refl]))
      | last =>
        exact (by simpa only [NativeCutPatches.run,early,late,List.map_append,List.map_map,Function.comp_def,
          Visit.left,Visit.right,Group.dispatch,low,high] using earlyLow.append lateHigh (by simpa using fun _ _ => inside))
      | left child =>
        have localTrace := il li child serial state
        have joined := localTrace.append lateHigh (by
          intro u hu v hv
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
          exact (localTrace.inside u hu).2)
        simpa only [NativeCutPatches.run,early,late,List.map_append,List.map_map,Function.comp_def,
          Visit.left,Visit.right,Group.dispatch,low,high] using joined
      | right child =>
        have localTrace := ir ri child (serial+early.2.length) early.1
        have joined := earlyLow.append localTrace (by
          intro u hu v hv
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
          exact (localTrace.inside v hv).1)
        simpa only [NativeCutPatches.run,early,late,List.map_append,List.map_map,Function.comp_def,
          Visit.left,Visit.right,Group.dispatch,low,high] using joined
  | within lower _ upper ih => exact (ih idx group serial state).enclose lower upper
  | next left separate right il ir =>
    let early := NativeCutPatches.run left idx serial state
    have a := il idx group serial state
    have b := ir idx group (serial+early.2.length) early.1
    have combined := (a.enclose (Cut.inc_refl _) (separate.inc_trans right.bounds)).append
      (b.enclose (left.bounds.inc_trans separate) (Cut.inc_refl _)) (fun u hu v hv =>
        (a.inside u hu).2.inc_trans (separate.inc_trans (b.inside v hv).1))
    simpa only [NativeCutPatches.run,List.map_append,early] using combined

/-- Every two observations in the native run have increasing true dispatch cuts
for this fixed group. The group may match either observer's static child. -/
theorem ordered {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ g lo hi)
    (idx : Index g) (group : Group g) (serial : Nat) (state : σ) :
    (NativeCutPatches.run plan idx serial state).2.Pairwise
      (fun x y => (group.dispatch x.path).Included (group.dispatch y.path)) :=
  List.pairwise_map.mp (trace plan idx group serial state).order

/-- Entering a saved group's cut makes the reduced value feasible at every later
actual callback, without a monotonicity assumption on the correction history. -/
theorem admitted_later {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ g lo hi)
    (idx : Index g) (group : Group g) (serial : Nat) (state : σ) {a b : Visit g}
    (issued : [a,b].Sublist (NativeCutPatches.run plan idx serial state).2)
    (e : NativeWarmResidency.Entry) (sound : e.Sound) (saved : e.status = .admitted (group.dispatch a.path)) :
    (group.dispatch b.path).Admits e.minimum := by
  have later := List.pairwise_cons.mp ((ordered plan idx group serial state).sublist issued)
  exact NativeWarmResidency.admitted_later e sound saved (later.1 b List.mem_cons_self)

/-- Below the current path exit, the defined group dispatch genuinely is the
common true LCA cut. The matching-child rule applies only at its own branching
node; no physical descendants need be inspected for a deeper group. -/
theorem deeper_dispatch {g : MarkTree.Tree ℝ} (p : Spine g) (path : Path g) (x : Site g)
    (group : Group g) (site : hanging p x = some group) (deeper : p.position path.site < p.position x) :
    group.dispatch path = path.cuts x := by
  induction p with
  | leaf => cases x; contradiction
  | left p ih =>
    cases x with
    | right x =>
      cases path <;> simp [Path.site,Spine.position] at deeper
    | left x =>
      obtain ⟨child,registered,same⟩ := Option.map_eq_some_iff.mp site
      subst group
      cases path with
      | left cell lw rw path => exact ih path x child registered (Nat.lt_of_succ_lt_succ deeper)
      | right => rfl
  | right p ih =>
    cases x with
    | left x =>
      cases path <;> simp [Path.site,Spine.position] at deeper
    | right x =>
      obtain ⟨child,registered,same⟩ := Option.map_eq_some_iff.mp site
      subst group
      cases path with
      | right cell lw rw path => exact ih path x child registered (Nat.lt_of_succ_lt_succ deeper)
      | left => rfl

private theorem depth_positive (p : Spine g) (x : Site g) : 0 < p.position x := by
  cases p <;> cases x <;> simp [Spine.position]

/-- For an equal or shallower hanging group the runtime's actual stack contains
precisely an applicable record with this dispatch, including matching children. -/
theorem stack_dispatch {g : MarkTree.Tree ℝ} (p : Spine g) (path : Path g) (x : Site g)
    (group : Group g) (site : hanging p x = some group) (on : p.position x ≤ p.position path.site) :
    ∃ r ∈ NativeWarmCorrection.stack p path, r.dispatch = group.dispatch path := by
  induction p with
  | leaf => cases x; contradiction
  | left p ih =>
    cases x with
    | right _ =>
      have same : Group.last = group := Option.some.inj site
      subst group
      cases path <;> exact ⟨_,List.mem_cons_self,rfl⟩
    | left x =>
      obtain ⟨child,registered,same⟩ := Option.map_eq_some_iff.mp site
      subst group
      cases path with
      | left cell lw rw path =>
        obtain ⟨rec,seen,correct⟩ := ih path x child registered (Nat.le_of_succ_le_succ on)
        exact ⟨rec,List.mem_cons_of_mem _ seen,correct⟩
      | right =>
        have pos := depth_positive p x
        simp [Spine.position,Path.site] at on
        omega
  | right p ih =>
    cases x with
    | left _ =>
      have same : Group.first = group := Option.some.inj site
      subst group
      cases path <;> exact ⟨_,List.mem_cons_self,rfl⟩
    | right x =>
      obtain ⟨child,registered,same⟩ := Option.map_eq_some_iff.mp site
      subst group
      cases path with
      | right cell lw rw path =>
        obtain ⟨rec,seen,correct⟩ := ih path x child registered (Nat.le_of_succ_le_succ on)
        exact ⟨rec,List.mem_cons_of_mem _ seen,correct⟩
      | left =>
        have pos := depth_positive p x
        simp [Spine.position,Path.site] at on
        omega

end UndirectedSSSP.NativeGroupCuts
