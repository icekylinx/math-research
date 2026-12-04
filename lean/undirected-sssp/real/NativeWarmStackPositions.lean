import NativeSavedBoundary

/-! The true frame of an on-stack hanging group encloses the actual projected
observation in tagged order. Equality with the right-group position holds
exactly in its matching child, including at clipped upper endpoints. -/

noncomputable section
namespace UndirectedSSSP.NativeWarmStackPositions

open NativeCuts (Cut Slice)
open NativeSchedule (Plan lowerCut)
open NativeCutPatches (Path Visit Index)
open NativeWarmPaths (Spine)
open NativeWarmProjection (Position Region Ordered Windowed project projected)
open MarkTree (Site)
open NativeGroupCuts (Group hanging)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Frame where
  cell : Slice ℝ
  left : Bool
  matched : Bool

def Frame.cut (f : Frame) := f.cell.admission (f.left || f.matched)

/-- Retrieve the actual branching occurrence named by the ticket's hanging
child. A shallower observer may exit before reaching that branch. -/
def focus : {g : MarkTree.Tree ℝ} → Spine g → Site g → Path g → Option Frame
  | _,.leaf _,.vertex _,.leaf .. => none
  | _,.left p,.left x,.left _ _ _ visited | _,.right p,.right x,.right _ _ _ visited => focus p x visited
  | _,.left _,.left _,.right .. | _,.right _,.right _,.left .. => none
  | _,.left _,.right _,.left cell .. => some ⟨cell,false,false⟩
  | _,.left _,.right _,.right cell .. => some ⟨cell,false,true⟩
  | _,.right _,.left _,.left cell .. => some ⟨cell,true,true⟩
  | _,.right _,.left _,.right cell .. => some ⟨cell,true,false⟩

theorem dispatch (p : Spine g) (x : Site g) (path : Path g) {a : Group g} {f : Frame}
    (known : hanging p x=some a) (seen : focus p x path=some f) :
    a.dispatch path=f.cut ∧ NativeWarmHook.side a=f.left ∧ NativeWarmHook.pitch a=f.cell.width := by
  induction p with
  | leaf => cases x; contradiction
  | left p ih =>
    cases x with
    | left x =>
      obtain ⟨grp,root,rfl⟩ := Option.map_eq_some_iff.mp known
      cases path with
      | left _ _ _ q => exact ih x q root seen
      | right => contradiction
    | right _ =>
      obtain rfl := Option.some.inj known
      cases path <;> obtain rfl := Option.some.inj seen <;> exact ⟨rfl,rfl,rfl⟩
  | right p ih =>
    cases x with
    | right x =>
      obtain ⟨grp,root,rfl⟩ := Option.map_eq_some_iff.mp known
      cases path with
      | right _ _ _ q => exact ih x q root seen
      | left => contradiction
    | left _ =>
      obtain rfl := Option.some.inj known
      cases path <;> obtain rfl := Option.some.inj seen <;> exact ⟨rfl,rfl,rfl⟩

private def Active : {g : MarkTree.Tree ℝ} → Path g → ℝ → Prop
  | _,.leaf ..,_ => True
  | _,.left cell _ _ q,z | _,.right cell _ _ q,z =>
    (∀ p, Windowed cell.lower cell.rightCut (project p q z)) ∧ Active q z

private theorem active {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ g lo hi) (idx : Index g) (serial : Nat) (s : σ) :
    ∀ v∈(NativeCutPatches.run plan idx serial s).2, Active v.path v.event.key := by
  induction plan generalizing serial s with
  | skip => simp [NativeCutPatches.run]
  | choose _ _ ih => exact ih s idx serial s
  | leaf =>
    intro v _
    obtain ⟨_,path⟩ := v
    cases path
    trivial
  | @cell l r cell left right il ir =>
    cases idx with
    | node lw rw li ri =>
      let early := NativeCutPatches.run left li serial s
      let start := serial+early.2.length
      let late := NativeCutPatches.run right ri start early.1
      intro v mem
      change v∈early.2.map (Visit.left cell lw rw) ++ late.2.map (Visit.right cell lw rw) at mem
      rcases List.mem_append.mp mem with before | after
      · obtain ⟨a,hit,rfl⟩ := List.mem_map.mp before
        exact ⟨fun p => NativeWarmProjection.windowed_actual left li p serial s a hit,il li serial s a hit⟩
      · obtain ⟨a,hit,rfl⟩ := List.mem_map.mp after
        exact ⟨fun p => NativeWarmProjection.windowed_actual right ri p start early.1 a hit,ir ri start early.1 a hit⟩
  | within _ _ _ ih => exact ih idx serial s
  | next first _ second il ir =>
    let before := NativeCutPatches.run first idx serial s
    intro v hit
    rcases List.mem_append.mp hit with earlier|later
    · exact il idx serial s v earlier
    · exact ir idx (serial+before.2.length) before.1 v later

def lower (cell : Slice ℝ) (d : Nat) : Position := ⟨lowerCut cell.lower,.left d⟩
def upper (cell : Slice ℝ) (d : Nat) : Position := ⟨cell.rightCut,.right d⟩

structure Encloses (f : Frame) (obs : Position) (d : Nat) : Prop where
  inside : Windowed f.cell.lower f.cell.rightCut obs
  early : Ordered (lower f.cell d) obs
  late : Ordered obs (upper f.cell d)
  matching : f.left=false → (obs=upper f.cell d ↔ f.matched=true)

private theorem deeper_inj : Function.Injective Position.deeper := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  obtain rfl : a=b := congrArg Position.cut h
  have eq := congrArg Position.region h
  cases x <;> cases y <;> simp_all [Region.deeper,Position.deeper]

private theorem Encloses.deeper {f : Frame} {obs : Position} {d : Nat} (h : Encloses f obs d) :
    Encloses f obs.deeper (d+1) := by
  refine ⟨h.inside.deeper,h.early.deeper,h.late.deeper,?_⟩
  intro right
  rw [←h.matching right]
  exact ⟨fun eq => deeper_inj eq,congrArg Position.deeper⟩

private theorem rr (p : Position) : Ordered p p := by
  exact (NativeWarmKeys.exact_le p p).mp le_rfl

private theorem edge (cell : Slice ℝ) (inhabited : cell.rightCut.Admits cell.lower) :
    Ordered (lower cell 1) (upper cell 1) := by
  refine ⟨NativeSchedule.openBelow inhabited,fun eq => ?_⟩
  change lowerCut cell.lower=cell.rightCut at eq
  rw [←eq] at inhabited
  exact (inhabited le_rfl).elim

private theorem positive_right (p : Spine g) (x : Site g) :
    NativeWarmProjection.region p x ≠ .right 0 := by
  cases p <;> cases x <;> simp only [NativeWarmProjection.region]
  all_goals first | decide | (cases NativeWarmProjection.region _ _ <;> simp [Region.deeper])

private theorem inner (p : Spine g) (x : Site g) (path : Path g) (k : ℝ) (actual : Active path k) {f : Frame}
    (seen : focus p x path=some f) : Encloses f (project p path k) (p.position x) := by
  induction p with
  | leaf => cases x; cases path; contradiction
  | left p ih =>
    cases x with
    | left x =>
      cases path with
      | left _ _ _ q => exact (ih x q actual.2 seen).deeper
      | right => contradiction
    | right x =>
      cases path with
      | left cell lw rw q =>
        obtain rfl := Option.some.inj seen
        have child := actual.1 p
        refine ⟨child.deeper,child.between.1,child.between.2,?_⟩
        intro _
        have miss : (project p q k).deeper ≠ upper cell 1 := by
          intro eq
          have tags := congrArg Position.region eq
          change (project p q k).region.deeper=.right 1 at tags
          rw [NativeWarmProjection.project_region] at tags
          cases h : NativeWarmProjection.region p q.site with
          | left _ | central => simp [h,Region.deeper] at tags
          | right d =>
            simp [h,Region.deeper] at tags
            exact positive_right p q.site (tags ▸ h)
        exact ⟨fun same => (miss same).elim,by simp⟩
      | right cell lw rw q =>
        obtain rfl := Option.some.inj seen
        have nonempty := (actual.1 (NativeWarmPaths.spine (NativeCutPatches.index _))).nonempty
        exact ⟨Windowed.right nonempty,edge cell nonempty,rr _,fun _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩
  | right p ih =>
    cases x with
    | right x =>
      cases path with
      | right _ _ _ q => exact (ih x q actual.2 seen).deeper
      | left => contradiction
    | left x =>
      cases path with
      | left cell lw rw q =>
        obtain rfl := Option.some.inj seen
        have nonempty := (actual.1 (NativeWarmPaths.spine (NativeCutPatches.index _))).nonempty
        exact ⟨Windowed.left nonempty,rr _,edge cell nonempty,by simp⟩
      | right cell lw rw q =>
        obtain rfl := Option.some.inj seen
        have child := actual.1 p
        exact ⟨child.deeper,child.between.1,child.between.2,by simp⟩

/-- Any real group frame enclosing the current callback orders both projected
faces, fixes all equality cases, and retains the mixed open/closed window. -/
theorem observed {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ g lo hi) (idx : Index g) (p : Spine g)
    (serial : Nat) (business : σ) {v : Visit g} (fired : v∈(NativeCutPatches.run plan idx serial business).2)
    (x : Site g) {f : Frame} (seen : focus p x v.path=some f) :
    Encloses f (projected p v) (p.position x) :=
  inner p x v.path v.event.key (active plan idx serial business v fired) seen

end UndirectedSSSP.NativeWarmStackPositions
