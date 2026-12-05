import NativeSoftBodyFusedIntake

/-! Number the hanging children of a compressed heavy path in top-down
order. Prepared ticket handles directly select their physical donor.
A terminal address that follows the heavy continuation has its own
suffix and is returned for direct service. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedRoster
open NativeSoftBodyFusedDonor (State Good Synced potential)
open NativeSoftBodyFusedHook (Target)
open NativeWarmPaths (Spine)
open NativeGroupCuts (Group hanging)
open MarkTree (Site)
open NativeSoftBodyFusedIntake (GroupRow)

def first : (g : MarkTree.Tree ℝ) → Site g
  | .vertex b => .vertex b
  | .join l _ _ => .left (first l)

private def pushLeft {p : Spine l} (t : Target p) : Target (.left (r:=r) (w:=w) p) :=
  ⟨.left t.site,.left t.group,by simp [hanging,t.assigned]⟩

private def pushRight {p : Spine r} (t : Target p) : Target (.right (l:=l) (w:=w) p) :=
  ⟨.right t.site,.right t.group,by simp [hanging,t.assigned]⟩

def target : {g : MarkTree.Tree ℝ} → (p : Spine g) → Fin p.width → Target p
  | _,.leaf _,i => Fin.elim0 i
  | .join _ _ r,.left p,i => Fin.cases ⟨.right (first r),.last,rfl⟩ (fun j => pushLeft (target p j)) i
  | .join l _ _,.right p,i => Fin.cases ⟨.left (first l),.first,rfl⟩ (fun j => pushRight (target p j)) i

def locate : {g : MarkTree.Tree ℝ} → (p : Spine g) → Site g → Option (Fin p.width)
  | _,.leaf _,.vertex _ => none
  | _,.left p,.left x => (locate p x).map Fin.succ
  | _,.left _,.right _ => some ⟨0,Nat.zero_lt_succ _⟩
  | _,.right _,.left _ => some ⟨0,Nat.zero_lt_succ _⟩
  | _,.right p,.right x => (locate p x).map Fin.succ

theorem located (p : Spine g) (x : Site g) :
    (locate p x).map (fun i => (target p i).group)=hanging p x := by
  induction p with
  | leaf => cases x; rfl
  | left p ih =>
    cases x with
    | right => rfl
    | left x =>
      have sub := ih x
      rw [locate,hanging,←sub]
      cases locate p x <;> rfl
  | right p ih =>
    cases x with
    | left => rfl
    | right x =>
      have sub := ih x
      rw [locate,hanging,←sub]
      cases locate p x <;> rfl

theorem centered (p : Spine g) (x : Site g) :
    locate p x=none ↔ x=NativeSoftBodyFusedMaster.center p := by
  induction p with
  | leaf => cases x; simp [locate,NativeSoftBodyFusedMaster.center]
  | left p ih =>
    cases x with
    | right => simp [locate,NativeSoftBodyFusedMaster.center]
    | left x => simp only [locate,NativeSoftBodyFusedMaster.center,Site.left.injEq]; exact Option.map_eq_none_iff.trans (ih x)
  | right p ih =>
    cases x with
    | left => simp [locate,NativeSoftBodyFusedMaster.center]
    | right x => simp only [locate,NativeSoftBodyFusedMaster.center,Site.right.injEq]; exact Option.map_eq_none_iff.trans (ih x)

structure Directory (n m : Nat) where
  membership : Vector (Option (Fin m)) n
  rows : Vector GroupRow m
  groups : Vector NativeSoftBodyFusedRegions.Descriptor m
  donor : NativeSoftBodyFusedDonor.Page n m

def prepare (v : NativeVirtualTree.View g) (p : Spine v.tree) (tickets : Vector (Site v.tree) n) (base : Nat) :
    Directory n p.width :=
  let targets := Vector.ofFn (target p)
  ⟨tickets.map (locate p),targets.map (NativeSoftBodyFusedIntake.row v p),NativeSoftBodyFusedHook.descriptors v p targets,
    NativeSoftBodyFusedIntake.page v p targets tickets base⟩

theorem first_edge (v : NativeVirtualTree.View g) (tickets : Vector (Site v.tree) n) (base : Nat) (x : Fin n) :
    let idx := NativeCutPatches.index v.tree
    let p := NativeWarmPaths.spine idx
    let dir := prepare v p tickets base
    (dir.membership.get x).map dir.donor.ranges.get =
      (NativeWarmPaths.lightChildren idx (tickets.get x) base).head? := by
  intro idx p dir
  have member : dir.membership.get x=locate p (tickets.get x) := Vector.getElem_map ..
  rw [member]
  have spec := located p (tickets.get x)
  cases hit : locate p (tickets.get x) with
  | some i =>
    have assigned : hanging p (tickets.get x)=some (target p i).group := by simpa only [hit,Option.map_some] using spec.symm
    have route := NativeSoftBodyFusedDonor.first_edge idx (tickets.get x) _ base assigned
    rw [route]
    simp only [Option.map_some,Option.some.injEq]
    change ((Vector.ofFn (target p)).map (fun t => NativeSoftBodyFusedDonor.interval t.group idx base)).get i=_
    rw [show ((Vector.ofFn (target p)).map (fun t => NativeSoftBodyFusedDonor.interval t.group idx base)).get i=
      NativeSoftBodyFusedDonor.interval ((Vector.ofFn (target p)).get i).group idx base from Vector.getElem_map ..]
    rw [show (Vector.ofFn (target p)).get i=target p i from Vector.getElem_ofFn i.isLt]
  | none =>
    have c := (centered p _).mp hit
    rw [c]
    have none_ {t : MarkTree.Tree ℝ} (j : NativeCutPatches.Index t) (b : Nat) :
        NativeWarmPaths.lightChildren j (NativeSoftBodyFusedMaster.center (NativeWarmPaths.spine j)) b=[] := by
      induction j generalizing b with
      | leaf => rfl
      | node lw rw l r il ir =>
        by_cases left : rw.count≤lw.count <;> simp [NativeWarmPaths.spine,left,NativeSoftBodyFusedMaster.center,NativeWarmPaths.lightChildren,il,ir]
    rw [none_]
    rfl

structure Change (n m : Nat) where
  state : State n m
  unplaced : Option (Fin n × ℝ)
  work : Nat

def submit (dir : Directory n m) (s : State n m) (x : Fin n) (v : ℝ) : Change n m :=
  let charged := NativeSoftBodyFusedIntake.offer s x v
  match charged.2.1 with
  | none => ⟨charged.1,none,charged.2.2+1⟩
  | some (t,z) =>
    match dir.membership.get t with
    | none => ⟨charged.1,some (t,z),charged.2.2+1⟩
    | some i =>
      let attached := NativeSoftBodyFusedIntake.attach charged.1 i t z
      ⟨attached.state,if (attached.state.world.donors.position.get t).isSome then none else some (t,z),charged.2.2+attached.work+1⟩

theorem submitted (dir : Directory n m) (s : State n m) (good : Good s) (same : Synced s) (x : Fin n) (v : ℝ) :
    let out := submit dir s x v
    Good out.state ∧ Synced out.state ∧ out.work+potential out.state≤potential s+138 := by
  let charged := NativeSoftBodyFusedIntake.offer s x v
  obtain ⟨valid,match_,paid⟩ := NativeSoftBodyFusedIntake.offered s good same x v
  change charged.2.2+potential charged.1≤potential s+90 at paid
  unfold submit
  cases placed : charged.2.1 with
  | none =>
    simp only [show (NativeSoftBodyFusedIntake.offer s x v).2.1=none from placed]
    exact ⟨valid,match_,by change charged.2.2+1+potential charged.1≤_;omega⟩
  | some tag =>
    obtain ⟨t,z⟩ := tag
    simp only [show (NativeSoftBodyFusedIntake.offer s x v).2.1=some (t,z) from placed]
    cases grp : dir.membership.get t with
    | none => exact ⟨valid,match_,by change charged.2.2+1+potential charged.1≤_;omega⟩
    | some i =>
      obtain ⟨ok,next,cost,_⟩ := NativeSoftBodyFusedIntake.attached charged.1 valid match_ i t z
      let attached := NativeSoftBodyFusedIntake.attach charged.1 i t z
      change attached.work+potential attached.state≤potential charged.1+47 at cost
      exact ⟨ok,next,by change charged.2.2+attached.work+1+potential attached.state≤_;omega⟩

end UndirectedSSSP.NativeSoftBodyFusedRoster
