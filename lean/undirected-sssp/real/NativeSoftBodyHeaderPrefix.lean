import NativeSoftBodyHeaderPresence
import NativeSoftBodyGroupGrid
import NativeSoftBodyCursorInstall

/-! Header causality at a selected leaf. The page is the one passed to
that callback. A resumed physical packet can trace its stamp to a
strictly earlier turn of the same packet. -/
noncomputable section
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeSoftBodyHeaderPrefix
open scoped NNReal
open NativeCappedAuxSweep (Context Log log)
open NativeSoftBodyWarmProgram (Page Call History Resident Select)
open NativeClockMachine (Parent Memo Visit)
open NativeSoftBodyPacketStream (Turn Slot Chain)
open NativeSoftBodyPacketLifetime (previous published stamp)
open NativeColdProgram (Program Group Window)
open NativeColdPhysical (State)
open NativeColdGeometry (View)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)

def Publishes (c : Call) (j : Fin room) :=
  c.id=j.val ∧ c.prior=none ∧ c.visit.saved.isSome=true

theorem saved (j : Fin room) (c : Call) (bank : Page room) (current : Publishes c j) :
    ((c.apply bank).headers.get j).isSome=true := by
  obtain ⟨id,parentId,span,tag,w,p,prior,v,generated⟩ := c
  obtain ⟨rfl,rfl,made⟩ := current
  obtain ⟨m,hit⟩ := Option.isSome_iff_exists.mp made
  change v.saved=some m at hit
  change ((NativeSoftBodyWarmProgram.write j.val p none v bank).headers.get j).isSome=true
  cases old : bank.headers.get j with
  | some priorHeader =>
    rw [NativeSoftBodyWarmProgram.permanent j.val p none v bank j priorHeader old];rfl
  | none =>
    simp only [Call.apply,NativeSoftBodyWarmProgram.write,hit,dite_eq_left j.isLt,old,Option.isNone_none,ite_true]
    rw [show (bank.headers.set j.val _ j.isLt).get j=_ from Vector.getElem_set_self j.isLt]
    rfl

private theorem newly (j : Fin room) (c : Call) (bank : Page room)
    (vacant : bank.headers.get j=none) (found : ((c.apply bank).headers.get j).isSome=true) : Publishes c j := by
  have same : c.id=j.val := by
    by_contra away
    change ((NativeSoftBodyWarmProgram.write c.id c.parent c.prior c.visit bank).headers.get j).isSome=true at found
    rw [NativeSoftBodyWarmProgram.read_other _ _ _ _ _ _ away,vacant] at found
    contradiction
  refine ⟨same,?_,?_⟩
  · cases old : c.prior with
    | none => rfl
    | some m =>
      simp [Call.apply,NativeSoftBodyWarmProgram.write,old,vacant] at found
  · cases old : c.prior with
    | some m => simp [Call.apply,NativeSoftBodyWarmProgram.write,old,vacant] at found
    | none =>
      cases made : c.visit.saved with
      | none => simp [Call.apply,NativeSoftBodyWarmProgram.write,old,made,vacant] at found
      | some m => rfl

theorem visible (j : Fin room) (xs : List Call) (bank : Page room) (before : History xs bank) :
    (bank.headers.get j).isSome=true ↔ ∃c∈xs,Publishes c j := by
  induction before with
  | init => simp [NativeSoftBodyWarmProgram.blank,Vector.get]
  | @record xs bank hist c ih =>
    constructor
    · intro present
      cases old : bank.headers.get j with
      | none => exact ⟨c,List.mem_cons_self,newly j c bank old present⟩
      | some h =>
        obtain ⟨a,mem,born⟩ := ih.mp (by simp [old])
        exact ⟨a,List.mem_cons_of_mem _ mem,born⟩
    · rintro ⟨a,mem,born⟩
      rcases List.mem_cons.mp mem with rfl|past
      · exact saved j _ bank born
      · obtain ⟨h,held⟩ := Option.isSome_iff_exists.mp (ih.mpr ⟨a,past,born⟩)
        have keep := NativeSoftBodyWarmProgram.permanent c.id c.parent c.prior c.visit bank j h held
        change ((NativeSoftBodyWarmProgram.write c.id c.parent c.prior c.visit bank).headers.get j).isSome=true
        rw [keep];rfl

theorem row (owners : Array Nat) (r : NativeSoftBodyFusedIntake.GroupRow) (j : Fin room)
    (named : owners[r.slot]?=some j.val) (bank : Page room) (xs : List Call) (before : History xs bank) :
    (∃h,NativeSoftBodyFusedIntake.read owners bank r=some h) ↔ ∃c∈xs,Publishes c j := by
  rw [NativeSoftBodyFusedIntake.read_exact owners bank r j named]
  exact Option.isSome_iff_exists.symm.trans (visible j xs bank before)

variable {A T V I U : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {ctx : Context (Log A T full) U}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (root : View A none full) (room : Nat)

/-- The callback's own page is inspected before its Action runs. The
recorded history supplied by the real warm-program context also works
for an unsuccessful read. -/
theorem selected (leaf : Select business root room ctx) {id parent : Nat} {leafView : View A tag (.vertex bit)}
    (win : Window) (c : NativeSoftBodyFusedTraversal.Cursor root leafView id parent room)
    (fit : NativeSoftBodyFusedProgram.TerminalAt (.leaf bit) leafView id) (space : id<room)
    (within : NativeSoftBodyObservedPath.Packed c.pos win.2) (s : State A T full h)
    (live : Resident U room) (entered : (NativeSoftBodyWarmProgram.context ctx room).ready (log s) live) :
    (NativeSoftBodyWarmProgram.observing business root room leaf win c fit space within s).eval live=
      (let got := (leaf win c fit space within s live.page).eval live.base; (got.1,⟨got.2,live.page⟩)) ∧
    ∃xs,History xs live.page ∧ ∀j,(live.page.headers.get j).isSome=true ↔ ∃a∈xs,Publishes a j := by
  obtain ⟨xs,hist⟩ := entered.2.2
  exact ⟨rfl,xs,hist,fun j => visible j xs live.page hist⟩

private theorem truncate {M C : Type} {start finish : Slot M} (pre rest : List (Turn M C))
    (walk : Chain start (pre++rest) finish) : ∃s,Chain start pre s := by
  induction pre generalizing start with
  | nil => exact ⟨_,.stop _⟩
  | cons a pre ih =>
    cases walk with
    | next legal tail =>
      obtain ⟨s,path⟩ := ih tail
      exact ⟨s,.next legal path⟩

theorem «prefix» (k : Nat) {t} (p : Program G pts h k t) (pre rest : List (NativeSoftBodyPacketDescent.Call k p T full))
    (stream : NativeSoftBodyPacketDescent.Stream slots leaders business k p (pre++rest)) :
    NativeSoftBodyPacketDescent.Stream slots leaders business k p pre := by
  obtain ⟨⟨last,steps⟩,real⟩ := stream
  exact ⟨truncate pre rest steps,fun a seen => real a (List.mem_append_left _ seen)⟩

theorem priorSave (k : Nat) {t} (p : Program G pts h k t)
    (pre : List (NativeSoftBodyPacketDescent.Call k p T full)) (now : NativeSoftBodyPacketDescent.Call k p T full)
    (after_ : List (NativeSoftBodyPacketDescent.Call k p T full))
    (stream : NativeSoftBodyPacketDescent.Stream slots leaders business k p (pre++now::after_))
    (fromMemo : previous k p now.input=some z) :
    ∃a∈pre,previous k p a.input=none ∧ published k p a.call.window a.input a.call.before=some z := by
  have full : NativeSoftBodyPacketDescent.Stream slots leaders business k p ((pre++[now])++after_) := by
    simpa only [List.append_assoc,List.singleton_append] using stream
  have past := «prefix» slots leaders business k p (pre++[now]) after_ full
  have issued := NativeSoftBodyPacketLifetime.resumed k p now.call.window now.input now.call.before fromMemo
  obtain ⟨a,mem,cold,first⟩ := NativeSoftBodyColdBirth.opened slots leaders business k p (pre++[now]) past z
    ⟨now,List.mem_append_right _ List.mem_cons_self,issued⟩
  rcases List.mem_append.mp mem with past|last
  · exact ⟨a,past,cold,first⟩
  · obtain rfl := List.mem_singleton.mp last
    rw [fromMemo] at cold
    contradiction

section Geometry
open NativeWarmPaths (Spine)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyPacketAncestry (signs)
open NativeSoftBodyFusedRoster (prepare target)
open NativeSoftBodyCursorInstall (observe)
open MarkTree (Site)

private theorem onPath {v : View A tag t} {path : NativeCutPatches.Path t}
    (witness : NativeCappedFrameQuery.Live frames v path parent) : (signs v path.site).2=true := by
  induction witness with
  | leaf => rfl
  | clockL _ _ _ ih | clockR _ _ _ ih | sharedL _ _ _ ih | sharedR _ _ _ ih => exact ih

private theorem units (v : View A tag t) (x : Site t) (i : Nat) (w : ℝ)
    (listed : (i,w)∈(signs v x).1) : 0<w := by
  induction v with
  | quiet | real => contradiction
  | clock u pos span id band a b il ir =>
    cases x with
    | left x =>
      rcases List.mem_cons.mp listed with eq|below
      · have same : w=u := congrArg Prod.snd eq
        exact same.symm ▸ pos
      · exact il x below
    | right x =>
      rcases List.mem_cons.mp listed with eq|below
      · have same : w=u := congrArg Prod.snd eq
        exact same.symm ▸ pos
      · exact ir x below
  | share u id band a b il ir =>
    cases x with
    | left x => exact il x listed
    | right x => exact ir x listed

private theorem pitch (v : NativeVirtualTree.View g) (a : NativeGroupCuts.Group v.tree) :
    NativeWarmHook.pitch (NativeSoftBodyFusedRegions.lift v a)=NativeWarmHook.pitch a := by
  induction v with
  | leaf => cases a
  | left _ ih | right _ ih => exact ih a
  | fork l r il ir =>
    cases a with
    | first | last => rfl
    | left child => exact il child
    | right child => exact ir child

variable {g : MarkTree.Tree ℝ} (v : NativeVirtualTree.View g) (spine : Spine v.tree)
variable (tickets : Vector (Site v.tree) n) (base : Nat) (physical : View A none g)

theorem owner (i : Fin spine.width) (at_ : At v spine physical) (deep : i.val<spine.position at_.localSite) :
    let row := (prepare v spine tickets base).rows.get i
    let id := NativeSoftBodyGroupOwner.owner physical (NativeSoftBodyGroupGrid.branch v spine i) 0
    let owners := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
    owners[row.slot]?=some id ∧ (id,row.width)∈(signs physical (v.site at_.localSite)).1 ∧ 0<row.width := by
  let group := NativeSoftBodyGroupGrid.branch v spine i
  let path := NativeCappedPatchedPaths.leaf at_.slot.pos at_.window.hi
  have live : (signs physical path.site).2=true := onPath
    (NativeSoftBodyFusedTraversal.observed at_.slot at_.fit at_.space at_.window.hi)
  have position : path.site=v.site at_.localSite := (NativeCappedPatchedPaths.leaf_site ..).trans at_.belongs.symm
  rw [position] at live
  have record := NativeSoftBodyGroupOwner.root physical group (v.site at_.localSite)
    ((NativeSoftBodyGroupGrid.inside v spine i at_.localSite).mpr deep) live
  let targets := Vector.ofFn (target spine)
  have table : (prepare v spine tickets base).rows.get i=NativeSoftBodyFusedIntake.row v spine (target spine i) := by
    rw [show (prepare v spine tickets base).rows.get i=NativeSoftBodyFusedIntake.row v spine (targets.get i)
      from Vector.getElem_map ..,show targets.get i=target spine i from Vector.getElem_ofFn i.isLt]
  dsimp only
  rw [table]
  have width : NativeWarmHook.pitch group=NativeWarmHook.pitch (target spine i).group := pitch _ _
  have named := record.2
  rw [width] at named
  exact ⟨record.1,named,units _ _ _ _ named⟩

def follow (actual : List (At v spine physical)) (cursor : WarmCursor.Cursor) :=
  actual.foldl (fun cur e => (observe v spine e cur).cursor) cursor

private theorem peak (actual : List (At v spine physical)) (cursor : WarmCursor.Cursor) :
    (follow v spine physical actual cursor).past=max cursor.past (WarmDepths.peak (actual.map (fun e => spine.depth e.localSite))) := by
  induction actual generalizing cursor with
  | nil => simp [follow,WarmDepths.peak]
  | cons e es ih =>
    have height := NativeSoftBodyCursorInstall.actual v spine e cursor
    change NativeSoftBodyCursorInstall.readExit spine.width e.address.exit=spine.depth e.localSite at height
    change (follow v spine physical es (observe v spine e cursor).cursor).past=_
    rw [ih]
    change max (max cursor.past (NativeSoftBodyCursorInstall.readExit spine.width e.address.exit)) _=_
    simp only [height,List.map_cons,WarmDepths.peak,Nat.max_assoc]

/-- The earlier-or-current positive-width packet witness comes directly
from the online cursor's past maximum. No future page is an input. -/
theorem witness (i : Fin spine.width) (roster : List Nat) (pre : List (At v spine physical)) (now : At v spine physical)
    (warm : ((prepare v spine tickets base).rows.get i).depth≤
      (observe v spine now (follow v spine physical pre (WarmCursor.prepare spine.width roster))).cursor.previous) :
    let row := (prepare v spine tickets base).rows.get i
    let id := NativeSoftBodyGroupOwner.owner physical (NativeSoftBodyGroupGrid.branch v spine i) 0
    let words := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
    words[row.slot]?=some id ∧ 0<row.width ∧
    ∃a∈pre++[now],(id,row.width)∈(signs physical (v.site a.localSite)).1 := by
  let cur := follow v spine physical pre (WarmCursor.prepare spine.width roster)
  have d := NativeSoftBodyCursorInstall.actual v spine now cur
  change NativeSoftBodyCursorInstall.readExit spine.width now.address.exit=spine.depth now.localSite at d
  have past := peak v spine physical pre (WarmCursor.prepare spine.width roster)
  change cur.past=max 0 _ at past
  rw [Nat.zero_max] at past
  rw [NativeSoftBodyCursorInstall.row_depth] at warm
  change i.val+1≤min (max cur.past (NativeSoftBodyCursorInstall.readExit spine.width now.address.exit)) cur.high at warm
  have reached := warm.trans (Nat.min_le_left _ _)
  rw [d,past] at reached
  have pick : ∃a∈pre++[now],i.val<spine.position a.localSite := by
    by_cases here : i.val+1≤spine.depth now.localSite
    · exact ⟨now,List.mem_append_right _ List.mem_cons_self,
        Nat.lt_of_succ_le (here.trans (Nat.min_le_left _ _))⟩
    · have old : i.val+1≤WarmDepths.peak (pre.map (fun a => spine.depth a.localSite)) := by omega
      obtain ⟨d,mem,deep⟩ := (WarmDepths.le_peak_iff (Nat.zero_lt_succ _) _).mp old
      obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
      exact ⟨a,List.mem_append_left _ h,Nat.lt_of_succ_le (deep.trans (Nat.min_le_left _ _))⟩
  obtain ⟨a,where_,inside⟩ := pick
  obtain ⟨num,listed,positive⟩ := owner v spine tickets base physical i a inside
  exact ⟨num,positive,a,where_,listed⟩
end Geometry

end UndirectedSSSP.NativeSoftBodyHeaderPrefix
