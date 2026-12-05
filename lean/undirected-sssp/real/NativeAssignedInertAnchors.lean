import NativeAssignedAnchorBook
import NativeFiberNameIndex

/-! Preserve every real callback, the site before the final adjustment, and the original site before either adjustment in one final physical frame. Both inert coordinates of every registration are bucketed in a common table. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeAssignedInertAnchors
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position site fixed)
open NativeScopedPlacements (anchor)
open NativeLaneAnchors (point code)
open MarkTree (Site)
open OrderedCuts (rank Location original)

private theorem old_point {t : ClockTree} (f : Frame t) (p : Position t) (x : Site t)
    (eq : site f p=site f (fixed x)) : anchor p=x := by
  induction f with
  | leaf => cases x;cases p <;> first | rfl | (rename_i x;cases x;rfl)
  | @fork l r w first last L R il ir =>
    let fr := Frame.fork w first last L R
    have leftSite (p : Position l) :
        site fr (.left p)=Site.right (Site.left (Site.left (site L p))) := by cases p <;> rfl
    have rightSite (p : Position r) :
        site fr (.right p)=Site.right (Site.left (Site.right (site R p))) := by cases p <;> rfl
    cases x with
    | left x =>
      cases p with
      | first z | last z | right z => cases eq
      | left z =>
        have localEq : site fr (.left z)=site fr (.left (fixed x)) := eq
        rw [leftSite,leftSite] at localEq
        dsimp only [fr,Frame.tree] at localEq
        rw [Site.right.injEq,Site.left.injEq,Site.left.injEq] at localEq
        exact congrArg Site.left (il _ x localEq)
    | right x =>
      cases p with
      | first z | last z | left z => cases eq
      | right z =>
        have localEq : site fr (.right z)=site fr (.right (fixed x)) := eq
        rw [rightSite,rightSite] at localEq
        dsimp only [fr,Frame.tree] at localEq
        rw [Site.right.injEq,Site.left.injEq,Site.right.injEq] at localEq
        exact congrArg Site.right (ir _ x localEq)

private theorem common {T : Nat→ClockTree} (ν : ℝ) (frames : ∀i,Frame (NativeLaneAnchors.tree ν (T i)))
    (a b : Location T) (lo hi : Fin 16) (p : Position (NativeLaneAnchors.tree ν (T a.tree)))
    (source : anchor p=point ν a.site lo)
    (eq : original (⟨a.tree,site (frames a.tree) p⟩ : Location (NativeExtremeAnchors.trees' frames))=
      original (⟨b.tree,site (frames b.tree) (fixed (point ν b.site hi))⟩ : Location (NativeExtremeAnchors.trees' frames))) :
    original a=original b ∧ lo=hi := by
  obtain ⟨u,x⟩ := a
  obtain ⟨v,y⟩ := b
  obtain ⟨roots,ranks⟩ := Prod.mk.inj eq
  change u=v at roots
  subst v
  have found := old_point (frames u) p (point ν y hi) (NativeFiberJobs.rank_injective _ ranks)
  obtain ⟨same,laneEq⟩ := NativeLaneAnchors.inverse ν x y lo hi (source.symm.trans found)
  exact ⟨congrArg (fun z : Site (T u) => (u,rank z)) same,laneEq⟩

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster enabled)
open NativeFiberJobs (Family handle)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
  (η ν : ℝ) (np : 0<ν)
local notation "T" => NativeRoles.table (geometry q p)
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp large (fun _ => 0) (fun _ => 0)
local notation "start" => NativeAssignedPromotedJobs.start q p D δ seed inside dp large
local notation "wish" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp large η
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp large η ν
local notation "Y" => NativeAssignedPromotedJobs.family q p D δ seed inside dp large η ν np
local notation "names" => (roster q p D).filter (fun a => a.role.role.real)
local notation "moved" => NativeAssignedPromotedJobs.clock q p D δ seed inside dp large η ν
local notation "tag" => handle Y T

def prior (a : Handle q D) : Location (NativeExtremeAnchors.trees' frame) :=
  ⟨(start a).tree,site (frame (start a).tree) (fixed (point ν (start a).site (code a)))⟩

local notation "old" => prior q p D δ seed inside dp large η ν

private theorem registered (a : Handle q D) (listed : a∈names) : enabled q p D a=true :=
  ((NativeMemoryJobs.roster_exact q p D a).mp (List.mem_filter.mp listed).1).2

theorem distinct (a b : Handle q D) (ha : a∈names) (hb : b∈names) (same : original (old a)=original (old b)) : a=b := by
  obtain ⟨location,bank⟩ := common ν frame (start a) (start b) (code a) (code b) _
    (NativeScopedPlacements.old_anchor _) same
  exact NativeAssignedPromotedJobs.name_unique q p D δ seed inside dp large a b
    (registered q p D a ha) (registered q p D b hb) location bank

theorem coincident (a b : Handle q D) (live : enabled q p D a=true) (on : b∈names)
    (same : original (moved a)=original (old b)) : a=b := by
  let pos := NativeLaneAnchors.lift ν (wish a).position (code a)
  have anchored : anchor pos=point ν (start a).site (code a) := by
    rw [show anchor pos=point ν (anchor (wish a).position) (code a) from NativeLaneAnchors.lift_anchor ..,(wish a).source]
  obtain ⟨location,bank⟩ := common ν frame (start a) (start b) (code a) (code b) pos anchored same
  exact NativeAssignedPromotedJobs.name_unique q p D δ seed inside dp large a b live (registered q p D b on) location bank

def page := NativeFiberNameIndex.inverse (NativeExtremeAnchors.trees' frame) D.count (fun a => original (old a)) names
local notation "stored" => page q p D δ seed inside dp large η ν

local notation "atNative" => NativeAssignedFirstFixedRoots.native q p D δ seed inside dp large η ν
local notation "entries" => NativeAssignedAnchorBook.entries q p D δ seed inside dp large η ν

private theorem unique_entry (a b : Handle q D×(Nat×Nat)) (ha : a∈entries) (hb : b∈entries)
    (same : a.2=b.2) : a=b := by
  obtain ⟨a,x⟩:=a
  obtain ⟨b,y⟩:=b
  change x=y at same
  subst y
  obtain ⟨ra,left⟩:=(NativeAssignedAnchorBook.listed q p D δ seed inside dp large η ν a x).mp ha
  obtain ⟨rb,right⟩:=(NativeAssignedAnchorBook.listed q p D δ seed inside dp large η ν b x).mp hb
  have ea:=registered q p D a ra
  have eb:=registered q p D b rb
  refine Prod.ext ?_ rfl
  rcases left with la|la <;> rcases right with lb|lb
  · exact distinct q p D δ seed inside dp large η ν a b ra rb (la.symm.trans lb)
  · exact NativeAssignedFirstFixedRoots.inert q p D δ seed inside dp large η ν a b ea eb (la.symm.trans lb)
  · exact (NativeAssignedFirstFixedRoots.inert q p D δ seed inside dp large η ν b a eb ea (lb.symm.trans la)).symm
  · exact NativeAssignedFirstFixedRoots.distinct q p D δ seed inside dp large η ν a b ea eb (la.symm.trans lb)

def cells : Vector (Array (Option (Handle q D))) D.count :=
  let sourceSlots:=NativeFiberNameIndex.cells (NativeExtremeAnchors.trees' frame) D.count Prod.snd entries
  sourceSlots.map (fun row=>row.map (Option.map Prod.fst))

private theorem readCell (i : Fin D.count) (x : Site ((Y).trees i.val)) :
    (((cells q p D δ seed inside dp large η ν).get i)[rank x]?).join=
      (NativeFiberNameIndex.inverse (NativeExtremeAnchors.trees' frame) D.count Prod.snd entries i x).map Prod.fst := by
  let raw:=NativeFiberNameIndex.cells (NativeExtremeAnchors.trees' frame) D.count Prod.snd entries
  have mapped : (cells q p D δ seed inside dp large η ν).get i=(raw.get i).map (Option.map Prod.fst) := by
    change (raw.map (fun row=>row.map (Option.map Prod.fst)))[i.val]=(raw.get i).map (Option.map Prod.fst)
    simp only [Vector.getElem_map] <;> rfl
  rw [mapped,Array.getElem?_map]
  change (((raw.get i)[rank x]?).map (Option.map Prod.fst)).join=(((raw.get i)[rank x]?).join).map Prod.fst
  cases h : (raw.get i)[rank x]? with
  | none => rfl
  | some slot => cases slot <;> rfl

private theorem finds (i : Fin D.count) (x : Site ((Y).trees i.val)) (a : Handle q D)
    (member : a∈names) (either : (i.val,rank x)=original (old a) ∨ (i.val,rank x)=original (atNative a)) :
    (((cells q p D δ seed inside dp large η ν).get i)[rank x]?).join=some a := by
  have found:=NativeFiberNameIndex.finds (trees:=NativeExtremeAnchors.trees' frame) Prod.snd entries
    (fun a ha b hb same=>unique_entry q p D δ seed inside dp large η ν a b ha hb same)
    i x (a,(i.val,rank x)) ((NativeAssignedAnchorBook.listed q p D δ seed inside dp large η ν _ _).mpr ⟨member,either⟩) rfl
  rw [readCell,found]
  rfl

def expanded (i : Fin D.count) (x : Site ((Y).trees i.val)) := (tag i x).orElse
  (fun _=>(((cells q p D δ seed inside dp large η ν).get i)[rank x]?).join)
local notation "both" => expanded q p D δ seed inside dp large η ν np

theorem callback (i : Fin D.count) (x : Site ((Y).trees i.val)) (a : Handle q D) (read : tag i x=some a) :
    both i x=some a := by simp only [expanded,read,Option.orElse_some]

theorem original_at (i : Fin D.count) (x : Site ((Y).trees i.val)) (a : Handle q D) (member : a∈names)
    (atOld : original (old a)=(i.val,rank x)) : both i x=some a := by
  have found:=finds q p D δ seed inside dp large η ν np i x a member (Or.inl atOld.symm)
  cases read : tag i x with
  | none => simpa only [expanded,read,Option.orElse_none] using found
  | some b =>
    obtain ⟨_,active,_,same⟩ := (NativeFiberJobs.handle_iff Y T i x b).mp read
    cases coincident q p D δ seed inside dp large η ν b a active member (same.trans atOld.symm)
    exact callback q p D δ seed inside dp large η ν np i x a read

theorem all_original (a : Handle q D) (member : a∈names) :
    ∃(i : Fin D.count) (x : Site ((Y).trees i.val)),original (old a)=(i.val,rank x) ∧ both i x=some a := by
  let i : Fin D.count := ⟨(start a).tree,NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp large a
    (registered q p D a member)⟩
  exact ⟨i,(old a).site,rfl,original_at q p D δ seed inside dp large η ν np i (old a).site a member rfl⟩

theorem emitted (i : Fin D.count) (x : Site ((Y).trees i.val)) (a : Handle q D) (read : both i x=some a) :
    a∈names := by
  cases actual : tag i x with
  | some b =>
    simp only [expanded,actual,Option.orElse_some,Option.some.injEq] at read
    subst b
    obtain ⟨_,live,known,_⟩:=(NativeFiberJobs.handle_iff Y T i x a).mp actual
    obtain ⟨real,ticket⟩:=Bool.and_eq_true_iff.mp known
    exact List.mem_filter.mpr ⟨(NativeMemoryJobs.roster_exact q p D a).mpr
      ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp ticket),live⟩,real⟩
  | none =>
    simp only [expanded,actual,Option.orElse_none,readCell] at read
    obtain ⟨v,hit,eq⟩:=Option.map_eq_some_iff.mp read
    have inPool:=(NativeFiberNameIndex.sound Prod.snd entries i x v hit).1
    have member:=((NativeAssignedAnchorBook.listed q p D δ seed inside dp large η ν v.1 v.2).mp inPool).1
    exact eq ▸ member

theorem labels (i : Fin D.count) (x : Site ((Y).trees i.val)) (a : Handle q D) (read : both i x=some a) :
    tag i x=some a ∨ original (old a)=(i.val,rank x) ∨ original (atNative a)=(i.val,rank x) := by
  cases actual : tag i x with
  | some b =>
    simp only [expanded,actual,Option.orElse_some,Option.some.injEq] at read
    subst b
    exact .inl actual
  | none =>
    simp only [expanded,actual,Option.orElse_none,readCell] at read
    obtain ⟨v,hit,eq⟩:=Option.map_eq_some_iff.mp read
    obtain ⟨held,where_⟩:=NativeFiberNameIndex.sound Prod.snd entries i x v hit
    obtain ⟨b,xy⟩:=v
    change b=a at eq
    subst b
    change xy=(i.val,rank x) at where_
    obtain la|lb:=((NativeAssignedAnchorBook.listed q p D δ seed inside dp large η ν a xy).mp held).2
    · exact .inr (.inl (la.symm.trans where_))
    · exact .inr (.inr (lb.symm.trans where_))

theorem positions (i : Fin D.count) (x : Site ((Y).trees i.val)) (a : Handle q D) (read : both i x=some a) :
    original (moved a)=(i.val,rank x) ∨ original (old a)=(i.val,rank x) ∨ original (atNative a)=(i.val,rank x) := by
  rcases labels q p D δ seed inside dp large η ν np i x a read with on|inert
  · exact .inl ((NativeFiberJobs.handle_iff Y T i x a).mp on).2.2.2
  · exact .inr inert

theorem native_at (i : Fin D.count) (x : Site ((Y).trees i.val)) (a : Handle q D) (member : a∈names)
    (atOld : original (atNative a)=(i.val,rank x)) : both i x=some a := by
  have found:=finds q p D δ seed inside dp large η ν np i x a member (Or.inr atOld.symm)
  cases read : tag i x with
  | none => simpa only [expanded,read,Option.orElse_none] using found
  | some b =>
    obtain ⟨_,active,_,same⟩ := (NativeFiberJobs.handle_iff Y T i x b).mp read
    cases NativeAssignedFirstFixedRoots.moved q p D δ seed inside dp large η ν b a active (registered q p D a member)
      (same.trans atOld.symm)
    exact callback q p D δ seed inside dp large η ν np i x a read

theorem all_native (a : Handle q D) (member : a∈names) :
    ∃(i : Fin D.count) (x : Site ((Y).trees i.val)),original (atNative a)=(i.val,rank x) ∧ both i x=some a := by
  have live:=(Bool.and_eq_true_iff.mp (registered q p D a member)).1
  let b:=NativeMarkedFiberJobs.location D.count D.names D.fallback (NativeMemoryCopies.drop a)
  have home : b.tree<D.count := (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback (NativeMemoryCopies.drop a) live).1
  have same : (atNative a).tree=b.tree := congrArg Prod.fst (NativeAssignedFirstFixedRoots.cast_key
    (NativeAssignedFirstFixedRoots.physical_eq q p D δ seed inside dp large).symm
    (NativeAssignedAnchorCoordinates.embed (NativeAssignedRegularForest.frame D (NativeFiberJobs.source q seed)
      (geometry q p) δ p.guard inside dp large) b))
  let i : Fin D.count:=⟨(atNative a).tree,same.trans_lt home⟩
  exact ⟨i,(atNative a).site,rfl,native_at q p D δ seed inside dp large η ν np i (atNative a).site a member rfl⟩

end UndirectedSSSP.NativeAssignedInertAnchors
