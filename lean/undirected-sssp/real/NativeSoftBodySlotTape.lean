import NativeColdGeometry
import NativeSoftBodyHandleOffsets
import NativeColdMount
import NativeBucketVolume

/-! Scatter the already placed numerical handle stream into each root's
padded leaf-name vector. Only real callback handles populate that vector.
The same physical ordinals locate passive and real handles in the forward
directory. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodySlotTape
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest capacity Handle)
open NativeGroupedSolve (Parameters geometry)
open MarkTree (Site)
open OrderedCuts (rank)
open IndexedPassiveRetirement (Addressing)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "T" => NativeRoles.table (geometry q p)
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "micro" => NativeMemoryRegistration.micro q
local notation "positive" => NativeMemoryRegistration.micro_positive q
local notation "family" => NativeMemoryJobs.family q p D δ ε (micro) (positive)
local notation "placed" => NativeMemoryJobs.clock q p D δ ε (micro)
local notation "roster" => NativeMemoryJobs.orderedRoster q p D

private theorem transport {trees : Nat→MarkTree.Tree ℝ} {A : Type} (names : (i : Fin k) → Site (trees i.val) → Option A)
    (loc : OrderedCuts.Location trees) (room : loc.tree<k) (i : Fin k) (x : Site (trees i.val)) (a : A)
    (registered : names ⟨loc.tree,room⟩ loc.site=some a)
    (address : OrderedCuts.original loc=(i.val,rank x)) : names i x=some a := by
  obtain ⟨r,y⟩ := loc
  obtain ⟨same,num⟩ := Prod.mk.inj address
  change r=i.val at same
  subst r
  change rank y=rank x at num
  obtain rfl := NativeFiberJobs.rank_injective _ num
  exact registered

private theorem named_root (i : Fin D.count) (x : Site ((family).trees i.val)) (a : H) :
    NativeFiberJobs.handle (family) (T) i x=some a ↔ a∈(roster) ∧ a.role.role.real=true ∧
      OrderedCuts.original ((placed) a)=(i.val,rank x) := by
  constructor
  · intro read
    obtain ⟨_,live,real,where_⟩ := (NativeFiberJobs.handle_iff (family) (T) i x a).mp read
    obtain ⟨flag,ticket⟩ := Bool.and_eq_true_iff.mp real
    refine ⟨(NativeMemoryJobs.orderedRoster_members ..).mpr ((NativeMemoryJobs.roster_exact ..).mpr
      ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp ticket),live⟩),flag,where_⟩
  · rintro ⟨mem,flag,where_⟩
    obtain ⟨ticket,live⟩ := (NativeMemoryJobs.roster_exact ..).mp ((NativeMemoryJobs.orderedRoster_members ..).mp mem)
    have real : NativeBaseJobs.real (T) a.role=true := Bool.and_eq_true_iff.mpr
      ⟨flag,List.contains_iff_mem.mpr ((NativeRoles.ticket_iff ..).mp ticket)⟩
    exact transport (NativeFiberJobs.handle (family) (T)) ((placed) a) _ i x a
      (NativeMemoryJobs.handle q p D δ ε (micro) (positive) a live real) where_

private theorem named_job (j : J) (issued : j∈(L).jobs) (x : Site j.original.tree) (a : H) :
    j.original.location.handle x=some a ↔ a∈(roster) ∧ a.role.role.real=true ∧
      OrderedCuts.original ((placed) a)=(j.root.val,rank x) := by
  obtain ⟨i,_,used⟩ := List.mem_filterMap.mp issued
  obtain ⟨sites,h,rfl⟩ := (NativeFiberJobs.shape ..).mp used
  exact named_root q p D δ ε i x a

abbrev Word (A : Type) := A×(Nat×Nat)

/-- Partition the real rows once for the whole forest. The static role bit
suffices because the source stream already contains only enabled tickets. -/
def partition (count : Nat) (isReal : A→Bool) (stream : List (Word A)) :=
  BusinessIndex.bucketed (fun r : Word A => NativeLaneForest.rootKey count r.2.1)
    (stream.filter fun r => isReal r.1)

private theorem member (count : Nat) (isReal : A→Bool) (stream : List (Word A))
    (i : Fin count) (r : Word A) :
    r∈(partition count isReal stream).get i ↔ r∈stream ∧ isReal r.1=true ∧ r.2.1=i.val := by
  simp only [partition,BusinessIndex.bucketed_at,List.mem_filter,decide_eq_true_eq]
  have same : NativeLaneForest.rootKey count r.2.1=some i ↔ r.2.1=i.val := by
    unfold NativeLaneForest.rootKey
    split
    · exact ⟨fun h => congrArg Fin.val (Option.some.inj h),fun h => congrArg some (Fin.ext h)⟩
    · exact ⟨fun h => by contradiction,fun h => by omega⟩
  simp [same,and_assoc]

def cell (size : Nat) (r : Word A) : Option (Fin size×A) :=
  if h : r.2.2<size then some (⟨r.2.2,h⟩,r.1) else none

def row (size : Nat) (words : List (Word A)) := NativeMergePointers.scatter (words.filterMap (cell size))

private theorem atCell (words : List (Word A)) (i : Fin size) (a : A) :
    (i,a)∈words.filterMap (cell size) ↔ ∃root,(a,root,i.val)∈words := by
  constructor
  · intro hit
    obtain ⟨⟨b,r,x⟩,mem,out⟩ := List.mem_filterMap.mp hit
    unfold cell at out
    split at out
    · obtain ⟨num,rfl⟩ := Prod.mk.inj (Option.some.inj out)
      obtain rfl : x=i.val := congrArg Fin.val num
      exact ⟨r,mem⟩
    · contradiction
  · rintro ⟨r,mem⟩
    exact List.mem_filterMap.mpr ⟨_,mem,by simp [cell,i.isLt]⟩

private theorem scatter_origin (rows : List (Fin size×A)) (i : Fin size) (a : A)
    (found : (NativeMergePointers.scatter rows).get i=some a) : (i,a)∈rows := by
  have go (xs : List (Fin size×A)) (base : Vector (Option A) size)
      (hit : (xs.foldl NativeMergePointers.write base).get i=some a) : base.get i=some a ∨ (i,a)∈xs := by
    induction xs generalizing base with
    | nil => exact .inl hit
    | cons x xs ih =>
      rcases ih _ hit with head|later
      · rw [NativeMergePointers.write_read] at head
        split at head
        · rename_i eq
          exact .inr (List.mem_cons.mpr (.inl (Prod.ext eq (Option.some.inj head)).symm))
        · exact .inl head
      · exact .inr (List.mem_cons_of_mem _ later)
  exact (go _ _ found).resolve_left (by simp [Vector.get])

def bank := partition D.count (fun a : H => a.role.role.real) (NativeSoftBodyHandleOffsets.stream q p D δ ε (micro))

def names (b : Vector (List (Word H)) D.count) (j : J) :=
  row (2^(NativeColdLeaves.width j.original.tree)) (b.get j.root)

private theorem key (j : J) (listed : j∈(L).jobs) (i : Fin (2^NativeColdLeaves.width j.original.tree)) (a : H) :
    (i,a)∈(((bank q p D δ ε).get j.root).filterMap (cell (2^NativeColdLeaves.width j.original.tree))) ↔
      (NativeColdMount.slots q p D δ ε slot j listed).names.get i=some a := by
  rw [atCell]
  have iff : (∃r,(a,r,i.val)∈(bank q p D δ ε).get j.root) ↔
      a∈(roster) ∧ a.role.role.real=true ∧ OrderedCuts.original ((placed) a)=(j.root.val,i.val) := by
    constructor
    · rintro ⟨r,hit⟩
      obtain ⟨s,flag,root⟩ := (member ..).mp hit
      obtain ⟨inside,num⟩ := (NativeSoftBodyHandleOffsets.stream_exact ..).mp s
      exact ⟨inside,flag,num.symm.trans (Prod.ext root rfl)⟩
    · rintro ⟨inside,flag,num⟩
      exact ⟨j.root.val,(member ..).mpr ⟨(NativeSoftBodyHandleOffsets.stream_exact ..).mpr ⟨inside,num.symm⟩,flag,rfl⟩⟩
  rw [iff]
  change _ ↔ (NativeColdLeaves.names j.original.tree j.original.location.handle).get i=some a
  by_cases fits : i.val<rank.lpack j.original.tree
  · let x := NativeColdLeaves.decode j.original.tree ⟨i.val,fits⟩
    have number : rank x=i.val := NativeColdLeaves.numbered _ _
    have place : NativeColdLeaves.address j.original.tree x=i := Fin.ext number
    rw [←place,NativeColdLeaves.named,named_job q p D δ ε slot j listed]
    simp [NativeColdLeaves.address]
  · rw [NativeColdLeaves.virtual _ _ _ (Nat.le_of_not_gt fits)]
    refine ⟨?_,fun h => by cases h⟩
    rintro ⟨_,_,num⟩
    -- The numerical word represents an original leaf of this same job.
    obtain ⟨j',_,emitted⟩ := List.mem_filterMap.mp listed
    obtain ⟨sites,registered,rfl⟩ := (NativeFiberJobs.shape ..).mp emitted
    have room := OrderedCuts.rank_lt ((placed) a).site
    have root := congrArg Prod.fst num
    have coord := congrArg Prod.snd num
    change ((placed) a).tree=j'.val at root
    change rank ((placed) a).site=i.val at coord
    apply False.elim
    apply fits
    rw [←coord]
    change rank ((placed) a).site<rank.lpack ((family).trees j'.val)
    exact (congrArg (fun n => rank.lpack ((family).trees n)) root) ▸ room

theorem names_exact (j : J) (listed : j∈(L).jobs) :
    names q D (bank q p D δ ε) j=(NativeColdMount.slots q p D δ ε slot j listed).names := by
  apply Vector.ext
  intro i room
  let idx : Fin (2^NativeColdLeaves.width j.original.tree) := ⟨i,room⟩
  change (row _ _).get idx=(NativeColdMount.slots q p D δ ε slot j listed).names.get idx
  cases known : (NativeColdMount.slots q p D δ ε slot j listed).names.get idx with
  | some a =>
    apply NativeMergePointers.scatter_read
    · exact (key q p D δ ε slot j listed idx a).mpr known
    · intro other found
      exact Option.some.inj (((key q p D δ ε slot j listed idx other).mp found).symm.trans known)
  | none =>
    cases found : (row _ _).get idx with
    | none => rfl
    | some a => exact (by have impossible := known.symm.trans ((key q p D δ ε slot j listed idx a).mp (scatter_origin _ _ _ found));cases impossible)


structure Filled (A : Type) (size : Nat) where
  cells : Vector (Option A) size
  reads : Nat
  writes : Nat

def mark (f : Filled A size) (r : Word A) : Filled A size :=
  match cell size r with
  | none => {f with reads:=f.reads+1}
  | some w => ⟨NativeMergePointers.write f.cells w,f.reads+1,f.writes+1⟩

def fill (size : Nat) (rs : List (Word A)) :=
  rs.foldl mark (⟨Vector.replicate size none,0,0⟩ : Filled A size)

private theorem marked (rs : List (Word A)) (start : Filled A size) :
    let out := rs.foldl mark start
    out.cells=(rs.filterMap (cell size)).foldl NativeMergePointers.write start.cells ∧
    out.reads=start.reads+rs.length ∧ out.writes≤start.writes+rs.length := by
  induction rs generalizing start with
  | nil => exact ⟨rfl,rfl,le_rfl⟩
  | cons r rs ih =>
    have next := ih (mark start r)
    cases eq : cell size r <;>
      simp only [mark,eq,List.foldl_cons,List.filterMap_cons,List.length_cons] at next ⊢ <;>
      exact ⟨next.1,by omega,by omega⟩

theorem fill_exact (size : Nat) (rs : List (Word A)) :
    (fill size rs).cells=row size rs ∧ (fill size rs).reads=rs.length ∧ (fill size rs).writes≤rs.length := by
  simpa only [fill,row,NativeMergePointers.scatter,Nat.zero_add] using marked rs ⟨Vector.replicate size none,0,0⟩

theorem local_work (size : Nat) (rs : List (Word A)) :
    let out := fill size rs
    size+out.reads+out.writes≤size+2*rs.length := by
  obtain ⟨_,eq,le⟩ := fill_exact size rs
  dsimp only
  omega

theorem bucket_work (count : Nat) (real : A→Bool) (rs : List (Word A)) :
    ((List.finRange count).map (fun i => ((partition count real rs).get i).length)).sum≤rs.length :=
  (NativeBucketVolume.bucket_mass _ _).trans (List.length_filter_le ..)

/-- The original raw root roster is available before constructing its
job, including roots which have no registered callback at all. -/
theorem root_read (i : Fin D.count) (x : Site ((family).trees i.val)) :
    let words := (bank q p D δ ε).get i
    let tape := fill (2^NativeColdLeaves.width ((family).trees i.val)) words
    NativeColdGeometry.read tape.cells (rank x)=NativeFiberJobs.handle (family) (T) i x := by
  intro words tape
  let aidx := NativeColdLeaves.address ((family).trees i.val) x
  have key (a : H) : (aidx,a)∈words.filterMap (cell (2^NativeColdLeaves.width ((family).trees i.val))) ↔
      NativeFiberJobs.handle (family) (T) i x=some a := by
    rw [atCell,named_root q p D δ ε]
    constructor
    · rintro ⟨r,seen⟩
      obtain ⟨stream,on,eq⟩ := (member ..).mp seen
      obtain ⟨listed,moved⟩ := (NativeSoftBodyHandleOffsets.stream_exact ..).mp stream
      exact ⟨listed,on,moved.symm.trans (Prod.ext eq rfl)⟩
    · rintro ⟨listed,on,eq⟩
      exact ⟨i.val,(member ..).mpr ⟨(NativeSoftBodyHandleOffsets.stream_exact ..).mpr ⟨listed,eq.symm⟩,on,rfl⟩⟩
  have range : rank x<2^NativeColdLeaves.width ((family).trees i.val) := aidx.isLt
  unfold NativeColdGeometry.read
  rw [dite_eq_left range]
  change (fill _ words).cells.get aidx=_
  rw [(fill_exact ..).1]
  cases known : NativeFiberJobs.handle (family) (T) i x with
  | some a =>
    apply NativeMergePointers.scatter_read _ _ _ ((key a).mpr known)
    exact fun other hit => Option.some.inj (((key other).mp hit).symm.trans known)
  | none =>
    cases hit : (row _ words).get aidx with
    | none => rfl
    | some a => have impossible := known.symm.trans ((key a).mp (scatter_origin _ _ _ hit));cases impossible

def index (table : Vector (Option (Nat×Nat)) extent) (encoded : Fin extent) (root height : Nat) : NativeSplitBlocks.Index height :=
  let k := NativeSoftBodyHandleOffsets.read table encoded root (fun _ => 0)
  if h : k<2^height then ⟨k,h⟩ else NativeSplitBase.origin height

/-- A missing or foreign handle may use the array's first slot. The
existing named-key validation rejects it. No raw offer traverses a
symbolic address to compute a fallback rank. -/
def slots (addr : Addressing H extent) (table : Vector (Option (Nat×Nat)) extent)
    (words : Vector (List (Word H)) D.count) (forward : table=NativeSoftBodyHandleOffsets.bank q p D δ ε (micro) addr)
    (reverse : words=bank q p D δ ε) (j : J) (_listed : j∈(L).jobs) :
    NativeColdOffers.Handles H (NativeColdLeaves.width j.original.tree) where
  names := (fill _ (words.get j.root)).cells
  position := fun a => index table (addr.slot a) j.root.val (NativeColdLeaves.width j.original.tree)
  inverse := by
    intro i a found
    rw [(fill_exact ..).1,reverse] at found
    have recorded := scatter_origin _ i a found
    obtain ⟨r,hit⟩ := (atCell _ _ _).mp recorded
    obtain ⟨member_,_,root⟩ := (member ..).mp hit
    obtain ⟨enabled,correct⟩ := (NativeSoftBodyHandleOffsets.stream_exact ..).mp member_
    change r=j.root.val at root
    have cached := NativeSoftBodyHandleOffsets.stored q p D δ ε (micro) addr a enabled
    simp only [index,NativeSoftBodyHandleOffsets.read,forward,cached,←correct,root,i.isLt,↓reduceDIte,↓reduceIte]

theorem slot_names (addr : Addressing H extent) (table : Vector (Option (Nat×Nat)) extent)
    (words : Vector (List (Word H)) D.count) (forward : table=NativeSoftBodyHandleOffsets.bank q p D δ ε (micro) addr)
    (reverse : words=bank q p D δ ε) (j : J) (listed : j∈(L).jobs) :
    (slots q p D δ ε slot addr table words forward reverse j listed).names=(NativeColdMount.slots q p D δ ε slot j listed).names := by
  change (fill _ (words.get j.root)).cells=_
  rw [(fill_exact ..).1,reverse]
  exact names_exact q p D δ ε slot j listed

/-- For all inputs, including offers to foreign and disabled handles,
both implementations write the very same physical bank cell or neither
writes. All measured delivery costs agree as well. -/
theorem deliver [DecidableEq A] (fast ref : NativeColdOffers.Handles A h) (same : fast.names=ref.names)
    (s : NativeColdOffers.Store A B h) (o : WindowExhaustion.Offer A) :
    NativeColdOffers.deliver fast s o=NativeColdOffers.deliver ref s o := by
  by_cases named : ref.names.get (ref.position o.destination)=some o.destination
  · have read : fast.names.get (ref.position o.destination)=some o.destination := same ▸ named
    have id := fast.inverse _ _ read
    simp only [NativeColdOffers.deliver,id,same,named,↓reduceIte]
  · have missing : fast.names.get (fast.position o.destination)≠some o.destination := by
      intro hit
      rw [same] at hit
      exact named ((ref.inverse _ _ hit).symm ▸ hit)
    simp only [NativeColdOffers.deliver,ite_eq_right named,ite_eq_right missing]

end UndirectedSSSP.NativeSoftBodySlotTape
