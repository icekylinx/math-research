import NativeSoftBodyPlacementWords
import NativeSoftBodyMemoryRanks
import NativeMergePointers
import NativeCopiedForest
import NativeMemoryRegistration

/-! A global direct-address directory of numerical root/leaf coordinates.
Every registered memory copy participates in the stable port scatter,
including the virtual tickets that have no callback name. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeSoftBodyHandleOffsets
open scoped NNReal
open NativeCappedForest (ClockTree)
open AffordablePlacement (span Container front)
open OrderedCuts (rank)
open NativePhysicalExtremes (Position)
open NativeSoftBodyPhysicalRanks (Input reference)
open NativeMemoryJobs (Forest Handle capacity)
open NativeGroupedSolve (geometry Parameters)
open ExecutableFrontend (InputEdges SourceMask)

structure Tables where
  oldRanks : Array Nat
  laneTicks : Array NativeSoftBodyLaneTicks.Word

def tables (t : ClockTree) : Tables := ⟨NativeSoftBodyPlacementWords.ranks t,NativeSoftBodyLaneTicks.table t⟩

def shared (count : Nat) (trees : Nat→ClockTree) : Nat→Tables :=
  let bank := Vector.ofFn fun i : Fin count => tables (trees i.val)
  fun i => if fits : i<count then bank.get ⟨i,fits⟩ else tables (trees i)

theorem shared_exact (count : Nat) (trees : Nat→ClockTree) (i : Nat) : shared count trees i=tables (trees i) := by
  unfold shared
  split <;> first | exact Vector.getElem_ofFn _ | rfl

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε ν : ℝ)
local notation "H" => Handle q D
local notation "old" => NativeMemoryJobs.oldTrees q p D δ
local notation "whereAt" => NativeMemoryJobs.start q p D δ
local notation "target" => NativeMemoryJobs.targets q p D δ ε
local notation "G" => geometry q p
local notation "M" => NativeBodyMemory.fromGeometry (G)
local notation "T" => NativeRoles.table (G)
local notation "listed" => NativeMemoryJobs.orderedRoster q p D
local notation "lanes" => NativeSoftBodyMemoryRanks.laneTree q p D δ ν
local notation "isVirtual" => NativeSoftBodyMemoryRanks.virtual q p D δ ν
local notation "req" => NativeMemoryJobs.request q p D δ ε ν
local notation "pool" => NativeMemoryJobs.requests q p D δ ε ν
local notation "frame" => NativeMemoryJobs.frames q p D δ ε ν

structure Generator {A : Type} (trees : Nat→ClockTree) (home : A→Nat) where
  input : (a : A)→Input (rank.lpack (trees (home a))) (span (trees (home a))+1)

private theorem encode {t : ClockTree} (tab : Tables) (eq : tab=tables t) (entry : Nat) (orig : MarkTree.Site t)
    (entered : entry=front (Container.leaf orig)) (move : NativeSoftBodyPlacementWords.Words) (z : Position t)
    (word : move=NativeSoftBodyPlacementWords.Words.ofPosition z) (source : NativeScopedPlacements.anchor z=orig)
    (a : NativeCopiedRows.Copy k (2*c)) (ν : ℝ) :
    let id := tab.oldRanks[entry]?.getD 0
    let code := NativeLaneAnchors.code a
    (⟨16*id+code.val,NativeSoftBodyLaneTicks.lookup tab.laneTicks move.tick code,(move.move==some false) && a.role.role.real,
        move.move.isSome⟩ : NativeSoftBodyLaneInputs.Words)=NativeSoftBodyLaneInputs.erase
        (reference (fun x=>NativePassiveForest.virtual (rank x)) (NativeLaneAnchors.lift ν z code)) := by
  subst tab;subst move;subst entry
  simp only [tables,NativeSoftBodyPlacementWords.rankAt]
  rw [←source]
  exact NativeSoftBodyLaneInputs.actual ν z a

private theorem erase_inj {u v : Input n width} (same : NativeSoftBodyLaneInputs.erase u=NativeSoftBodyLaneInputs.erase v) : u=v := by
  cases u;cases v
  simpa only [NativeSoftBodyLaneInputs.erase,NativeSoftBodyLaneInputs.Words.mk.injEq,Input.mk.injEq,Fin.ext_iff] using same

def generate : {gen : Generator (lanes) (fun (a : H)=>(whereAt a).tree) //
    ∀a,gen.input a=reference (isVirtual) ((req) a).position} := by
  let leaves := NativeMemorySparsePlan.entries (whereAt)
  let directory := shared D.count (old)
  let words := NativeSoftBodyPlacementWords.withEntries (T) (M) ε (whereAt) (NativeMemoryJobs.roster q p D) D.count leaves
  let word (a : H) : NativeSoftBodyLaneInputs.Words :=
    let entry := (leaves.get a.role.index).get a.slot
    let tab := directory ((whereAt) a).tree
    let move := words a
    let lane := NativeLaneAnchors.code a
    ⟨16*(tab.oldRanks[entry]?.getD 0)+lane.val,NativeSoftBodyLaneTicks.lookup tab.laneTicks move.tick lane,
      (move.move==some false) && a.role.role.real,move.move.isSome⟩
  have accurate (a : H) : word a=NativeSoftBodyLaneInputs.erase (reference (isVirtual) ((req) a).position) :=
    encode _ (shared_exact _ _ _) _ _ (NativeMemorySparsePlan.entry (whereAt) a) _ _
      (NativeSoftBodyPlacementWords.plan_exact (T) (M) ε (whereAt) _ D.count (NativeMemoryJobs.height q p D δ) a)
      ((target) a).source a ν
  let input (a : H) : Input (rank.lpack ((lanes) ((whereAt) a).tree)) (span ((lanes) ((whereAt) a).tree)+1) :=
    let w := word a
    let ref := reference (isVirtual) ((req) a).position
    ⟨⟨w.id,by change (word a).id < _;rw [accurate a];exact ref.id.isLt⟩,
      ⟨w.tick,by change (word a).tick < _;rw [accurate a];exact ref.tick.isLt⟩,w.rearReal,w.moved⟩
  refine ⟨⟨input⟩,fun a => ?_⟩
  exact erase_inj (accurate a)

section Routing
variable {A : Type} {trees : Nat→ClockTree}
structure Row (A : Type) (trees : Nat→ClockTree) where
  handle : A
  root : Nat
  input : Input (rank.lpack (trees root)) (span (trees root)+1)

def atRoot (i : Nat) (row : Row A trees) : Option (A×Input (rank.lpack (trees i)) (span (trees i)+1)) :=
  if same : row.root=i then some ⟨row.handle,same ▸ row.input⟩ else none

def bins (count : Nat) (rows : List (Row A trees)) :=
  BusinessIndex.bucketed (fun r : Row A trees => NativeLaneForest.rootKey count r.root) rows

def localRows (bank : Vector (List (Row A trees)) count) (i : Fin count) := (bank.get i).filterMap (atRoot i.val)

def rows (xs : List A) (home : A→Nat) (gen : Generator trees home) := xs.map fun a => (⟨a,home a,gen.input a⟩ : Row A trees)

private theorem rootListed (i : Fin count) (row : Row A trees) :
    NativeLaneForest.rootKey count row.root=some i ↔ row.root=i.val := by
  simp only [NativeLaneForest.rootKey];split
  · simp only [Option.some.injEq,Fin.ext_iff]
  · constructor
    · intro h;contradiction
    · intro h;have := i.isLt;omega

private theorem localList (i : Fin count) (xs : List (Row A trees)) :
    localRows (bins count xs) i=xs.filterMap (atRoot i.val) := by
  simp only [localRows,bins,BusinessIndex.bucketed_at]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hit : x.root=i.val
    · simp only [(rootListed i x).mpr hit,List.filter_cons,decide_true,ite_true,List.filterMap_cons,ih]
    · simp only [not_congr (rootListed i x) |>.mpr hit,List.filter_cons,decide_false,Bool.false_eq_true,ite_false,List.filterMap_cons,
      atRoot,dite_eq_right hit,ih]

private theorem localAt (i : Fin count) (xs : List A) (home : A→Nat) (gen : Generator trees home)
    (a : A) (e : Input (rank.lpack (trees i.val)) (span (trees i.val)+1)) :
    (a,e)∈localRows (bins count (rows xs home gen)) i ↔ a∈xs ∧ ∃h:home a=i.val, h ▸ gen.input a=e := by
  rw [localList]
  constructor
  · intro found
    obtain ⟨r,used,hit⟩ := List.mem_filterMap.mp found
    obtain ⟨a',mem,rfl⟩ := List.mem_map.mp used
    unfold atRoot at hit
    split at hit
    · rename_i same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact ⟨mem,same,rfl⟩
    · contradiction
  · rintro ⟨mem,h,rfl⟩
    exact List.mem_filterMap.mpr ⟨_,List.mem_map.mpr ⟨a,mem,rfl⟩,by simp [atRoot,h]⟩

private theorem referenceList (i : Fin count) (xs : List A) (home : A→Nat) (gen : Generator trees home)
    (pos : (a : A)→Position (trees (home a))) (virt : (k : Nat)→MarkTree.Site (trees k)→Bool)
    (word : ∀a,gen.input a=reference (virt (home a)) (pos a)) :
    (localRows (bins count (rows xs home gen)) i).map Prod.snd=
      (NativeLaneForest.localRows count (xs.map fun a => (⟨home a,pos a⟩ : NativeLaneForest.Request trees)) i.val).map (reference (virt i.val)) := by
  rw [localList]
  simp only [NativeLaneForest.localRows,dite_eq_left i.isLt,NativeLaneForest.bins,BusinessIndex.bucketed_at]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have test : NativeLaneForest.rootKey count (home x)=some i ↔ home x=i.val := rootListed i ⟨x,home x,gen.input x⟩
    simp only [rows,List.map_cons,List.filter_cons,List.filterMap_cons] at ih ⊢
    by_cases same : home x=i.val
    · have transport (j k : Nat) (h : j=k) (v : Position (trees j)) :
          (h ▸ reference (virt j) v : Input (rank.lpack (trees k)) (span (trees k)+1))=reference (virt k) (h ▸ v) := by cases h;rfl
      simp only [test.mpr same,decide_true,ite_true,List.filterMap_cons,atRoot,dite_eq_left same,List.map_cons,ih,List.cons.injEq,and_true]
      rw [word,transport (home x) i.val same]
    · simp only [atRoot,dite_eq_right same,not_congr test |>.mpr same,decide_false,Bool.false_eq_true,ite_false,ih]

end Routing

local notation "point" => NativeMemoryJobs.clock q p D δ ε ν
local notation "home" => fun (a : H) => ((whereAt) a).tree
local notation "gen" => (generate q p D δ ε ν).val
local notation "grouped" => bins D.count (rows (listed) (home) (gen))

private theorem order_inputs (i : Fin D.count) : (localRows (grouped) i).map Prod.snd=
    (NativeLaneForest.localRows D.count (pool) i.val).map (reference (isVirtual)) :=
  referenceList i (listed) (home) (gen) (fun a => ((req) a).position) (fun _ x => isVirtual x) (generate q p D δ ε ν).property

def output (r : Fin D.count) (atR : List (H×Input (rank.lpack ((lanes) r.val)) (span ((lanes) r.val)+1))) :=
  let dir := NativeSoftBodyPhysicalRanks.build (NativeSoftBodyFrameRanks.table ((frame) r.val)) (atR.map Prod.snd)
  atR.map fun (a,x) => (a,(r.val,NativeSoftBodyPhysicalRanks.lookup dir x))

def stream :=
  let buckets := grouped
  (List.finRange D.count).flatMap fun r => output q p D δ ε ν r (localRows buckets r)

private theorem site_inside (a : H) (member : a∈listed) : ((home) a)<D.count :=
  NativeMemoryJobs.root_valid q p D δ a ((NativeMemoryJobs.roster_exact q p D a).mp ((NativeMemoryJobs.orderedRoster_members q p D a).mp member)).2

theorem stream_exact (a : H) (word : Nat×Nat) :
    (a,word)∈stream q p D δ ε ν ↔ a∈listed ∧ word=OrderedCuts.original ((point) a) := by
  constructor
  · intro hit
    obtain ⟨i,_,found⟩ := List.mem_flatMap.mp hit
    obtain ⟨⟨b,k⟩,used,equal⟩ := List.mem_map.mp found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    obtain ⟨member,h,typed⟩ := (localAt i (listed) (home) (gen) b k).mp used
    refine ⟨member,?_⟩
    have transport (r : Nat) (i : Fin D.count) (h : r=i.val) (v : Input (rank.lpack ((lanes) r)) (span ((lanes) r)+1)) :
        NativeSoftBodyPhysicalRanks.lookup
          (NativeSoftBodyPhysicalRanks.build (NativeSoftBodyFrameRanks.table ((frame) i.val))
            ((NativeLaneForest.localRows D.count (pool) i.val).map (reference (isVirtual)))) (h ▸ v)=
          NativeSoftBodyPhysicalRanks.lookup
            (NativeSoftBodyPhysicalRanks.build (NativeSoftBodyFrameRanks.table ((frame) r))
              ((NativeLaneForest.localRows D.count (pool) r).map (reference (isVirtual)))) v := by subst r;rfl
    rw [←typed,order_inputs,transport, (generate q p D δ ε ν).property]
    exact Prod.ext h.symm (NativeSoftBodyMemoryRanks.actual q p D δ ε ν b member)
  · rintro ⟨mem,rfl⟩
    let i : Fin D.count := ⟨(home) a,site_inside q p D δ a mem⟩
    refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨(a,(gen).input a),?_,?_⟩⟩
    · exact (localAt i (listed) (home) (gen) a _).mpr ⟨mem,rfl,rfl⟩
    · dsimp only
      rw [order_inputs,(generate q p D δ ε ν).property]
      exact Prod.ext rfl (Prod.ext rfl (NativeSoftBodyMemoryRanks.actual q p D δ ε ν a mem))

open IndexedPassiveRetirement (Addressing)

def bank (addr : Addressing H extent) := NativeMergePointers.scatter ((stream q p D δ ε ν).map (fun (a,w) => (addr.slot a,w)))

theorem stored (addr : Addressing H extent) (a : H) (member : a∈listed) :
    (bank q p D δ ε ν addr).get (addr.slot a)=some (OrderedCuts.original ((point) a)) := by
  apply NativeMergePointers.scatter_read
  · exact List.mem_map.mpr ⟨(a,_),(stream_exact q p D δ ε ν ..).mpr ⟨member,rfl⟩,rfl⟩
  · rintro w hit
    obtain ⟨⟨b,v⟩,found,same⟩ := List.mem_map.mp hit
    obtain ⟨slot,rfl⟩ := Prod.mk.inj same
    obtain rfl := addr.slot_injective slot
    exact ((stream_exact q p D δ ε ν ..).mp found).2

private theorem fromScatter (xs : List (Fin k×A)) (tab : Vector (Option A) k) (i : Fin k) (a : A)
    (read : (xs.foldl NativeMergePointers.write tab).get i=some a) : tab.get i=some a ∨ (i,a)∈xs := by
  induction xs generalizing tab with
  | nil => exact .inl read
  | cons entry xs ih =>
    rcases ih (NativeMergePointers.write tab entry) read with head|tail
    · rw [NativeMergePointers.write_read] at head
      split at head
      · rename_i same
        exact .inr (List.mem_cons.mpr (.inl (Prod.ext same (Option.some.inj head)).symm))
      · exact .inl head
    · exact .inr (List.mem_cons_of_mem _ tail)

theorem sound (addr : Addressing H extent) (a : H) (w : Nat×Nat) (found :
    (bank q p D δ ε ν addr).get (addr.slot a)=some w) : w=OrderedCuts.original ((point) a) := by
  rcases fromScatter _ _ _ _ found with blank|added
  · change (Vector.replicate extent (none : Option (Nat×Nat))).get (addr.slot a)=some w at blank
    simp [Vector.get] at blank
  · obtain ⟨⟨b,v⟩,issued,eq⟩ := List.mem_map.mp added
    obtain ⟨slot,rfl⟩ := Prod.mk.inj eq
    obtain rfl := addr.slot_injective slot
    exact ((stream_exact q p D δ ε ν ..).mp issued).2

def read (table : Vector (Option (Nat×Nat)) extent) (encoded : Fin extent) (root : Nat) (fallback : Unit→Nat) :=
  match table.get encoded with
  | some (r,k) => if r=root then k else 0
  | none => fallback ()

private theorem first (t : ClockTree) : rank (MarkTree.root t)=0 := by induction t with | vertex => rfl | join _ _ _ ih _ => exact ih

private theorem coordinate {trees : Nat→ClockTree} (atPoint : A→OrderedCuts.Location trees) (a : A) (i : Nat) :
    (if (atPoint a).tree=i then rank (atPoint a).site else 0)=
    rank (if h : (atPoint a).tree=i then ((congrArg trees h) ▸ (atPoint a).site) else MarkTree.root (trees i)) := by
  split <;> rename_i equal
  · have changeRoot (j k : Nat) (h : j=k) (x : MarkTree.Site (trees j)) :
        rank x=rank ((congrArg trees h) ▸ x) := by cases h;rfl
    exact changeRoot _ _ equal _
  · simp [first]

local notation "micro" => NativeMemoryRegistration.micro q
variable (slot : Fin (capacity q D))
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

private theorem jobRank (j : J) (issued : j∈(L).jobs) (a : H) :
    (if (NativeMemoryJobs.clock q p D δ ε (micro) a).tree=j.root.val then rank (NativeMemoryJobs.clock q p D δ ε (micro) a).site else 0)=rank (j.original.location.address a) := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp issued
  obtain ⟨sites,exists_,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  exact coordinate (NativeMemoryJobs.clock q p D δ ε (micro)) a i.val

theorem read_job (addr : Addressing H extent) (table : Vector (Option (Nat×Nat)) extent)
    (built : table=bank q p D δ ε (micro) addr) (j : J) (issued : j∈(L).jobs) (a : H)
    (fallback : Unit→Nat) (correct : fallback ()=rank (j.original.location.address a)) :
    read table (addr.slot a) j.root.val fallback=rank (j.original.location.address a) := by
  unfold read
  cases found : table.get (addr.slot a) with
  | none => exact correct
  | some w =>
    subst table
    rw [sound q p D δ ε (micro) addr a w found]
    exact jobRank q p D δ ε slot j issued a

end UndirectedSSSP.NativeSoftBodyHandleOffsets
