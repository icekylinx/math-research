import NativeGraftSourceSchedule
import NativeGraftedNames
import NativeCallbackLeaves
import NativeMemoryJobs
import NativeFiberGatePrices
import NativeGraftSourceRows
import NativeGraftSourceDirectory
import NativeCallbackSourceCache
import NativeCallbackSourceStream
import NativeSourceRowBuckets

/-! The final positive, individually named forest consumed by the memory
executor. All roots share one actual fee table. Within an old leaf,
one indexed callback is allocated for each emitted role occurrence. -/

noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryGraft
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Zone Root Forest)
open NativeGraftedNames (Book Directory)
open NativeCallbackLeaves (Slot)
open NativeZeroGraft (Shell plain item)
open NativeCappedForest (ClockTree)
open NativeRoles (Address)
open NativeOldFibers (leaves)
open NativeOldRegistration (base)
open MarkTree (Site)
open OrderedCuts (rank Location)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
structure Fees (q : mask.Quotient) (ε : ℝ≥0) where
  values : Vector ℝ (8*q.addresses.size)
  actual : values=NativeFiberGatePrices.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))
    ε (NativeRadialCompiler.parameters q.addresses.size).guard 1

def prices (q : mask.Quotient) (ε : ℝ≥0) : Fees q ε :=
  ⟨NativeFiberGatePrices.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))
    ε (NativeRadialCompiler.parameters q.addresses.size).guard 1,rfl⟩

def Fees.charge (f : Fees q ε) (names : List (Address N)) : ℝ :=
  names.foldr (fun a rest => min (f.values.get (NativeOldRegistration.base a).index) rest) 1

theorem Fees.charge_eq (f : Fees q ε) (names : List (Address N)) :
    f.charge names=NativeFiberGatePrices.price G ε (P).guard 1 names := by
  rcases f with ⟨values,actual⟩
  subst values
  rfl

theorem Fees.positive (f : Fees q ε) (eps : 0<ε) (names : List (Address N)) : 0<f.charge names := by
  rw [f.charge_eq]
  exact NativeFiberGatePrices.positive G ε (P).guard 1 (by norm_num) (NativeGroupedSolve.positive q)
    (by exact_mod_cast eps) (by norm_num [NativeRadialCompiler.parameters]) names

def row (f : Fees q ε) (one : Book b) (j : Nat) : Slot N :=
  let names := one.names.toArray[j]?.getD []
  ⟨names.toArray,f.charge names⟩

theorem names_at (f : Fees q ε) (one : Book b) (u : Site one.root.tree) :
    (row f one (rank u)).names=(one.atLeaf u).toArray := by
  have fits : rank u<one.names.toArray.size := by simpa only [Vector.size_toArray] using OrderedCuts.rank_lt u
  simp only [row,Array.getElem?_eq_getElem fits,Option.getD_some]
  rfl

structure Piece (f : Fees q ε) (b : Bank q limit p index ε) where
  book : Book b
  shell : Shell (Slot N)
  placed : shell=(NativeCallbackLeaves.number (row f book) book.root.tree 0).2
  tree : ClockTree
  built : tree=NativeCallbackLeaves.output shell

def install (f : Fees q ε) (one : Book b) : Piece f b :=
  let shell := (NativeCallbackLeaves.number (row f one) one.root.tree 0).2
  ⟨one,shell,rfl,NativeCallbackLeaves.output shell,rfl⟩

variable {fees : Fees q ε}
def Piece.name (z : Piece fees b) (u : Site z.tree) : Option (Address N) :=
  NativeCallbackLeaves.name z.shell (z.built ▸ u)

def Piece.source (z : Piece fees b) : Site z.tree→Option (Vertex q) := by
  obtain ⟨one,shell,placed,t,built⟩ := z
  subst t
  subst shell
  exact NativeCallbackOrigins.read (row fees one) (NativeGraftSourceRows.sources one) one.root.tree 0

theorem Piece.hierarchy (z : Piece fees b) : OrderedCuts.Hierarchy z.tree := by
  rw [z.built]
  exact NativeZeroGraft.hierarchy Slot.tree (fun s => NativeFiberRefinement.ordered s.price _) z.shell none

theorem Piece.positive (z : Piece fees b) (eps : 0<ε) (old : CompleteNativeGrid.PositiveWidths z.book.root.tree) :
    CompleteNativeGrid.PositiveWidths z.tree := by
  rw [z.built,z.placed]
  apply NativeCallbackLeaves.positive_at _ none trivial (NativeCallbackLeaves.positive _ _ 0 old)
  intro a seen
  obtain ⟨j,rfl⟩ := NativeCallbackLeaves.numbers _ _ 0 a seen
  exact fees.positive eps _

theorem Piece.includes (z : Piece fees b) (u : Site z.book.root.tree) (a : Address N) (held : a∈z.book.atLeaf u) :
    ∃y : Site z.tree,z.name y=some a := by
  rcases z with ⟨one,shell,placed,t,built⟩
  subst t
  subst shell
  let shell := (NativeCallbackLeaves.number (row fees one) one.root.tree 0).2
  let start := NativeCallbackLeaves.anchor (row fees one) one.root.tree 0 u
  have same : (item shell start).names=(one.atLeaf u).toArray := by
    rw [show item shell start=row fees one (0+rank u) from NativeCallbackLeaves.indexed _ _ 0 u,
      Nat.zero_add,names_at]
  have hit : a∈(item shell start).names := same ▸ (by simpa using held)
  obtain ⟨j,low,eq⟩ := Array.mem_iff_getElem.mp hit
  let id : Fin (item shell start).names.size := ⟨j,low⟩
  exact ⟨NativeCallbackLeaves.location shell start id,(NativeCallbackLeaves.name_at shell start id).trans (congrArg some eq)⟩

def optTree : Option (Piece fees b)→ClockTree
  | none => .vertex false
  | some z => z.tree

def optName : (p : Option (Piece fees b))→Site (optTree p)→Option (Address N)
  | none,_ => none
  | some z,u => z.name u

def optSource : (z : Option (Piece fees b))→Site (optTree z)→Option (Vertex q)
  | none,_ => none
  | some z,u => z.source u

def Piece.sourceCells (z : Piece fees b) : Array (Option (Vertex q)) :=
  NativeCallbackSourceCache.prepare (row fees z.book) (NativeGraftSourceDirectory.sources z.book) z.book.root.tree 0

theorem Piece.sourceCells_read (z : Piece fees b) (u : Site z.tree) :
    z.sourceCells[rank u]?=some (z.source u) := by
  rcases z with ⟨one,shell,placed,t,built⟩
  subst t
  subst shell
  change (NativeCallbackSourceCache.prepare (row fees one) (NativeGraftSourceDirectory.sources one)
    one.root.tree 0)[rank u]?=some (NativeCallbackOrigins.read (row fees one) (NativeGraftSourceRows.sources one) one.root.tree 0 u)
  rw [show NativeGraftSourceDirectory.sources one=NativeGraftSourceRows.sources one from
    funext (NativeGraftSourceDirectory.exact one)]
  exact NativeCallbackSourceCache.actual _ _ _ _ _

theorem Piece.sourceCells_size (z : Piece fees b) : z.sourceCells.size=rank.lpack z.tree := by
  rcases z with ⟨one,shell,placed,t,built⟩
  subst t
  subst shell
  exact NativeCallbackSourceCache.volume _ _ _ _

def optSourceCells : Option (Piece fees b) → Array (Option (Vertex q))
  | none => #[]
  | some z => z.sourceCells

theorem optSourceCells_read (z : Option (Piece fees b)) (u : Site (optTree z)) :
    (optSourceCells z)[rank u]?.join=optSource z u := by
  cases z with
  | none => cases u; rfl
  | some z =>
    change Site z.tree at u
    change z.sourceCells[rank u]?.join=z.source u
    rw [Piece.sourceCells_read]
    rfl

abbrev sourceCount (q : mask.Quotient) :=
  (NativeRadialCompiler.referenceGraph q).reference.index.size+4*(8*q.addresses.size)+4*(8*q.addresses.size)

def physicalOrder (q : mask.Quotient) (limit : Nat) : List (Fin (sourceCount q+1)) :=
  ((NativePhysicalPreorder.run (NativeIntegerRouting.state (NativeShadowMerge.records q limit))).sites.map Fin.castSucc)++
    [Fin.last (sourceCount q)]

theorem physicalOrder_perm (q : mask.Quotient) (limit : Nat) :
    (physicalOrder q limit).Perm (List.finRange (sourceCount q+1)) := by
  have original := NativePhysicalPreorder.partition (NativeIntegerRouting.state (NativeShadowMerge.records q limit))
    (NativeIntegerRouting.good (NativeShadowMerge.records q limit)) (NativeRecordLegs.edges q limit)
  rw [List.finRange_succ_last]
  exact (original.map Fin.castSucc).append_right _

theorem Piece.source_named (z : Piece fees b) (u : Site z.tree) :
    (z.source u).map (role q)=z.name u := by
  rcases z with ⟨one,shell,placed,t,built⟩
  subst t
  subst shell
  apply NativeCallbackOrigins.named _ (NativeGraftSourceRows.sources one) (role q) _ one.root.tree 0 u
  intro j
  have same := NativeGraftSourceDirectory.named one j
  rw [NativeGraftSourceDirectory.exact] at same
  exact same

def Piece.sourceRows (z : Piece fees b) : List (Address q.addresses.size × Fin (sourceCount q+1)) :=
  NativeCallbackSourceStream.records (role q) (fun v => (NativeShadowGroups.embed q v).castSucc) z.sourceCells

theorem Piece.sourceRows_eq (z : Piece fees b) :
    z.sourceRows=(leaves z.tree).flatMap (fun u => (z.name u).toList.map
      (fun a => (base a,((z.source u).map (fun v => (NativeShadowGroups.embed q v).castSucc)).getD (Fin.last (sourceCount q))))) := by
  unfold Piece.sourceRows NativeCallbackSourceStream.records
  rw [NativeCallbackSourceStream.array_stream z.tree z.sourceCells z.source z.sourceCells_size z.sourceCells_read,
    List.filterMap_map]
  change (leaves z.tree).filterMap (fun u => (z.source u).map (fun v => (base (role q v),(NativeShadowGroups.embed q v).castSucc)))=_
  rw [NativeCallbackSourceStream.optional (leaves z.tree) z.source (role q)
    (fun v => (NativeShadowGroups.embed q v).castSucc) (Fin.last (sourceCount q))]
  apply List.flatMap_congr
  intro u _
  rw [Piece.source_named]

structure Output (f : Forest b) (d : Directory b f) (fees : Fees q ε) where
  roots : Array (Piece fees b)
  stored : roots=d.store.map (install fees)

def compile (f : Forest b) (d : Directory b f) (fees : Fees q ε) : Output f d fees :=
  ⟨d.store.map (install fees),rfl⟩

variable {f : Forest b} {d : Directory b f} (out : Output f d fees)

theorem Output.get (i : Fin f.roots.size) :
    out.roots[i.val]?=some (install fees (NativeGraftedNames.book f.roots[i])) := by
  rw [out.stored,Array.getElem?_map,NativeGraftedNames.get d i]
  rfl

def Output.sourceCells : Array (Array (Option (Vertex q))) := out.roots.map Piece.sourceCells

def Output.sourceOrdinal : Nat → Nat → Fin (sourceCount q+1) :=
  let stored := out.sourceCells
  fun i j => (((stored[i]?.getD #[])[j]?.join).map
    (fun v => (NativeShadowGroups.embed q v).castSucc)).getD (Fin.last (sourceCount q))

theorem Output.sourceOrdinal_at (i : Nat) (u : Site (optTree out.roots[i]?)) :
    out.sourceOrdinal i (rank u)=((optSource out.roots[i]? u).map
      (fun v => (NativeShadowGroups.embed q v).castSucc)).getD (Fin.last (sourceCount q)) := by
  unfold Output.sourceOrdinal Output.sourceCells
  rw [Array.getElem?_map]
  have eq : ((out.roots[i]?.map Piece.sourceCells).getD #[])=optSourceCells out.roots[i]? := by
    cases out.roots[i]? <;> rfl
  rw [eq,optSourceCells_read]


def Output.sourceRows : List (Address q.addresses.size × Fin (sourceCount q+1)) :=
  let stored := out.roots.map Piece.sourceRows
  (List.range f.roots.size).flatMap (fun i => stored[i]?.getD [])

def Output.sourceFunction : (i : Nat) → Site (optTree out.roots[i]?) → Fin (sourceCount q+1) :=
  fun i u => out.sourceOrdinal i (rank u)

theorem Output.sourceRows_at (i : Nat) :
    ((out.roots[i]?.map Piece.sourceRows).getD [])=
      (leaves (optTree out.roots[i]?)).flatMap (fun u => (optName out.roots[i]? u).toList.map
        (fun a => (base a,out.sourceFunction i u))) := by
  simp only [Output.sourceFunction]
  simp_rw [out.sourceOrdinal_at]
  cases hit : out.roots[i]? with
  | none => simp [optTree,optName,leaves]
  | some z => exact z.sourceRows_eq

theorem Output.sourceRows_eq :
    out.sourceRows=(NativeOldFibers.emitted f.roots.size (NativeMarkedFiberJobs.marks
      (fun i => optName out.roots[i]?))).map (fun row => (row.1,out.sourceFunction row.2.tree row.2.site)) := by
  unfold Output.sourceRows NativeOldFibers.emitted
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  rw [Array.getElem?_map,out.sourceRows_at]
  simp only [NativeOldFibers.atRoot,NativeMarkedFiberJobs.marks,List.map_flatMap,List.map_map,Function.comp_def]

def Output.sourceCopies : Address q.addresses.size → Nat → Fin (sourceCount q+1) :=
  NativeSourceRowBuckets.reader out.sourceRows (out.sourceFunction 0 (NativeGraftedNames.first _))

theorem Output.sourceCopies_at
    (a : NativeCopiedRows.Copy q.addresses.size (NativeMarkedFiberJobs.slots f.roots.size
      (fun i => optName out.roots[i]?))) :
    out.sourceCopies a.role a.slot.val=
      let loc := NativeMarkedFiberJobs.location f.roots.size (fun i => optName out.roots[i]?)
        ⟨0,NativeGraftedNames.first _⟩ a
      out.sourceFunction loc.tree loc.site := by
  exact NativeSourceRowBuckets.actual f.roots.size (fun i => optName out.roots[i]?)
    ⟨0,NativeGraftedNames.first _⟩ (fun loc => out.sourceFunction loc.tree loc.site) out.sourceRows out.sourceRows_eq a

def Output.forest (eps : 0<ε) : NativeMemoryJobs.Forest N :=
  let lookup := out.sourceOrdinal
  let trees := fun i => optTree out.roots[i]?
  let names : NativeMarkedFiberJobs.Anchors N trees := fun i => optName out.roots[i]?
  let fallback : Location trees := ⟨0,NativeGraftedNames.first _⟩
  let source : (i : Nat)→Site (trees i)→Fin (sourceCount q+1) := fun i u => lookup i (rank u)
  let copied := out.sourceCopies
  { count := f.roots.size
    trees := trees
    names := names
    fallback := fallback
    shapes := fun i => by
      change OrderedCuts.Hierarchy (optTree out.roots[i.val]?)
      rw [out.get i]
      exact (install fees (NativeGraftedNames.book f.roots[i])).hierarchy
    positive := fun i => by
      change CompleteNativeGrid.PositiveWidths (optTree out.roots[i.val]?)
      rw [out.get i]
      exact (install fees (NativeGraftedNames.book f.roots[i])).positive eps (f.roots[i].positive eps (f.member i))
    sourceLimit := limit
    sourceFactor := ε
    sourceCount := sourceCount q
    source := source
    sourceOrdinal := lookup
    sourceNumbered := fun _ _ => rfl
    sourceCopies := copied
    sourceCopied := fun a => out.sourceCopies_at a
    preorder := NativeGraftSourceSchedule.order b
    complete := NativeGraftSourceSchedule.complete b }

theorem Output.source_original (eps : 0<ε) (i : Nat) (u : Site ((out.forest eps).trees i)) :
    (out.forest eps).source i u=((optSource out.roots[i]? u).map
      (fun v => (NativeShadowGroups.embed q v).castSucc)).getD (Fin.last (sourceCount q)) :=
  out.sourceOrdinal_at i u

theorem Output.mode (eps : 0<ε) (v : Vertex q) :
    ∃(r : Fin (out.forest eps).count) (x : Site ((out.forest eps).trees r.val)),(out.forest eps).names r.val x=some (role q v) := by
  obtain ⟨i,u,inside⟩ := f.find v
  let old := NativeGraftedNames.book f.roots[i]
  have held := old.mark u v inside
  obtain ⟨y,tag⟩ := (install fees old).includes (f.roots[i].site u v) (role q v) held
  have transport (slot : Option (Piece fees b)) (z : Piece fees b) (read : slot=some z) (y : Site z.tree) (tag : z.name y=some (role q v)) :
      ∃x : Site (optTree slot),optName slot x=some (role q v) := by cases read;exact ⟨y,tag⟩
  exact ⟨i,transport _ _ (out.get i) y tag⟩

theorem Output.role (eps : 0<ε) (a : Address N) :
    ∃(r : Fin (out.forest eps).count) (x : Site ((out.forest eps).trees r.val)),(out.forest eps).names r.val x=some a := by
  let v := NativeWideBlocks.index (⟨a.index,.inward,false⟩ : LocalCopies.Copy (8*N))
  have same : NativeWideDefining.role q v=a := by simp only [NativeWideDefining.role,v,NativeWideBlocks.decode_index,NativeRoles.Address.decode_index]
  exact same ▸ out.mode eps v

def run (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) : NativeMemoryJobs.Forest q.addresses.size :=
  let f := NativeGraftedClocks.run q limit ε
  let d := NativeGraftedNames.build f
  let fees := prices q ε
  (compile f d fees).forest eps

theorem all (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) (a : Address q.addresses.size) :
    let D := run q limit ε eps
    ∃(r : Fin D.count) (x : Site (D.trees r.val)),D.names r.val x=some a :=
  (compile _ _ _).role eps a

end UndirectedSSSP.NativeMemoryGraft
