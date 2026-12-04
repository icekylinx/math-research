import NativeGraftedNames
import NativeCallbackLeaves
import NativeMemoryJobs
import NativeFiberGatePrices
import NativeGraftSourceRows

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

def Output.forest (eps : 0<ε) : NativeMemoryJobs.Forest N where
  count := f.roots.size
  trees := fun i => optTree out.roots[i]?
  names := fun i => optName out.roots[i]?
  fallback := ⟨0,NativeGraftedNames.first _⟩
  shapes := fun i => by
    rw [out.get i]
    exact (install fees (NativeGraftedNames.book f.roots[i])).hierarchy
  positive := fun i => by
    rw [out.get i]
    exact (install fees (NativeGraftedNames.book f.roots[i])).positive eps (f.roots[i].positive eps (f.member i))
  sourceLimit := limit
  sourceCount := sourceCount q
  source := fun i u => ((optSource out.roots[i]? u).map
    (fun v => (NativeShadowGroups.embed q v).castSucc)).getD (Fin.last (sourceCount q))
  preorder := physicalOrder q limit
  complete := physicalOrder_perm q limit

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
