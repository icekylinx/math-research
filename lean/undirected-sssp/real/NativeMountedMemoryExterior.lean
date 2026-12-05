import NativeMountedMemoryWriters
import NativeMountedMemoryDirectory
import NativeGraftMoves

/-! An exterior ordinary occurrence dispatches from every occupied
inner copy to the receiver's native copy. The buffered original arc
pays the old shell cut, or activates a strictly later root. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryExterior
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared Operation)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeWideDefining (Vertex role)
open NativeZeroGraft (plain item)
open NativeOrdinaryGraftedService (field address)
open NativeMountedCopyMemory (Piece pieces atRoot)
open NativeGraftMoves (Port)
open NativeMountedMemoryCoverage (Routed)
open NativeMountedMemoryDirectory (Paid copy)
open NativeMountedMemorySlotBounds (label)
open NativeOldRegistration (Demand)
open OrderedCuts (rank permits)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 750000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "par" => NativeRadialCompiler.parameters N
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q par)
local notation "roads" => NativeMountedExteriorInstall.install f eps
local notation "G" => NativeWideRows.edges q 4
local notation "whole" => NativeWideBlocks.bank G (NativeWideRows.mesh q 4) (NativeWideRows.macroRow q)

theorem origin {a : NativeWideDefining.Row q} {o : Operation q} (made : NativeWideDefining.occurrence q a=some o) :
    o.fromPort=NativeWideBlocks.index a.tail ∧ o.toPort=NativeWideBlocks.index a.head ∧
      NativeWideBlocks.price G a=NativeWideRows.outerPrice q 4 o.demand := by
  rcases a with ⟨x,id,y⟩
  cases id with
  | none => contradiction
  | some id =>
    change (if h : _ then some _ else none)=some o at made
    split at made
    · obtain rfl := Option.some.inj made
      exact ⟨rfl,rfl,congrArg OriginalOutput.Edge.weight (Vector.getElem_map _ id.isLt)⟩
    · contradiction

theorem named (v : Vertex q) (x : Port f v) (d : Fin 4) (legal : d∈(field (item f.roots[x.root].shell x.pocket)).digits v) :
    ∃u : Site ((D).trees x.root.val),label fees f eps ⟨x.root.val,u⟩=some (v,d) := by
  let i := x.root
  let r := f.roots[i]
  let old := address r x.pocket v d
  let t := roads r
  have stored := NativeOrdinaryGraftedMetric.contains r x.pocket v d ((NativeGraftedNames.label _ _).mpr x.inside) legal
  obtain ⟨k,atK⟩ := NativeMountedCopySeats.seat fees f eps r old v d (t.emitted ▸ stored)
  let leaf := NativeMountedCopyFibers.place fees t old k
  have tag : NativeMountedCopyFibers.named fees t leaf=some (v,d) :=
    (NativeMountedCopyFibers.original fees t old k).2.trans (congrArg some atK)
  let law := fun p : Piece q => ∃u : Site p.tree,p.mark (rank u)=some (v,d)
  have known : law (NativeMountedCopyMemory.piece fees f eps r (f.member i)) :=
    ⟨_,(NativeMountedCopyMemory.placed fees f eps r (f.member i) leaf).trans tag⟩
  obtain ⟨u,atU⟩ := (congrArg law (NativeMountedCopyMemory.root fees f eps i)).mpr known
  exact ⟨u,atU⟩

theorem across {u v : Vertex q} (x : Port f u) (y : Port f v) (a b : Fin 4)
    (left : a∈(field (item f.roots[x.root].shell x.pocket)).digits u)
    (right : b∈(field (item f.roots[y.root].shell y.pocket)).digits v)
    (after : x.root<y.root) (fee : ℝ) : Paid fees f eps fee (u,a) (v,b) := by
  obtain ⟨l,source⟩ := named fees f eps _ x a left
  obtain ⟨h,target⟩ := named fees f eps _ y b right
  obtain ⟨warm,aAt⟩ := NativeMountedMemoryDirectory.resolves fees f eps (u,a) ⟨x.root.val,l⟩ x.root.isLt source
  obtain ⟨hot,bAt⟩ := NativeMountedMemoryDirectory.resolves fees f eps (v,b) ⟨y.root.val,h⟩ y.root.isLt target
  refine ⟨warm,hot,?_⟩
  rw [aAt,bAt]
  change (if z : x.root.val=y.root.val then _ else decide (x.root.val<y.root.val))=true
  rw [dite_eq_right (ne_of_lt after : x.root.val≠y.root.val)]
  exact decide_eq_true after

theorem turn (row : NativeWideDefining.Row q) (issued : row∈LocalCopies.switches (NativeWideRows.mesh q 4))
    (x : Port f (NativeWideBlocks.index row.tail)) (y : Port f (NativeWideBlocks.index row.head)) (a b : Fin 4)
    (left : a∈(field (item f.roots[x.root].shell x.pocket)).digits (NativeWideBlocks.index row.tail))
    (right : b∈(field (item f.roots[y.root].shell y.pocket)).digits (NativeWideBlocks.index row.head)) :
    Paid fees f eps 0 (NativeWideBlocks.index row.tail,a) (NativeWideBlocks.index row.head,b) := by
  rcases x with ⟨i,u,src⟩
  rcases y with ⟨j,v,dst⟩
  by_cases same : i=j
  · subst j
    obtain ⟨step⟩ := NativeMountedFreeTurns.wide fees f eps f.roots[i] (f.member i) row issued u v src dst a b left right
    exact NativeMountedMemoryDirectory.seated fees f eps i step.from_ step.target step.source step.dest step.forward
  · let x : Port f _ := ⟨i,u,src⟩
    let y : Port f _ := ⟨j,v,dst⟩
    exact across fees f eps x y a b left right (NativeGraftMoves.root_forward f row (List.mem_append_right _ issued) x y same) 0

theorem transition (o : Operation q) (issued : o∈NativeVariableCenters.occurrences q) (x : Port f o.fromPort) (y : Port f o.toPort)
    (d : Fin 4) (legal : d∈(field (item f.roots[x.root].shell x.pocket)).digits o.fromPort)
    (apart : (x.root,rank x.pocket)≠(y.root,rank y.pocket)) : Paid fees f eps (o.demand.fee ε (par).guard T) (o.fromPort,d) (o.toPort,0) := by
  obtain ⟨a,held,built⟩ := List.mem_filterMap.mp issued
  obtain ⟨from_,to_,price⟩ := origin built
  rcases x with ⟨i,u,inside⟩
  rcases y with ⟨j,v,resident⟩
  have aSrc : NativeShadowGroups.embed q (NativeWideBlocks.index a.tail)∈(item f.roots[i].shell u).raw.leaves := from_ ▸ inside
  have aDst : NativeShadowGroups.embed q (NativeWideBlocks.index a.head)∈(item f.roots[j].shell v).raw.leaves := to_ ▸ resident
  let x : Port f o.fromPort := ⟨i,u,inside⟩
  let y : Port f o.toPort := ⟨j,v,resident⟩
  have native := NativeMountedMemoryCoverage.native (item f.roots[j].shell v) o.toPort
  by_cases eq : i=j
  · subst j
    have diff : u≠v := fun same => apart (congrArg (fun w => (i,rank w)) same)
    let r := f.roots[i]
    let t := roads r
    have shell := NativeGraftExterior.exterior r (f.member i) u v a held aSrc aDst (o.demand.fee ε (par).guard T)
      (by rw [price];exact NativePlanningMetric.permitted q (ε:ℝ) ε.coe_nonneg o.demand)
    have fromBin := NativeOrdinaryGraftedMetric.contains r u o.fromPort d ((NativeGraftedNames.label _ _).mpr inside) legal
    have toBin := NativeOrdinaryGraftedMetric.contains r v o.toPort 0 ((NativeGraftedNames.label _ _).mpr resident) native
    have paid := NativeZeroGraft.external (fun z => (field z).tree) r.shell none u v
      ((field (item r.shell u)).enter o.fromPort d) ((field (item r.shell v)).enter o.toPort 0) diff shell
    obtain ⟨moved⟩ := NativeMountedCopySeats.realize fees f eps r (f.member i) _ _ _ _ (t.emitted ▸ fromBin) (t.emitted ▸ toBin)
      o.demand o.generated o.fromRole paid
    exact NativeMountedMemoryDirectory.seated fees f eps i moved.from_ moved.target moved.left moved.right moved.paid
  · have after := NativeGraftMoves.root_forward f a held ⟨i,u,aSrc⟩ ⟨j,v,aDst⟩ eq
    exact across fees f eps x y d 0 legal native after _

/-- A numbered pocket needs the recursive copy dispatcher exactly in the
positive recursive case tested by the construction of the service. -/
def Recursive (z : NativeGraftedClocks.Zone bank) : Prop :=
  ∃e,z.cell=some e ∧ 0<e.out.value ∧
    NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive

private theorem baseClock (w : NativeGraftedClocks.Zone bank) (x y : Vertex q) (price : ℝ) (basic : ¬Recursive w)
    (old : permits price (NativeAtomPockets.atRole w.cell x) (NativeAtomPockets.atRole w.cell y)) :
    permits price ((field w).enter x 0) ((field w).enter y 0) := by
  let law := fun g : NativeOrdinaryGraftedService.Block q => permits price (g.enter x 0) (g.enter y 0)
  change law (field w)
  cases hit : w.cell with
  | none =>
    let vac : NativeOrdinaryGraftedService.Block q := ⟨.vertex false,trivial,trivial,fun _ _ => .vertex false,fun _ => [0]⟩
    have eq : field w=vac := by unfold field;rw [hit]
    rw [eq];trivial
  | some e =>
    let keep : NativeOrdinaryGraftedService.Block q := ⟨e.out.clock.tree,NativeAtomPockets.hierarchy (some e),
      NativeAtomPockets.positive (some e),fun u _ => e.port u,fun _ => [0]⟩
    have eq : field w=keep := by
      unfold field;rw [hit]
      by_cases cp : 0<e.out.value
      · have off : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank≠.recursive :=
          fun active => basic ⟨e,hit,cp,active⟩
        simp only [dite_eq_left cp,ite_eq_right off,keep]
      · simp only [dite_eq_right cp,keep]
    rw [eq]
    rw [hit] at old
    exact old

theorem base (i : Fin f.roots.size) (z : Site (plain f.roots[i].shell)) (o : Operation q)
    (issued : o∈NativeVariableCenters.occurrences q)
    (src : NativeShadowGroups.embed q o.fromPort∈(item f.roots[i].shell z).raw.leaves)
    (dst : NativeShadowGroups.embed q o.toPort∈(item f.roots[i].shell z).raw.leaves)
    (shallow : ¬Recursive (item f.roots[i].shell z)) :
    Paid fees f eps (o.demand.fee ε (par).guard T) (o.fromPort,0) (o.toPort,0) := by
  let r := f.roots[i]
  let w := item r.shell z
  let t := roads r
  have raw : permits (o.demand.fee ε (par).guard T) (NativeAtomPockets.atRole w.cell o.fromPort)
      (NativeAtomPockets.atRole w.cell o.toPort) := by
    rw [w.stored]
    exact NativeAtomPockets.operation bank w.raw (r.kept (f.member i) z) o issued ⟨src,dst⟩
  have localPaid : permits (o.demand.fee ε (par).guard T) ((field w).enter o.fromPort 0) ((field w).enter o.toPort 0) :=
    baseClock w _ _ _ shallow raw
  have shell : permits (o.demand.fee ε (par).guard T) (address r z o.fromPort 0) (address r z o.toPort 0) :=
    NativeZeroGraft.internal _ r.shell none z _ _ localPaid
  have fromBin := NativeOrdinaryGraftedMetric.contains r z o.fromPort 0 ((NativeGraftedNames.label _ _).mpr src)
    (NativeMountedMemoryCoverage.native w o.fromPort)
  have toBin := NativeOrdinaryGraftedMetric.contains r z o.toPort 0 ((NativeGraftedNames.label _ _).mpr dst)
    (NativeMountedMemoryCoverage.native w o.toPort)
  obtain ⟨step⟩ := NativeMountedCopySeats.realize fees f eps r (f.member i) _ _ _ _ (t.emitted ▸ fromBin) (t.emitted ▸ toBin)
    o.demand o.generated o.fromRole shell
  exact NativeMountedMemoryDirectory.seated fees f eps i step.from_ step.target step.left step.right step.paid

theorem posted (η : ℝ) (nonnegative : 0≤η) (o : Operation q) (issued : o∈NativeVariableCenters.occurrences q)
    (x : Port f o.fromPort) (y : Port f o.toPort) (d : Fin 4)
    (legal : d∈(field (item f.roots[x.root].shell x.pocket)).digits o.fromPort)
    (apart : (x.root,rank x.pocket)≠(y.root,rank y.pocket)) : NativeMountedMemoryWriters.Posted fees f eps η o.demand :=
  NativeMountedMemoryWriters.posted fees f eps η nonnegative o.demand o.generated ⟨(transition fees f eps o issued x y d legal apart).route fees f eps o.demand o.fromRole o.toRole⟩

end UndirectedSSSP.NativeMountedMemoryExterior
