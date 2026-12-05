import NativeMountedMemoryCoverage
import NativeGraftMoves

/-! Flat copy changes pay zero. At a common bin the fixed sixteen-class
counting pass places every inward/outward change forward. Across old
leaves it suffices to preserve the native zero-width row test. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedFreeTurns
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Root Forest)
open NativeMemoryGraft (Fees)
open NativeWideDefining (Vertex)
open NativeZeroGraft (plain item)
open NativeShadowGroups (embed)
open NativeOrdinaryGraftedService (field address)
open NativeAtomCopyDispatch (digit)
open NativeWideBlocks (index)
open MarkTree (Site)
open OrderedCuts (rank permits)
set_option quotPrecheck false
set_option maxHeartbeats 1250000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {caps : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p caps ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (r : Root bank)
local notation "T" => NativeMountedExteriorInstall.install f eps r
local notation "clock" => NativeMountedCopyFibers.tree fees T
local notation "tag" => NativeMountedCopyFibers.named fees T
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)

structure Step (u v : Vertex q × Fin 4) where
  from_ : Site clock
  target : Site clock
  source : tag from_=some u
  dest : tag target=some v
  forward : permits 0 from_ target

theorem realize (x y : Site (NativeOrdinaryGraftedService.mounted r)) (u v : Vertex q × Fin 4)
    (listed : u∈(T).bins.get ⟨rank x,OrderedCuts.rank_lt _⟩) (saved : v∈(T).bins.get ⟨rank y,OrderedCuts.rank_lt _⟩)
    (increase : (NativeMountedCopyFibers.actor u).slot<(NativeMountedCopyFibers.actor v).slot)
    (paid : permits 0 x y) : Nonempty (Step fees f eps r u v) := by
  obtain ⟨i,atI⟩ := NativeMountedCopySeats.seat fees f eps r x u.1 u.2 listed
  obtain ⟨j,atJ⟩ := NativeMountedCopySeats.seat fees f eps r y v.1 v.2 saved
  refine ⟨⟨_,_,(NativeMountedCopyFibers.original fees T x i).2.trans (congrArg some atI),
    (NativeMountedCopyFibers.original fees T y j).2.trans (congrArg some atJ),?_⟩⟩
  by_cases same : x=y
  · subst y
    exact NativeMountedCopyFibers.forward fees T x i j ((atI.symm ▸ atJ.symm ▸ increase))
  · exact NativeFiberRefinement.outside _ _ x y same paid _ _

private theorem phases {N : Nat} (x y : LocalCopies.Copy N) (p : x.phase=.inward) (q : y.phase=.outward) : digit x<digit y := by
  rcases x with ⟨a,h,b⟩
  rcases y with ⟨c,k,d⟩
  change h=.inward at p
  change k=.outward at q
  subst h
  subst k
  cases b <;> cases d <;> norm_num [digit,NativeWideBlocks.slot,Fin.lt_def]

private theorem reflexive {t : NativeCappedForest.ClockTree} (u : Site t) : permits 0 u u := by
  induction u with
  | vertex => trivial
  | left _ ih => exact ih
  | right _ ih => exact ih

variable (actual : r.raw∈NativeBufferedForest.run q limit)
local notation "M" => NativeWideRows.mesh q 4

include actual in
theorem wide (a : NativeWideDefining.Row q) (switched : a∈LocalCopies.switches M)
    (u v : Site (plain r.shell)) (first : embed q (index a.tail)∈(item r.shell u).raw.leaves)
    (last : embed q (index a.head)∈(item r.shell v).raw.leaves)
    (d e : Fin 4) (legal : d∈(field (item r.shell u)).digits (index a.tail))
    (head : e∈(field (item r.shell v)).digits (index a.head)) :
    Nonempty (Step fees f eps r (index a.tail,d) (index a.head,e)) := by
  let left := index a.tail
  let right := index a.head
  have actualLeft := NativeOrdinaryGraftedMetric.contains r u left d ((NativeGraftedNames.label _ _).mpr first) legal
  have actualRight := NativeOrdinaryGraftedMetric.contains r v right e ((NativeGraftedNames.label _ _).mpr last) head
  have turn := NativeSwitchBlocks.turn M switched
  have order := phases a.tail a.head turn.1 turn.2.1
  apply realize fees f eps r (address r u left d) (address r v right e) _ _ ((T).emitted ▸ actualLeft) ((T).emitted ▸ actualRight)
  · change 4*(digit (NativeWideBlocks.decode left)).val+d.val<4*(digit (NativeWideBlocks.decode right)).val+e.val
    simp only [left,right,NativeWideBlocks.decode_index]
    have h : (digit a.tail).val<(digit a.head).val := order
    have := d.isLt
    omega
  · by_cases same : u=v
    · subst v
      let z := item r.shell u
      have empty : z.cell=none := by
        rw [z.stored]
        cases eq : NativeAtomPockets.chosen bank z.raw with
        | none => rfl
        | some ent =>
          exact (NativeSwitchBlocks.outside q limit (NativeVariableCenters.actual_read q p ent.stored) switched
            ⟨NativeAtomPockets.contains bank z.raw (r.kept actual u) eq _ first,
             NativeAtomPockets.contains bank z.raw (r.kept actual u) eq _ last⟩).elim
      have samePort : (field z).enter left d=(field z).enter right e := by unfold field;rw [empty]
      apply NativeZeroGraft.internal
      exact samePort ▸ reflexive _
    · apply NativeZeroGraft.external (fun z => (field z).tree) r.shell none u v _ _ same
      apply NativeGraftExterior.exterior r actual u v a (List.mem_append_right _ switched) first last
      obtain ⟨_,_,atA⟩ := List.mem_flatMap.mp switched
      obtain ⟨_,_,given⟩ := List.mem_filterMap.mp atA
      split at given
      next => obtain rfl := Option.some.inj given;simp [NativeWideBlocks.price]
      next => contradiction

private theorem zeroSwitch {N Q : Nat} (edges : OriginalSSSP.Edges N Q) (g : LocalCopies.Mesh N)
    (mac : Fin Q→Bool) (a : LocalCopies.Arc N Q) (row : a∈NativeWideBlocks.bank edges g mac)
    (code : a.id=none) : a∈LocalCopies.switches g := by
  rcases List.mem_append.mp row with phys|turn
  · obtain ⟨i,_,occurs⟩ := List.mem_flatMap.mp phys
    have impossible {x y} (saved : a∈LocalCopies.scatter g mac i x y) : False := by
      obtain ⟨c,_,hit⟩ := List.mem_filterMap.mp saved
      cases step : LocalCopies.advance g (mac i) c y with
      | none => simp [step] at hit
      | some d =>
        have eq : (⟨c,some i,d⟩ : LocalCopies.Arc N Q)=a := by simpa [step] using hit
        rw [←eq] at code
        contradiction
    exact ((List.mem_append.mp occurs).elim impossible impossible).elim
  · exact turn

variable (z : Site (plain r.shell)) (entry : Entry q limit p caps ε) (hit : (item r.shell z).cell=some entry)
  (cp : 0<entry.out.value)
  (active : NativeLocalModes.mode (NativeAtomServiceGraph.block entry.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
local notation "cache" => entry.out.base.cache
local notation "inlet" => NativeAtomServiceGraph.entrance cache
local notation "E" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "src" => inlet entry.out.piece.atom.anchor
local notation "stage" => (NativeAtomOrdinaryWord.scale q).rank
local notation "rows" => NativeSubatomProgram.rows E conn src stage
local notation "vertex" => entry.out.piece.block.names.get

include actual hit cp active in
theorem inner (i : Fin (rows).length) (k : Fin entry.out.piece.block.size)
    (code : ((rows).get i).id=none) (from_ : ((rows).get i).tail.site=inlet k) :
    let a := (rows).get i
    Nonempty (Step fees f eps r (vertex k,digit a.tail) (vertex k,digit a.head)) := by
  let a := (rows).get i
  have exists_ := List.get_mem (rows) i
  have legal := NativeOrdinaryGraftedDispatch.ends E conn src stage a exists_
  obtain ⟨stored,_⟩ := List.mem_filter.mp exists_
  unfold NativeDistortedBank.rows at stored
  rw [NativeLocalStateBank.bank_exact] at stored
  have turn := NativeSwitchBlocks.turn _ (zeroSwitch _ _ _ a stored code)
  have to_ : a.head.site=inlet k := turn.2.2.symm.trans from_
  apply realize fees f eps r _ _ _ _
    (NativeOrdinaryGraftedDispatch.occupied r z entry hit cp active actual T k a.tail from_ legal.1)
    (NativeOrdinaryGraftedDispatch.occupied r z entry hit cp active actual T k a.head to_ legal.2)
  · have lt : (digit a.tail).val<(digit a.head).val := phases _ _ turn.1 turn.2.1
    exact Nat.add_lt_add_left lt _
  · exact NativeOrdinaryGraftedDispatch.mountedTurn r z entry hit cp active i k code from_ to_

end UndirectedSSSP.NativeMountedFreeTurns
