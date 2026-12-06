import NativeMountedInteriorSweep
import NativeMountedPortStream
import NativeOrdinaryGraftedDispatch
import NativePocketOrigin

/-! Primary names of a mounted recursive pocket are original resident
ports. Their complete-tape ranks are precisely the physical offsets read
by the sparse interval pass. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedInteriorCoverage
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeVariableCenters (Prepared)
open NativeShadowSeeds (seed back)
open NativeAtomBank (Bank Entry)
open NativeWideDefining (Vertex)
open NativeGraftedClocks (Zone Root)
open NativeZeroGraft (plain item port)
open NativeOrdinaryGraftedService (field ordinary)
open NativeOrdinaryGraftedMetric (table)
open NativeMountedInteriorRoads (offer tape handle)
open NativeMountedInteriorSweep (heads inventory)
open NativeOrdinaryAddresses (mark)
open MarkTree (Site)
open OrderedCuts (rank)
set_option quotPrecheck false
set_option maxHeartbeats 900000

theorem position {k : Nat} {V J : Type} {G : OriginalOutput.Graph V ℝ≥0 J} {P : NativeClockGaps.Anchors (Fin k) V}
    (tree : NativeMergeHierarchy.Tree k Unit ℝ) (full : tree.leaves.Perm (List.finRange k))
    (inv : List (NativeClippedBoundaryTape.Row G P))
    (funds : ∀x y,NativeClippedBoundaryCoverage.Adjacent tree.leaves x y → ∃r∈inv,r.src=x ∧ r.dst=y)
    (a : Fin k) : ((NativeOrdinaryBoundaryMetric.install tree full inv funds).pos a).val=
      rank (NativeOrdinaryAddresses.address tree full a) := by
  let x := NativeOrdinaryAddresses.address tree full a
  let seq := NativeOrdinaryAddresses.emit tree []
  have seq_eq : seq=tree.leaves := by simp [seq,NativeOrdinaryAddresses.emitted]
  have bounds : rank x<seq.length := by rw [seq_eq,←NativeClockVolume.erase_size tree mark];exact OrderedCuts.rank_lt x
  let i : Fin seq.length := ⟨rank x,bounds⟩
  have read : seq.get i=a := by
    have eq := NativeOrdinaryAddresses.named tree x
    rw [←seq_eq,NativeClippedRowPayments.named] at eq
    exact Option.some.inj ((List.getElem?_eq_getElem bounds).symm.trans eq)
  have found := NativeOrdinaryAddresses.stored (seq_eq ▸ full.nodup_iff.mpr (List.nodup_finRange _)) i
  rw [read] at found
  change min (((NativeOrdinaryAddresses.positions seq).get a).getD 0) (seq.length-1)=rank x
  rw [found]
  exact min_eq_left (by change rank x≤seq.length-1;omega)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p idx ε}
variable (r : Root bank) (actual : r.raw∈NativeBufferedForest.run q limit) (z : Site (plain r.shell))
  (e : Entry q limit p idx ε) (hit : (item r.shell z).cell=some e) (cp : 0<e.out.value)
  (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
local notation "patch" => (fun z : Zone bank => (field z).tree)
local notation "start" => NativeGraftRanks.offset patch r.shell z
local notation "cap" => rank.lpack (patch (item r.shell z))
local notation "Seat" => Vertex q × Fin 4

include actual hit cp mode
theorem aligned (x : Site (patch (item r.shell z))) (a : Seat)
    (saved : a∈(table r).get ⟨rank (port patch r.shell none z x),OrderedCuts.rank_lt _⟩) :
    a.1∈e.tree.leaves ∧ ((tape e cp).pos (handle e a)).val=rank x := by
  obtain ⟨u,member,_,placed⟩ := NativeMountedPortStream.origin r _ a.1 a.2 saved
  let find := NativePocketOrigin.find patch r.shell none
  have orig := NativePocketOrigin.exact patch r.shell none u ((field (item r.shell u)).enter a.1 a.2)
  have now := NativePocketOrigin.exact patch r.shell none z x
  have parent : u=z := (congrArg PSigma.fst orig).symm.trans
    ((congrArg (fun site => (find site).1) placed).trans (congrArg PSigma.fst now))
  subst u
  have inside := NativeAtomPockets.contains bank _ (r.kept actual z) ((item r.shell z).stored.symm.trans hit) a.1
    ((NativeGraftedNames.label _ _).mp member)
  refine ⟨inside,?_⟩
  have ranks := congrArg rank placed
  change rank (port patch r.shell none z _)=rank (port patch r.shell none z x) at ranks
  rw [NativeGraftRanks.quote,NativeGraftRanks.quote] at ranks
  have assigned := Nat.add_left_cancel ranks
  have installed := NativeOrdinaryGraftedDispatch.chosen r z e hit cp mode
  have rebase := congrArg (fun b : NativeOrdinaryGraftedService.Block q => rank (b.enter a.1 a.2)) installed
  unfold tape NativeOrdinaryBoundaryMetric.build
  rw [position]
  exact rebase.symm.trans assigned

include actual hit cp mode in
theorem primary (a : Seat) (k : Fin cap)
    (selected : (((table r).toArray[start+k.val]?).bind List.head?)=some a) :
    a.1∈e.tree.leaves ∧ ((tape e cp).pos (handle e a)).val=k.val := by
  let x := NativeColdLeaves.decode (patch (item r.shell z)) k
  have num := NativeColdLeaves.numbered (patch (item r.shell z)) k
  have placed : rank (port patch r.shell none z x)=start+k.val :=
    (NativeGraftRanks.quote patch r.shell none z x).trans (congrArg (start+·) num)
  let i := (⟨rank (port patch r.shell none z x),OrderedCuts.rank_lt _⟩ : Fin (rank.lpack (NativeOrdinaryGraftedService.mounted r)))
  have size : i.val<(table r).toArray.size := i.isLt.trans_eq (table r).size_toArray.symm
  rw [←placed,Array.getElem?_eq_getElem size,Option.bind_some] at selected
  have saved : a∈(table r).get i := List.mem_of_head? selected
  exact (aligned r actual z e hit cp mode x a saved).imp_right (·.trans num)

include actual hit cp mode in
theorem member (a : Seat) (present : a∈heads (table r).toArray start cap) : a.1∈e.tree.leaves := by
  obtain ⟨k,range,read⟩ := List.mem_filterMap.mp present
  exact (primary r actual z e hit cp mode a ⟨k,List.mem_range.mp range⟩ read).1

include actual hit cp mode in
theorem gap (eps : 0<ε) (a b : Seat) (adj : let xs := heads (table r).toArray start cap; (a,b)∈xs.zip xs.tail) :
    ∃o∈inventory eps r,o.src=a.1 ∧ o.dst=b.1 ∧
      o.road.amount=(455/ε)*(tape e cp).amount (handle e a) (handle e b) := by
  let xs := heads (table r).toArray start cap
  have left : a∈xs := List.of_mem_zip adj |>.1
  have right : b∈xs := List.tail_subset _ (List.of_mem_zip adj).2
  have names := NativeMountedInteriorRoads.names e eps (tape e cp) a b
    (member r actual z e hit cp mode a left) (member r actual z e hit cp mode b right)
  exact ⟨_,NativeMountedInteriorSweep.emits eps r z e hit cp mode a b adj,(Prod.mk.inj names).1,
    (Prod.mk.inj names).2,NativeMountedInteriorRoads.price e eps _ a b⟩

end UndirectedSSSP.NativeMountedInteriorCoverage
