import Mathlib.Tactic.FinCases
import NativeMixedGapRead
import NativeOrdinaryMountedMoves
import NativeGraftPocketSources

/-! Recover the actual pocket and copy from an occupied bucket of the
mounted ordinary tree. All aliases at one leaf agree in hard host and
vertical phase, including aliases from different inlet ports. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryCohortGeometry
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Zone Root)
open NativeZeroGraft (plain item)
open NativeOrdinaryGraftedService (field mounted address Block inner)
open NativeOrdinaryGraftedMetric (table points)
open MarkTree (Site)
open OrderedCuts (rank)
set_option quotPrecheck false
set_option maxHeartbeats 1600000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
local notation "Port" => Vertex q × Fin 4

def position (q : mask.Quotient) (v : Vertex q) := ((points q).site v,(points q).offset v)

theorem origin (r : Root bank) (k : Fin (rank.lpack (mounted r))) (a : Port)
    (held : a∈(table r).get k) : ∃x : Site (plain r.shell),
    a.1∈NativeGraftedNames.labels (item r.shell x) ∧ a.2∈(field (item r.shell x)).digits a.1 ∧
    rank (address r x a.1 a.2)=k.val := by
  let patch := fun z : Zone bank => (field z).tree
  let enter := fun (z : Zone bank) (a : Port) => (field z).enter a.1 a.2
  let dest := NativeOrdinaryGraftedMetric.destination r
  let emit := NativeOrdinaryGraftedService.emit r
  have read : (table r).get k=((BusinessIndex.bucketed dest emit).get k).map Prod.fst :=
    Vector.getElem_map _ k.isLt
  rw [read] at held
  obtain ⟨⟨v,j⟩,atBin,rfl⟩ := List.mem_map.mp held
  rw [BusinessIndex.bucketed_at] at atBin
  obtain ⟨issued,test⟩ := List.mem_filter.mp atBin
  have key := of_decide_eq_true test
  change (if inside : j<rank.lpack (mounted r) then some ⟨j,inside⟩ else none)=some k at key
  split at key
  · have ordinal := congrArg Fin.val (Option.some.inj key)
    obtain old|⟨x,listed,number⟩ := NativeGraftPocketSources.trace patch NativeOrdinaryGraftedService.labels
      enter r.shell 0 [] v j issued
    · cases old
    obtain ⟨u,hu,hw⟩ := List.mem_flatMap.mp listed
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp hw
    subst v
    refine ⟨x,hu,hd,?_⟩
    rw [←ordinal]
    change rank (NativeZeroGraft.port patch r.shell none x _)=j
    rw [NativeGraftRanks.quote]
    simpa only [Nat.zero_add] using number.symm
  · contradiction

private theorem digit_inner (i : Fin k) (d : Fin 4) : NativeAtomCopyDispatch.digit (inner i d)=d := by
  fin_cases d <;> rfl

private theorem native (e : Entry q limit p index ε) (eps : 0<ε) (cp : 0<e.out.value)
    (v : Vertex q) (d : Fin 4) (inside : v∈e.tree.leaves) :
    let h := NativeAtomReserves.hosts e
    let i := NativeOrdinaryGraftedService.memberPort e cp ((NativeOrdinaryGraftedService.ordinary e cp).enter v d)
    (h.site i,h.offset i)=position q v := by
  let i := e.out.piece.block.index v
  let x := NativeAtomServiceGraph.entrance e.out.base.cache i
  have name : e.out.piece.block.names.get i=v := e.out.piece.block.lookup v (e.out.piece.names ▸ inside)
  obtain ⟨hs,ho⟩ := NativeOrdinaryGraftedService.atReceiver e eps cp (inner x d) i rfl
  rw [digit_inner,name] at hs ho
  apply Prod.ext
  · exact hs.trans (congrArg (points q).site name)
  · exact ho.trans (congrArg (points q).offset name)

private theorem upstream (v w : Vertex q)
    (eq : (NativePlanningLegs.points q).site (NativeShadowGroups.embed q v)=
        (NativePlanningLegs.points q).site (NativeShadowGroups.embed q w) ∧
      (NativePlanningLegs.points q).offset (NativeShadowGroups.embed q v)=
        (NativePlanningLegs.points q).offset (NativeShadowGroups.embed q w)) : position q v=position q w := by
  obtain ⟨hs,ho⟩ := eq
  rw [(NativePlanningLegs.at_target q v).1,(NativePlanningLegs.at_target q w).1] at hs
  rw [(NativePlanningLegs.at_target q v).2,(NativePlanningLegs.at_target q w).2] at ho
  exact Prod.ext hs ho

private def agrees (B : Block q) (a b : Port) := B.enter a.1 a.2=B.enter b.1 b.2 → position q a.1=position q b.1

theorem localSite (r : Root bank) (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)
    (x : Site (plain r.shell)) (a b : Port) (ha : a.1∈NativeGraftedNames.labels (item r.shell x))
    (hb : b.1∈NativeGraftedNames.labels (item r.shell x)) :
    agrees (field (item r.shell x)) a b := by
  let z := item r.shell x
  have la := (NativeGraftedNames.label z a.1).mp ha
  have lb := (NativeGraftedNames.label z b.1).mp hb
  have kept := r.kept actual x
  change agrees (field z) a b
  unfold field
  cases cell : z.cell with
  | none =>
    intro _
    exact upstream _ _ (NativeGraftResidualCoordinates.actual z.raw kept (z.stored.symm.trans cell) _ _ la lb)
  | some e =>
    dsimp only
    have chosen := z.stored.symm.trans cell
    have av := NativeAtomPockets.contains bank z.raw kept chosen a.1 la
    have bv := NativeAtomPockets.contains bank z.raw kept chosen b.1 lb
    split
    · rename_i cp
      split
      · intro eq
        have same := congrArg (NativeOrdinaryGraftedService.memberPort e cp) eq
        exact (native e eps cp a.1 a.2 av).symm.trans ((congrArg (fun i =>
          ((NativeAtomReserves.hosts e).site i,(NativeAtomReserves.hosts e).offset i)) same).trans (native e eps cp b.1 b.2 bv))
      · intro eq
        exact upstream _ _ (NativeGraftAtomCoordinates.port e eps _ _ av bv eq)
    · intro eq
      exact upstream _ _ (NativeGraftAtomCoordinates.port e eps _ _ av bv eq)

theorem aliases (r : Root bank) (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)
    (k : Fin (rank.lpack (mounted r))) (a b : Port) (ha : a∈(table r).get k) (hb : b∈(table r).get k) :
    position q a.1=position q b.1 := by
  let patch := fun z : Zone bank => (field z).tree
  obtain ⟨x,ax,_,hi⟩ := origin r k a ha
  obtain ⟨y,by_,_,hj⟩ := origin r k b hb
  have eq := NativeGraftRanks.injective _ (hi.trans hj.symm)
  have recovered := congrArg (NativePocketOrigin.find patch r.shell none) eq
  change NativePocketOrigin.find patch r.shell none (NativeZeroGraft.port patch r.shell none x _) =
    NativePocketOrigin.find patch r.shell none (NativeZeroGraft.port patch r.shell none y _) at recovered
  rw [NativePocketOrigin.exact,NativePocketOrigin.exact] at recovered
  have same := congrArg PSigma.fst recovered
  change x=y at same
  subst y
  exact localSite r eps actual x a b ax by_ (eq_of_heq ((PSigma.mk.inj recovered).2))

variable (r : Root bank) (eps : 0<ε)
local notation "T" => NativeOrdinaryGraftedMetric.prepare r eps
local notation "N" => rank.lpack (mounted r)
local notation "G" => NativeSelectedPaths.graph q.numerical

def stop (k : Fin N) : NativeOrdinaryGraftedMetric.Index T := ⟨k.val+1,by change k.val+1<((table r).toList.map _).length+1;simp⟩

theorem anchored (actual : r.raw∈NativeBufferedForest.run q limit) (k : Fin N) (a : Port)
    (held : a∈(table r).get k) :
    position q ((T).sheet.labels.get (stop r eps k))=position q a.1 := by
  let bins := table r
  let tags := bins.toList.map fun list => list.head?.map Prod.fst
  let i : Fin tags.length := ⟨k.val,by simp [tags]⟩
  cases row : bins.get k with
  | nil => rw [show (table r).get k=[] from row] at held;cases held
  | cons b rest =>
    have listed : b∈bins.get k := row ▸ List.mem_cons_self
    have mark : tags.get i=some b.1 := by
      change (bins.toList.map _)[i.val]=_
      rw [List.getElem_map]
      change ((bins.get k).head?.map Prod.fst)=_
      rw [row];rfl
    change position q ((NativeRetimeMixedService.stops _ tags).get i.succ)=_
    rw [NativeMixedGapRead.step,mark]
    exact aliases r eps actual k b a listed held

theorem named (x : Site (mounted r)) (a : Port)
    (held : a∈(table r).get ⟨rank x,OrderedCuts.rank_lt x⟩) :
    NativeOrdinaryGraftedMetric.name T x=some (stop r eps ⟨rank x,OrderedCuts.rank_lt x⟩) := by
  let k : Fin N := ⟨rank x,OrderedCuts.rank_lt x⟩
  have ne : ((table r).get k).isEmpty=false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem held)
  change (if ((table r).get k).isEmpty then none else _) = _
  rw [ne];rfl

/-- The itinerary quote is a genuine original-graph leg for every pair of
participating aliases, at the exact amount debited by the mounted sheet. -/
def leg (actual : r.raw∈NativeBufferedForest.run q limit) (k j : Fin N) (a b : Port)
    (ha : a∈(table r).get k) (hb : b∈(table r).get j) : NativeClockGaps.Leg G (points q) a.1 b.1 := by
  let physical := (NativeOrdinaryGraftedMetric.road T (stop r eps k) (stop r eps j)).leg
  have left := anchored r eps actual k a ha
  have right := anchored r eps actual j b hb
  refine ⟨physical.horizontal,?_,physical.vertical,?_⟩
  · rw [←show (points q).site ((T).sheet.labels.get (stop r eps k))=(points q).site a.1 from congrArg Prod.fst left,
      ←show (points q).site ((T).sheet.labels.get (stop r eps j))=(points q).site b.1 from congrArg Prod.fst right]
    exact physical.path
  · rw [←show (points q).offset ((T).sheet.labels.get (stop r eps k))=(points q).offset a.1 from congrArg Prod.snd left,
      ←show (points q).offset ((T).sheet.labels.get (stop r eps j))=(points q).offset b.1 from congrArg Prod.snd right]
    exact physical.shift

theorem fare (actual : r.raw∈NativeBufferedForest.run q limit) (k j : Fin N) (a b : Port)
    (ha : a∈(table r).get k) (hb : b∈(table r).get j) :
    (leg r eps actual k j a b ha hb).cost=(NativeOrdinaryGraftedMetric.metric T (stop r eps k) (stop r eps j):ℝ) :=
  NativeOrdinaryGraftedMetric.priced T _ _

end UndirectedSSSP.NativeOrdinaryCohortGeometry
