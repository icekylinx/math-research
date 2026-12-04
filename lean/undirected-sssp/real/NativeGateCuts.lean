import NativeGatePrices

/-! Every wide planning support pays each emitted corridor cut between
its hard hosts. The argument applies to the very same reference row and
dictionary fee chosen by the native original-edge lookup. -/
noncomputable section
namespace UndirectedSSSP.NativeGateCuts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry positive)
open NativeRadialCompiler (parameters budgets detours referenceGraph radial)
open NativeGatePrices (host span)
open NativeRoles (Operation)
open NativeDemandWords (Request)
open NativeWideRows (outerPrice)
open OriginalOutput (OriginalWalk)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "data" => NativeRoles.table G
local notation "out" => referenceGraph q
local notation "rad" => radial N

private abbrev reduced := HostReferencePairs.reduce (out).reference.edges
private abbrev graph := ReferenceMarkedForest.graph (reduced q)
private abbrev ids := ReferenceMarkedForest.unionIds (out).first (out).connected
abbrev Cut := ReferenceCorridors.Cut (ReferenceDetours.Host out)
  (TruncatedPrim.Dart (HostReferencePairs.representatives (out).reference.edges).length)
abbrev Split (cut : Cut q) := ReferenceOwnerSeparation.Fundamental (graph q) (ids q) cut.edge.1

theorem partition {cut : Cut q} (emitted : cut∈ReferenceCorridors.compile out) : Nonempty (Split q cut) :=
  ReferenceOwnerSeparation.fundamental _ _ (fun i h => (ReferenceMarkedForest.union_fixed (out).first (out).connected i).mp h)
    (ReferenceDetours.corridor_kept out emitted)

private theorem host_side {cut : Cut q} (emitted : cut∈ReferenceCorridors.compile out)
    (part : Split q cut) (x : ReferenceDetours.Host out) :
    part.side (ReferenceGateRadii.owner out x)=part.side x := by
  obtain ⟨vs,ds,_,route⟩ := ReferenceGateRadii.recorded out x
  have kept : ReferenceOwners.uncut out⊆ids q :=
    fun i h => ReferenceOwnerRadii.named_in_selected (out).tree.valid ((ReferenceOwners.uncut_iff out i).mp h).1
  apply part.constant kept _ (TruncatedPrim.widen (ReferenceOwnerRadii.route_ids route) (ReferenceOwnerRadii.route_walk route))
  intro retained
  exact ((ReferenceOwners.uncut_iff out _).mp retained).2 (List.mem_map.mpr ⟨cut,emitted,rfl⟩)

private theorem pays {cut : Cut q} (part : Split q cut) {u v : ReferenceDetours.Host out} {w : ℝ≥0}
    (walk : OriginalWalk (out).reference.graph u v w) (separated : part.side u≠part.side v) :
    ReferenceCorridors.price out cut.edge≤w := by
  by_contra! less
  exact separated (ReferenceArmMinimax.full_walk_cheap part walk less)

theorem physical {cut : Cut q} (emitted : cut∈ReferenceCorridors.compile out) (part : Split q cut)
    (op : Operation (HardeningPipeline.edges q.numerical))
    (cross : part.side (host q op.tail.site)≠part.side (host q op.head.site)) :
    ReferenceCorridors.price out cut.edge≤span q op ∧
      ReferenceCorridors.price out cut.edge≤(detours q).get op.id := by
  have sep : host q op.tail.site≠host q op.head.site := fun eq => cross (congrArg part.side eq)
  obtain ⟨i,ends,weight,fee⟩ := NativeGatePrices.reference_row q op sep
  let edge := (out).reference.edges.get i
  have crosses : part.side edge.left ≠ part.side edge.right := by
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [edge,a,b] using cross
    · simpa only [edge,a,b] using Ne.symm cross
  have separated : part.side (ReferenceGateRadii.owner out edge.left) ≠ part.side (ReferenceGateRadii.owner out edge.right) := by
    rwa [host_side q emitted,host_side q emitted]
  have diff : (ReferenceOwnerCoverage.arm out edge.left).owner≠(ReferenceOwnerCoverage.arm out edge.right).owner :=
    fun h => separated (congrArg part.side (congrArg (ReferenceDetours.pivotHost out) h))
  obtain ⟨_,_,_,_,w,walk,short⟩ := (ReferenceDetourIndex.price_exact out (positive q) i).2 diff
  exact ⟨(pays q part (ReferenceDetours.row_walk out i) crosses).trans weight.le,
    (pays q part walk separated).trans (short.trans fee.le)⟩

theorem generated {cut : Cut q} (emitted : cut∈ReferenceCorridors.compile out) (part : Split q cut)
    (e : Request q.numerical) (built : e.Generated (P).guard data)
    (cross : part.side (host q e.tail.site) ≠ part.side (host q e.head.site)) :
    ReferenceCorridors.price out cut.edge≤outerPrice q 4 e := by
  cases e with
  | host wake =>
    have actual := NativeDemandWords.actual_host G (show wake∈NativeRoles.wakes data from built)
    have hard := (NativeRoles.host_sound G wake.guest).1
    have tie : ((data).get wake.host).host=((data).get wake.guest).host := by
      rw [actual]; exact NativeRadialEnvelope.hard_host_self G (positive q) _ hard
    have same : host q wake.host=host q wake.guest :=
      (out).reference.index.unique ((NativeGatePrices.host_site q _).trans (tie.trans (NativeGatePrices.host_site q _).symm))
    exact False.elim (cross (congrArg part.side same))
  | original ord op =>
    obtain ⟨natural,named⟩ := physical q emitted part op cross
    let fee := (detours q).get op.id
    let arms := ((budgets q).sites.get op.tail.site).X+((budgets q).sites.get op.head.site).X
    change _ ≤ (match NativeWideRows.classify q (.original ord op) with
      | .paidMacro => 4*span q op | .stemMacro => 4*fee | .radial => min (4*span q op) (4*arms+fee))
    cases NativeWideRows.classify q (.original ord op)
    · exact natural.trans (le_mul_of_one_le_left zero_le (by norm_num))
    · exact named.trans (le_mul_of_one_le_left zero_le (by norm_num))
    · exact le_min (natural.trans (le_mul_of_one_le_left zero_le (by norm_num))) (named.trans (le_add_left le_rfl))

end UndirectedSSSP.NativeGateCuts
