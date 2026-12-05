import NativeAtomOrdinaryOffers
import NativeClippedRowPayments
import NativeCenterProtection

/-! Follow selected original occurrences through the compact graph of
the actual atom, retaining their physical ordinals and every intervening
administrative copy turn. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomOrdinaryWord
open scoped NNReal
open NativeLocalCenters (Point number center)
open NativeAtomPorts (Atom)
open NativeAtomSnapshot (Raw)
open NativeRoles (Address)
open NativeAtomBank (Entry)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeWideDefining (role)
open LocalArms (Uses physical Price)
open PathBound (Weighted)
set_option quotPrecheck false
set_option maxHeartbeats 500000

section Compact
variable {n m k b : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin b→Address n} {K factor : ℝ≥0} {one : 1≤K} {ε cap : ℝ≥0} {a : Atom g ports K factor}
variable (c : Raw one ε cap a) (rate : ℝ≥0)
local notation "E" => NativeAtomServiceGraph.localGraph c rate
local notation "orig" => NativeLocalCenters.edges rate c.links
local notation "roster" => NativeAtomServiceGraph.block c
local notation "src" => NativeAtomServiceGraph.entrance c

def rowId (i : Fin c.short.length) : Fin c.links.length :=
  (NativeCenterWords.rowId one (ε:ℝ) c.short a.stubs i).cast (congrArg List.length c.links_exact).symm

theorem numbered (i : Fin c.short.length) :
    (NativeAtomServiceGraph.rows c).get (rowId c i)=c.short[i].link one ε := by
  rcases c with ⟨sh,_,ac,_,links,rfl,st,_,pl,_⟩
  change (((sh.map (NativeLocalCenters.Occurrence.link one (ε:ℝ)) ++ _) ++ _)[i.val])=_
  rw [List.getElem_append_left (by simp;omega),List.getElem_append_left (by simp),List.getElem_map]
  rfl

theorem cost (i : Fin c.links.length) : Price E i=Price orig i := by
  rw [Price,Price,NativeLocalCenters.edges_get,NativeAtomServiceGraph.read]
  rfl

theorem original {x y i} (arc : Uses E x i y) :
    Uses orig ((roster).names.get x) i ((roster).names.get y) := by
  obtain ⟨z,read,_,dir⟩ := arc
  obtain rfl := Option.some.inj read
  have data := NativeAtomServiceGraph.original c rate i
  refine ⟨_,rfl,rfl,?_⟩
  rw [NativeLocalCenters.edges_get]
  rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨data.1.symm,data.2.1.symm⟩
  · exact .inr ⟨data.1.symm,data.2.1.symm⟩

theorem project {x y w} (path : Weighted (physical E) x y w) :
    Weighted (physical orig) ((roster).names.get x) ((roster).names.get y) w := by
  induction path with
  | nil => exact .nil _
  | cons step _ ih =>
    obtain ⟨i,used,pr⟩ := step
    exact .cons ⟨i,original c rate used,(cost c rate i).symm.trans pr⟩ ih

theorem active (i : Fin c.short.length) :
    c.point c.short[i].fromPort=center c.short[i].fromPort ∧ c.point c.short[i].toPort=center c.short[i].toPort := by
  have yes (v) (atV : v=c.short[i].fromPort ∨ v=c.short[i].toPort) : c.active.get v=true := by
    rw [c.active_exact]
    exact (NativeCenterWords.activeMask_exact _ v).mpr ⟨_,List.get_mem _ i,atV⟩
  exact ⟨by rw [Raw.point,ite_eq_left (yes _ (.inl rfl))],by rw [Raw.point,ite_eq_left (yes _ (.inr rfl))]⟩

theorem issued (i : Fin c.short.length) :
    Uses E (src c.short[i].fromPort) (rowId c i) (src c.short[i].toPort) := by
  refine ⟨_,rfl,rfl,.inl ⟨?_,?_⟩⟩ <;> rw [NativeAtomServiceGraph.read,numbered]
  · change (roster).index (number (center _))=(roster).index (number (c.point _));rw [(active c i).1]
  · change (roster).index (number (center _))=(roster).index (number (c.point _));rw [(active c i).2]

end Compact

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prepared : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (e : Entry q limit prepared index ε)
local notation "cache" => e.out.base.cache
local notation "part" => NativeAtomServiceGraph.block cache
local notation "entry" => NativeAtomServiceGraph.entrance cache
local notation "qcap" => e.out.value
local notation "par" => NativeRadialCompiler.parameters q.addresses.size
local notation "geom" => NativeGroupedSolve.geometry q par
local notation "E" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "src" => entry e.out.piece.atom.anchor
local notation "rows" => (cache).short
local notation "rate" => (ε/65)
local notation "stretch" => NativeLocalCenters.distortion (par).half 1

variable (dist : Fin q.addresses.size→ℝ≥0) (metric : ∀x,OriginalOutput.IsDistance (NativeSelectedPaths.graph q.numerical) q.source x (dist x))
  (v : Nat→Fin e.out.piece.block.size) (ids : Nat→Fin e.out.base.cache.short.length) (N : Nat)
  (occurs : ∀i<N,e.out.base.cache.short[ids i].fromPort=v i ∧ e.out.base.cache.short[ids i].toPort=v (i+1) ∧
    NativeDemandWords.Selected (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))
      dist (NativeRadialCompiler.parameters q.addresses.size).guard e.out.base.cache.short[ids i].demand)
local notation "vertices" => entry ∘ v
local notation "keys" => rowId cache ∘ ids

include occurs in
theorem uses (i : Nat) (within : i<N) : Uses E (vertices i) (keys i) (vertices (i+1)) := by
  have arc := issued cache rate (ids i)
  rw [(occurs i within).1,(occurs i within).2.1] at arc
  exact arc

include occurs metric in
theorem selected (nonempty : 0<N) : LocalWords.Protected E vertices keys N stretch := by
  have live (i : Nat) (hi : i≤N) : (cache).point (v i)=center (v i) := by
    by_cases inside : i<N
    · rw [←(occurs i inside).1];exact (active cache _).1
    · have last : i-1<N := by omega
      have eq : i-1+1=i := by omega
      have end_ := (occurs (i-1) last).2.1
      rw [eq] at end_
      rw [←end_]
      exact (active cache _).2
  let id0 := NativeCenterWords.rowId (show (1:ℝ≥0)≤1 from le_rfl) (ε:ℝ) rows e.out.piece.atom.stubs
  have same (i) : Price E (keys i)=Price (NativeLocalCenters.edges rate
      (NativeCenterWords.plan (show (1:ℝ≥0)≤1 from le_rfl) (ε:ℝ) rows e.out.piece.atom.stubs)) (id0 (ids i)) := by
    rw [cost,Price,Price,NativeLocalCenters.edges_get,NativeCenterWords.get_row]
    change ((rate*((NativeAtomServiceGraph.rows cache).get (rowId cache (ids i))).cost:ℝ≥0):ℝ)=_
    rw [numbered]
    rfl
  intro start len within amount path
  have projected := project cache rate path
  change Weighted _ ((part).names.get (entry (v start))) ((part).names.get (entry (v (start+len)))) amount at projected
  rw [NativeAtomServiceGraph.entrance_name,NativeAtomServiceGraph.entrance_name,live start (by omega),live _ within] at projected
  obtain ⟨w,a,⟨trace⟩,total⟩ := NativeCenterWords.segment le_rfl (ε:ℝ) (par).guard rate rows e.out.piece.atom.stubs dist v ids N occurs start len within
  rw [show (fun i => Price E (keys i))=_ from funext same,total]
  exact NativeLocalCenters.quasigeodesic (NativeGroupedSolve.prepared q par) (NativeGroupedSolve.positive q)
    (par).blockPositive (par).half (par).halfPositive (par).candidate (par).comparable (par).guard (par).envelopeDenominator
    (par).floor (by norm_num [NativeRadialCompiler.parameters]) (by intro w;simp [NativeRadialCompiler.parameters];norm_num)
    (NativeRadialCompiler.guard_constants q) dist metric ε (par).guard rate (cache).links trace projected

def scale (q : mask.Quotient) :=
  NativeDistortionScale.cover (NativeLocalCenters.distortion (NativeRadialCompiler.parameters q.addresses.size).half 1).toNNReal

theorem covers : stretch≤(2:ℝ)^(scale q).rank := by
  have h := NativeDistortionScale.spec (stretch).toNNReal
  have covered := h.1.trans_eq h.2.1
  have nn : 0≤stretch := by unfold NativeLocalCenters.distortion; positivity
  have real : (((stretch).toNNReal:ℝ≥0):ℝ)≤(2:ℝ)^(scale q).rank := by exact_mod_cast covered
  simpa only [Real.coe_toNNReal _ nn] using real

local notation "rank" => (scale q).rank
local notation "donor" => NativeSubatomBusinessRows.handle E conn src rank
local notation "wires" => NativeSubatomBusinessRows.wires E conn src rank

include occurs metric in
theorem lift (nonempty : 0<N) (ordinary : NativeLocalModes.mode (part).size rank=.recursive) :
    ∃x : LocalCopies.Copy (part).size,x.site=vertices N ∧ LocalCopies.legal (NativeSubatomProgram.grid E conn src rank) x ∧
      NativeSubatomBusinessRows.Travel wires (donor (LocalCopies.native (vertices 0) .inward)) (donor x)
        (LocalWords.slice keys 0 N) (NativeSubatomBusinessRows.weight E (LocalWords.slice keys 0 N)) := by
  have nn : 0≤stretch := by unfold NativeLocalCenters.distortion; positivity
  apply NativeSubatomBusinessRows.numbered E conn src rank (stretch).toNNReal _ ordinary vertices keys N
    (uses e dist v ids N occurs)
  · simpa only [Real.coe_toNNReal _ nn] using selected e dist metric v ids N occurs nonempty
  · simpa only [Real.coe_toNNReal _ nn] using covers (q:=q)

section Calendar
variable (C : Nat) (pos : 0<C) (qp : 0<e.out.value)
local notation "clock" => NativeClippedDiscovery.tree E qcap conn src rank C pos qp
local notation "full" => NativeClippedDiscovery.complete E qcap conn src rank C pos qp
local notation "place" => NativeOrdinaryAddresses.address clock full
local notation "native" => NativeAtomOrdinaryOffers.handle e rank

theorem writer (i : Fin (NativeSubatomProgram.rows E conn src rank).length) :
    OrderedCuts.permits (((wires).get i).weight:ℝ) (place ((wires).get i).tail) (place ((wires).get i).head) :=
  NativeClippedRowPayments.wire E qcap conn src rank C pos qp (NativeAtomOrdinaryOffers.spans e qp) i

theorem long {a} (held : a∈e.out.piece.atom.rows) (reset : a∉(cache).short) (from_ : NativeSubatomZeroNames.Cell E conn src rank) :
    OrderedCuts.permits (a.demand.fee ε (par).guard (NativeRoles.table geom)) (place from_) (place (native a.toPort)) := by
  have actual : a∉e.out.piece.atom.shortRows ε qcap := (cache).short_exact ▸ reset
  have high : qcap≤(ε/5)*NativeDemandWords.support geom ε (par).guard a.demand := by
    by_contra! low
    exact actual ((NativeCenterWords.short_exact ..).mpr ⟨held,low⟩)
  have cover := NativeBaseForest.fee geom ε ε.coe_nonneg (par).guard (by norm_num [NativeRadialCompiler.parameters]) a.demand
  change (ε:ℝ)*(NativeDemandWords.support geom ε (par).guard a.demand:ℝ)/5≤_ at cover
  apply NativeClippedRowPayments.reset E qcap conn src rank C pos qp _ _ _
  have hh : (qcap:ℝ)≤((ε:ℝ)/5)*(NativeDemandWords.support geom ε (par).guard a.demand:ℝ) := by exact_mod_cast high
  linarith only [hh,cover]

end Calendar
end UndirectedSSSP.NativeAtomOrdinaryWord
