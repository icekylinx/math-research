import NativeAtomServiceGraph
import NativeClippedBoundaryTape
import NativeVariableMetric
import NativeGraftAtomCoordinates

/-! Project strict-discovery receipts on the actual compact center/stub graph
to the true hard hosts and phase baselines of the original graft ports.
The uniform input scale is chosen before discovery. It does not change
which occurrences the snapshot classified as short at its original rate. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomOrdinaryOffers
open scoped NNReal
open NativeLocalCenters (Point number decode)
open NativeClockGaps (Route Leg Anchors)
open NativeAtomPorts (Atom)
open NativeAtomSnapshot (Raw)
open NativeRoles (Address)
open NativeAtomBank (Entry)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeWideDefining (role)
open NativeCertificateRouter (Quote)
open NativeCertificateTrace (join)
set_option quotPrecheck false
set_option maxHeartbeats 400000

section Coordinates
variable {n m k b : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin b→Address n} {K factor : ℝ≥0} {one : 1≤K} {ε cap : ℝ≥0} {a : Atom g ports K factor}

def portOf : Point b→Fin b := Sum.elim id id

def port (c : Raw one ε cap a) (x : Fin (NativeAtomServiceGraph.block c).size) :=
  portOf (decode ((NativeAtomServiceGraph.block c).names.get x))

theorem native (c : Raw one ε cap a) (i : Fin b) : port c (NativeAtomServiceGraph.entrance c i)=i := by
  rw [port,NativeAtomServiceGraph.entrance_name,NativeLocalCenters.decode_number]
  unfold Raw.point
  split <;> rfl

def access (phase : Fin b→ℝ) (x : Point b) : Route (NativeSelectedPaths.graph es)
    ((NativeAtomHosts.hosts g ports phase).site (portOf x)) (NativeLocalCenters.site g ports x)
    (NativeLocalCenters.reserve g ports x) := by
  cases x with
  | inl i =>
    obtain ⟨_,walk⟩ := NativeRoles.host_sound g (ports i).site
    have rooted := Classical.choice (NativeCenterLegs.numbered walk)
    simpa [NativeAtomHosts.hosts,portOf,NativeLocalCenters.site,NativeLocalCenters.reserve,NativeRoles.table_read] using rooted
  | inr i => exact .point _

end Coordinates

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prepared : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (e : Entry q limit prepared index ε)
local notation "cache" => e.out.base.cache
local notation "block" => NativeAtomServiceGraph.block cache
local notation "qcap" => e.out.value
local notation "ports" => role q ∘ e.out.piece.block.names.get
local notation "phase" => (fun i => NativePlanningMetric.sigma q ((ports) i))
local notation "geom" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
local notation "ambient" => NativeSelectedPaths.graph q.numerical
local notation "hosts" => NativeAtomHosts.hosts geom ports phase
local notation "row" => (NativeAtomServiceGraph.rows cache).get
local notation "E" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "src" => NativeAtomServiceGraph.entrance cache e.out.piece.atom.anchor

theorem bounded (i : Fin (cache).links.length) : ((E).get i).weight≤qcap := by
  have cap : (ε/5)*(row i).cost≤13*qcap := by
    rcases e with ⟨r,t,stored,out,eq⟩
    subst out
    apply NativeVariableCaps.plan q limit prepared index r t stored ε
    exact (NativeLocalSelected.all (NativeVariableClocks.build q limit prepared index r t stored ε).base.cache) ▸ List.get_mem _ i
  rw [NativeAtomServiceGraph.read]
  change (ε/65)*(row i).cost≤_
  have : (ε/65:ℝ≥0)=(ε/5)/13 := by rw [div_div];norm_num
  rw [this,div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  simpa only [mul_comm] using cap

theorem spans (pos : 0<qcap) : NativeOrdinarySpanningHeader.Spans E qcap := by
  intro x y
  apply (NativeAtomServiceGraph.paths cache (ε/65) x y).mono
  rintro _ _ ⟨i,inc⟩
  exact ⟨i,inc,(bounded e i).trans_lt (by simpa only [two_mul] using (lt_add_of_pos_right qcap pos))⟩

private theorem phases (i : Fin (cache).links.length) :
    |NativeCenterLegs.offset phase (row i).head-NativeCenterLegs.offset phase (row i).tail|≤4*((row i).cost:ℝ) := by
  rcases e with ⟨r,t,stored,out,eq⟩
  subst out
  apply NativeVariablePhases.plan q prepared r t stored ε (NativeVariableClocks.build q limit prepared index r t stored ε).value
  exact (NativeLocalSelected.all (NativeVariableClocks.build q limit prepared index r t stored ε).base.cache) ▸ List.get_mem _ i

private theorem link (i : Fin (cache).links.length) :
    ∃leg : Leg ambient hosts (portOf (row i).tail) (portOf (row i).head),leg.cost=7*((row i).cost:ℝ) := by
  let z := row i
  obtain ⟨w,walk,paid⟩ := z.physical
  have reach := (access (g:=geom) («ports»:=ports) phase z.tail).walk
  have leave := (access (g:=geom) («ports»:=ports) phase z.head).back.walk
  have move := (reach.append walk).append leave
  let fee : ℝ≥0 := 7*z.cost
  have result : ∃leg : Leg ambient hosts (portOf z.tail) (portOf z.head),leg.cost=(fee:ℝ) := by
    apply NativeCenterLegs.padded
    refine ⟨_,move,?_⟩
    have wlim : (w:ℝ)≤z.cost := by simpa only [one_mul] using (show (w:ℝ)≤((1*z.cost:ℝ≥0):ℝ) by exact_mod_cast paid)
    have left : (NativeLocalCenters.reserve geom ports z.tail:ℝ)≤z.cost := by exact_mod_cast z.leftPaid
    have right : (NativeLocalCenters.reserve geom ports z.head:ℝ)≤z.cost := by exact_mod_cast z.rightPaid
    have atPhase (x : Point e.out.piece.block.size) :
        (hosts).offset (portOf x)=NativeCenterLegs.offset phase x := by cases x <;> rfl
    rw [atPhase,atPhase]
    simp only [NNReal.coe_add,fee,NNReal.coe_mul,NNReal.coe_ofNat]
    linarith only [wlim,left,right,phases e i]
  simpa only [fee,NNReal.coe_mul,NNReal.coe_ofNat] using result

theorem edge (eps : 0<ε) (i : Fin (cache).links.length) {x y w} (inc : OriginalOutput.Incident (OriginalSSSP.Graph E) i x w y) :
    ∃leg : Leg ambient hosts (port cache x) (port cache y),leg.cost=((455/ε:ℝ≥0):ℝ)*(w:ℝ) := by
  obtain ⟨r,look,price,ways⟩ := inc
  obtain rfl := Option.some.inj look
  cases price
  have original := NativeAtomServiceGraph.original cache (ε/65) i
  obtain ⟨u,paid⟩ := link e i
  have lower : (port cache ((E).get i).left)=portOf (row i).tail := by rw [port,original.1,NativeLocalCenters.decode_number]
  have upper : (port cache ((E).get i).right)=portOf (row i).head := by rw [port,original.2.1,NativeLocalCenters.decode_number]
  have charge : ((455/ε:ℝ≥0):ℝ)*(((E).get i).weight:ℝ)=7*((row i).cost:ℝ) := by
    rw [original.2.2,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_div]
    norm_num
    field_simp [show (ε:ℝ)≠0 by exact_mod_cast eps.ne']
    ring
  rw [charge]
  rcases ways with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [lower,upper];exact ⟨u,paid⟩
  · rw [lower,upper];exact ⟨u.back,paid⟩

theorem route (eps : 0<ε) {x y w} (path : Route (OriginalSSSP.Graph E) x y w) :
    ∃leg : Leg ambient hosts (port cache x) (port cache y),leg.cost=((455/ε:ℝ≥0):ℝ)*(w:ℝ) := by
  induction path with
  | point x => exact ⟨NativeCertificateTrace.stationary _,by simp⟩
  | edge i _ inc => exact edge e eps i inc
  | join _ _ il ir =>
    obtain ⟨l,pl⟩ := il
    obtain ⟨r,pr⟩ := ir
    exact ⟨join l r,by rw [NativeCertificateTrace.join_cost,pl,pr,NNReal.coe_add,mul_add]⟩
  | back _ ih => obtain ⟨u,paid⟩ := ih;exact ⟨u.back,paid⟩

variable (j C : Nat) (size : 0<C) (positive : 0<e.out.value)
local notation "slots" => NativeSubatomPositiveRoutes.anchors E conn src j
local notation "wires" => NativeSubatomBusinessRows.wires E conn src j
local notation "net" => NativeOrdinaryWriters.graph (OriginalSSSP.Graph E) (slots).site wires
local notation "H" => NativeSubatomZeroNames.Cell E conn src j
local notation "detour" => NativeSubatomExteriorBridges.entrance E conn src j
local notation "fee" => (455/ε:ℝ≥0)

def endpoint (x : H) := port cache ((slots).site x)

def handle (i : Fin e.out.piece.block.size) : H := detour (NativeAtomServiceGraph.entrance cache i)

theorem address (eps : 0<ε) (i : Fin e.out.piece.block.size) :
    (hosts).site (endpoint e j (handle e j i))=(hosts).site i ∧
      (hosts).offset (endpoint e j (handle e j i))=(hosts).offset i := by
  let x := NativeAtomServiceGraph.entrance cache i
  let z := LocalCopies.native x .inward
  let app := NativeSubatomBusinessRows.approach E conn src j z
  obtain ⟨leg,paid⟩ := route e eps app
  have actual : port cache z.site=i := native cache i
  have zero : leg.cost=0 := by simpa only [NNReal.coe_zero,mul_zero] using paid
  have physical := NativeLegCoordinates.site (NativeGraftAtomCoordinates.positive (q:=q)) leg zero
  have time := NativeLegCoordinates.phase leg zero
  rw [actual] at physical time
  exact ⟨physical,time⟩

def translate (eps : 0<ε) {x y : H} (r : Quote net slots x y) :
    Quote ambient hosts (endpoint e j x) (endpoint e j y) := by
  refine ⟨fee*r.amount,?_⟩
  let a := r.leg
  obtain ⟨p⟩ := NativeOrdinaryWriters.lower (OriginalSSSP.Graph E) (slots).site wires
    (NativeSubatomBusinessRows.issued E conn src j) a.path
  obtain ⟨l,paid⟩ := route e eps p
  apply NativeCenterLegs.padded
  refine ⟨l.horizontal,l.path.walk,?_⟩
  have cost : (a.horizontal:ℝ)≤r.amount :=
    (le_add_of_nonneg_right a.vertical.coe_nonneg).trans_eq r.priced
  rw [NNReal.coe_mul]
  exact (add_le_add (le_rfl : (l.horizontal:ℝ)≤l.horizontal) l.shift).trans (paid.le.trans (mul_le_mul_of_nonneg_left cost (NNReal.coe_nonneg _)))

def convert (eps : 0<ε) (x : NativeClippedBoundaryTape.Row net slots) :
    NativeClippedBoundaryTape.Row ambient hosts :=
  ⟨endpoint e j x.src,endpoint e j x.dst,x.width,translate e j eps x.road⟩

def offers (eps : 0<ε) : List (NativeClippedBoundaryTape.Row ambient hosts) :=
  (NativeClippedBoundaryTape.inventory E qcap conn src j C size positive).map (convert e j eps)

theorem generated (eps : 0<ε) (r : NativeClippedBoundaryTape.Row ambient hosts) :
    r∈offers e j C size positive eps ↔ ∃(a : NativeGroupKeys.Member (NativeOrdinarySpanningHeader.source E qcap conn src j C size))
      (p : NativeOrdinaryAnchorReceipts.Registered net slots),
      NativeOrdinaryAnchorReceipts.register E qcap conn src j C size positive a=some p ∧
      ∃i,convert e j eps (NativeClippedBoundaryTape.issue p i)=r := by
  constructor
  · intro mem
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨a,p,reg,i,rfl⟩ := NativeClippedBoundaryTape.source E qcap conn src j C size positive x hit
    exact ⟨a,p,reg,i,rfl⟩
  · rintro ⟨a,p,reg,i,rfl⟩
    exact List.mem_map_of_mem (NativeClippedBoundaryTape.registered E qcap conn src j C size positive a p reg i)

theorem charge (eps : 0<ε) (p : NativeOrdinaryAnchorReceipts.Registered net slots) :
    (((NativeClippedBoundaryTape.rows p).map (convert e j eps)).map (fun r => (r.road.amount:ℝ))).sum≤
      (fee:ℝ)*(10*(p.mass:ℝ)+2*(p.unit:ℝ)*(p.gaps+1:Nat)) := by
  have exact_ (xs : List (NativeClippedBoundaryTape.Row net slots)) :
      ((xs.map (convert e j eps)).map (fun r => (r.road.amount:ℝ))).sum=
        (fee:ℝ)*(xs.map (fun r => (r.road.amount:ℝ))).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,mul_add]
      rfl
  rw [exact_]
  exact mul_le_mul_of_nonneg_left (NativeClippedBoundaryTape.money p) (NNReal.coe_nonneg _)

end UndirectedSSSP.NativeAtomOrdinaryOffers
