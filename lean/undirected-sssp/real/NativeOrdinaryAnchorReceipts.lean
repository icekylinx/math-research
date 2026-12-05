import NativeClippedDiscovery
import NativeDiscoveryReanchor

/-! Price the two endpoint connectors for each actual finish transition
at the first leaves of the rebuilt children. The sum over the connectors
uses the recorded permutation and the disjoint child certificate masses. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 60000
set_option pp.maxSteps 1800
namespace UndirectedSSSP.NativeOrdinaryAnchorReceipts
open scoped NNReal BigOperators
open NativeMergeHierarchy (Tree Link)
open NativeGroupProjection (address)
open NativeGroupKeys (Member)
open NativeClockGaps (Anchors Leg)
open NativeDiscoveryLocalBills (mass)
open NativeDiscoveryDirectory (Cache)
open NativeLocalGatePass (Price)
private theorem endpoints {k : Nat} (f : Fin (k+1)→ℝ≥0) :
    (∑i : Fin k,(f i.castSucc:ℝ))≤∑i : Fin (k+1),(f i:ℝ) ∧
    (∑i : Fin k,(f i.succ:ℝ))≤∑i : Fin (k+1),(f i:ℝ) := by
  let h (i : Fin (k+1)) : ℝ := f i
  have sums {n : Nat} (g : Fin n→ℝ) : (∑i,g i)=(List.ofFn g).sum := by
    rw [List.ofFn_eq_map,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have L := congrArg List.sum (List.ofFn_succ_last (f:=h))
  have R := congrArg List.sum (List.ofFn_succ (f:=h))
  simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero] at L R
  change (∑i : Fin k,h i.castSucc)≤∑i,h i ∧ (∑i : Fin k,h i.succ)≤∑i,h i
  simp only [sums]
  have last : 0≤h (Fin.last k) := (f _).coe_nonneg
  have first : 0≤h 0 := (f _).coe_nonneg
  constructor <;> linarith

variable {n v w b : Nat} {I V J : Type*} {G : OriginalOutput.Graph V ℝ≥0 J} {pts : Anchors (Fin n) V}
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→Price)
  (planning : Vector (ShadowCompiler.Row (Fin v) Price) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
local notation "idx" => cache.ready.idx
local notation "st" => NativeIntegerRouting.state rs
variable (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat) (stored : a.val.tree=.join l e r)
local notation "p" => address rs a
local notation "d" => ((idx).data.get p).size
local notation "kids" => ((idx).kids p).get
local notation "dir" => NativeRosterFinish.directory rs idx a l r e stored
local notation "positive" => NativeRosterFinish.size_positive rs idx a l r e stored
local notation "base" => cache.label ⟨p,⟨0,positive⟩⟩
local notation "out" => NativeDiscoveryDirectory.run rs embed height planning price fee cache p base
variable (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n))
include full
local notation "fit" => NativeDiscoveryMounted.size rs embed height planning price fee cache a l r e stored full
local notation "records" => NativeDiscoveryPackets.data (out).marks fit
local notation "entry" => (records).get
def member (i : Fin ((d-1)+1)) : Member rs := kids (entry i).1
local notation "kid" => member rs embed height planning price fee cache a l r e stored full
local notation "ix" => NativeClippedDiscovery.index rs embed height planning price fee cache full
def finish {N : Nat} {T H : Type*} : (t : Tree N T H) → {x : Fin N // x∈t.leaves}
  | .leaf v => ⟨v,List.mem_singleton_self _⟩
  | .join _ _ r => ⟨(finish r).val,List.mem_append_right _ (finish r).property⟩

variable (tip : (t : Tree n Unit Nat)→{x : Fin n // x∈t.leaves})
def representative (i : Fin ((d-1)+1)) : Fin n :=
  (tip (NativeIndexedGroups.rebuild ix (kid i))).val
local notation "first" => representative rs embed height planning price fee cache a l r e stored full tip
def previous (i : Fin ((d-1)+1)) : Fin n := (entry i).2.1
local notation "old" => previous rs embed height planning price fee cache a l r e stored full
def stamp (i : Fin ((d-1)+1)) : ℝ := (entry i).2.2
local notation "stamps" => stamp rs embed height planning price fee cache a l r e stored full
def amount (i : Fin ((d-1)+1)) : ℝ≥0 := cache.dist (first i) (old i)
local notation "quotes" => amount rs embed height planning price fee cache a l r e stored full tip
local notation "funds" => NativeDiscoveryMounted.funds rs embed height planning price fee cache a
variable (legs : NativeCertificateOrder.Edges (NativeIntegerRouting.state rs) G pts)
    (priced : ∀r t (read : (NativeIntegerRouting.state rs).trees.get r=some t) e (used : e∈t.links),(legs r t read e used).cost≤(fee e:ℝ))
    (physical : ∀i,∃edge : Leg G pts (embed (planning.get i).tail) (embed (planning.get i).head),edge.cost=(price i:ℝ))
local notation "pack" => NativeDiscoveryMounted.packet rs embed height planning price fee cache a l r e stored legs priced physical full

include full physical in
theorem recorded (i : Fin ((d-1)+1)) : (old) i∈((kid) i).val.tree.leaves := by
  have mem : entry i∈(out).marks := by
    rw [NativeDiscoveryPackets.data,NativeFinishTimeline.array_get]
    exact List.getElem_mem ..
  have h := NativeDiscoveryLocalRoutes.placed rs embed height planning price fee cache a l r e stored physical base (entry i) mem
  unfold NativeFinishCertificate.home at h
  rw [(dir).child_tree] at h
  exact h

theorem mounted (i : Fin ((d-1)+1)) : (first) i∈((kid) i).val.tree.leaves :=
  (NativeIndexedGroups.leaves ix ((kid) i)).mem_iff.mp (tip _).property

theorem timed (i : Fin (d-1)) : ((pack).between i).cost=(stamps) i.castSucc-(stamps) i.succ :=
  NativeDiscoveryPackets.quote _ _ _ _ i

theorem cited (i : Fin ((d-1)+1)) : (pack).anchor.get i=(old) i := Vector.getElem_map _ _

def anchors : Vector (Fin n) ((d-1)+1) := Vector.ofFn first
local notation "who" => anchors rs embed height planning price fee cache a l r e stored full tip

include priced in
theorem connector (i : Fin ((d-1)+1)) : ∃u : Leg G pts ((who).get i) ((pack).anchor.get i),u.cost=((quotes) i:ℝ) := by
  obtain ⟨path,paid⟩ := NativeDiscoveryLocalRoutes.quote rs embed height planning price fee cache ((kid) i) legs priced _ _
    (mounted rs embed height planning price fee cache a l r e stored full tip i)
    (recorded rs embed height planning price fee cache a l r e stored full physical i)
  have hx : (who).get i=first i := Vector.getElem_ofFn _
  have hy := cited rs embed height planning price fee cache a l r e stored full legs priced physical i
  exact ⟨NativeFinishTimeline.transport path hx.symm hy.symm,(NativeFinishTimeline.transport_cost path hx.symm hy.symm).trans paid⟩

include full physical in
theorem within (i : Fin ((d-1)+1)) : ((quotes) i:ℝ)≤(mass fee ((kid) i).val.tree:ℝ) := by
  obtain ⟨root,t,read,u,eq⟩ := NativeDiscoveryLocalBills.root rs ((kid) i)
  have hx := mounted rs embed height planning price fee cache a l r e stored full tip i
  have hy := recorded rs embed height planning price fee cache a l r e stored full physical i
  rw [←eq] at hx hy
  have val := NativeDiscoveryMetric.diameter st (NativeIntegerRouting.good rs) fee root t read u ((first) i) ((old) i) hx hy
  rw [eq,←NativeDiscoveryLocalBills.real_mass] at val
  change ((cache.dist _ _):ℝ)≤_
  rw [cache.metric]
  exact val

include full physical in
theorem total : (∑i : Fin ((d-1)+1),((quotes) i:ℝ))≤(mass fee a.val.tree:ℝ) := by
  let f (i : Fin d) : ℝ := mass fee (kids i).val.tree
  have tally := NativeFinishTimeline.sum_array (out).marks fit (fun m => f m.1)
  have perm := (NativeClippedDiscovery.marked rs embed height planning price fee cache full p base).map f
  rw [List.map_map,Function.comp_def] at perm
  have table : ((List.finRange d).map f).sum=∑i,f i := by
    rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  calc
    _ ≤ ∑i : Fin ((d-1)+1),f (entry i).1 := Finset.sum_le_sum fun i _ =>
      within rs embed height planning price fee cache a l r e stored full tip physical i
    _ = ∑i : Fin d,f i := tally.trans (perm.sum_eq.trans table)
    _ ≤ _ := by
      dsimp only [f]
      exact_mod_cast NativeDiscoveryPeriod.child_mass rs embed height planning price fee cache a l r e stored

local notation "con" => connector rs embed height planning price fee cache a l r e stored full tip legs priced physical
local notation "time" => timed rs embed height planning price fee cache a l r e stored full legs priced physical
def packet := NativeDiscoveryReanchor.packet pack stamps time id monotone_id who (fun i => Classical.choose (con i)) (pack).reserve (pack).nonnegative

theorem budget (Q : ℝ≥0) (rowPrice : ∀i,(planning.get i).cost=(price i:Price))
    (boundary : ∀i : Fin d,height (NativeCatalogBoundaries.cut rs (kids i))=(Q:Price)) :
    (∑i,((packet rs embed height planning price fee cache a l r e stored full tip legs priced physical).between i).cost)≤
      10*(mass fee a.val.tree:ℝ)+2*(Q:ℝ)*d := by
  have before := NativeDiscoveryMounted.actual_bill rs embed height planning price fee cache a l r e stored legs priced physical full Q rowPrice boundary
  have moved := NativeDiscoveryReanchor.bounded pack stamps time id monotone_id who (fun i => Classical.choose (con i))
    quotes (fun i => Classical.choose_spec (con i)) (pack).reserve (pack).nonnegative before
  exact moved.trans (by linarith [total rs embed height planning price fee cache a l r e stored full tip physical])

local notation "pointAt" => anchors rs embed height planning price fee cache a l r e stored full
local notation "side" => connector rs embed height planning price fee cache a l r e stored full
local notation "debit" => amount rs embed height planning price fee cache a l r e stored full

/-- The binary calendar boundary goes from the last emitted physical leaf
of the left child to the first of the right child. -/
def crossing (i : Fin (d-1)) : Leg G pts
    ((pointAt finish).get i.castSucc) ((pointAt NativeCertificateOrder.start).get i.succ) :=
  NativeCertificateTrace.join (NativeCertificateTrace.join
    (Classical.choose (side finish legs priced physical i.castSucc)) ((pack).between i))
    (Classical.choose (side NativeCertificateOrder.start legs priced physical i.succ)).back

theorem crossing_cost (i : Fin (d-1)) :
    (crossing rs embed height planning price fee cache a l r e stored full legs priced physical i).cost=
      ((debit finish i.castSucc):ℝ)+((stamps i.castSucc)-(stamps i.succ))+(debit NativeCertificateOrder.start i.succ:ℝ) := by
  simp only [crossing,NativeCertificateTrace.join_cost]
  change (Classical.choose (side finish legs priced physical i.castSucc)).cost+((pack).between i).cost+
    (Classical.choose (side NativeCertificateOrder.start legs priced physical i.succ)).cost=_
  rw [Classical.choose_spec (side finish legs priced physical i.castSucc),Classical.choose_spec (side NativeCertificateOrder.start legs priced physical i.succ),time i]

theorem crossing_budget (Q : ℝ≥0) (rowPrice : ∀i,(planning.get i).cost=(price i:Price))
    (boundary : ∀i : Fin d,height (NativeCatalogBoundaries.cut rs (kids i))=(Q:Price)) :
    (∑i,(crossing rs embed height planning price fee cache a l r e stored full legs priced physical i).cost)≤
      10*(mass fee a.val.tree:ℝ)+2*(Q:ℝ)*d := by
  have before := NativeDiscoveryMounted.actual_bill rs embed height planning price fee cache a l r e stored legs priced physical full Q rowPrice boundary
  have left := total rs embed height planning price fee cache a l r e stored full finish physical
  have right := total rs embed height planning price fee cache a l r e stored full NativeCertificateOrder.start physical
  have L := (endpoints (debit finish)).1.trans left
  have R := (endpoints (debit NativeCertificateOrder.start)).2.trans right
  simp only [crossing_cost,Finset.sum_add_distrib]
  simp only [time] at before
  linarith only [before,L,R]

/-- The two endpoint vectors reflect the order of the installed child
list. The physical calendar uses the first vector for activation. The
adjacent retiming uses last-to-first transitions between distinct children. -/
structure Registered {N : Nat} {V J : Type} (G : OriginalOutput.Graph V ℝ≥0 J) (pts : Anchors (Fin N) V) where
  gaps : Nat
  unit : ℝ≥0
  mass : ℝ≥0
  children : NativeGapRelease.Children G pts gaps
  last : Vector (Fin N) (gaps+1)
  across : ∀i : Fin gaps,Leg G pts (last.get i.castSucc) (children.anchor.get i.succ)
  price : Fin gaps→ℝ
  actual : ∀i,(across i).cost=price i
  charged : (∑i,price i)≤10*(mass:ℝ)+2*(unit:ℝ)*(gaps+1:Nat)

section Actual
omit full
variable {N M : Nat} (es : OriginalSSSP.Edges N M) (q : ℝ≥0) (conn : TruncatedPrim.Connected (OriginalLocal.tagged es))
  (source : Fin N) (j C : Nat) (pos : 0<C) (qp : 0<q)
local notation "U" => NativeSubatomClockRouting.unit es conn source j C pos
local notation "E" => NativeOrdinarySpanningHeader.source es q conn source j C pos
local notation "site" => NativeSubatomSparseInput.place es conn source j
local notation "plan" => NativeSubatomSparseInput.planning es conn source j
local notation "weight" => NativeSubatomClockDispatch.weight es conn source j
local notation "feeAt" => NativeOrdinaryHeaderSource.grade (NativeSubatomScaleSource.fee es conn source j) (NativeSubatomExteriorBridges.fee es conn source j)
local notation "width" => NativeOrdinaryHeaderSource.width U q
local notation "pts_" => NativeSubatomPositiveRoutes.anchors es conn source j
local notation "net" => NativeOrdinaryWriters.graph (OriginalSSSP.Graph es) (pts_).site (NativeSubatomBusinessRows.wires es conn source j)
local notation "H" => NativeClippedDiscovery.height es q conn source j C pos
local notation "fund" => fun e => feeAt e.id
local notation "data" => NativeClippedDiscovery.cache E site H plan weight fund
local notation "edges" => NativeClippedDiscovery.legs es q conn source j C pos qp
local notation "pre" => NativeClippedDiscovery.preorder es q conn source j C pos qp

def register (x : Member E) : Option (Registered net pts_) :=
  match h : x.val.tree with
  | .leaf _ => none
  | .join L k R => by
    let arity := ((data).ready.idx.data.get (address E x)).size
    let Q := NativeDiscoveryPacketCatalog.level width k.height
    let parentMass := NativeDiscoveryLocalBills.mass fund x.val.tree
    have prices : ∀z t (found : (NativeIntegerRouting.state E).trees.get z=some t) edge (inside : edge∈t.links),
        (edges z t found edge inside).cost≤(feeAt edge.id:ℝ) := fun _ _ _ _ _ => by simp [NativeClippedDiscovery.legs,NativeClockGaps.Leg.cost]
    have real : ∀i,∃l : Leg net pts_ (site ((plan).get i).tail) (site ((plan).get i).head),l.cost=(weight i:ℝ) := by
      intro i
      let l := NativeSubatomPlanningLegs.occurrence es conn source j i
      exact ⟨⟨l.horizontal,NativeOrdinaryWriters.lift _ _ _ l.path,l.vertical,l.shift⟩,NativeSubatomPlanningLegs.cost es conn source j i⟩
    let firsts := packet E site H plan weight fund data x L R k h pre NativeCertificateOrder.start edges prices real
    let lasts := anchors E site H plan weight fund data x L R k h pre finish
    let arcs := crossing E site H plan weight fund data x L R k h pre edges prices real
    let cost (i : Fin (arity-1)) :=
      ((amount E site H plan weight fund data x L R k h pre finish i.castSucc):ℝ)+
      (stamp E site H plan weight fund data x L R k h pre i.castSucc-stamp E site H plan weight fund data x L R k h pre i.succ)+
      (amount E site H plan weight fund data x L R k h pre NativeCertificateOrder.start i.succ:ℝ)
    have actual : ∀i,(arcs i).cost=cost i := crossing_cost E site H plan weight fund data x L R k h pre edges prices real
    have total := crossing_budget E site H plan weight fund data x L R k h pre edges prices real Q
      (NativeSubatomClockPackets.weights es conn source j)
      (NativeDiscoveryPacketCatalog.boundary E H width (data).ready.idx x L R k h (fun _ => Fin.lastCases_castSucc ..))
    have many : 0<arity := NativeRosterFinish.size_positive E (data).ready.idx x L R k h
    have len : arity-1+1=arity := by omega
    refine some ⟨arity-1,Q,parentMass,firsts,lasts,arcs,cost,actual,?_⟩
    rw [len]
    simpa only [←actual] using total
def sizes := (data).ready.idx.data.map (fun block => block.size)

theorem sizes_at (a : Member E) :
    (sizes es q conn source j C pos).get (address E a)=((data).ready.idx.data.get (address E a)).size :=
  Vector.getElem_map _ (address E a).isLt

theorem sizes_total : (∑r,(sizes es q conn source j C pos).get r)=(NativeCatalogBoundaries.catalog E).entries.length := by
  change (∑r,((data).ready.idx.data.map (fun block => block.size)).get r)=_
  have each (r) : ((data).ready.idx.data.map (fun block => block.size)).get r=((data).ready.idx.data.get r).size :=
    Vector.getElem_map _ r.isLt
  simp_rw [each]
  exact (data).ready.idx.cells

theorem capacity (a : Member E) : (register es q conn source j C pos qp a).elim 0 Registered.gaps≤
    (sizes es q conn source j C pos).get (address E a) := by
  rw [sizes_at]
  unfold register
  split
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

end Actual
end UndirectedSSSP.NativeOrdinaryAnchorReceipts
