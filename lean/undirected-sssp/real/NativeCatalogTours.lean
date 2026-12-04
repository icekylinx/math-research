import NativeRecordLegs
import NativeFinishGroups

/-! A stored catalog member inherits the actual entered preorder and
the physical certificate of its native root. Its link weights are read
from the original numbered merge records, including atom links. -/

noncomputable section
set_option maxHeartbeats 1100000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCatalogTours
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeCertificateTour (Certificate)
open NativeCertificateRestrictions (Node)
open NativeCertificateOrder (Costs)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)

theorem subunique {n : Nat} {I W : Type*} {t : Tree n I W} (u : Node t) (good : t.leaves.Nodup) : u.tree.leaves.Nodup := by
  induction u with
  | root => exact good
  | left u ih => exact ih (List.nodup_append.mp good).1
  | right u ih => exact ih (List.nodup_append.mp good).2.1

theorem subcosts {n : Nat} {I W V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors (Fin n) V}
    {t : Tree n I W} (u : Node t) (cert : Certificate G pts t) (f : Link n I W→ℝ) (good : Costs cert f) :
    Costs (u.certificate cert) f := by
  induction u with
  | root => exact good
  | left u ih => cases cert with | fork L _ _ => exact ih L good.1
  | right u ih => cases cert with | fork _ _ R => exact ih R good.2.2

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupKeys (Member)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
local notation "P" => H+V+V
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativePlanningLegs.points q

structure Local {v : Nat} {I W X J : Type*} (graph : Graph X ℝ≥0 J) (layout : Anchors (Fin v) X)
    (t : Tree v I W) (charge : Link v I W→ℝ) where
  cert : Certificate graph layout t
  joined : t.Joined
  unique : t.leaves.Nodup
  entry : Fin v
  located : entry∈t.leaves
  priced : Costs cert charge

def Local.order {v : Nat} {I W X Y : Type*} {graph : Graph X ℝ≥0 Y} {layout : Anchors (Fin v) X}
    {t : Tree v I W} {f : Link v I W→ℝ} (entry : Local graph layout t f) :=
  (entry.cert.tour entry.joined entry.entry entry.located).visits

theorem Local.order_cast {v : Nat} {I W X Y : Type*} {graph : Graph X ℝ≥0 Y} {layout : Anchors (Fin v) X}
    {t u : Tree v I W} {f : Link v I W→ℝ} (eq : t=u) (entry : Local graph layout t f) :
    ((eq ▸ entry : Local graph layout u f)).order=entry.order := by subst u; rfl

variable (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit

def charge (e : Link P (NativeShadowMerge.Id q) Nat) : ℝ := NativeRecordLegs.cost q e.id

def Agrees (a : Member rows) (localData : Local G pts a.val.tree (charge q)) : Prop :=
  ∃ (r : Fin P) (t : NativeRecordLegs.Outer q) (read : (NativeIntegerRouting.state rows).trees.get r=some t),
    let ref := NativeRecordLegs.tree q limit r t read
    let good := NativeIntegerRouting.good rows
    let start := NativeCertificateOrder.start t
    (ref.tour (good.joined r t read) start.val start.property).visits.filter (fun x => decide (x∈a.val.tree.leaves))=
      (localData.cert.tour localData.joined localData.entry localData.located).visits

theorem exists_local (a : Member rows) : ∃ localData : Local G pts a.val.tree (charge q), Agrees q limit a localData := by
  obtain ⟨t,root,stored⟩ := List.mem_flatMap.mp (NativeGroupKeys.at_cut rows a)
  obtain ⟨r,read⟩ := (NativeMergeHierarchy.mem_forest _ _).mp root
  obtain ⟨u,eq⟩ := NativeCertificateOrder.cut_node _ t _ stored
  let good := NativeIntegerRouting.good rows
  let joined := good.joined r t read
  let unique := good.unique r t read
  let ref := NativeRecordLegs.tree q limit r t read
  let start := NativeCertificateOrder.start t
  let entry := u.entry joined start.val start.property
  have prices : Costs ref (charge q) := NativeCertificateOrder.attach_costs t _ _ (fun e he =>
    Classical.choose_spec (NativeRecordLegs.link q limit r t read e he))
  let here : Local G pts u.tree (charge q) := ⟨u.certificate ref,u.joined joined,subunique u unique,entry.val,entry.property,
    subcosts u ref _ prices⟩
  let moved : Local G pts a.val.tree (charge q) := eq ▸ here
  refine ⟨moved,r,t,read,?_⟩
  change (ref.tour joined start.val start.property).visits.filter (fun x => decide (x∈a.val.tree.leaves))=moved.order
  rw [Local.order_cast eq here,←eq]
  exact NativeCertificateRestrictions.restrict u ref joined unique start.val start.property

def localData (a : Member rows) := Classical.choose (exists_local q limit a)

theorem global_order (a : Member rows) : Agrees q limit a (localData q limit a) :=
  Classical.choose_spec (exists_local q limit a)

theorem mass (a : Member rows) : (localData q limit a).cert.mass=(a.val.tree.links.map (charge q)).sum :=
  NativeCertificateOrder.sum_cost _ _ (localData q limit a).priced

end UndirectedSSSP.NativeCatalogTours
