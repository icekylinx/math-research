import NativeSubatomClockPhysical

/-! Restrict the single certificate preorder to each compiled catalog
member. Its selected entry and metric use the same retained links as
the shared preorder scan. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockTours
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link)
open NativeCatalogTours (Local)
open NativeGroupKeys (Member)
open NativeSubatomPhysicalForest (Slot)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "S" => Slot es conn s j
local notation "G" => OriginalSSSP.Graph es
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "fee" => NativeSubatomScaleSource.fee es conn s j
local notation "legs" => NativeSubatomClockPhysical.edges es conn s j C pos
local notation "st" => NativeIntegerRouting.state E
local notation "good" => NativeIntegerRouting.good E
local notation "pre" => (NativePhysicalPreorder.run st).sites

def charge (e : Link (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1 S Nat) : ℝ := fee e.id
local notation "f" => charge es conn s j

theorem restricted (a : Member E) : ∃d : Local G pts a.val.tree f,
    (pre).filter (fun x => decide (x∈a.val.tree.leaves))=d.order := by
  obtain ⟨t,root,stored⟩ := List.mem_flatMap.mp (NativeGroupKeys.at_cut E a)
  obtain ⟨r,read⟩ := (NativeMergeHierarchy.mem_forest _ _).mp root
  obtain ⟨u,eq⟩ := NativeCertificateOrder.cut_node _ t _ stored
  let joined := (good).joined r t read
  let unique := (good).unique r t read
  let cert := NativeCertificateTour.attach t (legs r t read)
  let start := NativeCertificateOrder.start t
  let here := u.entry joined start.val start.property
  have prices : NativeCertificateOrder.Costs cert f := NativeCertificateOrder.attach_costs t _ _
    (NativeSubatomClockPhysical.paid es conn s j C pos r t read)
  let d : Local G pts u.tree f := ⟨u.certificate cert,u.joined joined,NativeCatalogTours.subunique u unique,here.val,here.property,
    NativeCatalogTours.subcosts u cert _ prices⟩
  refine ⟨eq ▸ d,?_⟩
  rw [Local.order_cast eq d,←eq]
  have where_ (x) (inside : decide (x∈u.tree.leaves)=true) : x∈NativeCertificateOrder.roster st good legs r := by
    rw [NativeCertificateOrder.roster_at _ _ _ r t read]
    exact (cert.tour_visits joined _ _).mem_iff.mpr (u.subset (of_decide_eq_true inside))
  rw [NativePhysicalPreorder.restriction st good legs r _ where_,NativeCertificateOrder.roster_at _ _ _ r t read]
  exact NativeCertificateRestrictions.restrict u cert joined unique start.val start.property

def data (a : Member E) := Classical.choose (restricted es conn s j C pos a)

theorem order (a : Member E) : (pre).filter (fun x => decide (x∈a.val.tree.leaves))=(data es conn s j C pos a).order :=
  Classical.choose_spec (restricted es conn s j C pos a)

theorem mass (a : Member E) : (data es conn s j C pos a).cert.mass=(a.val.tree.links.map f).sum :=
  NativeCertificateOrder.sum_cost _ _ (data es conn s j C pos a).priced

end UndirectedSSSP.NativeSubatomClockTours
