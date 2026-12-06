import NativeMemoryPhysicalRoutes

/-! Read each endpoint's cached physical role row once. At a common original
vertex the zero-edge walk realizes exactly the required vertical displacement.
All other pairs use the shared installed certificate table. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativePreparedSiteRoutes
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeCertificateRouter (Quote)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Handle Forest)
open OriginalOutput (Graph)
variable {A V J : Type*} [DecidableEq V] {G : Graph V ℝ≥0 J} {pts : Anchors A V}

def read (view : A→V×ℝ) (exact_ : ∀a,view a=(pts.site a,pts.offset a))
    (old : ∀a b,Quote G pts a b) (a b : A) : Quote G pts a b :=
  let x := view a
  let y := view b
  if same : x.1=y.1 then
    let delta : ℝ≥0 := ⟨|y.2-x.2|,abs_nonneg _⟩
    let path : Leg G pts a b :=
      ⟨0,by
          have site : pts.site a=pts.site b :=
            (congrArg Prod.fst (exact_ a)).symm.trans (same.trans (congrArg Prod.fst (exact_ b)))
          rw [site]
          exact .point _,delta,by
          change |pts.offset b-pts.offset a|≤|(view b).2-(view a).2|
          rw [exact_ a,exact_ b]⟩
    ⟨delta,⟨path,by change (0:ℝ)+(delta:ℝ)=(delta:ℝ);simp⟩⟩
  else old a b

theorem shared {view : A→V×ℝ} (exact_ : ∀a,view a=(pts.site a,pts.offset a))
    (old : ∀a b,Quote G pts a b) (a b : A) (same : pts.site a=pts.site b) :
    ((read view exact_ old a b).amount:ℝ)=|pts.offset b-pts.offset a| := by
  have hit : (view a).1=(view b).1 := by rw [exact_ a,exact_ b];exact same
  unfold read
  rw [dite_eq_left hit]
  change |(view b).2-(view a).2|=|pts.offset b-pts.offset a|
  rw [exact_ a,exact_ b]

theorem displacement (w : Quote G pts a b) : |pts.offset b-pts.offset a|≤(w.amount:ℝ) :=
  (w.leg.shift.trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))).trans_eq w.priced

theorem lesser {view : A→V×ℝ} (exact_ : ∀a,view a=(pts.site a,pts.offset a))
    (old : ∀a b,Quote G pts a b) (a b : A) : (read view exact_ old a b).amount≤(old a b).amount := by
  by_cases same : pts.site a=pts.site b
  · apply NNReal.coe_le_coe.mp
    rw [shared exact_ old a b same,←(old a b).priced]
    exact (old a b).leg.shift.trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))
  · have no : (view a).1≠(view b).1 := by rw [exact_ a,exact_ b];exact same
    simp only [read,dite_eq_right no,le_refl]

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "H" => NativeMemoryJobs.Handle q D
local notation "points" => NativeCappedMemory.anchors q p D

def coordinates {b c : Nat} (rows : NativeRoles.Table n b) (a : NativeCopiedRows.Copy n c) : Fin n×ℝ :=
  let row := rows.get a.site
  let shift := match a.role.role with
    | .hard | .entry => 0
    | .sentinel | .receipt => -row.envelope.b.eval
    | .early | .earlyClone => -(16*row.envelope.beta)
    | .late | .lateClone => 16*row.envelope.beta
  (row.host,shift)

def base : ∀a b : H,Quote (OriginalRows.graph (HardeningPipeline.edges q.numerical)) points a b :=
  let rows := NativeRoles.table (geometry q p)
  let old := NativeMemoryPhysicalRoutes.quotes q p D
  read (coordinates rows) (fun _ => rfl) old

theorem cheaper (a b : H) : (base q p D a b).amount≤(NativeMemoryPhysicalRoutes.quotes q p D a b).amount :=
  lesser (view:=coordinates (NativeRoles.table (geometry q p))) (fun _ => rfl) _ a b

theorem at_site (a b : H) (same : (points).site a=(points).site b) :
    ((base q p D a b).amount:ℝ)=|(points).offset b-(points).offset a| :=
  shared (view:=coordinates (NativeRoles.table (geometry q p))) (fun _ => rfl) _ a b same

end UndirectedSSSP.NativePreparedSiteRoutes
