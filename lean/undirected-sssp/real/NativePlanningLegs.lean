import NativeShadowGroups
import NativeCertificateTrace

/-! Every actual wide planning occurrence has a numbered undirected
clock leg. Padding its vertical allowance to the stored finite price
makes discovery pricing a direct read of that occurrence, independently
of how the supporting original walk is represented. -/

noncomputable section
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativePlanningLegs
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeClockGaps (Anchors Leg Route)
open NativeWideDefining (Vertex role)
open NativeShadowGeometry (Price)
open NativeShadowRouting (Occurrence planning)
open NativeShadowGroups (embed)
open NativeCertificateTrace (stationary)
open OriginalOutput (Graph OriginalWalk)

theorem numbered {V I : Type*} {G : Graph V ℝ≥0 I} {x y : V} {w : ℝ≥0} (walk : OriginalWalk G x y w) :
    Nonempty (Route G x y w) := by
  induction walk with
  | nil => exact ⟨.point _⟩
  | @snoc u v d w i prior used allowed ih =>
    obtain ⟨prefixRoute⟩ := ih
    exact ⟨.join prefixRoute (.edge i w used)⟩

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "out" => NativeRadialCompiler.referenceGraph q
local notation "H" => (out).reference.index.size
local notation "P" => H+V+V
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "data" => NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters N))
local notation "es₀" => NativeWideRows.edges q 4
local notation "bank" => NativeWideBlocks.bank es₀ (NativeWideRows.mesh q 4) (NativeWideRows.macroRow q)

def host (x : Vertex q) := ((data).get (role q x).site).host

def shadowHost : NativeShadowForest.Point q → Fin N := NativeShadowForest.site q

def points : Anchors (Fin P) (Fin N) where
  site := Fin.addCases (shadowHost q) (host q)
  offset := Fin.addCases (NativeShadowForest.phase q) (fun x => NativePlanningMetric.sigma q (role q x))

theorem at_target (x : Vertex q) : (points q).site (embed q x)=host q x ∧
    (points q).offset (embed q x)=NativePlanningMetric.sigma q (role q x) := by simp [points,NativeShadowGroups.embed]

def row (limit : Nat) (i : Occurrence q limit) : NativeWideDefining.Row q :=
  (bank).get ⟨i.val,by simpa [NativeShadowSeeds.input,NativeShadowGeometry.input] using i.isLt⟩

theorem occurs (limit : Nat) (i : Occurrence q limit) : row q limit i∈bank := List.get_mem _ _

theorem projected (limit : Nat) (i : Occurrence q limit) :
    (planning q limit).get i=NativeShadowGeometry.projected q (row q limit i) := by
  change ((bank).map (NativeShadowGeometry.projected q)).toArray[i.val]=_
  rw [List.getElem_toArray,List.getElem_map]
  rfl

def price (limit : Nat) (i : Occurrence q limit) := NativeWideBlocks.price es₀ (row q limit i)

theorem price_at (limit : Nat) (i : Occurrence q limit) :
    ((planning q limit).get i).cost=(price q limit i : Price) := congrArg ShadowCompiler.Row.cost (projected q limit i)

theorem paid (limit : Nat) (i : Occurrence q limit) :
    ∃ witness : Leg G (points q) (embed q ((planning q limit).get i).tail) (embed q ((planning q limit).get i).head),
      witness.cost=(price q limit i:ℝ) := by
  let a := (planning q limit).get i
  have origin : NativePlanningMetric.Paid q (role q a.tail) (role q a.head) (price q limit i) := by
    dsimp only [a]
    rw [projected]
    exact NativeWideDefining.paid q _ (occurs q limit i)
  obtain ⟨w,walk,le⟩ := origin
  let p := price q limit i
  have covering : w≤p := by
    exact_mod_cast (le_add_of_nonneg_right (abs_nonneg _)).trans le
  have residual : ((p-w:ℝ≥0):ℝ)=(p:ℝ)-(w:ℝ) := NNReal.coe_sub covering
  have left := at_target q a.tail
  have right := at_target q a.head
  have path : OriginalWalk G ((points q).site (embed q a.tail)) ((points q).site (embed q a.head)) w := by
    rw [left.1,right.1]
    exact walk
  have height : |(points q).offset (embed q a.head)-(points q).offset (embed q a.tail)|≤((p-w:ℝ≥0):ℝ) := by
    rw [residual,right.2,left.2,abs_sub_comm]
    linarith
  refine ⟨⟨w,Classical.choice (numbered path),p-w,height⟩,?_⟩
  change (w:ℝ)+((p-w:ℝ≥0):ℝ)=(p:ℝ)
  rw [residual]
  ring

def occurrence (limit : Nat) (i : Occurrence q limit) := Classical.choose (paid q limit i)

theorem occurrence_cost (limit : Nat) (i : Occurrence q limit) :
    (occurrence q limit i).cost=(price q limit i:ℝ) := Classical.choose_spec (paid q limit i)

theorem retained (limit : Nat) (a : NativeSparseGroupGraph.Arc (NativeShadowMerge.records q limit) (NativeShadowSeeds.input q limit).rows.length)
    (present : a∈NativeShadowGroups.arcs q limit) (height : ℝ≥0)
    (finite : NativeShadowGroups.height q limit a.boundary=(height:Price)) :
    (occurrence q limit a.id).cost<(height:ℝ) := by
  have low := (NativeSparseGroupGraph.retained (NativeShadowMerge.records q limit) (embed q)
    (NativeShadowGroups.height q limit) (planning q limit) a present).1
  rw [price_at,finite] at low
  rw [occurrence_cost]
  exact_mod_cast WithTop.coe_lt_coe.mp low

end UndirectedSSSP.NativePlanningLegs
