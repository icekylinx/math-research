import NativeRetimeComponentGeometry
import NativePreplacementClocks
import NativeGraftNormalizedSource

/-! Assign each actual physical packet to the last containing normalized
source owner in the source preorder. A component with no positive owner
has zero physical bill. This lookup characterizes ownership independently
of the two placements that produced the packet. -/
noncomputable section
namespace UndirectedSSSP.NativeRetimePacketOwner
open scoped NNReal
open NativePreplacementClocks (Host hosts weight ratio)
open NativeGraftPositiveScale (Input Edge view)
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (prepare assign)
open NativeCertificateRestrictions (Node)
variable {k : Nat}

def owner (C : Nat) (cp : 0<C) (t : Input k) (xs : List (Fin k)) : Option (Host t) :=
  (hosts C cp t).reverse.find? (fun h => xs.all (fun x => decide (x∈h.source.tree.leaves)))

private theorem root_or_free (C : Nat) (cp : 0<C) (t : Input k) (ordered : t.Ordered)
    (free : ∀e∈t.links,e.height≤0 → (e.id:ℝ)=0) :
    weight t≤0 ∨ ∃h∈hosts C cp t,h.source.tree=t := by
  cases t with
  | leaf => exact Or.inl le_rfl
  | join l e r =>
    by_cases pos : 0<e.height
    · right
      simp only [hosts,view,dite_eq_left pos,NativeScaleMass.native,prepare,assign,
        NativePreplacementClocks.scan,NativeScaleClocks.owns,Option.any,Bool.not_false,
        ite_true,List.mem_cons]
      exact ⟨_,Or.inl rfl,rfl⟩
    · left
      have mass := NativePreplacementClocks.mass_bound (l.join e r) ordered free
      simpa only [view,dite_eq_right pos,NativeScaleRoots.physicalMass,Tree.links,List.map_nil,List.sum_nil] using mass

theorem absent (C : Nat) (cp : 0<C) (t : Input k) (xs : List (Fin k))
    (inside : xs⊆t.leaves) (ordered : t.Ordered) (free : ∀e∈t.links,e.height≤0 → (e.id:ℝ)=0)
    (none_ : owner C cp t xs=none) : weight t≤0 := by
  rcases root_or_free C cp t ordered free with cheap|⟨h,seen,atRoot⟩
  · exact cheap
  · have no := List.find?_eq_none.mp none_ h (List.mem_reverse.mpr seen)
    have yes : xs.all (fun x => decide (x∈h.source.tree.leaves))=true := by
      rw [atRoot,List.all_eq_true]
      exact fun x hx => decide_eq_true (inside hx)
    exact (no yes).elim

theorem posted (C : Nat) (cp : 0<C) (t : Input k) (xs : List (Fin k)) (h : Host t)
    (hit : owner C cp t xs=some h) : h∈hosts C cp t ∧ xs⊆h.source.tree.leaves := by
  refine ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some hit),?_⟩
  have selected : xs.all (fun x => decide (x∈h.source.tree.leaves))=true :=
    List.find?_some (p:=fun h : Host t => xs.all (fun x => decide (x∈h.source.tree.leaves))) (a:=h) hit
  have all := List.all_eq_true.mp selected
  exact fun x hx => of_decide_eq_true (all x hx)

open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeGraftInnerSources (Shape old)
open NativeRetimeComponentGeometry (packetRows packet_component packet_group)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "state" => NativeGraftCombinedRoster.state bank
local notation "src" => fun a => old q (NativeMemoryCertificateOrigins.origin out eps a)
local notation "price" => NativeMemoryInstalledRoutes.bill (q:=q) (limit:=limit) (ε:=ε) (f:=f) (d:=d) (fees:=fees) out eps
set_option maxHeartbeats 1000000

theorem actual (C : Nat) (cp : 0<C) (δ η ν : ℝ) (i : Fin f.roots.size) (tick : Nat) :
    let xs := packetRows out eps δ η ν i.val tick
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧
      match owner C cp t (xs.map src) with
      | none => price xs≤0
      | some h => h∈hosts C cp t ∧ (xs.map src)⊆h.source.tree.leaves ∧ 0<h.level.now.tape.unit ∧
          price xs/h.level.now.tape.unit≤2*ratio h := by
  intro xs
  obtain ⟨r,t,stored,inside⟩ := packet_component out eps δ η ν i tick
  have inRoot : xs.map src⊆t.leaves := by
    intro x mem
    obtain ⟨a,atA,rfl⟩ := List.mem_map.mp mem
    exact inside a atA
  have sorted := NativeGraftSourceHierarchy.actual bank eps stored
  have free (e) (seen : e∈t.links) (nonpos : e.height≤0) : (e.id:ℝ)=0 := by
    obtain ⟨nn,paid⟩ := NativeGraftCombinedMetric.priced bank eps stored seen
    rw [le_antisymm nonpos nn,mul_zero] at paid
    exact le_antisymm paid e.id.coe_nonneg
  have charged (u : Node t) (ok : ∀a∈xs,src a∈u.tree.leaves) : price xs≤2*weight u.tree := by
    change price (packetRows out eps δ η ν i.val tick)≤_
    rw [packet_group out eps δ η ν i.val tick t u ok]
    exact NativeMemoryInstalledRoutes.budget out eps r t stored u _
  refine ⟨r,t,stored,?_⟩
  cases read : owner C cp t (xs.map src) with
  | none =>
    have no := absent C cp t _ inRoot sorted free read
    have paid := charged .root inside
    change price xs≤2*weight t at paid
    linarith
  | some h =>
    obtain ⟨seen,within⟩ := posted C cp t _ h read
    have positive := NativePreplacementClocks.positive C cp t sorted h seen
    have paid := charged h.source (fun a member => within (List.mem_map_of_mem member))
    refine ⟨seen,within,positive,?_⟩
    simpa only [ratio,mul_div_assoc] using div_le_div_of_nonneg_right paid positive.le

end UndirectedSSSP.NativeRetimePacketOwner
