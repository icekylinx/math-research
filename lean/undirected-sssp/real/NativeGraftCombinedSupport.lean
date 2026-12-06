import NativeGraftCombinedRoster
import NativeGraftCopyPockets

/-! Embed each buffered outer threshold component and every contracted
inner atom container in the same stored global physical source hierarchy.
Inner descriptors select their own native source subtree. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftCombinedSupport
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeWideDefining (Vertex)
open NativeShadowGroups (embed)
open NativeGraftCombinedNames (Count source)
open NativeGraftInnerSources (Shape old projection)
open NativeGraftCombinedForest (tree)
open NativeMergeHierarchy (Tree)
open NativeCertificateRestrictions (Node)
open NativeCertificateOrder (start)
open NativeCutComponents (cuts)
open NativeRecordLegs (Outer)
variable {N : Nat} {I W : Type*} {t : Tree N I W}

def below : {t : Tree N I W} → (u : Node t) → Node u.tree → Node t
  | _,.root,v => v
  | _,.left z,v => .left (below z v)
  | _,.right z,v => .right (below z v)

theorem transport {a b : Tree N I W} (eq : a=b) (v : Node b) : ∃u : Node a,u.tree=v.tree := by
  cases eq;exact ⟨v,rfl⟩

theorem below_tree (u : Node t) (v : Node u.tree) : (below u v).tree=v.tree := by
  induction u with
  | root => rfl
  | left u ih | right u ih => exact ih v

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε)
local notation "raw" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "built" => NativeBufferedForest.run q limit
local notation "state" => NativeGraftCombinedRoster.state b
local notation "real" => NativeGraftCombinedForest.forest b

theorem cut (h : Nat) (pos : 0<h) (t z : Outer q) (atZ : z∈t.cutSubtrees (fun k => decide (k<h))) :
    ∃u : Node (tree b t),u.tree=tree b z := by
  induction t with
  | leaf x => exact ⟨.root,congrArg (tree b) (List.mem_singleton.mp atZ).symm⟩
  | join l e r il ir =>
    by_cases hit : e.height<h
    · have eq : z=.join l e r := by simpa [Tree.cutSubtrees,hit] using atZ
      exact ⟨.root,congrArg (tree b) eq.symm⟩
    · have nz : e.height≠0 := by omega
      rw [tree,ite_eq_right nz]
      have rest : z∈l.cutSubtrees (fun k => decide (k<h))++r.cutSubtrees (fun k => decide (k<h)) := by
        simpa [Tree.cutSubtrees,hit] using atZ
      rcases List.mem_append.mp rest with left|right
      · obtain ⟨u,eq⟩ := il left;exact ⟨.left u,eq⟩
      · obtain ⟨u,eq⟩ := ir right;exact ⟨.right u,eq⟩

theorem zero (t z : Outer q) (atZ : z∈t.cutSubtrees (fun k => decide (k<1))) :
    tree b z=NativeGraftCombinedPockets.build b z := by
  induction t with
  | leaf x => obtain rfl := List.mem_singleton.mp atZ;rfl
  | join l e r il ir =>
    by_cases hit : e.height=0
    · have eq : z=.join l e r := by simpa [Tree.cutSubtrees,hit] using atZ
      rw [eq,tree,ite_eq_left hit]
    · have rest : z∈l.cutSubtrees (fun k => decide (k<1))++r.cutSubtrees (fun k => decide (k<1)) := by
        simpa [Tree.cutSubtrees,hit] using atZ
      exact (List.mem_append.mp rest).elim il ir

private theorem root (eps : 0<ε) {r t} (held : (raw).trees.get r=some t) : ∃k,(state).trees.get k=some (tree b t) := by
  refine ⟨_,(NativeGraftCombinedRoster.stored b eps _ _).mpr ⟨List.mem_append_left _ ?_,rfl⟩⟩
  exact List.mem_map_of_mem ((NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,held⟩)

theorem pocket (eps : 0<ε) (z : NativeAtomPockets.Pocket q) (atZ : z∈cuts (built) 1) :
    ∃r, ∃t : Shape q,(state).trees.get r=some t ∧ ∃u : Node t,∃a : Outer q,
      u.tree=NativeGraftCombinedPockets.build b a ∧ (∀x,x∈z.leaves ↔ x∈a.leaves) ∧
      NativeGraftCutLookup.lookup b (start a).val=NativeAtomPockets.chosen b z := by
  let first := NativeCertificateOrder.start z
  obtain ⟨r,t,held,u,sub,eq⟩ := NativeGraftCertificateCuts.support q limit 1 z atZ first.val first.property
  obtain ⟨v,found⟩ := cut b 1 (by decide) t u.tree sub
  obtain ⟨k,record⟩ := root b eps held
  exact ⟨k,tree b t,record,v,u.tree,found.trans (zero b t u.tree sub),eq,
    NativeGraftCutLookup.consistent b atZ _ ((eq _).mpr (start u.tree).property)⟩

theorem inner (eps : 0<ε) {z : NativeAtomPockets.Pocket q} (atZ : z∈cuts (built) 1)
    {e : Entry q limit p index ε} (picked : NativeAtomPockets.chosen b z=some e)
    (v : Node (NativeGraftInnerSources.shape e)) :
    ∃k,∃t : Shape q,(state).trees.get k=some t ∧ ∃u : Node t,u.tree=v.tree := by
  obtain ⟨k,t,held,u,a,found,_,eq⟩ := pocket b eps z atZ
  have localEq : u.tree=NativeGraftInnerSources.shape e := by
    rw [found,NativeGraftCombinedPockets.build,eq,picked]
  obtain ⟨v',same⟩ : ∃v' : Node u.tree,v'.tree=v.tree := transport localEq v
  exact ⟨k,t,held,below u v',(below_tree u v').trans same⟩

theorem container (eps : 0<ε) {z : NativeAtomPockets.Pocket q} (atZ : z∈cuts (built) 1)
    {e : Entry q limit p index ε} (picked : NativeAtomPockets.chosen b z=some e)
    (d : AffordablePlacement.Container e.out.clock.tree) :
    ∃k,∃t : Shape q,(state).trees.get k=some t ∧ ∃u : Node t,∀v : Vertex q,v∈e.tree.leaves →
      (d.Holds (e.port v) ↔ old q (embed q v)∈u.tree.leaves) := by
  obtain ⟨w,law⟩ := NativeGraftInnerSources.support e d
  obtain ⟨k,t,held,u,eq⟩ := inner b eps atZ picked w
  exact ⟨k,t,held,u,eq ▸ law⟩

end UndirectedSSSP.NativeGraftCombinedSupport
