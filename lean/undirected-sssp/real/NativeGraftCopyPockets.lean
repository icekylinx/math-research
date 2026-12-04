import NativeGraftCertificateCuts

/-! Read each real relocated copy's zero pocket directly from its occupied
old address. All copies with the same pocket are routed by one native
certificate subtree, including copies whose semantic roles have a common
old base and copies in distinct memory lanes. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftCopyPockets
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root Zone Forest)
open NativeGraftedNames (Book Directory)
open NativeMemoryGraft (Fees Piece optSource optTree)
open NativeWideDefining (Vertex)
open NativeAtomPockets (Pocket)
open NativeZeroGraft (plain item)
open NativeCertificateRestrictions (Node)
open NativeShadowGroups (embed)
open MarkTree (Site)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε} {fees : Fees q ε}

def parent (r : Root b) (u : Site r.tree) : Site (plain r.shell) :=
  (NativePocketOrigin.find Zone.tree r.shell none (r.built ▸ u)).1

theorem placed (r : Root b) (x : Site (plain r.shell)) (v : Vertex q) : parent r (r.site x v)=x := by
  rcases r with ⟨t,sh,eq,tree,e⟩
  subst tree
  exact congrArg PSigma.fst (NativePocketOrigin.exact Zone.tree sh none x ((item sh x).site v))

def owner (z : Piece fees b) : Site z.tree→Site (plain z.book.root.shell) := by
  obtain ⟨one,shell,e,t,eq⟩ := z
  subst t
  subst shell
  let data := NativeMemoryGraft.row fees one
  let sh := (NativeCallbackLeaves.number data one.root.tree 0).2
  exact fun u => parent one.root (NativeCallbackOrigins.old data one.root.tree 0
    (NativePocketOrigin.find NativeCallbackLeaves.Slot.tree sh none u).1)

def pocket (z : Piece fees b) (u : Site z.tree) := (item z.book.root.shell (owner z u)).raw

theorem mem (z : Piece fees b) (u : Site z.tree) (v : Vertex q) (hit : z.source u=some v) :
    embed q v∈(pocket z u).leaves := by
  rcases z with ⟨one,shell,e,t,eq⟩
  subst t
  subst shell
  obtain ⟨x,inside,old⟩ := NativeGraftPocketSources.physical fees one u v hit
  change embed q v∈(item one.root.shell (parent one.root _)).raw.leaves
  rw [←old,placed]
  exact inside

def optional : (z : Option (Piece fees b))→Site (optTree z)→Option (Pocket q)
  | none,_ => none
  | some z,u => some (pocket z u)

theorem located (z : Option (Piece fees b)) (u : Site (optTree z)) (v : Vertex q) (hit : optSource z u=some v) :
    ∃t,optional z u=some t ∧ embed q v∈t.leaves := by
  cases z with
  | none => contradiction
  | some z => exact ⟨_,rfl,mem z u v hit⟩

variable {f : Forest b} {d : Directory b f} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q (D)
local notation "source" => NativeMemoryCertificateOrigins.origin out eps
local notation "state" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)

def read (a : H) : Option (Pocket q) :=
  let loc := NativeMemoryCertificateOrigins.location out eps a
  optional out.roots[loc.tree]? loc.site

theorem actual (a : H) (live : NativeMemoryJobs.enabled q (P) (D) a=true) :
    ∃z,read out eps a=some z ∧ z∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1 ∧ source a∈z.leaves := by
  let loc := NativeMemoryCertificateOrigins.location out eps a
  have bound : loc.tree<f.roots.size := (NativeMarkedFiberJobs.actual_mark (D).names (D).count (D).fallback (NativeMemoryCopies.drop a)
    (Bool.and_eq_true_iff.mp live).1).1
  obtain ⟨v,raw,_⟩ := NativeMemoryCertificateOrigins.found out eps a live
  obtain ⟨z,stored,inside⟩ := located out.roots[loc.tree]? loc.site v raw
  have kept (slot : Option (Piece fees b)) (u : Site (optTree slot))
      (r : Fin f.roots.size) (atR : slot=some (NativeMemoryGraft.install fees (NativeGraftedNames.book f.roots[r])))
      (found : optional slot u=some z) : z∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1 := by
    subst slot
    obtain rfl := Option.some.inj found
    exact (f.roots[r]).kept (f.member r) _
  refine ⟨z,stored,kept _ loc.site ⟨loc.tree,bound⟩ (out.get ⟨loc.tree,bound⟩) stored,?_⟩
  simpa only [NativeMemoryCertificateOrigins.origin,raw,Option.getD_some] using inside

theorem support (a : H) (live : NativeMemoryJobs.enabled q (P) (D) a=true) :
    ∃z,read out eps a=some z ∧ ∃root, ∃t : NativeRecordLegs.Outer q,(state).trees.get root=some t ∧
      ∃u : Node t,u.tree∈t.cutSubtrees (fun k => decide (k<1)) ∧
        ∀c : H,NativeMemoryJobs.enabled q (P) (D) c=true → read out eps c=some z → source c∈u.tree.leaves := by
  obtain ⟨z,found,cut,inside⟩ := actual out eps a live
  obtain ⟨r,t,stored,u,sub,same⟩ := NativeGraftCertificateCuts.support q limit 1 z cut _ inside
  refine ⟨z,found,r,t,stored,u,sub,?_⟩
  intro c on got
  obtain ⟨z',hit,_,atZ⟩ := actual out eps c on
  obtain rfl := Option.some.inj (hit.symm.trans got)
  exact (same _).mp atZ

end UndirectedSSSP.NativeGraftCopyPockets
