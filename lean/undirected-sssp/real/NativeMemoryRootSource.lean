import NativeMemoryInstalledRoutes
import NativeGraftOuterSupport

/-! Every real callback of a final memory job still originates in that
job's one buffered source root.  The entire root is contained in a
single actual combined certificate component, after both relocations. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeMemoryRootSource
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root Forest Zone)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees Piece optTree optSource)
open NativeWideDefining (Vertex)
open NativeShadowGroups (embed)
open NativeZeroGraft (groups item)
open NativeMergeHierarchy (Tree)
open MarkTree (Site)

def ceiling {N : Nat} {I : Type*} : Tree N I Nat → Nat
  | .leaf _ => 1
  | .join _ e _ => e.height+1

theorem ceiling_pos {N : Nat} {I : Type*} (t : Tree N I Nat) : 0<ceiling t := by cases t <;> simp [ceiling]

theorem whole {N : Nat} {I : Type*} (t : Tree N I Nat) :
    t∈t.cutSubtrees (fun h => decide (h<ceiling t)) := by cases t <;> simp [Tree.cutSubtrees,ceiling]

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε} {f : Forest b} {d : Directory b f} {fees : Fees q ε}

theorem piece (z : Piece fees b) (u : Site z.tree) (v : Vertex q) (read : z.source u=some v) :
    embed q v∈z.book.root.raw.leaves := by
  have inside := NativeGraftCopyPockets.mem z u v read
  have cut : NativeGraftCopyPockets.pocket z u∈z.book.root.raw.cutSubtrees (fun h => decide (h<1)) := by
    rw [←z.book.root.pockets]
    exact List.mem_map_of_mem (NativeZeroGraft.present z.book.root.shell (NativeGraftCopyPockets.owner z u))
  obtain ⟨node,eq⟩ := NativeGraftCertificateCuts.node _ z.book.root.raw _ cut
  exact node.subset (eq.symm ▸ inside)

variable (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)

theorem output (i : Fin f.roots.size) (u : Site ((out.forest eps).trees i.val)) (v : Vertex q)
    (read : NativeGraftOrigins.origin out eps i.val u=some v) : embed q v∈f.roots[i].raw.leaves := by
  have atSlot (z : Option (Piece fees b)) (u : Site (optTree z))
      (stored : z=some (NativeMemoryGraft.install fees (NativeGraftedNames.book f.roots[i])))
      (read : optSource z u=some v) : embed q v∈f.roots[i].raw.leaves := by
    subst z
    exact piece _ u v read
  exact atSlot _ u (out.get i) read

theorem origin (a : NativeMemoryJobs.Handle q (out.forest eps))
    (live : NativeMemoryJobs.enabled q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) a=true)
    (i : Fin f.roots.size) (home : (NativeMemoryCertificateOrigins.location out eps a).tree=i.val) :
    NativeMemoryCertificateOrigins.origin out eps a∈f.roots[i].raw.leaves := by
  obtain ⟨v,read,_⟩ := NativeMemoryCertificateOrigins.found out eps a live
  have bound : (NativeMemoryCertificateOrigins.location out eps a).tree<f.roots.size := home ▸ i.isLt
  let j : Fin f.roots.size := ⟨(NativeMemoryCertificateOrigins.location out eps a).tree,bound⟩
  have found := output out eps j (NativeMemoryCertificateOrigins.location out eps a).site v read
  have eq : j=i := Fin.ext home
  rw [eq] at found
  simpa only [NativeMemoryCertificateOrigins.origin,read,Option.getD_some] using found

theorem support (i : Fin f.roots.size) :
    ∃root,∃t : NativeGraftInnerSources.Shape q,(NativeGraftCombinedRoster.state b).trees.get root=some t ∧
      ∀a : NativeMemoryJobs.Handle q (out.forest eps),
        NativeMemoryJobs.enabled q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) a=true →
        (NativeMemoryCertificateOrigins.location out eps a).tree=i.val →
        NativeGraftInnerSources.old q (NativeMemoryCertificateOrigins.origin out eps a)∈t.leaves := by
  have cut : f.roots[i].raw∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) (ceiling f.roots[i].raw) :=
    List.mem_flatMap.mpr ⟨f.roots[i].raw,f.member i,whole _⟩
  obtain ⟨root,t,stored,u,law⟩ := NativeGraftOuterSupport.cover b eps (ceiling f.roots[i].raw)
    (ceiling_pos _) f.roots[i].raw cut
  exact ⟨root,t,stored,fun a live home => u.subset ((law _).mp (origin out eps a live i home))⟩

theorem handle (δ η : ℝ) (slot : Fin (NativeMemoryJobs.capacity q (out.forest eps)))
    (j : NativeCopiedForest.Job q.addresses.size (2*NativeMemoryJobs.capacity q (out.forest eps)) (out.forest eps).count)
    (listed : j∈(NativeMemoryRegistration.raw q (NativeRadialCompiler.parameters q.addresses.size)
      (out.forest eps) δ η slot).jobs)
    (u : Site j.original.tree) (a : NativeMemoryJobs.Handle q (out.forest eps))
    (read : j.original.location.handle u=some a) :
    NativeMemoryJobs.enabled q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) a=true ∧
      a.role.role.real=true ∧ (NativeMemoryCertificateOrigins.location out eps a).tree=j.root.val := by
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,has,rfl⟩ := (NativeFiberJobs.shape ..).mp found
  have actual := (NativeFiberJobs.handle_iff _ _ _ _ _).mp read
  refine ⟨actual.2.1,(Bool.and_eq_true_iff.mp actual.2.2.1).1,?_⟩
  exact congrArg Prod.fst actual.2.2.2

theorem job (δ η : ℝ) (slot : Fin (NativeMemoryJobs.capacity q (out.forest eps)))
    (j : NativeCopiedForest.Job q.addresses.size (2*NativeMemoryJobs.capacity q (out.forest eps)) (out.forest eps).count)
    (listed : j∈(NativeMemoryRegistration.raw q (NativeRadialCompiler.parameters q.addresses.size)
      (out.forest eps) δ η slot).jobs) :
    ∃root,∃t : NativeGraftInnerSources.Shape q,(NativeGraftCombinedRoster.state b).trees.get root=some t ∧
      ∀u : Site j.original.tree,∀a : NativeMemoryJobs.Handle q (out.forest eps),
        j.original.location.handle u=some a →
        NativeGraftInnerSources.old q (NativeMemoryCertificateOrigins.origin out eps a)∈t.leaves := by
  obtain ⟨root,t,stored,all⟩ := support out eps j.root
  refine ⟨root,t,stored,?_⟩
  intro u a read
  obtain ⟨live,_,home⟩ := handle out eps δ η slot j listed u a read
  exact all a live home

end UndirectedSSSP.NativeMemoryRootSource
