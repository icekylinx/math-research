import NativeCenterLegs
import NativeAtomAssembly

/-! Preserve the actual role-phase budget while restricting a defining
tree to its cached local roster and adding private center shoulders. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomPhases
open scoped NNReal
open NativeLocalCenters (Occurrence Defining Link)
open NativeCenterLegs (offset)
open NativeAtomPorts (Atom)
open NativeRoles (Address)
open NativeSelectedPaths (graph)
open OriginalOutput (OriginalWalk)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}

theorem plan (one : 1≤K) (ε cap : ℝ≥0) (a : Atom g ports K factor) (phase : Fin q→ℝ) (C : ℝ≥0)
    (rows : ∀e∈a.rows,|phase e.toPort-phase e.fromPort|≤(C:ℝ)*(NativeDemandWords.support g ε factor e.demand:ℝ))
    (stubs : ∀e∈a.stubs,|phase e.toPort-phase e.fromPort|≤(C:ℝ)*(e.cost:ℝ))
    (e : Link g ports K) (present : e∈a.plan one ε cap) :
    |offset phase e.head-offset phase e.tail|≤(C:ℝ)*(e.cost:ℝ) := by
  rcases List.mem_append.mp present with old|stub
  · rcases List.mem_append.mp old with row|shoulder
    · obtain ⟨f,short,rfl⟩ := List.mem_map.mp row
      exact rows f ((NativeCenterWords.short_exact ..).mp short).1
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp shoulder
      change |phase i-phase i|≤_
      rw [sub_self,abs_zero]
      positivity
  · obtain ⟨f,saved,rfl⟩ := List.mem_map.mp stub
    exact stubs f saved

variable {N : Nat} {I W : Type*} {role : Fin N→Address n}
variable (t : NativeMergeHierarchy.Tree N I W) (joined : t.Joined)
    (block : NativeAtomBlock.Block N) (names : block.names.toList=t.leaves)
    (charge : NativeMergeHierarchy.Link N I W→ℝ≥0)
    (certificate : ∀e∈t.links,∃w,OriginalWalk (graph es)
      ((NativeRoles.table g).get (role e.tail).site).host ((NativeRoles.table g).get (role e.head).site).host w ∧ w≤K*charge e)

theorem restricted (phase : Fin N→ℝ) (C : ℝ≥0)
    (paid : ∀e∈t.links,|phase e.head-phase e.tail|≤(C:ℝ)*(charge e:ℝ))
    (f : Defining g (role ∘ block.names.get) K)
    (present : f∈NativeAtomAssembly.stubs t joined block names charge certificate) :
    |phase (block.names.get f.toPort)-phase (block.names.get f.fromPort)|≤(C:ℝ)*(f.cost:ℝ) := by
  obtain ⟨⟨e,seen⟩,_,rfl⟩ := List.mem_map.mp present
  have inside := NativeAtomAssembly.endpoints t joined e seen
  have left := NativeAtomAssembly.local_name t block names e.tail inside.1
  have right := NativeAtomAssembly.local_name t block names e.head inside.2
  change |phase (block.names.get (block.index e.head))-phase (block.names.get (block.index e.tail))|≤(C:ℝ)*(charge e:ℝ)
  rw [left,right]
  exact paid e seen

end UndirectedSSSP.NativeAtomPhases
