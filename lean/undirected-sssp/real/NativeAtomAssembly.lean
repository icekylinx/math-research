import NativeAtomBlock
import NativeAtomRouting
import NativeDefiningAtoms

/-! Assemble private centers and shoulders from a supplied cached local
roster and its own sparse row batch. Both endpoints of each true defining
link require only two local-index reads; no roster is built inside a map. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomAssembly
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeAtomBlock (Block)
open NativeLocalCenters (Occurrence Defining)
open NativeAtomPorts (Atom StubArc)
open NativeRoles (Address)
open OriginalOutput (OriginalWalk)
open NativeSelectedPaths (graph)
open Bottleneck (Path)
variable {N n m k : Nat} {I W : Type*} {source : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es source k} {g : HardeningPipeline.Geometry es p}
    {role : Fin N→Address n} {K factor : ℝ≥0}

theorem endpoints (t : Tree N I W) (joined : t.Joined) (e : Link N I W) (present : e∈t.links) :
    e.tail∈t.leaves ∧ e.head∈t.leaves := by
  induction t with
  | leaf => contradiction
  | join l f r il ir =>
    rcases List.mem_cons.mp present with rfl|mem
    · exact ⟨List.mem_append_left _ joined.1,List.mem_append_right _ joined.2.1⟩
    · rcases List.mem_append.mp mem with left|right
      · have inside := il joined.2.2.1 left
        exact ⟨List.mem_append_left _ inside.1,List.mem_append_left _ inside.2⟩
      · have inside := ir joined.2.2.2 right
        exact ⟨List.mem_append_right _ inside.1,List.mem_append_right _ inside.2⟩

def restrict (block : Block N) (e : Occurrence g role factor) :
    Option (Occurrence g (role ∘ block.names.get) factor) :=
  let x := block.index e.fromPort
  let y := block.index e.toPort
  if inside : block.names.get x=e.fromPort ∧ block.names.get y=e.toPort then
    some ⟨x,y,e.demand,e.generated,(congrArg role inside.1).trans e.fromRole,(congrArg role inside.2).trans e.toRole⟩
  else none

variable (t : Tree N I W) (joined : t.Joined) (block : Block N) (names : block.names.toList=t.leaves)
variable (charge : Link N I W→ℝ≥0)
variable (certificate : ∀e∈t.links,∃w,OriginalWalk (graph es)
  ((NativeRoles.table g).get (role e.tail).site).host ((NativeRoles.table g).get (role e.head).site).host w ∧ w≤K*charge e)

include names in
theorem local_name (x : Fin N) (present : x∈t.leaves) : block.names.get (block.index x)=x :=
  block.lookup x (by rw [names];exact present)

def stub (e : {e // e∈t.links}) : Defining g (role ∘ block.names.get) K := by
  have inside := endpoints t joined e.val e.property
  refine ⟨block.index e.val.tail,block.index e.val.head,charge e.val,?_⟩
  have left := local_name t block names e.val.tail inside.1
  have right := local_name t block names e.val.head inside.2
  simpa only [NativeLocalCenters.site,NativeLocalCenters.stub,Function.comp_apply,left,right] using certificate e.val e.property

def stubs : List (Defining g (role ∘ block.names.get) K) := t.links.attach.map (stub t joined block names charge certificate)

theorem spanning (i j : Fin block.size) :
    Path (StubArc (stubs t joined block names charge certificate)) i j := by
  have member (i : Fin block.size) : block.names.get i∈t.leaves := by
    rw [←names,NativeAtomBlock.get_list]
    exact List.getElem_mem _
  have along {x y : Fin N} (path : Path (NativeDefiningAtoms.Arc t) x y) :
      Path (StubArc (stubs t joined block names charge certificate)) (block.index x) (block.index y) := by
    induction path with
    | nil => exact .nil _
    | cons first _ ih =>
      obtain ⟨e,mem,ways⟩ := first
      let local_ := stub t joined block names charge certificate ⟨e,mem⟩
      have saved : local_∈stubs t joined block names charge certificate :=
        List.mem_map.mpr ⟨⟨e,mem⟩,List.mem_attach _ _,rfl⟩
      apply Path.cons _ ih
      refine ⟨local_,saved,?_⟩
      rcases ways with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
  have path := along (NativeDefiningAtoms.connected t joined (member i) (member j))
  rw [block.index_name,block.index_name] at path
  exact path

def compile (batch : List (Occurrence g role factor)) : Atom g (role ∘ block.names.get) K factor :=
  ⟨batch.filterMap (restrict block),stubs t joined block names charge certificate,
    ⟨0,block.positive⟩,spanning t joined block names charge certificate _⟩

theorem covered (batch : List (Occurrence g role factor)) (e : Occurrence g role factor)
    (present : e∈batch) (inside : e.fromPort∈t.leaves ∧ e.toPort∈t.leaves) :
    ∃f∈(compile t joined block names charge certificate batch).rows,f.demand=e.demand ∧
      block.names.get f.fromPort=e.fromPort ∧ block.names.get f.toPort=e.toPort := by
  have left := local_name t block names e.fromPort inside.1
  have right := local_name t block names e.toPort inside.2
  let f : Occurrence g (role ∘ block.names.get) factor :=
    ⟨block.index e.fromPort,block.index e.toPort,e.demand,e.generated,(congrArg role left).trans e.fromRole,(congrArg role right).trans e.toRole⟩
  have made : restrict block e=some f := dite_eq_left ⟨left,right⟩
  exact ⟨f,List.mem_filterMap.mpr ⟨e,present,made⟩,rfl,left,right⟩

theorem sizes (batch : List (Occurrence g role factor)) :
    (compile t joined block names charge certificate batch).rows.length≤batch.length ∧
      (compile t joined block names charge certificate batch).stubs.length=t.links.length :=
  ⟨List.length_filterMap_le _ _,by simp [compile,stubs]⟩

end UndirectedSSSP.NativeAtomAssembly
