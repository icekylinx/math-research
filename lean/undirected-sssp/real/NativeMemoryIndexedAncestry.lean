import NativeMemoryAssemblyIndex
import NativeMemoryAncestorTotal

/-! Iterating the physical indexed parent array is exactly the original
ancestry on retained virtual nodes. This connects the executable jump
table to the already verified old-tree compression. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeMemoryIndexedAncestry
open NativeVirtualParents (Node Times assemble Parent)
open AffordablePlacement (Container)
variable {g : MarkTree.Tree ℝ}
variable (times : Times g) (sites : List (Container g))
local notation "a" => assemble times sites
local notation "src" => NativeMemoryAssemblyIndex.source times sites
local notation "par" => (NativeMemoryAssemblyIndex.build times sites).pointers

def label (i : Fin (a).parents.rows.length) : Node g := (src).get i |>.1

theorem injective : Function.Injective (label times sites) := by
  intro i j same
  apply (NativeMemoryAssemblyIndex.strict times sites).injective
  have li : (NativeMemoryIndexedParents.keys src).get i=(label times sites i).enter := Vector.getElem_map ..
  have lj : (NativeMemoryIndexedParents.keys src).get j=(label times sites j).enter := Vector.getElem_map ..
  rw [li,lj,same]

theorem step (i : Fin (a).parents.rows.length) :
    label times sites i=label times sites ((par).get i) ∨
      Parent (a).parents (label times sites i) (label times sites ((par).get i)) := by
  cases at_ : ((src).get i).2 with
  | none =>
    have fixed := NativeMemoryIndexedParents.root src i at_
    exact .inl (congrArg (label times sites) fixed.symm)
  | some p =>
    have good := NativeMemoryAssemblyIndex.correct times sites i
    rw [at_] at good
    obtain ⟨j,atJ⟩ := NativeMemoryAssemblyIndex.locate times sites p good.1
    have edge : ((src).get i).2=some ((src).get j).1 := at_.trans (congrArg some atJ.symm)
    have pointer := NativeMemoryIndexedParents.parent src (NativeMemoryAssemblyIndex.strict times sites) i j edge
    right
    change (label times sites i,some (label times sites ((NativeMemoryIndexedParents.build src).pointers.get i)))∈(a).parents.rows
    rw [pointer]
    have actual := NativeMemoryAssemblyIndex.row times sites i
    have row : (src).get i=(label times sites i,some (label times sites j)) := Prod.ext rfl edge
    rwa [row] at actual

theorem edge (i : Fin (a).parents.rows.length) (p : Node g)
    (present : Parent (a).parents (label times sites i) p) :
    label times sites ((par).get i)=p := by
  have same := List.inj_on_of_nodup_map (NativeVirtualParents.assemble_distinct times sites)
    (NativeMemoryAssemblyIndex.row times sites i) present rfl
  have stored : ((src).get i).2=some p := congrArg Prod.snd same
  have good := NativeMemoryAssemblyIndex.correct times sites i
  rw [stored] at good
  obtain ⟨j,atJ⟩ := NativeMemoryAssemblyIndex.locate times sites p good.1
  have edge : ((src).get i).2=some ((src).get j).1 := stored.trans (congrArg some atJ.symm)
  have pointer := NativeMemoryIndexedParents.parent src (NativeMemoryAssemblyIndex.strict times sites) i j edge
  change label times sites ((NativeMemoryIndexedParents.build src).pointers.get i)=p
  rw [pointer]
  exact atJ

theorem iterates (i : Fin (a).parents.rows.length) (k : Nat) :
    Relation.ReflTransGen (Parent (a).parents) (label times sites i) (label times sites ((par).get^[k] i)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases step times sites ((par).get^[k] i) with same|next
    · exact same ▸ ih
    · exact .tail ih next

theorem lift {x y : Node g} (path : Relation.ReflTransGen (Parent (a).parents) x y) :
    ∀i : Fin (a).parents.rows.length,label times sites i=x → ∃k,label times sites ((par).get^[k] i)=y := by
  induction path with
  | refl => intro i same;exact ⟨0,same⟩
  | @tail y z path next ih =>
    intro i same
    obtain ⟨k,atK⟩ := ih i same
    refine ⟨k+1,?_⟩
    rw [Function.iterate_succ_apply']
    apply edge times sites
    rw [atK]
    exact next

theorem ancestry (i j : Fin (a).parents.rows.length) :
    (∃k,(par).get^[k] i=j) ↔ (label times sites i).old.Nested (label times sites j).old := by
  have actual := NativeVirtualParents.ancestry times sites (label times sites i) (label times sites j)
    (NativeMemoryAssemblyIndex.occurs times sites i) (NativeMemoryAssemblyIndex.occurs times sites j)
  constructor
  · rintro ⟨k,rfl⟩
    exact actual.mp (iterates times sites i k)
  · intro contains
    obtain ⟨k,atK⟩ := lift times sites (actual.mpr contains) i rfl
    exact ⟨k,injective times sites atK⟩

end UndirectedSSSP.NativeMemoryIndexedAncestry
