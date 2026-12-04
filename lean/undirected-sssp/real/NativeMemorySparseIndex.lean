import NativeMemoryOrdinalRead
import NativeMemoryVirtualRoster
import NativeMemoryIndexedPlacement

/-! A sparse body/root cache retains its node payloads, shared ancestor
table and integer-to-row directory. A placement reads only those arrays;
the old leaf entry may itself come from a previously cached address. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeMemorySparseIndex
open NativeVirtualParents (Node Times assemble)
open NativeMemoryIndexedAncestry (label)
open NativeMemoryIndexedPlacement (Directory)
open NativeMemoryTargets (Target)
open NativePhysicalExtremes (fixed extreme)
open AffordablePlacement (Container front)
open BarrierOrder (HeightOrdered)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ}
variable (times : Times g) (nodes : List (Container g))
local notation "size" => (assemble times nodes).parents.rows.length
local notation "keys" => NativeMemoryIndexedParents.keys (NativeMemoryAssemblyIndex.source times nodes)

structure Cached where
  data : Directory g size
  ordinals : NativeMemoryOrdinalLookup.Table size
  named : ∀i,data.nodes.get i=label times nodes i
  indexed : data.ancestors=NativeMemoryAffordableIndex.prepare times nodes
  located : ordinals=NativeMemoryOrdinalLookup.build keys

def build : Cached times nodes where
  data := NativeMemoryIndexedPlacement.build times nodes
  ordinals := NativeMemoryOrdinalLookup.build keys
  named := NativeMemoryIndexedPlacement.named times nodes
  indexed := rfl
  located := rfl

theorem key (i : Fin size) : (keys).get i=(label times nodes i).enter := Vector.getElem_map ..

theorem source (cache : Cached times nodes) (x : Site g) (entry : Nat) (correct : entry=front (Container.leaf x))
    (i : Fin size) (read : (NativeMemoryOrdinalLookup.lookup cache.ordinals entry).1=some i) :
    (label times nodes i).old=Container.leaf x := by
  rw [cache.located] at read
  have found := NativeMemoryOrdinalRead.hit keys (NativeMemoryAssemblyIndex.strict times nodes) entry i read
  rw [key] at found
  apply NativeMemoryVirtualRoster.front_injective
  exact (label times nodes i).enters.symm.trans (found.trans correct)

def query (cache : Cached times nodes) (order : HeightOrdered g)
    (x : Site g) (entry : Nat) (correct : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ) : Target x :=
  match dir with
  | none => ⟨fixed x,NativeScopedPlacements.old_anchor x,0⟩
  | some first =>
    let found := NativeMemoryOrdinalLookup.lookup cache.ordinals entry
    match read : found.1 with
    | none => ⟨fixed x,NativeScopedPlacements.old_anchor x,found.2⟩
    | some i =>
      if paid : 0≤fee then
        let answer := NativeMemoryIndexedPlacement.read times nodes order cache.data.nodes cache.named
          cache.data.ancestors cache.indexed x i (source times nodes cache x entry correct i read) fee paid first
        {answer with comparisons:=found.2+answer.comparisons+1}
      else
        ⟨extreme first (Container.leaf x) x (Container.leaf_holds x),
          NativeScopedPlacements.moved_anchor first (Container.leaf x) x (Container.leaf_holds x),found.2+1⟩

theorem comparisons (cache : Cached times nodes) (order : HeightOrdered g)
    (x : Site g) (entry : Nat) (correct : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ) :
    (query times nodes cache order x entry correct dir fee).comparisons≤2*Accounting.bits size+2 := by
  have directory : (NativeMemoryOrdinalLookup.lookup cache.ordinals entry).2≤Accounting.bits size+1 := by
    rw [cache.located]
    exact NativeMemoryOrdinalLookup.work keys entry
  cases dir with
  | none => exact Nat.zero_le _
  | some first =>
    simp only [query]
    split
    · dsimp only
      omega
    · split
      · simp only
        rw [NativeMemoryIndexedPlacement.comparisons]
        omega
      · dsimp only
        omega

theorem present (cache : Cached times nodes) (x : Site g) (entry : Nat) (correct : entry=front (Container.leaf x))
    (i : Fin size) (atI : (label times nodes i).old=Container.leaf x) :
    (NativeMemoryOrdinalLookup.lookup cache.ordinals entry).1=some i := by
  rw [cache.located]
  have equal : (keys).get i=entry := by rw [key,(label times nodes i).enters,atI,correct]
  rw [←equal]
  exact NativeMemoryOrdinalLookup.found keys (NativeMemoryAssemblyIndex.strict times nodes) i

end UndirectedSSSP.NativeMemorySparseIndex
