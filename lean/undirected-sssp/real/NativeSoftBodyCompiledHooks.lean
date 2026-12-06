import NativeSoftBodyHeavyWidths
import NativeSoftBodyPathCursors

/-! Reuse the final sparse body's existing numbered parents and leaf
ordinal lookup. A real hook reads its precomputed persistent light path
after one binary lookup, without traversing its original physical tree. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyCompiledHooks
open NativeMemorySparseBody (Body)
open NativeSoftBodyHeavyPaths (Hook Exit)
open NativeSoftBodyPathCursors (Command)
open NativeVirtualParents (assemble)
open NativeVirtualRosters (lca nodeRoster)
open AffordablePlacement (Container front)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ} (body : Body g)
abbrev count (body : Body g) := (assemble body.times (nodeRoster lca body.bases)).parents.rows.length
local notation "sites" => nodeRoster lca body.bases
local notation "parent" => body.cache.data.ancestors.parents

structure Packet (n : Nat) where
  hooks : Vector (Hook n) n
  widths : Vector Nat n

def build : Packet (count body) :=
  let kids := NativeSoftBodyHeavyRows.children (parent)
  let sizes := NativeSoftBodyHeavyRows.sweep kids (List.finRange (parent).size)
  let paths := NativeSoftBodyHeavyPaths.build (parent) sizes
  ⟨paths,NativeSoftBodyHeavyWidths.widths paths⟩

theorem paths : (build body).hooks=NativeSoftBodyHeavyPaths.hooks body.times (sites) := by
  have same := congrArg NativeMemoryAffordableIndex.Cache.parents body.cache.indexed
  change _=(NativeMemoryAssemblyIndex.build body.times (sites)).pointers at same
  simp only [build,same,NativeSoftBodyHeavyPaths.hooks,NativeSoftBodyHeavyRows.build]

def commands (packet : Packet n) (i : Fin n) : List (Command n) :=
  let h := packet.hooks.get i
  (h.chain,h.depth)::h.exits.map (fun e => (e.chain,e.depth))

theorem visits_size (i : Fin (count body)) :
    (commands (build body) i).length≤1+(2*body.bases.length).log2 := by
  have sparse := NativeMemorySparseBody.size body
  have bound := NativeSoftBodyHeavyPaths.length body.times (sites) i
  have mono : (count body).log2≤(2*body.bases.length).log2 := by
    by_cases zero : count body=0
    · rw [zero];exact Nat.zero_le _
    · apply (Nat.le_log2 (Nat.ne_of_gt ((Nat.zero_lt_of_ne_zero zero).trans_le sparse))).mpr
      exact (Nat.log2_self_le zero).trans sparse
  simp only [commands,List.length_cons,List.length_map,paths]
  exact (Nat.add_le_add_right (bound.trans mono) 1).trans_eq (Nat.add_comm ..)

def lookup (packet : Packet (count body)) (entry : Nat) : List (Command (count body)) × Nat :=
  let out := NativeMemoryOrdinalLookup.lookup body.cache.ordinals entry
  (out.1.elim [] (commands packet),out.2)

theorem lookup_exact (x : Site g) (member : x∈body.bases) (entry : Nat) (number : entry=front (Container.leaf x)) :
    ∃i : Fin (count body),
      (body.cache.data.nodes.get i).old=Container.leaf x ∧
      (lookup body (build body) entry).1=commands (build body) i := by
  have inside : Container.leaf x∈sites := List.mem_append_left _ (List.mem_map_of_mem (f:=Container.leaf) member)
  obtain ⟨p,in_,old⟩ := List.mem_map.mp ((NativeVirtualParents.assemble_sites body.times (sites) _).mpr inside)
  obtain ⟨i,at_⟩ := NativeMemoryAssemblyIndex.locate body.times (sites) p in_
  have stored : (NativeMemoryIndexedAncestry.label body.times (sites) i).old=Container.leaf x := (congrArg NativeVirtualParents.Node.old at_).trans old
  have found := NativeMemorySparseIndex.present body.times (sites) body.cache x entry number i stored
  exact ⟨i,(congrArg NativeVirtualParents.Node.old (body.cache.named i)).trans stored,by simp [lookup,found]⟩

end UndirectedSSSP.NativeSoftBodyCompiledHooks
