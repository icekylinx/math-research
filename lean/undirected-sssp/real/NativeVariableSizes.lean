import NativeVariableAtoms
import NativeDeletionVolume
import NativeShadowSeeds

/-! Each computed provisional atom of the original wide planner has at
most 32 times the postorder threshold in physical copy names. At a pivot
only administrative turns can remain in a large block. All other large
atoms lie in one pivot-deleted component of the actual host MST. -/
noncomputable section
namespace UndirectedSSSP.NativeVariableSizes

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideRows (edges entries mesh macroRow)
open NativeWideDefining (Row Vertex role)
open NativeWideBlocks (index)
open NativeShadowGeometry (Price)
open NativeGatePrices (host star)
open NativeShadowSeeds (block groups seed back)
open NativeRoles (Address)
open Bottleneck (Path)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters N)
local notation "out" => NativeRadialCompiler.referenceGraph q
local notation "data" => NativeRoles.table G
local notation "E" => edges q 4
local notation "M" => mesh q 4
local notation "mac" => macroRow q
local notation "bank" => NativeWideBlocks.bank E M mac
local notation "cap" => ReferencePivots.cap N
local notation "P" => NativeShadowSeeds.input q cap
local notation "adj" => NativeVariableAtoms.Step q (seed q cap) (back q cap)
local notation "state" => NativeVariableAtoms.state q (seed q cap) (back q cap)
local notation "free" => ReferenceCorridors.pivotBits out

private theorem flip {x y : ReferenceDetours.Host out} (h : ReferencePivotBlocks.Step out x y) :
    ReferencePivotBlocks.Step out y x := by
  obtain ⟨⟨i,b⟩,inc,l,r,fx,fy⟩ := h
  refine ⟨⟨i,!b⟩,inc,?_,?_,fy,fx⟩
  · cases b <;> simpa [TruncatedPrim.tail,TruncatedPrim.head] using r
  · cases b <;> simpa [TruncatedPrim.tail,TruncatedPrim.head] using l

def Together (a b : Address N) : Prop := a=b ∨
  free (host q a.site)=false ∧ free (host q b.site)=false ∧ Path (ReferencePivotBlocks.Step out) (host q a.site) (host q b.site)

private theorem Together.symm {a b : Address N} (rel : Together q a b) : Together q b a := by
  rcases rel with eq | ⟨fx,fy,route⟩
  · exact .inl eq.symm
  · exact .inr ⟨fy,fx,Kruskal.reverse_path (fun edge => flip q edge) route⟩

private theorem Together.trans {a b c : Address N} (l : Together q a b) (r : Together q b c) : Together q a c := by
  rcases l with rfl | ⟨fx,_,path⟩
  · exact r
  rcases r with rfl | ⟨_,fz,next⟩
  · exact .inr ⟨fx,by assumption,path⟩
  · exact .inr ⟨fx,fz,path.append next⟩

private theorem same_block {x y : Vertex q} (one : adj x y) : block q x=block q y := by
  obtain ⟨e,_,same,ways⟩ := (ShadowCompiler.atom_iff P).mp one
  rcases ways with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact same.2.1
  · exact same.2.1.symm

set_option maxHeartbeats 1200000 in
private theorem raw {a : Row q} (real : a∈bank) (same : ShadowCompiler.sameRow P (NativeShadowGeometry.projected q a))
    (large : cap≤((groups q).get (block q (index a.tail))).length) :
    Together q (role q (index a.tail)) (role q (index a.head)) := by
  let x := index a.tail
  let y := index a.head
  have equal : block q x=block q y := same.2.1
  have ny : cap≤((groups q).get (block q y)).length := equal ▸ large
  have gx := (NativeShadowSeeds.computed_at q cap x).symm.trans (NativeShadowSeeds.large_gate q cap x large)
  have gy := (NativeShadowSeeds.computed_at q cap y).symm.trans (NativeShadowSeeds.large_gate q cap y ny)
  have cheap := same.2.2
  change (NativeWideBlocks.price E a:Price) < max (ShadowCompiler.price P x) (ShadowCompiler.price P y) at cheap
  rw [gx,gy] at cheap
  rcases NativeShadowGeometry.physical q a real with ⟨_,eq⟩ | ⟨i,id,ends⟩
  · exact .inl eq
  · let d := (entries q).get i
    have atId : ((E).get i).weight=NativeWideRows.outerPrice q 4 d :=
      congrArg OriginalOutput.Edge.weight (Vector.getElem_map _ i.isLt)
    have bill : NativeWideBlocks.price E a=NativeWideRows.outerPrice q 4 d := by simp [NativeWideBlocks.price,id,atId]
    have gen := (NativeBaseForest.demands_exact G (NativeRadialCompiler.parameters N).guard d).mp
      (List.get_mem (NativeWideRows.demands q) i)
    have affordable (sep : ReferencePivotBlocks.Separated out (host q d.tail.site) (host q d.head.site)) :
        max (star q d.tail.site:Price) (star q d.head.site:Price) ≤ (NativeWideBlocks.price E a:Price) := by
      rw [bill]
      exact_mod_cast NativeGatePrices.endpoints_separated q d gen sep
    have turned {u v : Address N} (eqs : (u=d.tail ∧ v=d.head) ∨ (u=d.head ∧ v=d.tail))
        (low : (NativeWideBlocks.price E a:Price) < max (star q u.site:Price) (star q v.site:Price)) : Together q u v := by
      have tiny : (NativeWideBlocks.price E a:Price) < max (star q d.tail.site:Price) (star q d.head.site:Price) := by
        rcases eqs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact low
        · rwa [max_comm] at low
      have clear : ¬ReferencePivotBlocks.Separated out (host q d.tail.site) (host q d.head.site) :=
        fun sep => (not_lt_of_ge (affordable sep)) tiny
      have fromE : Together q d.tail d.head :=
        .inr ⟨Bool.eq_false_iff.mpr (fun a => clear (.inl a)),Bool.eq_false_iff.mpr (fun a => clear (.inr (.inl a))),
          Classical.byContradiction (fun h => clear (.inr (.inr h)))⟩
      rcases eqs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact fromE
      · exact Together.symm q fromE
    exact turned ends cheap

private theorem step {x y : Vertex q} (one : adj x y) (large : cap≤((groups q).get (block q x)).length) :
    Together q (role q x) (role q y) := by
  obtain ⟨e,known,same,ways⟩ := (ShadowCompiler.atom_iff P).mp one
  obtain ⟨a,reg,rfl⟩ := List.mem_map.mp known
  rcases ways with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact raw q reg same large
  · have equal : block q (index a.tail)=block q (index a.head) := same.2.1
    exact Together.symm q (raw q reg same (equal ▸ large))

private theorem follow {x y : Vertex q} (route : Path adj x y)
    (large : cap≤((groups q).get (block q x)).length) : Together q (role q x) (role q y) := by
  induction route with
  | nil => exact .inl rfl
  | cons first _ ih =>
    have eq := same_block q first
    exact Together.trans q (step q first large) (ih (eq ▸ large))

private theorem at_one_site (sites : List (Vertex q)) (nd : sites.Nodup) (v : Fin N)
    (all : ∀ i∈sites,(role q i).site=v) : sites.length≤32 := by
  let phase (i : Vertex q) : Fin 32 := ⟨i.val%32,Nat.mod_lt _ (by decide)⟩
  have injection : Set.InjOn phase (↑sites.toFinset) := by
    intro i ip j jp e
    have same := (all i (List.mem_toFinset.mp ip)).trans (all j (List.mem_toFinset.mp jp)).symm
    have div := congrArg Fin.val same
    rw [NativeAtomVolume.site_value,NativeAtomVolume.site_value] at div
    have mod := congrArg Fin.val e
    change i.val%32=j.val%32 at mod
    exact Fin.ext (by omega)
  have result := Finset.card_le_card_of_injOn phase (t:=Finset.univ) (fun _ _ => Finset.mem_univ _) injection
  simpa only [List.toFinset_card_of_nodup nd,Finset.card_univ,Fintype.card_fin] using result

theorem bounded (r : Vertex q) (t : NativeWideCutPorts.Node q) (read : (state).trees.get r=some t) :
    t.leaves.length≤32*cap := by
  let valid := NativeMergeHierarchy.build_valid (NativeVariableAtoms.retained q (seed q cap) (back q cap))
  have nd := valid.unique r t read
  let scratch := Vector.replicate (4*(8*N)) 0
  let x := (NativeDefiningAtoms.roster t nd scratch).first
  have known : x∈t.leaves := NativeDefiningAtoms.first_mem t nd scratch
  have route {y} (mem : y∈t.leaves) : Path adj x y :=
    (NativeVariableAtoms.materialized q (seed q cap) (back q cap) x y).mpr ⟨r,t,read,known,mem⟩
  have in_block {a b : Vertex q} (path : Path adj a b) : block q a=block q b := by
    induction path with
    | nil => rfl
    | cons first _ ih => exact (same_block q first).trans ih
  by_cases large : cap≤((groups q).get (block q x)).length
  · by_cases pivot : free (host q (role q x).site)=true
    · have n := at_one_site q t.leaves nd (role q x).site (by
        intro y mem
        rcases follow q (route mem) large with same | ⟨clear,_,_⟩
        · exact congrArg Address.site same.symm
        · simp_all)
      have pos : 0<cap := pow_pos (Accounting.bits_pos _) _
      omega
    · have clear : free (host q (role q x).site)=false := Bool.eq_false_iff.mpr pivot
      have mass : (out).selection.mass=ReferencePivots.hostMass data := by rw [(out).selection_exact]; rfl
      have small := (out).branch_bound
      rw [mass] at small
      let first := host q (role q x).site
      apply (NativeAtomVolume.component q (out).selection.marked cap small (NativeDeletionVolume.unique out)
        (HostReference.site (out).reference.index first) (NativeDeletionVolume.present out first)
        (NativeDeletionVolume.clear out clear) t.leaves nd ?_).le
      intro y mem
      rw [←NativeGatePrices.host_site]
      rcases follow q (route mem) large with same | ⟨_,_,path⟩
      · exact (congrArg (fun a : Address N => HostReference.site (out).reference.index (host q a.site)) same) ▸ Relation.ReflTransGen.refl
      · exact NativeDeletionVolume.reach out path
  · have sub : t.leaves.toFinset⊆((groups q).get (block q x)).toFinset := by
      intro y mem
      exact List.mem_toFinset.mpr ((NativeShadowSeeds.grouped q y _).mpr (in_block (route (List.mem_toFinset.mp mem))).symm)
    have le := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    rw [List.toFinset_card_of_nodup nd] at le
    omega

end UndirectedSSSP.NativeVariableSizes
