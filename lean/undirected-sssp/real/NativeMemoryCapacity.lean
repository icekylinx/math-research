import NativeGraftInventory
import Mathlib.Data.Fintype.Card

/-! Uniform physical-copy capacity of the actual memory forest. The bound
is obtained from its emitted names and the finite wide-mode enumeration,
not from a caller-supplied bound on fibers. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMemoryCapacity
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRoles (Address)
open NativeOldRegistration (base)
open NativeOldFibers (leaves emitted buckets)
open NativeMarkedFiberJobs (marks)
open NativeGraftInventory (inventory)
open NativeWideDefining (Vertex role)

variable {n m N : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n}
  {mask : SourceMask es s} (q : mask.Quotient)

theorem emitted_names (D : NativeMemoryJobs.Forest N) :
    (emitted D.count (marks D.names)).map Prod.fst=(inventory D).map base := by
  simp only [emitted,NativeOldFibers.atRoot,inventory,List.map_flatMap,List.map_map,
    Function.comp_def,List.filterMap_eq_flatMap_toList,marks]

theorem site_index (v : Vertex q) : (role q v).site.val=v.val/32 := by
  have fits : v.val/4/8<q.addresses.size := by have h := v.isLt;omega
  change (if h : v.val/4/8<q.addresses.size then (⟨v.val/4/8,h⟩ : Fin q.addresses.size)
    else q.source).val=v.val/32
  rw [dite_eq_left fits]
  change v.val/4/8=v.val/32
  omega

theorem wide_multiplicity (k : Fin (8*q.addresses.size)) :
    ((List.finRange (4*(8*q.addresses.size))).map (role q)).countP
      (fun a => decide ((base a).index=k))≤32 := by
  let chosen := (List.finRange (4*(8*q.addresses.size))).filter
    (fun v => decide ((base (role q v)).index=k))
  let residue : Vertex q → Fin 32 := fun v => ⟨v.val%32,Nat.mod_lt _ (by decide)⟩
  have unique : (chosen.map residue).Nodup := by
    apply List.Nodup.map_on
    · intro x hx y hy same
      have ax := of_decide_eq_true (List.mem_filter.mp hx).2
      have ay := of_decide_eq_true (List.mem_filter.mp hy).2
      have sameAddress := Address.index_injective (ax.trans ay.symm)
      have sameSite := congrArg (fun a : Address q.addresses.size => a.site.val) sameAddress
      change (role q x).site.val=(role q y).site.val at sameSite
      rw [site_index,site_index] at sameSite
      have sameResidue : x.val%32=y.val%32 := congrArg Fin.val same
      exact Fin.ext (by omega)
    · exact (List.nodup_finRange _).filter _
  have bound := unique.length_le_card
  rw [List.countP_map,List.countP_eq_length_filter]
  simpa only [List.length_map,Fintype.card_fin,chosen,Function.comp_def] using bound

theorem bucket_count (D : NativeMemoryJobs.Forest N) (k : Fin (8*N)) :
    ((buckets D.count (marks D.names)).get k).size=
      (inventory D).countP (fun a => decide ((base a).index=k)) := by
  let data := emitted D.count (marks D.names)
  have read : (buckets D.count (marks D.names)).get k=
      (((BusinessIndex.bucketed (fun e : NativeOldFibers.Entry N D.trees => some e.1.index) data).get k).map Prod.snd).toArray :=
    Vector.getElem_map ..
  rw [read,List.size_toArray,List.length_map,BusinessIndex.bucketed_at]
  simp only [Option.some.injEq]
  rw [←List.countP_eq_length_filter]
  have names := congrArg (List.countP (fun a : Address N => decide (a.index=k))) (emitted_names D)
  simpa only [List.countP_map,Function.comp_def,data] using names

theorem run_bucket_bound (limit : Nat) (ε : ℝ≥0) (eps : 0<ε)
    (k : Fin (8*q.addresses.size)) :
    ((buckets (NativeMemoryGraft.run q limit ε eps).count
      (marks (NativeMemoryGraft.run q limit ε eps).names)).get k).size≤32 := by
  rw [bucket_count]
  rw [(NativeGraftInventory.run_inventory q limit ε eps).countP_eq]
  exact wide_multiplicity q k

theorem slots_of_bucket_bound (D : NativeMemoryJobs.Forest N) {cap : Nat} (positive : 0<cap)
    (bound : ∀k, ((buckets D.count (marks D.names)).get k).size≤cap) :
    NativeMarkedFiberJobs.slots D.count D.names≤cap := by
  let table := buckets D.count (marks D.names)
  have every : ∀a∈table.toList,a.size≤cap := by
    intro a held
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp held
    exact bound ⟨j,by simpa [table] using hj⟩
  have max_bound (xs : List Nat) (all : ∀v∈xs,v≤cap) : xs.foldr max 0≤cap := by
    induction xs with
    | nil => exact Nat.zero_le cap
    | cons x tail ih =>
      exact max_le (all x (by simp)) (ih (fun v hv => all v (by simp [hv])))
  have hi := max_bound (table.toList.map Array.size) (by
    intro v held
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp held
    exact every a ha)
  change (table.toList.map Array.size).foldr max 0-1+1≤cap
  omega

theorem run_capacity (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) :
    NativeMemoryJobs.capacity q (NativeMemoryGraft.run q limit ε eps)≤32 :=
  slots_of_bucket_bound _ (by decide) (run_bucket_bound q limit ε eps)

theorem doubled_capacity (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) :
    2*NativeMemoryJobs.capacity q (NativeMemoryGraft.run q limit ε eps)≤64 := by
  have h := run_capacity q limit ε eps
  omega

end UndirectedSSSP.NativeMemoryCapacity
