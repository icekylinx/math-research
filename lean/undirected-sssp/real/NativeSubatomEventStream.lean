import NativeSubatomEventOrder

/-! The sparse staged stream retains precisely the original physical
merge records. Internal records appear in their exact, private-grid,
or shared-grid bank according to their measured classification.
Structural records reuse the same global predecessor as their donor. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomEventStream
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomTreeRows (Ord)
open NativeSubatomBlockRadii (Block)
open NativeSubatomMergeEdges (Event events)
open NativeSubatomRoundedInner (Code Approx)
open NativeSubatomEventOrder (Record schedule internal privateKey privateIndex sharedKey owners insider outsider tiny middle global)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "T" => Ord es conn s j
local notation "B" => Block es conn s j
local notation "G" => NativeSubatomTinyParts.graph es conn s j
local notation "sel" => NativeSubatomTinyParts.mask es conn s j
local notation "rs" => internal es conn s j
local notation "codes" => NativeSubatomRoundedInner.run es conn s j
local notation "list_" => schedule es conn s j
local notation "g" => NativeSubatomBandGrid.grid es conn s j

theorem exactCode (k : T) : ((codes).get k).1=.exact ↔ (sel).get k=true := by
  have rd := NativeSubatomRoundedInner.read es conn s j k
  rw [rd,show (sel).get k=_ from Vector.getElem_map _ k.isLt]
  let c := NativeSubatomBlockRadii.owner es conn s j ((G).get k).left
  let t := (NativeSubatomMeshCut.cuts es conn s j).get c
  let w := ((G).get k).weight
  change (NativeSubatomRoundedInner.encode _ _ c _ t _ w).1=.exact ↔ decide (w<t)=true
  by_cases h : w<t
  · simp [NativeSubatomRoundedInner.encode,h]
  · simp only [NativeSubatomRoundedInner.encode,decide_eq_true_eq,h,iff_false]
    cases (NativeSubatomBlockWindows.modes es conn s j).get c with
    | zero => exact fun h => nomatch h
    | isolated => cases NativeSubatomMeshCut.locate ((NativeSubatomLocalGrid.grids es conn s j).get c) 0 w <;> exact fun h => nomatch h
    | aligned i =>
      change ¬((NativeSubatomMeshCut.locate g i (max ((NativeSubatomBlockRadii.base es conn s j).get c) w)).elim (.zero,2) (fun r => (Code.globalBand r.index,2+r.comparisons))).1=Code.exact (blocks:=B)
      cases NativeSubatomMeshCut.locate g i (max ((NativeSubatomBlockRadii.base es conn s j).get c) w) <;> exact fun h => nomatch h

theorem low (r : Record es conn s j) : r∈tiny es conn s j ↔ ∃k : T,((codes).get k).1=.exact ∧ (rs).get k=r := by
  rw [tiny,List.mem_map]
  apply exists_congr
  intro k
  apply and_congr_left'
  rw [exactCode,List.mem_flatMap]
  let banks := NativeSubatomTinySort.run es conn s j
  constructor
  · rintro ⟨c,_,occurs⟩
    exact ((NativeSubatomTreeRows.lowAt es conn s j c k).mp ((NativeSubatomTinySort.sorted es conn s j c).1.mem_iff.mp occurs)).1
  · intro cheap
    let c := NativeBareComponents.block G sel ((G).get k).left
    exact ⟨c,List.mem_finRange c,(NativeSubatomTinySort.sorted es conn s j c).1.mem_iff.mpr
      ((NativeSubatomTreeRows.lowAt es conn s j c k).mpr ⟨cheap,rfl⟩)⟩

theorem medium (r : Record es conn s j) : r∈middle es conn s j ↔ ∃k : T, (∃c a,((codes).get k).1=.localBand c a) ∧ (rs).get k=r := by
  unfold middle
  simp only [List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,NativeSubatomEventOrder.deposited,owners,BusinessIndex.bucketed_at,
    List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨c,k,⟨eq,idx⟩,rfl⟩
    refine ⟨k,?_,rfl⟩
    cases tag : ((codes).get k).1 <;> simp_all [privateKey,privateIndex]
  · rintro ⟨k,⟨c,a,tag⟩,rfl⟩
    exact ⟨c,k,⟨by simp [privateKey,tag],by simp [privateIndex,tag]⟩,rfl⟩

theorem high (r : Record es conn s j) : r∈global es conn s j ↔
    (∃k : T,(∃t,sharedKey ((codes).get k).1=some t) ∧ (rs).get k=r) ∨
    ∃ row∈NativeSubatomOutsideBuckets.inventory es conn s j,r=(row.1,if row.2=0 then 0 else (g).value (row.2-1)) := by
  unfold global
  simp only [List.mem_map,NativeSubatomEventOrder.deposited,Option.some.injEq,exists_eq',and_true,List.mem_append]
  constructor
  · rintro ⟨p,h|h,rfl⟩
    · left
      obtain ⟨k,_,at_⟩ := List.mem_filterMap.mp h
      obtain ⟨i,seen,rfl⟩ := Option.map_eq_some_iff.mp at_
      exact ⟨k,⟨i,seen⟩,rfl⟩
    · obtain ⟨row,present,rfl⟩ := List.mem_map.mp h
      exact .inr ⟨row,present,rfl⟩
  · rintro (⟨k,⟨t,yes⟩,rfl⟩|⟨row,mem,rfl⟩)
    · refine ⟨((rs).get k,t),.inl (List.mem_filterMap.mpr ⟨k,List.mem_finRange _,?_⟩),rfl⟩
      exact Option.map_eq_some_iff.mpr ⟨t,yes,rfl⟩
    · exact ⟨_,.inr (List.mem_map.mpr ⟨row,mem,rfl⟩),rfl⟩

theorem classified (r : Record es conn s j) : r∈list_ ↔ (∃k : T,(rs).get k=r) ∨
    ∃ row∈NativeSubatomOutsideBuckets.inventory es conn s j,r=(row.1,if row.2=0 then 0 else (g).value (row.2-1)) := by
  simp only [schedule,List.mem_append,low,medium,high]
  constructor
  · rintro ((⟨k,_,rfl⟩|⟨k,_,rfl⟩)|h)
    · exact .inl ⟨k,rfl⟩
    · exact .inl ⟨k,rfl⟩
    · exact h.imp_left (fun ⟨k,_,hit⟩ => ⟨k,hit⟩)
  · rintro (⟨k,rfl⟩|h)
    · cases tag : ((codes).get k).1 with
      | exact => exact .inl (.inl ⟨_,tag,rfl⟩)
      | localBand c a => exact .inl (.inr ⟨k,⟨c,a,tag⟩,rfl⟩)
      | zero => exact .inr (.inl ⟨k,⟨0,by simp [sharedKey,tag]⟩,rfl⟩)
      | globalBand a => exact .inr (.inl ⟨k,⟨a+1,by simp [sharedKey,tag]⟩,rfl⟩)
    · exact .inr (.inr h)

theorem source (r : Record es conn s j) (mem : r∈list_) : r.1∈events es conn s j ∧ Approx r.1.height r.2 := by
  rcases (classified es conn s j r).mp mem with ⟨k,rfl⟩|⟨⟨row,t⟩,inside,rfl⟩
  · obtain ⟨eq,val_⟩ := NativeSubatomEventOrder.inside es conn s j k
    rw [eq,val_]
    have paid := NativeSubatomRoundedInner.enclosure es conn s j k
    have read : (G).get k=(NativeSubatomGateRows.edges es conn s j).get ((NativeSubatomTinyParts.original es conn s j).get k) := Vector.getElem_map _ k.isLt
    rw [read] at paid ⊢
    refine ⟨?_,paid⟩
    rw [NativeSubatomMergeEdges.sources]
    simp only [List.mem_append,List.mem_map]
    exact .inl (.inl (.inl ⟨_,List.get_mem _ k,rfl⟩))
  · obtain ⟨ext,cost⟩ := NativeSubatomOutsideBuckets.exact es conn s j row t inside
    refine ⟨?_,?_⟩
    · rw [NativeSubatomMergeEdges.sources]
      simp only [NativeSubatomOutsideBuckets.rows,List.mem_append] at ext ⊢
      tauto
    · rcases cost with ⟨z,rfl⟩|⟨i,rfl,pred,half⟩
      · exact .inl ⟨z,rfl⟩
      · exact .inr ⟨pred.2.1,half⟩

theorem covers (r : Event es conn s j) (listed : r∈events es conn s j) : ∃h,(r,h)∈list_ := by
  have split : r∈(NativeSubatomInternalForest.selected es conn s j).map (NativeSubatomMergeEdges.inner es conn s j) ∨ r∈NativeSubatomOutsideBuckets.rows es conn s j := by
    rw [NativeSubatomMergeEdges.sources] at listed
    simp only [List.mem_append,NativeSubatomOutsideBuckets.rows] at listed ⊢
    tauto
  rcases split with a|b
  · obtain ⟨i,inI,rfl⟩ := List.mem_map.mp a
    obtain ⟨k,hit⟩ := List.mem_iff_get.mp inI
    change (NativeSubatomTinyParts.original es conn s j).get k=i at hit
    obtain ⟨read,_⟩ := NativeSubatomEventOrder.inside es conn s j k
    rw [hit] at read
    exact ⟨((rs).get k).2,(classified es conn s j _).mpr (.inl ⟨k,Prod.ext read rfl⟩)⟩
  · let lookup := NativeSubatomOutsideBuckets.donors es conn s j
    let t := ((lookup (NativeSubatomOutsideBuckets.sponsor r.id)).map NativeSubatomDonorSlots.Bucket.key).getD 0
    have visited : (r,t)∈NativeSubatomOutsideBuckets.inventory es conn s j := List.mem_map.mpr ⟨r,b,rfl⟩
    exact ⟨_,(classified es conn s j _).mpr (.inr ⟨(r,t),visited,rfl⟩)⟩

end UndirectedSSSP.NativeSubatomEventStream
