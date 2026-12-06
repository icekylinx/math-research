import NativeGateIndex
import ReferenceDictionaryCost

/-! The shared catalog sorts only actual macro families, attained
large-block seeds, and physical corridor cuts. Its population bound does
not charge all ordinary blocks as if they were occupied windows. -/
noncomputable section
namespace UndirectedSSSP.NativeGatePopulation
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeGateNames (names slots)
open NativeGateCatalog (edgeSlots rows catalog)
open NativeShadowGeometry (Block blocks)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "out" => NativeRadialCompiler.referenceGraph q

def large (limit : Nat) : Finset (Block q) :=
  Finset.univ.filter (fun c => limit≤((NativeShadowSeeds.groups q).get c).length)

private theorem bucket_count {A : Type*} {b : Nat} (key : A → Option (Fin b)) (items : List A) :
    ∑ x : Fin b,((BusinessIndex.bucketed key items).get x).length≤items.length := by
  simp_rw [BusinessIndex.bucketed_at]
  induction items with
  | nil => simp
  | cons e es ih =>
    have each (x : Fin b) : ((e::es).filter (fun a => decide (key a=some x))).length=
        (if key e=some x then 1 else 0)+(es.filter (fun a => decide (key a=some x))).length := by
      by_cases hit : key e=some x <;> simp [hit,Nat.add_comm]
    simp only [each,Finset.sum_add_distrib,List.length_cons]
    cases eq : key e with
    | none => simpa [eq] using ih.trans (Nat.le_succ _)
    | some j => simpa [eq,Option.some.injEq,Nat.add_comm] using Nat.add_le_add_left ih 1

theorem large_mass (limit : Nat) : (large q limit).card*limit≤32*N := by
  have total : (∑ c : Block q,((NativeShadowSeeds.groups q).get c).length)≤32*N := by
    exact (bucket_count (fun x => some (NativeShadowSeeds.block q x)) (List.finRange (4*(8*N)))).trans_eq
      (by rw [List.length_finRange]; omega)
  calc
    _ = ∑ c∈large q limit,limit := by simp
    _ ≤ ∑ c∈large q limit,((NativeShadowSeeds.groups q).get c).length :=
      Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp hc).2)
    _ ≤ ∑ c : Block q,((NativeShadowSeeds.groups q).get c).length :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := total

theorem large_count (limit : Nat) (positive : 0<limit) : (large q limit).card≤32*N/limit :=
  (Nat.le_div_iff_mul_le positive).mpr (large_mass q limit)

def live (limit : Nat) := NativeGatePriceIndex.finiteRows (catalog q limit)

def macroIds : Finset (Fin (names q+edgeSlots q)) :=
  Finset.univ.image (fun i : Fin (2*slots q) => ⟨i.val,by have := i.isLt; unfold names; omega⟩)

def largeIds (limit : Nat) : Finset (Fin (names q+edgeSlots q)) :=
  (large q limit).image (fun c => ⟨2*slots q+c.val,by have := c.isLt; unfold names; omega⟩)

def cutIds : Finset (Fin (names q+edgeSlots q)) :=
  ((NativeShadowForest.corridors q).map (fun c => c.dart.1.natAdd (names q))).toFinset

theorem actual_names (limit : Nat) :
    ((live q limit).map NativeGatePriceIndex.Named.id).toFinset⊆macroIds q∪largeIds q limit∪cutIds q := by
  intro i hi
  obtain ⟨entry,used,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  have read := (NativeGatePriceIndex.finiteRows_mem (catalog q limit) entry).mp used
  obtain ⟨⟨w,registered,address,_⟩,_⟩ := NativeGateRangeAssembly.catalog_attained _ entry.id entry.family read
  rcases NativeGateCatalog.row_origin q limit w registered with
    ⟨x,p,stored,_,name,_,_⟩ | ⟨c,mem,rfl⟩
  · have actual := (NativeGateNames.packet_origin q limit x stored).1
    apply Finset.mem_union_left
    cases actual with
    | large c x size member minimum named =>
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,size⟩,?_⟩
      apply Fin.ext
      have eq := congrArg Fin.val address
      rw [name,named] at eq
      exact eq
    | reset a physical enabled named =>
      obtain ⟨j,_,_,_,code,bounded⟩ := NativeGateCatalog.reset_source q a enabled
      have bound : (ofLex p.directional).2<2*slots q := by
        rw [named]
        change a.id.elim 0 (fun i => NativeGateNames.family q ((NativeWideRows.entries q).get i))<2*slots q
        rw [code]
        exact bounded
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨⟨(ofLex p.directional).2,bound⟩,Finset.mem_univ _,?_⟩
      apply Fin.ext
      exact name.symm.trans (congrArg Fin.val address)
  · apply Finset.mem_union_right
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,mem,address⟩)

theorem population (limit : Nat) :
    (live q limit).length≤2*slots q+(large q limit).card+(NativeShadowForest.corridors q).length := by
  have contained := Finset.card_le_card (actual_names q limit)
  have exact : ((live q limit).map NativeGatePriceIndex.Named.id).toFinset.card=(live q limit).length := by
    unfold live
    rw [List.toFinset_card_of_nodup (NativeGateRangeAssembly.live_names (catalog q limit)),List.length_map]
  rw [exact] at contained
  have macros : (macroIds q).card≤2*slots q := Finset.card_image_le.trans_eq (by simp)
  have blocks : (largeIds q limit).card≤(large q limit).card := Finset.card_image_le
  have cuts : (cutIds q).card≤(NativeShadowForest.corridors q).length :=
    (List.toFinset_card_le _).trans_eq (List.length_map _)
  exact contained.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add macros blocks)) cuts))

theorem cuts : (NativeShadowForest.corridors q).length≤(out).selection.pivots.length := by
  change ((ReferenceShadows.corridorLinks out).map _).length≤_
  rw [List.length_map]
  change ((ReferenceCorridors.compile out).map _).length≤_
  rw [List.length_map]
  exact ReferenceCorridors.compiled_count out

def width := CoarseDictionary.width (out).selection.pivots.length (NativeGateNames.batch q).count

theorem slots_bound : slots q≤(out).selection.pivots.length*(7*width q) :=
  Nat.mul_le_mul (ReferenceDictionaryCost.bands_count (NativeGateNames.batch q).keys)
    (DictionaryStretch.top_le (NativeGateNames.batch q).keys)

theorem sparse_population (limit : Nat) (positive : 0<limit) :
    (live q limit).length≤14*(out).selection.pivots.length*width q+32*N/limit+(out).selection.pivots.length := by
  have bound := population q limit
  have macros := Nat.mul_le_mul_left 2 (slots_bound q)
  have large := large_count q limit positive
  have cut := cuts q
  calc
    _ ≤ 2*((out).selection.pivots.length*(7*width q))+32*N/limit+(out).selection.pivots.length := by omega
    _ = _ := by ring

theorem query_count (limit : Nat) : (rows q limit).length≤33*N := by
  have rowCount := NativeGateRangeAssembly.query_count (names q) (NativeGateCatalog.packets q limit)
    (NativeShadowForest.corridors q)
  have cuts := (cuts q).trans (ReferenceDictionaryCost.pivots_le_original out)
  change (rows q limit).length≤4*(8*N)+(NativeShadowForest.corridors q).length at rowCount
  omega

theorem live_count (limit : Nat) : (live q limit).length≤33*N := by
  let ids := ((rows q limit).map (fun w => w.name)).toFinset
  have cover : ((live q limit).map NativeGatePriceIndex.Named.id).toFinset⊆ids := by
    intro i hi
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have found := (NativeGatePriceIndex.finiteRows_mem (catalog q limit) e).mp mem
    obtain ⟨⟨w,mem,name,_⟩,_⟩ := NativeGateRangeAssembly.catalog_attained _ e.id e.family found
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,mem,name⟩)
  have bound := Finset.card_le_card cover
  have unique := NativeGateRangeAssembly.live_names (catalog q limit)
  change ((live q limit).map NativeGatePriceIndex.Named.id).Nodup at unique
  rw [List.toFinset_card_of_nodup unique,List.length_map] at bound
  exact bound.trans (((List.toFinset_card_le _).trans_eq (List.length_map _)).trans (query_count q limit))

end UndirectedSSSP.NativeGatePopulation
