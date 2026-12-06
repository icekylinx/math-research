import CoarseDictionary

/-! Batch extension and support-size bounds on the computed sparse supports. -/
namespace UndirectedSSSP.SupportVolume
open scoped NNReal
open Finset
open DictionaryRun (Input)
variable {n m : Nat}

section Distribution
variable {t : Nat}

theorem distribution (xs : List (Fin m × Fin t)) (v : Vector (List (Fin m)) t) (j : Fin t) :
    (xs.foldl MatchingProgram.place v).get j =
      ((xs.filter (fun p => decide (p.2=j))).map Prod.fst).reverse++v.get j := by
  induction xs generalizing v with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨i,k⟩ := p
    simp only [List.foldl_cons,ih,MatchingProgram.read_place]
    by_cases h : k=j <;> simp [h]

theorem one_copy (d : Nat) (positive : 0<d) (l r : Fin m → Fin n) (j : Fin (d*d)) :
    ((MatchingProgram.grid d positive l r).get j).Nodup := by
  let xs := MatchingProgram.events d positive l r
  let which (p : Fin m × Fin (d*d)) := decide (p.2=j)
  have all : (xs.map Prod.fst).Nodup := by simpa only [xs,MatchingProgram.events,MatchingProgram.identifiers] using List.nodup_finRange m
  have kept := all.sublist ((List.filter_sublist (p := which) (l := xs)).map Prod.fst)
  unfold MatchingProgram.grid
  rw [distribution]
  simpa [Vector.get,xs,which] using kept

end Distribution

noncomputable section
theorem unique_jobs (G : Input n m) (b : List (Fin m)) (hit : b∈CoarseDictionary.batches G) : b.Nodup := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
  exact one_copy ..

theorem bin_list (G : Input n m) (ids : List (Fin m)) (h : Nat) (xs : List (Fin m)) (k : DictionaryRun.Key G)
    (v : DictionaryRun.Bins G) :
    (xs.foldl (DictionaryRun.place G ids h) v).get (DictionaryRun.index G k)=
    (xs.filter (fun i => DictionaryRun.failed G ids h i && decide (DictionaryRun.group G i=k))).reverse++
      v.get (DictionaryRun.index G k) := by
  induction xs generalizing v with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons,ih,DictionaryRun.place_spec]
    cases eq : (DictionaryRun.failed G ids h i && decide (DictionaryRun.group G i=k)) <;> simp [eq]

theorem bin_unique (G : Input n m) (ids : List (Fin m)) (h : Nat) {xs : List (Fin m)} (k : DictionaryRun.Key G)
    (unique : xs.Nodup) : ((DictionaryRun.bins G ids h xs).get (DictionaryRun.index G k)).Nodup := by
  unfold DictionaryRun.bins
  rw [bin_list]
  simpa [Vector.get] using unique.filter (fun i => DictionaryRun.failed G ids h i && decide (DictionaryRun.group G i=k))

def fiber (G : Input n m) (b : Fin (DictionaryRun.count G)) :=
  (univ : Finset (Fin n)).filter (fun v => (b,v)∈BandSites.active G)

theorem projected (G : Input n m) (ids : List (Fin m)) (h : Nat) (batch : List (Fin m)) (k : DictionaryRun.Key G) :
    DictionaryRun.images G k ((DictionaryRun.bins G ids h batch).get (DictionaryRun.index G k)).toFinset⊆fiber G k.1 := by
  let xs := ((DictionaryRun.bins G ids h batch).get (DictionaryRun.index G k)).toFinset
  have keyed {e : Fin m} (mem : e∈xs) : DictionaryRun.bandId G e=k.1 :=
    congrArg Prod.fst ((DictionaryRun.bin_members G ids h batch k e).mp (List.mem_toFinset.mp mem)).2.2
  intro v inside
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases mem_union.mp inside with left | right
  · obtain ⟨e,hit,rfl⟩ := mem_image.mp left
    have proof := BandSites.endpoint_mem G e false
    simpa [BandSites.endpoint,DictionaryRun.classBand,keyed hit,DictionaryRun.coords,PhysicalSpanner.left] using proof
  · obtain ⟨e,hit,rfl⟩ := mem_image.mp right
    have proof := BandSites.endpoint_mem G e true
    simpa [BandSites.endpoint,DictionaryRun.classBand,keyed hit,DictionaryRun.coords,PhysicalSpanner.right] using proof

theorem one_bin (G : Input n m) (ids : List (Fin m)) (h : Nat) {batch : List (Fin m)} (unique : batch.Nodup)
    (k : DictionaryRun.Key G) :
    (DictionaryRun.fresh G k (DictionaryRun.bins G ids h batch)).length≤2*(fiber G k.1).card := by
  let v := DictionaryRun.bins G ids h batch
  let xs := (v.get (DictionaryRun.index G k)).toFinset
  let chosen := DictionaryRun.selected G k xs
  have sub : (DictionaryRun.fresh G k v).toFinset⊆chosen := by
    intro i hi;exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  have nd : (DictionaryRun.fresh G k v).Nodup := (bin_unique G ids h k unique).filter _
  have size := (BallSpanner.build_spec xs (PhysicalSpanner.left G.edges (DictionaryRun.coords G k))
    (PhysicalSpanner.right G.edges (DictionaryRun.coords G k)) (DictionaryRun.images G k xs)).2.1
  calc
    _ = (DictionaryRun.fresh G k v).toFinset.card := (List.toFinset_card_of_nodup nd).symm
    _ ≤ chosen.card := card_le_card sub
    _ ≤ _ := size.trans (Nat.mul_le_mul_left 2 (card_le_card (projected G ids h batch k)))

theorem sum_fibers (G : Input n m) : ∑ b, (fiber G b).card=(BandSites.active G).length := by
  let xs := (BandSites.active G).toFinset
  have eq (b : Fin (DictionaryRun.count G)) : (fiber G b).card=(xs.filter (fun p => p.1=b)).card := by
    apply card_bij (fun x _ => (b,x))
    · intro x h; exact mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_filter.mp h).2,rfl⟩
    · intro a ha c hc same; exact (Prod.mk.inj same).2
    · rintro ⟨c,v⟩ hit
      obtain ⟨yes,first⟩ := mem_filter.mp hit
      change c=b at first
      subst c
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,List.mem_toFinset.mp yes⟩,rfl⟩
  simp_rw [eq]
  rw [sum_card_fiberwise_eq_card_filter]
  have card : xs.card = (BandSites.active G).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  simpa [xs] using card

theorem key_sum (G : Input n m) :
    ((DictionaryRun.allKeys G).map (fun k => 2*(fiber G k.1).card)).sum =
      (DictionaryRun.top G+1)*(2*(BandSites.active G).length) := by
  have listSum (bs : List (Fin (DictionaryRun.count G))) :
      ((bs.flatMap (fun b => (List.finRange (DictionaryRun.top G+1)).map (fun j => (b,j)))).map
        (fun k => 2*(fiber G k.1).card)).sum =
      (DictionaryRun.top G+1)*(2*(bs.map (fun b => (fiber G b).card)).sum) := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_map,List.map_cons,List.sum_cons]
      simp [Function.comp_def,List.map_const',Nat.mul_add,Nat.mul_assoc]
  rw [DictionaryRun.allKeys,listSum]
  congr 2
  simpa only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using
    sum_fibers G

theorem next_length (G : Input n m) (ids : List (Fin m)) (h : Nat) {batch : List (Fin m)} (unique : batch.Nodup) :
    (DictionaryRun.next G ids h batch).length≤ids.length+16*n*(DictionaryRun.top G+1) := by
  let charge (k : DictionaryRun.Key G) := 2*(fiber G k.1).card
  let v := DictionaryRun.bins G ids h batch
  have localFee (ks : List (DictionaryRun.Key G)) : (ks.flatMap (fun k => DictionaryRun.fresh G k v)).length≤
      (ks.map charge).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (one_bin G ids h unique k) ih
  have low := localFee (DictionaryRun.allKeys G)
  rw [show ((DictionaryRun.allKeys G).map charge).sum=(DictionaryRun.top G+1)*(2*(BandSites.active G).length) from key_sum G] at low
  have bound := Nat.mul_le_mul_left (DictionaryRun.top G+1) (Nat.mul_le_mul_left 2 (BandSites.total G))
  have norm : (DictionaryRun.top G+1)*(2*(8*n))=16*n*(DictionaryRun.top G+1) := by ring
  change (_++ids).length≤_
  rw [List.length_append]
  dsimp only [v] at low
  omega

end
end UndirectedSSSP.SupportVolume
