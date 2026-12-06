import NativeMixedItineraryMetric
import NativeMemoryRegistration
import NativeColdLeaves
import NativeReserveMetricBounds

/-! All registered jobs share one reverse handle index. Each occupied
physical leaf issues its local ordinal once. The stored numbers agree
with the actual family location even if the same handle is looked up
through several rows. Empty sites issue no directory entry. -/
noncomputable section
namespace UndirectedSSSP.NativeRetimeItineraryIndex
open NativeCopiedRows (Copy)
open NativeRoles (Table)
open NativeFiberJobs (Family handle point)
open OrderedCuts (rank)
open NativeColdLeaves (emit listed)
open MarkTree (Site)
variable {n c r b : Nat} (X : Family n c r) (T : Table n b)

def roots : Vector (List (Option (Copy n c))) r :=
  Vector.ofFn (fun i => emit (X.trees i.val) (handle X T i) [])

theorem atRoot (i : Fin r) : (roots X T).get i=listed (X.trees i.val) (handle X T i) := by
  change (Vector.ofFn _)[i.val]=_
  rw [Vector.getElem_ofFn,NativeColdLeaves.emitted,List.append_nil]

def entries {A : Type*} (xs : List (Option A)) : List (A×Nat) :=
  xs.zipIdx.filterMap (fun q => q.1.map (fun a => (a,q.2)))

theorem entry {A : Type*} (xs : List (Option A)) (a : A) (i : Nat) :
    (a,i)∈entries xs ↔ xs[i]?=some (some a) := by
  constructor
  · intro found
    obtain ⟨⟨u,j⟩,present,eq⟩ := List.mem_filterMap.mp found
    cases u with
    | none => cases eq
    | some a' =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact List.mk_mem_zipIdx_iff_getElem?.mp present
  · intro yes
    exact List.mem_filterMap.mpr ⟨(some a,i),List.mk_mem_zipIdx_iff_getElem?.mpr yes,rfl⟩

def records (rows : Vector (List (Option (Copy n c))) r) := rows.toList.flatMap entries
def key (p : Copy n c×Nat) := some p.1.index

def book (rows : Vector (List (Option (Copy n c))) r) : Vector Nat (8*n*c) :=
  (BusinessIndex.bucketed key (records rows)).map (fun bucket => (bucket.head?.map Prod.snd).getD 0)

private theorem catalog (a : Copy n c) (k : Nat) :
    (a,k)∈records (roots X T) ↔ ∃i : Fin r,∃u : Site (X.trees i.val),
       handle X T i u=some a ∧ rank u=k := by
  constructor
  · intro inside
    obtain ⟨row,held,present⟩ := List.mem_flatMap.mp inside
    obtain ⟨j,bound,read⟩ := List.mem_iff_getElem.mp held
    let i : Fin r := ⟨j,by simpa using bound⟩
    have rowEq : row=listed (X.trees i.val) (handle X T i) := read.symm.trans (atRoot X T i)
    have got := (entry row a k).mp present
    rw [rowEq] at got
    have small : k<rank.lpack (X.trees i.val) := by
      rw [←NativeColdLeaves.size _ (handle X T i)]
      exact List.getElem?_eq_some_iff.mp got |>.1
    let u := NativeColdLeaves.decode (X.trees i.val) ⟨k,small⟩
    have idx : rank u=k := NativeColdLeaves.numbered ..
    have actual : (listed (X.trees i.val) (handle X T i))[rank u]?=some (handle X T i u) := by
      rw [List.getElem?_eq_getElem (by rw [NativeColdLeaves.size];exact OrderedCuts.rank_lt u),NativeColdLeaves.reads]
    have same := congrArg (fun j : Nat => (listed (X.trees i.val) (handle X T i))[j]?) idx
    exact ⟨i,u,Option.some.inj (actual.symm.trans (same.trans got)),idx⟩
  · rintro ⟨i,u,named,rfl⟩
    refine List.mem_flatMap.mpr ⟨(roots X T).get i,?_,(entry _ _ _).mpr ?_⟩
    · exact List.mem_iff_getElem.mpr ⟨i.val,by simp,rfl⟩
    · rw [atRoot,List.getElem?_eq_getElem (by rw [NativeColdLeaves.size];exact OrderedCuts.rank_lt u),NativeColdLeaves.reads,named]

theorem lookup (i : Fin r) (u : Site (X.trees i.val)) (a : Copy n c) (found : handle X T i u=some a) :
    (book (roots X T)).get a.index=rank u := by
  let bucket := BusinessIndex.bucketed key (records (roots X T))
  have atI : (book (roots X T)).get a.index=((bucket.get a.index).head?.map Prod.snd).getD 0 := Vector.getElem_map ..
  rw [atI]
  let xs := bucket.get a.index
  have recorded : (a,rank u)∈xs := by
    change _∈(BusinessIndex.bucketed key _).get a.index
    rw [BusinessIndex.bucketed_at]
    exact List.mem_filter.mpr ⟨(catalog X T a _).mpr ⟨i,u,found,rfl⟩,by simp [key]⟩
  have all (v : Copy n c×Nat) (seen : v∈xs) : v.2=rank u := by
    change v∈(BusinessIndex.bucketed key _).get a.index at seen
    rw [BusinessIndex.bucketed_at] at seen
    obtain ⟨real,atCopy⟩ := List.mem_filter.mp seen
    have same : v.1=a := Copy.index_injective (Option.some.inj (of_decide_eq_true atCopy))
    obtain ⟨j,w,other,number⟩ := (catalog X T v.1 v.2).mp real
    rw [same] at other
    have place := (NativeFiberJobs.handle_iff X T i u a).mp found
    have otherPlace := (NativeFiberJobs.handle_iff X T j w a).mp other
    exact number.symm.trans (congrArg Prod.snd (otherPlace.2.2.2.symm.trans place.2.2.2))
  change (xs.head?.map Prod.snd).getD 0=_
  cases h : xs with
  | nil => rw [h] at recorded; contradiction
  | cons v vs => exact all v (h ▸ List.mem_cons_self)

theorem capacity (rows : Vector (List (Option (Copy n c))) r) :
    (book rows).toArray.size=8*n*c := (book rows).size_toArray

theorem emitted (xs : List (Option (Copy n c))) : (entries xs).length≤xs.length :=
  (List.length_filterMap_le ..).trans_eq List.length_zipIdx

end UndirectedSSSP.NativeRetimeItineraryIndex
