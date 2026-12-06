import NativeMixedGapRead
import NativeMixedForestBudget

/-! Identify the exact physical purchase at every entry of the
weighted boundary bill of each real registered job. Its root can
have any number of padded or unnamed leaves between the two ends. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeMixedJobBoundaries
open scoped NNReal
open NativeRetimeMixedService (sheet stops adjacent buckets pos reader)
open NativeMixedGapRead (Gap)
variable {A : Type*}

private theorem first (xs : List (Option A)) {a : A} {ys : List A} (starts : xs.filterMap id=a::ys) :
    ∃j : Nat,xs[j]?=some (some a) ∧ ∀k,k<j → xs[k]?=some none := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | some x =>
      have same := (List.cons.inj starts).1
      exact ⟨0,by simp [same],by omega⟩
    | none =>
      obtain ⟨j,hj,front⟩ := ih starts
      refine ⟨j+1,hj,?_⟩
      intro k hk
      cases k with
      | zero => rfl
      | succ k => exact front k (by omega)

private theorem indexed (xs : List (Option A)) (x y : A)
    (seen : (x,y)∈(xs.filterMap id).zip (xs.filterMap id).tail) :
    ∃i j : Nat,xs[i]?=some (some x) ∧ xs[j]?=some (some y) ∧
      i<j ∧ ∀k,i<k → k<j → xs[k]?=some none := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have shift (left : Option A) (mem : (x,y)∈(xs.filterMap id).zip (xs.filterMap id).tail) :
        ∃i j : Nat,(left::xs)[i]?=some (some x) ∧ (left::xs)[j]?=some (some y) ∧ i<j ∧
          ∀k,i<k → k<j → (left::xs)[k]?=some none := by
      obtain ⟨i,j,hi,hj,lt,gap⟩ := ih mem
      refine ⟨i+1,j+1,hi,hj,by omega,?_⟩
      intro k ik kj
      cases k with
      | zero => omega
      | succ k => exact gap k (by omega) (by omega)
    cases a with
    | none => exact shift none seen
    | some a =>
      change (x,y)∈(a::xs.filterMap id).zip (xs.filterMap id) at seen
      cases cut : xs.filterMap id with
      | nil => rw [cut] at seen;contradiction
      | cons b ys =>
        have two : (x,y)=(a,b) ∨ (x,y)∈(xs.filterMap id).zip (xs.filterMap id).tail := by
          simpa only [cut,List.tail_cons,List.zip_cons_cons,List.mem_cons] using seen
        rcases two with pair|later
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
          obtain ⟨j,read,blank⟩ := first xs cut
          refine ⟨0,j+1,rfl,read,by omega,?_⟩
          intro k left right
          cases k with
          | zero => omega
          | succ k => exact blank k (by omega)
        · exact shift (some a) later

theorem gap (xs : List (Option A)) (x y : A)
    (seen : (x,y)∈(xs.filterMap id).zip (xs.filterMap id).tail) :
    ∃i j : Fin xs.length,xs.get i=some x ∧ xs.get j=some y ∧ Gap xs i j := by
  obtain ⟨i,j,l,r,lt,empty⟩ := indexed xs x y seen
  obtain ⟨li,hi⟩ := List.getElem?_eq_some_iff.mp l
  obtain ⟨lj,hj⟩ := List.getElem?_eq_some_iff.mp r
  exact ⟨⟨i,li⟩,⟨j,lj⟩,hi,hj,lt,fun k ik kj => Option.some.inj
    ((List.getElem?_eq_getElem k.isLt).symm.trans (empty k.val ik kj))⟩

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Handle Forest capacity)
open NativeRetimeItineraryIndex (roots book)
open NativeAdjacentBoundaries (edges)
open NativeReserveMetricBounds (names)
open NativeMemoryRegistration (micro)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ η : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "pts" => NativeCappedMemory.anchors q p D
local notation "H" => Handle q D
local notation "F" => NativeMemoryJobs.family q p D δ η (micro q) (NativeMemoryRegistration.micro_positive q)
local notation "T" => NativeRoles.table (geometry q p)
local notation "L" => NativeMemoryRegistration.raw q p D δ η slot
local notation "base" => NativeMemoryPhysicalRoutes.quotes q p D
variable (offers : List (NativeRetimeMixedService.Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D)))
local notation "fare" => adjacent base (buckets offers)
local notation "ready" => NativeRetimeMixedService.prepare q p D δ η slot offers
local notation "addr" => fun a : H => (ready).slots.get a.index
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
  (listed : j∈(NativeMemoryRegistration.raw q p D δ η slot).jobs)
local notation "paid" => NativeRetimeMixedService.quotes q p D δ η slot offers j

private theorem rootIndex (root : Fin D.count) (i : Fin ((roots F T).get root).length) (x : H)
    (found : ((roots F T).get root).get i=some x) : (book (roots F T)).get x.index=i.val := by
  let t := (F).trees root.val
  let lab := NativeFiberJobs.handle F T root
  have list := NativeRetimeItineraryIndex.atRoot F T root
  have size : ((roots F T).get root).length=OrderedCuts.rank.lpack t := by rw [list,NativeColdLeaves.size]
  let u := NativeColdLeaves.decode t ⟨i.val,size ▸ i.isLt⟩
  have rank : OrderedCuts.rank u=i.val := NativeColdLeaves.numbered ..
  have left : ((roots F T).get root)[i.val]?=some (some x) := (List.getElem?_eq_getElem i.isLt).trans (congrArg some found)
  have orig : (NativeColdLeaves.listed t lab)[OrderedCuts.rank u]?=some (lab u) := by
    rw [List.getElem?_eq_getElem (by rw [NativeColdLeaves.size];exact OrderedCuts.rank_lt u),NativeColdLeaves.reads]
  rw [rank] at orig
  have eq := congrArg (fun arr : List (Option H) => arr[i.val]?) list
  have named := Option.some.inj ((eq.trans orig).symm.trans left)
  exact (NativeRetimeItineraryIndex.lookup F T root u x named).trans rank

include listed in
theorem purchased (e : ℝ×H×H) (on : e∈edges j.original.tree j.original.location.handle) :
    ((paid) e.2.1 e.2.2).amount=(fare e.2.1 e.2.2).amount := by
  obtain ⟨root,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,stored,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  let raw := (roots F T).get root
  let S := sheet (L).source raw fare
  have cache : (ready).rows.get root=S := Vector.getElem_map ..
  have order : raw.filterMap id=names ((F).trees root.val) (NativeFiberJobs.handle F T root) := by
    change _=List.filterMap id _
    rw [←NativeRetimeItineraryIndex.atRoot F T root]
  have found : e.2∈(raw.filterMap id).zip (raw.filterMap id).tail := by
    rw [order,←NativeAdjacentBoundaries.partition]
    exact List.mem_map.mpr ⟨e,on,rfl⟩
  obtain ⟨i,k,left,right,hollow⟩ := gap raw _ _ found
  have located (i : Fin raw.length) (x : H) (name : raw.get i=some x) : pos S addr x=i.succ := by
    have see := rootIndex q p D δ η root i x name
    exact Fin.ext (show min (((ready).slots.get x.index)+1) raw.length=i.val+1 by
      change min ((book (roots F T)).get x.index+1) raw.length=i.val+1
      rw [see,min_eq_left (Nat.succ_le_of_lt i.isLt)])
  have atI := located i _ left
  have atK := located k _ right
  have marked (i : Fin raw.length) (x : H) (name : raw.get i=some x) : S.labels.get i.succ=x := by
    change (stops (L).source raw).get i.succ=x
    rw [NativeMixedGapRead.step,name];rfl
  have good := NativeRetimeMixedService.valid S addr base e.2.1 e.2.2
    (atI ▸ marked _ _ left) (atK ▸ marked _ _ right)
  change (reader ((ready).rows.get root) addr base _ _).amount=_
  rw [cache,good]
  apply NNReal.coe_injective
  change |S.times.get (pos S addr _)-S.times.get (pos S addr _)|=_
  rw [atI,atK]
  exact NativeMixedGapRead.amount (L).source raw fare i k left right hollow (by simp [adjacent];rfl)

include listed in
theorem bill :
    NativeMixedForestBudget.bill q p D δ η slot offers j=
      NativeAdjacentAllowance.bill (fun x y => (fare x y).amount) j.original.tree j.original.location.handle := by
  unfold NativeMixedForestBudget.bill NativeAdjacentAllowance.bill
  congr 1
  apply List.map_congr_left
  intro e mem
  exact congrArg (fun v : ℝ≥0 => (v:ℝ)/e.1) (purchased q p D δ η slot offers j listed e mem)

end UndirectedSSSP.NativeMixedJobBoundaries
