import NativeMixedJobBoundaries

/-! Mount actual mixed purchase sheets on the assigned/promoted job family.
Every purchased boundary can be read back from its own root's prefix tape,
including across arbitrarily many unnamed padding leaves. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedMixedRouting
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeFiberJobs (Family)
open NativeRoles (Table)
open NativeCopiedRows (Copy)
open NativeCertificateRouter (Quote)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
open NativeRetimeItineraryIndex (roots book)
open NativeRetimeMixedService (Offer Sheet adjacent buckets sheet stops pos reader)
open NativeAdjacentBoundaries (edges)
open NativeReserveMetricBounds (names)
open OrderedCuts (rank)
open MarkTree (Site)
variable {n c num b : Nat} {V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors (Copy n c) V}
  (X : Family n c num) (T : Table n b) (seed : Copy n c)
  (base : ∀a b,Quote G pts a b) (offers : List (Offer G pts))
local notation "H" => Copy n c
local notation "alt" => adjacent base (buckets offers)
local notation "label" => NativeFiberJobs.handle X T

structure Installed (G : Graph V ℝ≥0 J) (pts : Anchors (Copy n c) V) (num : Nat) where
  sheets : Vector (Sheet G pts) num
  slots : Vector Nat (8*n*c)

def build : Installed G pts num :=
  let raw := roots X T
  let alternatives := buckets offers
  let purchase := adjacent base alternatives
  ⟨raw.map (fun xs => sheet seed xs purchase),book raw⟩
local notation "ready" => build X T seed base offers
local notation "index" => fun a : H => (ready).slots.get a.index

def quotes (i : Fin num) := reader ((ready).sheets.get i) index base
def metric (i : Fin num) := NativeRetimeMixedService.dist ((ready).sheets.get i) index

private theorem slot (root : Fin num) (i : Fin ((roots X T).get root).length) (a : H)
    (found : ((roots X T).get root).get i=some a) : (book (roots X T)).get a.index=i.val := by
  let t := X.trees root.val
  let lab := label root
  have list := NativeRetimeItineraryIndex.atRoot X T root
  have size : ((roots X T).get root).length=rank.lpack t := by rw [list,NativeColdLeaves.size]
  let u := NativeColdLeaves.decode t ⟨i.val,size ▸ i.isLt⟩
  have number : rank u=i.val := NativeColdLeaves.numbered ..
  have left : ((roots X T).get root)[i.val]?=some (some a) := (List.getElem?_eq_getElem i.isLt).trans (congrArg some found)
  have orig : (NativeColdLeaves.listed t lab)[rank u]?=some (lab u) := by
    rw [List.getElem?_eq_getElem (by rw [NativeColdLeaves.size];exact OrderedCuts.rank_lt u),NativeColdLeaves.reads]
  rw [number] at orig
  have eq := congrArg (fun arr : List (Option H) => arr[i.val]?) list
  have named := Option.some.inj ((eq.trans orig).symm.trans left)
  exact (NativeRetimeItineraryIndex.lookup X T root u a named).trans number

private theorem numbered (r : Fin num) (i : Fin ((roots X T).get r).length) (a : H) (found : ((roots X T).get r).get i=some a) :
    pos (sheet seed ((roots X T).get r) alt) index a=i.succ := by
  apply Fin.ext
  change min ((book (roots X T)).get a.index+1) ((roots X T).get r).length=i.val+1
  rw [slot X T r i a found,min_eq_left (Nat.succ_le_of_lt i.isLt)]

theorem purchased (r : Fin num) (e : ℝ×H×H) (occurs : e∈edges (X.trees r.val) (label r)) :
    (quotes X T seed base offers r e.2.1 e.2.2).amount=(alt e.2.1 e.2.2).amount := by
  let raw := (roots X T).get r
  let S := sheet seed raw alt
  have stored : (ready).sheets.get r=S := Vector.getElem_map ..
  have order : raw.filterMap id=names (X.trees r.val) (label r) := by rw [show raw=_ from NativeRetimeItineraryIndex.atRoot X T r];rfl
  have found : e.2∈(raw.filterMap id).zip (raw.filterMap id).tail := by
    rw [order,←NativeAdjacentBoundaries.partition]
    exact List.mem_map.mpr ⟨e,occurs,rfl⟩
  obtain ⟨i,j,left,right,gap⟩ := NativeMixedJobBoundaries.gap raw _ _ found
  have atI := numbered X T seed base offers r i _ left
  have atJ := numbered X T seed base offers r j _ right
  have marked (k : Fin raw.length) (a : H) (named : raw.get k=some a) : S.labels.get k.succ=a := by
    change (stops seed raw).get k.succ=a
    rw [NativeMixedGapRead.step,named];rfl
  have priced := NativeRetimeMixedService.valid S index base e.2.1 e.2.2 (atI ▸ marked _ _ left) (atJ ▸ marked _ _ right)
  unfold quotes
  rw [stored,priced]
  apply NNReal.coe_injective
  change |S.times.get (pos S index _)-S.times.get (pos S index _)|=_
  rw [atI,atJ]
  exact NativeMixedGapRead.amount seed raw alt i j left right gap (by simp [adjacent];rfl)

theorem agrees (r : Fin num) : NativeAdjacentPhysicalPlan.Agrees (fun a b => (quotes X T seed base offers r a b).amount)
    (metric X T seed base offers r) (X.trees r.val) (label r) := by
  let raw := (roots X T).get r
  let S := sheet seed raw alt
  have stored : (ready).sheets.get r=S := Vector.getElem_map ..
  have indexed (a : H) (mem : a∈names (X.trees r.val) (label r)) : S.labels.get (pos S index a)=a := by
    have occurs : a∈raw.filterMap id := by rw [show raw=_ from NativeRetimeItineraryIndex.atRoot X T r];exact mem
    obtain ⟨x,h,hit⟩ := List.mem_filterMap.mp occurs
    obtain ⟨k,atK,eq⟩ := List.mem_iff_getElem.mp h
    have yes : raw.get ⟨k,atK⟩=some a := eq.trans hit
    rw [numbered X T seed base offers r _ a yes]
    change (stops seed raw).get (Fin.succ ⟨k,atK⟩)=a
    rw [NativeMixedGapRead.step,yes];rfl
  intro a ha b hb
  unfold quotes metric
  rw [stored]
  exact NativeRetimeMixedService.valid S index base a b (indexed a ha) (indexed b hb)

theorem bill (r : Fin num) : NativeAdjacentAllowance.bill (fun a b => (quotes X T seed base offers r a b).amount) (X.trees r.val) (label r)=
    NativeAdjacentAllowance.bill (fun a b => (alt a b).amount) (X.trees r.val) (label r) := by
  unfold NativeAdjacentAllowance.bill
  exact congrArg List.sum (List.map_congr_left fun e mem => congrArg (fun amount : ℝ≥0 => (amount:ℝ)/e.1)
    (purchased X T seed base offers r e mem))

end UndirectedSSSP.NativeAssignedMixedRouting
