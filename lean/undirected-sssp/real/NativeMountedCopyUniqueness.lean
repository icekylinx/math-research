import NativeMountedFreeTurns
import NativeGraftInventory

/-! The true wide source partition gives each pair of wide source and
local digit exactly one physical occurrence whenever it is emitted. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedCopyUniqueness
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root Forest Zone)
open NativeWideDefining (Vertex)
open NativeOrdinaryGraftedService (field)
open NativeZeroGraft (groups)
open MarkTree (Site)
open OrderedCuts (rank)
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {caps : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p caps ε}

private theorem refineNames {A B : Type*} (names : List A) (digits : A→List B) (simple : names.Nodup)
    (unique : ∀x,(digits x).Nodup) :
    (names.flatMap (fun v => (digits v).map (fun d => (v,d)))).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => (unique x).map (fun _ _ h => congrArg Prod.snd h),?_⟩
  apply simple.imp
  intro x y ne z l rr
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp l
  obtain ⟨e,_,eq⟩ := List.mem_map.mp rr
  exact ne (congrArg Prod.fst eq).symm

private theorem transfer {A X Y : Type*} (xs : List A) (orig : A→List X) (extra : A→List Y)
    (project : Y→X) (source : ∀a y,y∈extra a→project y∈orig a)
    (unique : ∀a∈xs,(orig a).Nodup→(extra a).Nodup)
    (partition : (xs.flatMap orig).Nodup) : (xs.flatMap extra).Nodup := by
  obtain ⟨within,across⟩ := List.nodup_flatMap.mp partition
  apply List.nodup_flatMap.mpr
  exact ⟨fun a mem => unique a mem (within a mem),
    across.imp fun {a b} d => List.disjoint_left.mpr
      (fun _ ha hb => List.disjoint_left.mp d (source a _ ha) (source b _ hb))⟩

private theorem injectReal {x y} {v : Vertex q} (hx : NativeGraftedNames.realPart x=some v)
    (hy : NativeGraftedNames.realPart y=some v) : x=y := by
  have key (j) (h : NativeGraftedNames.realPart j=some v) : j=NativeShadowGroups.embed q v := by
    unfold NativeGraftedNames.realPart at h
    cases found : NativeShadowMerge.unnumber q j with
    | inl _ => simp [found] at h
    | inr a =>
      simp only [found,Option.some.injEq] at h
      subst a
      exact (NativeShadowMerge.number_unnumber q j).symm.trans (congrArg (NativeShadowMerge.number q) found)
  exact (key x hx).trans (key y hy).symm

theorem digits (z : Zone bank) (v : Vertex q) : ((field z).digits v).Nodup := by
  unfold field
  split
  · simp
  · split
    · split
      · exact (List.nodup_finRange _).filter _
      · simp
    · simp

private theorem original (r : Root bank) :
    (groups r.shell).flatMap NativeGraftedNames.labels=r.raw.leaves.filterMap NativeGraftedNames.realPart := by
  have partition := NativeForestVolume.cut_names (fun h => decide (h<1)) r.raw
  rw [←r.pockets,List.flatMap_map] at partition
  unfold NativeGraftedNames.labels
  rw [←List.filterMap_flatMap,partition]

private theorem projects (z : Zone bank) (a : Vertex q × Fin 4) (in_ : a∈NativeOrdinaryGraftedService.labels z) :
    a.1∈NativeGraftedNames.labels z := by
  obtain ⟨v,here,written⟩ := List.mem_flatMap.mp in_
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp written
  exact here

theorem emits (r : Root bank) :
    ((NativeOrdinaryGraftedService.emit r).map Prod.fst).Perm ((groups r.shell).flatMap NativeOrdinaryGraftedService.labels) := by
  simpa only [NativeOrdinaryGraftedService.emit,List.map_nil,List.append_nil] using NativeGraftEnumeration.scan_inventory (fun z => (field z).tree)
    NativeOrdinaryGraftedService.labels (fun z a => (field z).enter a.1 a.2) r.shell 0 []

theorem root (r : Root bank) (actual : r.raw∈NativeBufferedForest.run q limit) :
    ((NativeOrdinaryGraftedService.emit r).map Prod.fst).Nodup := by
  apply (emits r).nodup_iff.mpr
  apply transfer (groups r.shell) NativeGraftedNames.labels _ Prod.fst projects
    (fun z _ unique => refineNames _ _ unique (digits z))
  rw [original]
  have global := (NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _)
  exact List.Nodup.filterMap (fun _ _ _ hx hy => injectReal hx hy) ((List.nodup_flatMap.mp global).1 _ actual)

theorem forest (f : Forest bank) :
    (f.roots.toList.flatMap fun r => (NativeOrdinaryGraftedService.emit r).map Prod.fst).Nodup := by
  let orig := fun r : Root bank => (groups r.shell).flatMap NativeGraftedNames.labels
  let extra := fun r : Root bank => (NativeOrdinaryGraftedService.emit r).map Prod.fst
  have projected (r : Root bank) (a : Vertex q × Fin 4) (listed : a∈extra r) : a.1∈orig r := by
    obtain ⟨z,here,emitted⟩ := List.mem_flatMap.mp ((emits r).mem_iff.mp listed)
    exact List.mem_flatMap.mpr ⟨z,here,projects _ _ emitted⟩
  apply transfer f.roots.toList orig extra Prod.fst projected
  · intro r located _
    apply root r
    rw [←f.sources]
    exact List.mem_map_of_mem located
  · have map : (f.roots.toList.flatMap orig)=((NativeBufferedForest.run q limit).flatMap NativeMergeHierarchy.Tree.leaves).filterMap NativeGraftedNames.realPart := by
      simp only [orig,original]
      rw [List.filterMap_flatMap,←f.sources,List.flatMap_map]
    rw [map]
    exact List.Nodup.filterMap (fun _ _ _ hx hy => injectReal hx hy) ((NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _))

theorem cells (r : Root bank) (t : NativeOrdinaryGraftedMetric.Tape r) (live : r.raw∈NativeBufferedForest.run q limit)
    (i : Fin (rank.lpack (NativeOrdinaryGraftedService.mounted r))) : (t.bins.get i).Nodup := by
  rw [t.emitted]
  change ((BusinessIndex.bucketed (NativeOrdinaryGraftedMetric.destination r) (NativeOrdinaryGraftedService.emit r)).map (List.map Prod.fst)).get i |>.Nodup
  rw [show ((BusinessIndex.bucketed _ _).map (List.map Prod.fst)).get i=_ from Vector.getElem_map _ i.isLt]
  change (((BusinessIndex.bucketed (NativeOrdinaryGraftedMetric.destination r) (NativeOrdinaryGraftedService.emit r)).get i).map Prod.fst).Nodup
  rw [BusinessIndex.bucketed_at]
  exact (root r live).sublist ((List.filter_sublist ..).map Prod.fst)

theorem volume (f : Forest bank) :
    (f.roots.toList.flatMap fun r => (NativeOrdinaryGraftedService.emit r).map Prod.fst).length≤4*(8*q.addresses.size)*4 := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using (forest f).length_le_card

private theorem binRow (r : Root bank) (t : NativeOrdinaryGraftedMetric.Tape r)
    (x : Site (NativeOrdinaryGraftedService.mounted r)) (port : Vertex q × Fin 4)
    (hit : port∈t.bins.get ⟨rank x,OrderedCuts.rank_lt _⟩) :
    (port,rank x)∈NativeOrdinaryGraftedService.emit r := by
  let i := (⟨rank x,OrderedCuts.rank_lt _⟩ : Fin (rank.lpack (NativeOrdinaryGraftedService.mounted r)))
  rw [t.emitted] at hit
  have read : (NativeOrdinaryGraftedMetric.table r).get i=
      ((BusinessIndex.bucketed (NativeOrdinaryGraftedMetric.destination r) (NativeOrdinaryGraftedService.emit r)).get i).map Prod.fst := Vector.getElem_map _ i.isLt
  change port∈(NativeOrdinaryGraftedMetric.table r).get i at hit
  rw [read] at hit
  obtain ⟨⟨alias_,j⟩,saved,eq⟩ := List.mem_map.mp hit
  change alias_=port at eq
  subst alias_
  rw [BusinessIndex.bucketed_at] at saved
  obtain ⟨issued,slot⟩ := List.mem_filter.mp saved
  have exact_ := of_decide_eq_true slot
  unfold NativeOrdinaryGraftedMetric.destination at exact_
  split at exact_
  next =>
    have same : j=rank x := congrArg Fin.val (Option.some.inj exact_)
    exact same ▸ issued
  next => contradiction

theorem bin (r : Root bank) (t : NativeOrdinaryGraftedMetric.Tape r) (live : r.raw∈NativeBufferedForest.run q limit)
    (x y : Site (NativeOrdinaryGraftedService.mounted r)) (p : Vertex q × Fin 4)
    (one : p∈t.bins.get ⟨rank x,OrderedCuts.rank_lt _⟩) (two : p∈t.bins.get ⟨rank y,OrderedCuts.rank_lt _⟩) : x=y := by
  have same := List.inj_on_of_nodup_map (root r live) (binRow r t x p one) (binRow r t y p two) rfl
  exact NativeGraftRanks.injective _ (congrArg Prod.snd same)

private theorem cap_onto (price : ℝ) (t : NativeCappedForest.ClockTree) (u : Site (NativeCappedForest.cap price t)) :
    ∃v : Site t,NativeCappedForest.capSite price v=u := by
  have fits : rank u<rank.lpack t := (OrderedCuts.rank_lt u).trans_eq (NativeGraftRanks.cap_count price t)
  let v := NativeColdLeaves.decode t ⟨rank u,fits⟩
  exact ⟨v,NativeGraftRanks.injective _ ((NativeGraftRanks.cap_rank price v).trans (NativeColdLeaves.numbered t _))⟩

private theorem onto (t : NativeCappedForest.ClockTree) (inside : Site t→NativeCappedForest.ClockTree)
    (v : Site (NativeCappedForest.graft t inside)) : ∃x a,NativeCappedForest.inject inside x a=v := by
  induction t with
  | vertex b => exact ⟨.vertex b,v,rfl⟩
  | join l h r il ir =>
    cases v with
    | left u =>
      obtain ⟨w,eq⟩ := cap_onto h _ u
      obtain ⟨x,a,hx⟩ := il (fun x => inside (.left x)) w
      exact ⟨.left x,a,congrArg Site.left ((congrArg (NativeCappedForest.capSite h) hx).trans eq)⟩
    | right u =>
      obtain ⟨w,eq⟩ := cap_onto h _ u
      obtain ⟨x,a,hx⟩ := ir (fun x => inside (.right x)) w
      exact ⟨.right x,a,congrArg Site.right ((congrArg (NativeCappedForest.capSite h) hx).trans eq)⟩

variable (r : Root bank) (fees : NativeMemoryGraft.Fees q ε) (t : NativeOrdinaryGraftedMetric.Tape r)
local notation "clock" => NativeMountedCopyFibers.tree fees t
local notation "C" => NativeMountedCopyFibers.cell fees t
local notation "marks" => (fun x => (C x).marks)
local notation "bill" => (fun x => (C x).price)
local notation "pocket" => NativeFiberRefinement.localTree marks bill
local notation "named" => NativeMountedCopyFibers.named fees t
local notation "place" => NativeMountedCopyFibers.place fees t

theorem issued (x : Site clock) (a : Vertex q × Fin 4) (written : named x=some a) :
    ∃y,∃i : Fin (C y).ports.size,place y i=x ∧ (C y).ports[i.val]=a := by
  obtain ⟨y,z,rfl⟩ := onto _ pocket x
  let read := fun o : (u : Site (NativeOrdinaryGraftedService.mounted r)) ×' Site (pocket u) =>
    (C o.1).ports[rank o.2]?
  have exact_ := congrArg read (NativeFiberRefinement.origin_inject pocket y z)
  have saved : (C y).ports[rank z]?=some a := exact_.symm.trans written
  obtain ⟨h,eq⟩ := Array.getElem?_eq_some_iff.mp saved
  let i := (⟨rank z,h⟩ : Fin (C y).ports.size)
  have aligned : NativeFiberRefinement.port (bill y) (NativeFiberRefinement.depth (marks y).length)
      ⟨i.val,(i.isLt.trans_eq (NativeMountedCopyFibers.count fees t y)).trans_le (NativeFiberRefinement.depth_size _).1⟩=z :=
    NativeGraftRanks.injective _ (NativeFiberRefinement.port_rank ..)
  exact ⟨y,i,congrArg (NativeCappedForest.inject pocket y) aligned,eq⟩

theorem sole (live : r.raw∈NativeBufferedForest.run q limit) (x y : Site clock) (a : Vertex q × Fin 4)
    (lx : named x=some a) (ry : named y=some a) : x=y := by
  obtain ⟨u,i,hi,one⟩ := issued r fees t x a lx
  obtain ⟨v,j,hj,two⟩ := issued r fees t y a ry
  have member {u} (i : Fin (C u).ports.size) (one : (C u).ports[i.val]=a) : a∈t.bins.get ⟨rank u,OrderedCuts.rank_lt _⟩ := by
    have found : a∈(C u).ports.toList := one ▸ Array.getElem_mem_toList i.isLt
    simpa only [NativeMountedCopyFibers.read,List.toList_toArray,NativeMountedCopyFibers.order_mem] using found
  have same := bin r t live u v a (member i one) (member j two)
  subst v
  have clean : (C u).ports.toList.Nodup := by
    simp only [NativeMountedCopyFibers.read,List.toList_toArray]
    exact (NativeIntegerBuckets.perm _ _).nodup_iff.mpr (cells r t live _)
  have slots : i=j := clean.get_inj_iff.mp (one.trans two.symm)
  exact hi.symm.trans ((congrArg (place u) slots).trans hj)

end UndirectedSSSP.NativeMountedCopyUniqueness
