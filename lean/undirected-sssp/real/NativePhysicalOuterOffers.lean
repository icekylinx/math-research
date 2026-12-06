import NativeRetimeMixedService
import NativeBufferedHostOwners
import NativeForestLCA

/-! Generate exterior discovery alternatives for the consecutive live
names of the actual registered jobs. The LCA in the owner-tagged buffered
forest identifies a catalogue group by its integer address. The two child
memberships certify the entry and exit portals of the stored DFS walk. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativePhysicalOuterOffers
open scoped NNReal
open NativeCertificateRouter (Quote)
open NativeRetimeMixedService (Offer)
open NativeMergeHierarchy (Tree Link)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {prep : Prepared q (seed q limit) (back q limit)}
  {cap : NativeAtomCapIndex.Compiled q limit} {bank : Bank q limit prep cap ε}
  {f : Forest bank} {d : Directory bank f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q (out.forest eps)
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativeCappedMemory.anchors q P D
local notation "src" => NativeMemoryCertificateOrigins.origin out eps
local notation "rows" => NativeShadowMerge.records q limit
local notation "cat" => NativeCatalogBoundaries.catalog rows
local notation "live" => NativeMemoryJobs.enabled q P D

private def pairwise {A : Type*} (xs : List A) := xs.zip xs.tail

def label {N : Nat} (t : NativeBufferedHostOwners.Tagged N) : Tree N Unit Nat :=
  NativeGraftSourceMap.map id (fun _ => ()) (fun e => e.height.2) t

def parents (q : mask.Quotient) (limit : Nat) :=
  let tagged := (NativeBufferedHostOwners.run q limit).map label
  NativeForestLCA.prepare tagged.toArray.toVector

def child {A : Type*} [DecidableEq A] {k : Nat} (members : Fin k→List A) (x : A) :
    Option {i : Fin k // x∈members i} :=
  (List.finRange k).findSome? (fun i => if atI : x∈members i then some ⟨i,atI⟩ else none)

variable (idx : NativeRosterDirectory.Compiled (NativeShadowMerge.records q limit))
  (group : Member (NativeShadowMerge.records q limit))
  (l r : NativeRecordLegs.Outer q) (e : NativeGraftCombinedForest.Edge q) (fork : group.val.tree=.join l e r)
local notation "plan" => NativeShadowFinish.build q limit idx group l r e fork
local notation "layout" => NativeRosterFinish.directory rows idx group l r e fork
local notation "arity" => (idx.data.get (address rows group)).size
local notation "region" => (fun i => ((layout).children ((plan).order.get i).1).tree.leaves)

private def crossed (x y : H) (onX : live x=true) (onY : live y=true) (i j : Fin (arity-1+1))
    (before : i<j) (inX : src x∈region i) (inY : src y∈region j) : Quote G pts x y := by
  let keep (v : Fin 2) : Fin (arity-1+1) := if v=0 then i else j
  let names : Vector H 2 := #v[x,y]
  have two (u : Fin 2) : u=0 ∨ u=1 := by
    by_cases h : u.val=0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by have small := u.isLt;change u.val=1;omega))
  have asc : StrictMono keep := by
    intro u v lt
    rcases two u with rfl|rfl <;> rcases two v with rfl|rfl <;> simp_all [keep]
  have selected (v : Fin 2) : live (names.get v)=true := by
    rcases two v with rfl|rfl <;> first | exact onX | exact onY
  have held (v : Fin 2) : src (names.get v)∈region (keep v) := by
    rcases two v with rfl|rfl <;> first | exact inX | exact inY
  exact NativeGraftMixedBoundaries.packet out eps idx group l r e fork keep asc names selected held 0

private def reversed {A V J : Type*} {g : OriginalOutput.Graph V ℝ≥0 J} {p : NativeClockGaps.Anchors A V}
    {x y : A} (price : Quote g p x y) : Quote g p y x := ⟨price.amount,⟨price.leg.back,price.priced⟩⟩

def priceAt (x y : H) (onX : live x=true) (onY : live y=true) : Option (Quote G pts x y) := do
  let i ← child region (src x)
  let j ← child region (src y)
  if fwd : i.val<j.val then
    return crossed out eps idx group l r e fork x y onX onY i.val j.val fwd i.property j.property
  else if back : j.val<i.val then
    return reversed (crossed out eps idx group l r e fork y x onY onX j.val i.val back j.property i.property)
  else none

def groupQuote (x y : H) (onX : live x=true) (onY : live y=true) : Option (Quote G pts x y) :=
  match stored : group.val.tree with
  | .leaf _ => none
  | .join l z r => if z.height=0 then none else priceAt out eps idx group l r z stored x y onX onY

def groups (q : mask.Quotient) (limit : Nat) :=
  NativeMergePointers.scatter ((NativeCatalogBoundaries.catalog (NativeShadowMerge.records q limit)).entries.attach.map
    (fun a => (address (NativeShadowMerge.records q limit) a,a)))

def selectQuote (owner : Fin (NativeGraftSourceProgram.oldCount q)→Fin (NativeGraftSourceProgram.oldCount q)→Option Nat)
    (table : Vector (Option (Member (NativeShadowMerge.records q limit))) ((cat).slots+1))
    (x y : H) : Option (Quote G pts x y) := do
  if first : live x=true then
    if last : live y=true then
      let id ← owner (src x) (src y)
      let group ← table.toArray[id]?.join
      groupQuote out eps idx group x y first last
    else none
  else none

def readQuote : (x y : H)→Option (Quote G pts x y) :=
  let ids := parents q limit
  let table := groups q limit
  let finish := NativeRosterDirectory.build rows
  selectQuote out eps finish (NativeForestLCA.query ids) table

def reader : H×H→Option (Offer G pts) :=
  let lookup := readQuote out eps
  fun ⟨x,y⟩ => (lookup x y).map (fun fare => ⟨x,y,fare⟩)

theorem foundChild {A : Type*} [DecidableEq A] {k : Nat} (members : Fin k→List A) (x : A)
    (i : Fin k) (hit : x∈members i) (unique : ∀j : Fin k,x∈members j→j=i) : child members x=some ⟨i,hit⟩ := by
  cases got : child members x with
  | none =>
    unfold child at got
    have absent := List.findSome?_eq_none_iff.mp got i (List.mem_finRange i)
    rw [dite_eq_left hit] at absent
    contradiction
  | some a =>
    have same : a=⟨i,hit⟩ := Subtype.ext (unique a.val a.property)
    rw [same]

theorem child_unique (x) (i j : Fin (arity-1+1)) (atI : x∈region i) (atJ : x∈region j) : i=j := by
  let first := ((plan).order.get i).1
  let last := ((plan).order.get j).1
  let parent := address rows group
  let firstChild := (idx.kids parent).get first
  let lastChild := (idx.kids parent).get last
  have sameLevel : NativeCatalogBoundaries.cut rows firstChild=NativeCatalogBoundaries.cut rows lastChild :=
    Fin.ext ((NativeRosterFinish.child_level rows idx group l r e fork first).trans
      (NativeRosterFinish.child_level rows idx group l r e fork last).symm)
  have lHeld : x∈firstChild.val.tree.leaves := (congrArg NativeMergeHierarchy.Tree.leaves ((layout).child_tree first)) ▸ atI
  have rHeld : x∈lastChild.val.tree.leaves := (congrArg NativeMergeHierarchy.Tree.leaves ((layout).child_tree last)) ▸ atJ
  let h := NativeCatalogBoundaries.cut rows firstChild
  have lFound := (NativeGroupProjection.reference_at (Q:=Unit) rows [] h x firstChild).mpr ⟨rfl,lHeld⟩
  have rFound := (NativeGroupProjection.reference_at (Q:=Unit) rows [] h x lastChild).mpr ⟨sameLevel.symm,rHeld⟩
  have equal := Option.some.inj (lFound.symm.trans rFound)
  have li := (NativeRosterFinish.lookup_at rows idx parent firstChild first).mpr rfl
  have ri := (NativeRosterFinish.lookup_at rows idx parent firstChild last).mpr equal
  have positions := Option.some.inj (li.symm.trans ri)
  exact Fin.ext (((plan).ordinal i).symm.trans ((congrArg (plan).rank.get positions).trans ((plan).ordinal j)))

private theorem catalogued (a : Member rows) :
    (groups q limit).toArray[(address rows a).val]?=some (some a) := by
  have found : (groups q limit).get (address rows a)=some a := by
    apply NativeMergePointers.scatter_read
    · exact List.mem_map_of_mem (f:=fun m : Member rows => (address rows m,m)) (List.mem_attach ..)
    · intro z hit
      obtain ⟨v,_,eq⟩ := List.mem_map.mp hit
      have same := NativeGroupProjection.address_injective rows (congrArg Prod.fst eq)
      exact (congrArg Prod.snd eq).symm.trans same
  exact (Array.getElem?_eq_getElem (by simp)).trans (congrArg some found)

theorem group_at (x y : H) (hx : live x=true) (hy : live y=true) (positive : e.height≠0) :
    groupQuote out eps idx group x y hx hy=priceAt out eps idx group l r e fork x y hx hy := by
  unfold groupQuote
  split
  · rename_i h
    rw [fork] at h
    contradiction
  · rename_i L z R h
    cases fork.symm.trans h
    rw [ite_eq_right positive]

theorem forward_quote (x y : H) (hx : live x=true) (hy : live y=true)
    (i j : Fin (arity-1+1)) (order : i<j) (atI : src x∈region i) (atJ : src y∈region j) (pos : e.height≠0) :
    ∃quote,groupQuote out eps idx group x y hx hy=some quote ∧ quote.amount=(NativeGraftMixedBoundaries.fare plan i j).toNNReal := by
  rw [group_at out eps idx group l r e fork x y hx hy pos]
  unfold priceAt
  rw [foundChild region (src x) i atI (fun k hk => child_unique idx group l r e fork _ k i hk atI),
    foundChild region (src y) j atJ (fun k hk => child_unique idx group l r e fork _ k j hk atJ)]
  dsimp only [Bind.bind,Option.bind]
  rw [dite_eq_left order]
  exact ⟨_,rfl,rfl⟩

local notation "index" => NativeRosterDirectory.build rows
local notation "lookupArity" => ((index).data.get (address rows group)).size
local notation "lookupPlan" => NativeShadowFinish.build q limit index group l r e fork
local notation "lookupLayout" => NativeRosterFinish.directory rows index group l r e fork
local notation "lookupRegion" => fun i => ((lookupLayout).children ((lookupPlan).order.get i).1).tree.leaves

theorem forward_read (x y : H) (hx : live x=true) (hy : live y=true)
    (i j : Fin (lookupArity-1+1)) (order : i<j) (atI : src x∈lookupRegion i) (atJ : src y∈lookupRegion j)
    (pos : e.height≠0) (located : NativeForestLCA.query (parents q limit) (src x) (src y)=some (address rows group).val) :
    ∃quote,readQuote out eps x y=some quote ∧ quote.amount=(NativeGraftMixedBoundaries.fare lookupPlan i j).toNNReal := by
  obtain ⟨fare,quoted,amount⟩ := forward_quote out eps index group l r e fork x y hx hy i j order atI atJ pos
  refine ⟨fare,?_,amount⟩
  simp only [readQuote,selectQuote,dite_eq_left hx,dite_eq_left hy,located]
  change ((groups q limit).toArray[(address rows group).val]?.join.bind (fun c => groupQuote out eps index c x y hx hy))=some fare
  rw [catalogued]
  exact quoted

structure Receipt (q : mask.Quotient) (limit : Nat) (idx : NativeRosterDirectory.Compiled (NativeShadowMerge.records q limit)) where
  parent : Member (NativeShadowMerge.records q limit)
  left : NativeRecordLegs.Outer q
  right : NativeRecordLegs.Outer q
  gate : NativeGraftCombinedForest.Edge q
  fork : parent.val.tree=.join left gate right
  positive : gate.height≠0
  lo : Fin ((idx.data.get (address (NativeShadowMerge.records q limit) parent)).size-1+1)
  hi : Fin ((idx.data.get (address (NativeShadowMerge.records q limit) parent)).size-1+1)
  increasing : lo<hi

def Receipt.fee (v : Receipt q limit idx) := (NativeGraftMixedBoundaries.fare
  (NativeShadowFinish.build q limit idx v.parent v.left v.right v.gate v.fork) v.lo v.hi).toNNReal

def Receipt.support (v : Receipt q limit idx) (a b : Fin (NativeGraftSourceProgram.oldCount q)) : Prop :=
  let f := NativeShadowFinish.build q limit idx v.parent v.left v.right v.gate v.fork
  let d := NativeRosterFinish.directory rows idx v.parent v.left v.right v.gate v.fork
  let names := fun i => (d.children (f.order.get i).1).tree.leaves
  (a∈names v.lo ∧ b∈names v.hi) ∨ (b∈names v.lo ∧ a∈names v.hi)

private theorem at_price (x y : H) (hx : live x=true) (hy : live y=true) (pos : e.height≠0)
    (road : Quote G pts x y) (found : priceAt out eps idx group l r e fork x y hx hy=some road) :
    ∃v : Receipt q limit idx,v.fee idx=road.amount ∧ v.support idx (src x) (src y) := by
  unfold priceAt at found
  cases first : child region (src x) with
  | none => rw [first] at found;contradiction
  | some i =>
    cases last : child region (src y) with
    | none => rw [first,last] at found;contradiction
    | some j =>
      rw [first,last] at found
      dsimp only [Bind.bind,Option.bind] at found
      split at found
      · rename_i inc
        obtain rfl := Option.some.inj found
        exact ⟨⟨group,l,r,e,fork,pos,i.val,j.val,inc⟩,rfl,.inl ⟨i.property,j.property⟩⟩
      · split at found
        · rename_i dec
          obtain rfl := Option.some.inj found
          exact ⟨⟨group,l,r,e,fork,pos,j.val,i.val,dec⟩,rfl,.inr ⟨j.property,i.property⟩⟩
        · contradiction

private theorem at_group (x y : H) (hx : live x=true) (hy : live y=true)
    (road : Quote G pts x y) (found : groupQuote out eps idx group x y hx hy=some road) :
    ∃v : Receipt q limit idx,v.fee idx=road.amount ∧ v.support idx (src x) (src y) := by
  cases h : group.val.tree with
  | leaf u =>
    unfold groupQuote at found
    split at found
    · contradiction
    · rename_i hh
      rw [h] at hh
      contradiction
  | join ll z rr =>
    by_cases zero : z.height=0
    · unfold groupQuote at found
      split at found
      · contradiction
      · rename_i read
        cases h.symm.trans read
        rw [ite_eq_left zero] at found
        contradiction
    · rw [group_at out eps idx group ll rr z h x y hx hy zero] at found
      exact at_price out eps idx group ll rr z h x y hx hy zero road found

theorem receipt (x y : H) (road : Quote G pts x y) (found : readQuote out eps x y=some road) :
    ∃v : Receipt q limit index,v.fee index=road.amount ∧ v.support index (src x) (src y) := by
  unfold readQuote selectQuote at found
  split at found
  · rename_i hx
    split at found
    · rename_i hy
      obtain ⟨id,_,atId⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨a,_,atA⟩ := Option.bind_eq_some_iff.mp atId
      exact at_group out eps index a x y hx hy road atA
    · contradiction
  · contradiction

variable (δ η : ℝ)
local notation "F" => NativeMemoryJobs.family q P D δ η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)

def inventory : List (Offer G pts) :=
  let quote := reader out eps
  let names := NativeRetimeItineraryIndex.roots F T
  names.toList.flatMap (fun row => (pairwise (row.filterMap id)).filterMap quote)

theorem volume : (inventory out eps δ η).length≤((NativeRetimeItineraryIndex.roots F T).toList.map List.length).sum := by
  let choose := reader out eps
  have coarse (xs : List (List (Option H))) :
      (xs.flatMap (fun row => (pairwise (row.filterMap id)).filterMap choose)).length≤(xs.map List.length).sum := by
    induction xs with
    | nil => rfl
    | cons row xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      refine Nat.add_le_add (List.length_filterMap_le .. |>.trans ?_) ih
      unfold pairwise
      rw [List.length_zip]
      exact (Nat.min_le_left ..).trans (List.length_filterMap_le ..)
  exact coarse _

variable (slot : Fin (NativeMemoryJobs.capacity q (out.forest eps)))
  (j : NativeCopiedForest.Job q.addresses.size (2*NativeMemoryJobs.capacity q (out.forest eps)) (out.forest eps).count)
  (listed : j∈(NativeMemoryRegistration.raw q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) δ η slot).jobs)

def compile := NativeRetimeMixedService.compile q P D δ η slot (inventory out eps δ η) j listed

theorem normalized :
    let code := compile out eps δ η slot j listed
    NativeCappedGridResidency.Normal code.depth code.program none :=
  NativeRetimeMixedService.normalized q P D δ η slot (inventory out eps δ η) j listed

end UndirectedSSSP.NativePhysicalOuterOffers
