import NativeMountedExteriorPayments

/-! Evaluate exterior charges on the actual binary DFS tree. All suffix
joins at one raw header collectively pay each crossing once, including
when the child between two occupied ports is empty. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeMountedBinaryCharges
open NativeMergeHierarchy (Tree Link)
open NativeLevelGroups (weld bundle)
open NativeMountedExteriorCoverage (select)
open NativeMountedExteriorPayments (ends)
open NativeMountedExteriorInstall (crossings)
open NativeAdjacentBoundaries (boundary)
variable {n : Nat} {V : Type*} (key : V→Fin n) (fee : Nat→V×V→ℝ)

def charge (h : Nat) (pairs : List (V×V)) := (pairs.map (fee h)).sum

def source : Tree n Unit Nat→List V→ℝ
  | .leaf _,_ => 0
  | .join l e r,word =>
    if e.height=0 then 0 else
    let L := select key word l.leaves
    let R := select key word r.leaves
    source l L+charge fee e.height (boundary L R)+source r R

def Supports (t : Tree n Unit Nat) (w : List V) := ∀v∈w,key v∈t.leaves

theorem separated (l r : Tree n Unit Nat) (e : Link n Unit Nat) (hp : e.height≠0)
    (L R : List V) (good : (l.leaves++r.leaves).Nodup) (hl : Supports key l L) (hr : Supports key r R) :
    source key fee (.join l e r) (L++R)=source key fee l L+charge fee e.height (boundary L R)+source key fee r R := by
  have ok : List.Forall₂ (fun (a : Tree n Unit Nat) w => ∀x∈w,key x∈a.leaves) [l,r] [L,R] :=
    .cons hl (.cons hr .nil)
  have same := NativeMountedExteriorCoverage.parts Tree.leaves key ok (by simpa using good)
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.map_cons,List.map_nil,List.cons.injEq,
    and_true] at same
  rw [source,ite_eq_right hp,←same.1,←same.2]

private theorem allParts {ts : List (Tree n Unit Nat)} {ws : List (List V)}
    (ok : List.Forall₂ (Supports key) ts ws) : ∀v∈ws.flatten,key v∈ts.flatMap Tree.leaves := by
  induction ok with
  | nil => simp
  | cons a _ ih =>
    intro v hit
    rcases List.mem_append.mp hit with l|r
    · exact List.mem_append_left _ (a _ l)
    · exact List.mem_append_right _ (ih v r)

theorem welded (h : Nat) (hp : h≠0) (t : Tree n Unit Nat) (ts : List (Tree n Unit Nat))
    (w : List V) (ws : List (List V)) (ok : List.Forall₂ (Supports key) (t::ts) (w::ws))
    (unique : ((t::ts).flatMap Tree.leaves).Nodup) :
    source key fee (weld h t ts) (w::ws).flatten=
      (((t::ts).zipWith (source key fee) (w::ws)).sum)+charge fee h (crossings ((w::ws).filterMap ends)) := by
  induction ts generalizing t w ws with
  | nil =>
    cases ok with
    | cons _ tail =>
      cases tail
      cases w with
      | nil => simp [charge,weld,crossings,ends]
      | cons v w =>
        have last := List.getLast?_eq_some_getLast (l:=v::w) (by simp)
        simp [charge,weld,crossings,ends,last]
  | cons u ts ih =>
    cases ok with
    | cons left right =>
      obtain ⟨z,zs,_,_,rfl⟩ := List.forall₂_cons_left_iff.mp right
      have union : (weld h u ts).leaves=(u::ts).flatMap Tree.leaves := NativeLevelGroups.weld_leaves ..
      have lower : Supports key (weld h u ts) (z::zs).flatten := by
        intro v atV
        rw [union]
        exact allParts key right v atV
      have apart : (t.leaves++(weld h u ts).leaves).Nodup := by rw [union];exact unique
      have bound := separated key fee t (weld h u ts) ⟨NativeLevelGroups.first t,NativeLevelGroups.first (weld h u ts),(),h⟩ hp w (z::zs).flatten apart left lower
      change source key fee (NativeLevelGroups.join h t (weld h u ts)) (w++(z::zs).flatten)=_
      rw [NativeLevelGroups.join,bound,ih u z zs right (List.nodup_append.mp unique).2.1,NativeMountedExteriorPayments.bridges w (z::zs)]
      simp only [List.zipWith_cons_cons,List.sum_cons,charge,List.map_append,List.sum_append]
      ring

theorem grouped {A : Type*} (tree : A→Tree n Unit Nat) (word : A→List V) (members : List A)
    (h : Nat) (hp : h≠0) (fallback : Tree n Unit Nat) (nonempty : members≠[])
    (supported : ∀a∈members,Supports key (tree a) (word a))
    (unique : (members.flatMap (fun a => (tree a).leaves)).Nodup) :
    source key fee (bundle h fallback (members.map tree)) (members.map word).flatten=
      (members.map (fun a => source key fee (tree a) (word a))).sum+
        charge fee h (crossings ((members.map word).filterMap ends)) := by
  have zip (as : List A) : (as.map tree).zipWith (source key fee) (as.map word)=
      as.map (fun a => source key fee (tree a) (word a)) := by
    induction as with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]
  have both : List.Forall₂ (Supports key) (members.map tree) (members.map word) := by
    apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr supported
  rw [←zip]
  cases members with
  | nil => contradiction
  | cons a as =>
    apply welded key fee h hp _ _ _ _ both
    simpa only [List.flatMap_cons,List.flatMap_map,Function.comp_def] using unique

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Forest)
open NativeShadowGroups (embed)
open NativeGroupKeys (Member)
open NativeWideDefining (Vertex)
open NativeMountedExteriorCoverage (word)
open NativeMountedExteriorPayments (ports money spending)
variable {N M : Nat} {es : InputEdges N M ℝ≥0} {s : Fin N} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : NativeAtomBank.Bank q limit p idx ε}
local notation "rows" => NativeShadowMerge.records q limit
local notation "view" => NativeRosterDirectory.build (NativeShadowMerge.records q limit)
local notation "prior" => NativeShadowChildren.build q limit (view)
local notation "ix" => NativeShadowChildren.index q limit (view) (prior)
local notation "rebuilt" => NativeIndexedGroups.rebuild (ix)
local notation "wd" => NativeBufferedWidths.width idx ε
variable (f : Forest bank) (eps : 0<ε)

def ratio (h : Nat) (xy : Vertex q×Vertex q) := money f eps xy/(wd h/2)
def bill (a : Member rows) := source (embed q) (ratio f eps) (rebuilt a) (ports f a)
def Valid (a : Member rows) := NativeMountedPortBlocks.Blocks
  (fun z : NativeExteriorPortExtrema.Entry (Vertex q) => embed q z.2) (rebuilt a) (word f a)

theorem atFork (a : Member rows) {l r : NativeRecordLegs.Outer q} {e} (raw : a.val.tree=l.join e r)
    (hp : e.height≠0) (valid : Valid f a) :
    bill f eps a=(((ix).children a e.height).map (bill f eps)).sum+spending f eps a := by
  let kids := (ix).children a e.height
  have two := NativeIndexedGroups.two (ix) a l r e raw
  have nonempty : kids≠[] := by intro eq;change 2≤kids.length at two;rw [eq] at two;contradiction
  obtain ⟨_,layout⟩ := NativeMountedExteriorCoverage.children f a raw hp valid
  have words : ports f a=(kids.map (ports f)).flatten := by
    rw [ports,layout,List.map_flatten]
    simp only [List.map_map,Function.comp_def]
    rfl
  have ok (b : Member rows) (_ : b∈kids) : Supports (embed q) (rebuilt b) (ports f b) := by
    intro x kept
    obtain ⟨z,atZ,rfl⟩ := List.mem_map.mp kept
    exact (NativeIndexedGroups.leaves (ix) b).mem_iff.mpr (of_decide_eq_true (List.mem_filter.mp atZ).2)
  have trees := NativeIndexedGroups.join (ix) a l r e raw
  rw [List.attach_map_val] at trees
  have unique : (kids.flatMap (fun b => (rebuilt b).leaves)).Nodup := by
    have same := (NativeIndexedGroups.leaves (ix) a).nodup_iff.mpr (NativeCatalogTours.localData q limit a).unique
    rw [trees,NativeLevelGroups.bundle_leaves _ _ _ (by simpa [kids] using nonempty),List.flatMap_map] at same
    exact same
  have all := grouped (embed q) (ratio f eps) (rebuilt) (ports f) kids e.height hp (.leaf e.tail) nonempty ok unique
  have matrix : (kids.map (ports f)).filterMap ends=(kids.map (word f)).filterMap NativeMountedExteriorInstall.extremes := by
    simp only [List.filterMap_map]
    apply List.filterMap_congr
    intro b _
    simp only [Function.comp_def,ports,ends,NativeMountedExteriorInstall.extremes,List.head?_map,List.getLast?_map]
    cases (word f b).head? <;> cases (word f b).getLast? <;> rfl
  have sumRatio (xs : List (Vertex q×Vertex q)) :
      charge (ratio f eps) e.height xs=(xs.map (money f eps)).sum/(wd e.height/2) := by
    induction xs with
    | nil => simp [charge]
    | cons x xs ih => simpa only [charge,List.map_cons,List.sum_cons,add_div,ratio] using congrArg (ratio f eps e.height x + ·) ih
  rw [matrix,←NativeMountedExteriorCoverage.receipts f a raw hp,sumRatio] at all
  change source (embed q) (ratio f eps) (rebuilt a) (ports f a)=_
  rw [trees,words]
  rw [spending,raw]
  exact all

private theorem distinct {A B X : Type*} (xs : List A) (scope : A→List X) (pick : B→X)
    (issued : A→List B) (one : ∀a∈xs,(issued a).Nodup)
    (inside : ∀a∈xs,∀b∈issued a,pick b∈scope a) (sep : (xs.flatMap scope).Nodup) :
    (xs.flatMap issued).Nodup := by
  refine List.nodup_flatMap.mpr ⟨one,(List.nodup_flatMap.mp sep).2.imp_of_mem ?_⟩
  intro a b ha hb avoid
  apply List.disjoint_left.mpr
  intro x left right
  exact List.disjoint_left.mp avoid (inside a ha x left) (inside b hb x right)

private theorem regroup {A B : Type*} (xs : List A) (issued : A→List B) (price : B→ℝ) :
    ((xs.flatMap issued).map price).sum=(xs.map (fun a => ((issued a).map price).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

private structure Paid (a : Member rows) (xs : List (Member rows)) : Prop where
  unique : xs.Nodup
  sizes : ∀b∈xs,NativeLevelGroups.size b.val.tree≤NativeLevelGroups.size a.val.tree
  contained : ∀b∈xs,b.val.tree.leaves⊆a.val.tree.leaves
  price : bill f eps a=(xs.map (spending f eps)).sum

private theorem accounted (a : Member rows) (valid : Valid f a) : ∃xs,Paid f eps a xs := by
  classical
  cases raw : a.val.tree with
  | leaf x =>
    exact ⟨[],⟨by simp,by simp,by simp,by simp [bill,NativeIndexedGroups.leaf (ix) a x raw,source]⟩⟩
  | join l e r =>
    let kids := (ix).children a e.height
    by_cases zero : e.height=0
    · have two := NativeIndexedGroups.two (ix) a l r e raw
      have tree := NativeIndexedGroups.join (ix) a l r e raw
      rw [List.attach_map_val] at tree
      change rebuilt a=bundle e.height _ (kids.map (rebuilt)) at tree
      change 2≤kids.length at two
      have nil : bill f eps a=0 := by
        unfold bill
        rw [tree]
        match h : kids with
        | [] | [_] => simp at two
        | b::c::cs => simp only [List.map_cons,bundle,weld,NativeLevelGroups.join,source,zero,ite_true]
      exact ⟨[],⟨by simp,by simp,by simp,by simpa using nil⟩⟩
    · obtain ⟨children,_⟩ := NativeMountedExteriorCoverage.children f a raw zero valid
      have each (b : Member rows) (h : b∈kids) : ∃xs,Paid f eps b xs := by
        have lt := (ix).smaller a l r e raw b h
        exact accounted b (children b h)
      let list (b : Member rows) := if h : b∈kids then (each b h).choose else []
      have law (b : Member rows) (h : b∈kids) : Paid f eps b (list b) := by
        simpa only [list,dite_eq_left h] using (each b h).choose_spec
      have partition := ((ix).proper a l e r raw).flatMap_right Tree.leaves
      rw [List.flatMap_map,NativeLevelGroups.children_leaves] at partition
      have native : (kids.flatMap (fun b => b.val.tree.leaves)).Perm a.val.tree.leaves := by rw [raw];exact partition
      have unique : (kids.flatMap list).Nodup :=
        distinct kids (fun b => b.val.tree.leaves) (fun b : Member rows => (NativeCertificateOrder.start b.val.tree).val)
          list (fun b h => (law b h).unique) (fun b hb c hc => (law b hb).contained c hc (NativeCertificateOrder.start c.val.tree).property)
          (native.nodup_iff.mpr (NativeCatalogTours.localData q limit a).unique)
      have shrink (b : Member rows) (hb : b∈kids.flatMap list) : NativeLevelGroups.size b.val.tree<NativeLevelGroups.size a.val.tree := by
        obtain ⟨kid,hk,seen⟩ := List.mem_flatMap.mp hb
        exact ((law kid hk).sizes b seen).trans_lt ((ix).smaller a l r e raw kid hk)
      refine ⟨a::kids.flatMap list,⟨List.nodup_cons.mpr ⟨fun ha => (lt_irrefl _) (shrink a ha),unique⟩,?_,?_,?_⟩⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · rfl
        · exact (shrink _ hb).le
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact fun _ h => h
        · obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp hb
          exact fun _ h => native.mem_iff.mp (List.mem_flatMap.mpr ⟨k,hk,(law k hk).contained b mem h⟩)
      · rw [atFork f eps a raw zero valid,List.map_cons,List.sum_cons,regroup]
        rw [add_comm]
        apply congrArg (spending f eps a + ·)
        exact congrArg List.sum (List.map_congr_left (fun b h => (law b h).price))
termination_by NativeLevelGroups.size a.val.tree
decreasing_by assumption

local notation "crown" => NativeShadowRootOrder.roots q limit
local notation "all_" => (NativeCatalogBoundaries.catalog (NativeShadowMerge.records q limit)).entries.attach

theorem forest : (ε:ℝ)*((crown).map (bill f eps)).sum≤4352*(NativeMemoryGraft.sourceCount q:ℝ) := by
  classical
  have legal := List.forall₂_same.mp (List.forall₂_map_right_iff.mp (NativeMountedExteriorCoverage.roots f).1)
  have each (b : Member rows) (h : b∈crown) := accounted f eps b (legal b h)
  let list (b : Member rows) := if h : b∈crown then (each b h).choose else []
  have law (b : Member rows) (h : b∈crown) : Paid f eps b (list b) := by simpa [list,h] using (each b h).choose_spec
  have originals := (NativeBufferedCuts.native_roots q limit (view))
  have unique : ((crown).flatMap (fun b => b.val.tree.leaves)).Nodup := by
    have shape := originals.flatMap_right Tree.leaves
    rw [List.flatMap_map] at shape
    exact shape.nodup_iff.mpr ((NativeForestVolume.all_names _ (NativeIntegerRouting.good rows)).nodup_iff.mpr (List.nodup_finRange _))
  have once := distinct (crown) (fun b : Member rows => b.val.tree.leaves) (fun b : Member rows => (NativeCertificateOrder.start b.val.tree).val)
    list (fun b h => (law b h).unique) (fun b hb c hc => (law b hb).contained c hc (NativeCertificateOrder.start c.val.tree).property) unique
  have rowsUnique : (all_).Nodup := List.nodup_attach.mpr (List.Nodup.of_map NativeGroupRosters.Entry.node
    (NativeCatalogBoundaries.catalog rows).unique)
  have nonneg (a : Member rows) : 0≤spending f eps a := by
    unfold spending
    split
    · rfl
    · apply div_nonneg _ (by unfold NativeBufferedWidths.width;positivity)
      exact List.sum_nonneg (by intro x hx;obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx;exact NNReal.coe_nonneg _)
  have le : (((crown).flatMap list).map (spending f eps)).sum≤((all_).map (spending f eps)).sum := by
    rw [←List.sum_toFinset _ once,←List.sum_toFinset _ rowsUnique]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b _;exact List.mem_toFinset.mpr (List.mem_attach _ b)
    · intro b _ _;exact nonneg b
  rw [regroup] at le
  have same := List.map_congr_left (l:=crown) (fun b h => (law b h).price)
  rw [←same] at le
  exact (mul_le_mul_of_nonneg_left le ε.coe_nonneg).trans (NativeMountedExteriorPayments.actual f eps)

open NativeGraftedClocks (Root)
open NativeMountedPortBlocks (number)

def heads (r : Root bank) := (NativeMountedTapeCoordinates.tags r).filterMap id

private theorem projected {X : Type*} (xs : List (Option X)) (lo : Nat) :
    (number lo xs).map Prod.snd=xs.filterMap id := by
  induction xs generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [number,List.zipIdx_cons,List.map_filterMap] at ih ⊢
    · exact ih _
    · exact ih _

def outer (r : Root bank) := source (embed q) (ratio f eps) r.raw (heads r)

theorem actual : (ε:ℝ)*(f.roots.toList.map (outer f eps)).sum≤4352*(NativeMemoryGraft.sourceCount q:ℝ) := by
  let rs := f.roots.toList
  let tags := NativeMountedTapeCoordinates.tags (bank:=bank)
  let rootPorts := rs.flatMap heads
  let names := NativeMountedExteriorInstall.names f
  let code := fun t => source (embed q) (ratio f eps) t (select (embed q) rootPorts t.leaves)
  have real : names.map Prod.snd=rootPorts := by
    change (number 0 (rs.flatMap tags)).map Prod.snd=_
    rw [projected,List.filterMap_flatMap]
    rfl
  have kept (r : Root bank) : ∀x∈heads r,embed q x∈r.raw.leaves := by
    intro x hx
    change x∈(tags r).filterMap id at hx
    rw [←projected (tags r) 0] at hx
    obtain ⟨entry,listed,rfl⟩ := List.mem_map.mp hx
    exact NativeMountedPortBlocks.inside _ _ _ (NativeMountedPortBlocks.actual r 0) entry listed
  have seen : List.Forall₂ (fun (r : Root bank) w => ∀x∈w,embed q x∈r.raw.leaves) rs (rs.map heads) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun r _ => kept r))
  have disjoint : (rs.flatMap (fun r => r.raw.leaves)).Nodup := by
    have partition := NativeBufferedForest.partition q limit
    rw [←f.sources,List.flatMap_map] at partition
    exact partition.nodup_iff.mpr (List.nodup_finRange _)
  have blocks := NativeMountedExteriorCoverage.parts (fun (r : Root bank) => r.raw.leaves) (embed q) seen disjoint
  have one (r : Root bank) (listed : r∈rs) : outer f eps r=code r.raw := by
    unfold outer
    rw [List.map_inj_left.mp blocks r listed]
    rfl
  have read (a : Member rows) : code (rebuilt a)=bill f eps a := by
    unfold bill
    apply congrArg (source (embed q) (ratio f eps) (rebuilt a))
    change select (embed q) rootPorts (rebuilt a).leaves=(word f a).map Prod.snd
    rw [←real,select,List.filter_map,NativeMountedExteriorCoverage.word,select]
    apply congrArg (List.map Prod.snd)
    apply List.filter_congr
    intro x _
    simp only [Function.comp_def,(NativeIndexedGroups.leaves (ix) a).mem_iff]
  have same : rs.map (outer f eps)=(crown).map (bill f eps) := by
    rw [List.map_congr_left one]
    change rs.map (code ∘ Root.raw)=_
    rw [←List.map_map,f.sources,NativeMountedExteriorCoverage.emitted,List.map_map]
    exact List.map_congr_left (fun a _ => read a)
  change (ε:ℝ)*(rs.map (outer f eps)).sum≤_
  rw [same]
  exact forest f eps

end UndirectedSSSP.NativeMountedBinaryCharges
