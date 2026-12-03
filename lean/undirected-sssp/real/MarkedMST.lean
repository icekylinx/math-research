import HandledPrimMST
import MSTCutReplacement

/-! The actual four-pass original-ID MST, rooted at an original source and
marked at original vertices, supplies the nearest-mark graph interface. -/
namespace UndirectedSSSP.MarkedMST
open TruncatedPrim MSTTreeBuilder
open scoped NNReal
abbrev W := TreeUpper.W
abbrev Original (n m : Nat) := Fin m→Kruskal.Edge (TruncatedPrim.Site n) W

def erase (es : Original n m) (mark : TruncatedPrim.Site n→Bool) : Named n m→MarkTree.Tree W
  | .vertex v => .vertex (mark v)
  | .join l d r => .join (erase es mark l) (es d.1).cost (erase es mark r)

abbrev Position (es : Original n m) (mark : TruncatedPrim.Site n→Bool) (t : Named n m) :=
  MarkTree.Site (erase es mark t)

def location (es : Original n m) (mark : TruncatedPrim.Site n→Bool) :
    (t : Named n m)→Position es mark t→TruncatedPrim.Site n
  | .vertex v,.vertex _ => v
  | .join l _ _,.left x => location es mark l x
  | .join _ _ r,.right x => location es mark r x

theorem at_root (es : Original n m) (mark : TruncatedPrim.Site n→Bool) (t : Named n m) :
    location es mark t (MarkTree.root _)=t.root := by
  induction t with
  | vertex _ => rfl
  | join _ _ _ il _ => exact il

theorem marking (es : Original n m) (mark : TruncatedPrim.Site n→Bool) (t : Named n m) (x : Position es mark t) :
    MarkTree.mark x ↔ mark (location es mark t x)=true := by
  induction t with
  | vertex v => cases x; rfl
  | join l e r il ir => cases x with
    | left a => exact il a
    | right b => exact ir b

private theorem located (es : Original n m) (mark : TruncatedPrim.Site n→Bool) (t : Named n m) (x : Position es mark t) :
    location es mark t x∈t.sites := by
  induction t with
  | vertex v => cases x; simp [location,Named.sites]
  | join l _ r il ir => cases x with
    | left a => exact Finset.mem_union_left _ (il a)
    | right a => exact Finset.mem_union_right _ (ir a)

private theorem location_injective (es : Original n m) (mark : TruncatedPrim.Site n→Bool)
    {ids : List (Fin m)} {t : Named n m} (good : Good (tagged es) ids t) :
    Function.Injective (location es mark t) := by
  induction good with
  | vertex v => intro x y _; cases x; cases y; rfl
  | @join l r _ _ d _ _ _ separate il ir =>
    intro x y same
    cases x with
    | left a => cases y with
      | left b => exact congrArg MarkTree.Site.left (il same)
      | right b => exact False.elim (Finset.disjoint_left.mp separate (located es mark l a) (same ▸ located es mark r b))
    | right a => cases y with
      | left b => exact False.elim (Finset.disjoint_left.mp separate (located es mark l b) (same ▸ located es mark r a))
      | right b => exact congrArg MarkTree.Site.right (ir same)

/-- Deterministic constructive inverse before dense address caching. -/
def find (es : Original n m) (mark : TruncatedPrim.Site n→Bool) (v : TruncatedPrim.Site n) :
    (t : Named n m)→Option (Position es mark t)
  | .vertex x => if x=v then some (.vertex (mark x)) else none
  | .join l _ r => match find es mark v l with
    | some x => some (.left x)
    | none => (find es mark v r).map MarkTree.Site.right

private theorem find_exists (es : Original n m) (mark : TruncatedPrim.Site n→Bool) (t : Named n m)
    (v : TruncatedPrim.Site n) : (find es mark v t).isSome=true ↔ v∈t.sites := by
  induction t with
  | vertex x => by_cases eq : x=v <;> simp [find,Named.sites,eq,Ne.symm]; rfl
  | join l d r il ir =>
    cases left : find es mark v l with
    | none =>
      have absent : v∉l.sites := by intro h; have yes := il.mpr h; simp [left] at yes
      rw [find,left,Named.sites,Finset.mem_union]
      simp only [absent,false_or]
      change ((find es mark v r).map (fun x => MarkTree.Site.right (l := erase es mark l)
        (w := (es d.1).cost) x)).isSome = true ↔ _
      rw [Option.isSome_map]
      exact ir
    | some x =>
      have present : v∈l.sites := il.mp (by simp [left])
      simp [find,left,Named.sites,present]
      rfl

private theorem find_location (es : Original n m) (mark : TruncatedPrim.Site n→Bool) (v : TruncatedPrim.Site n)
    (t : Named n m) (p : Position es mark t) (found : find es mark v t=some p) : location es mark t p=v := by
  induction t with
  | vertex x => by_cases eq : x=v
                · cases p; exact eq
                · simp [find,eq] at found
  | join l d r il ir =>
    cases first : find es mark v l with
    | some x =>
      rw [find, first] at found
      have eq := Option.some.inj found
      subst p; exact il x first
    | none =>
      cases last : find es mark v r with
      | none =>
        rw [find, first, last] at found
        change none = some p at found
        cases found
      | some x =>
        rw [find, first, last] at found
        change some (MarkTree.Site.right x) = some p at found
        have eq := Option.some.inj found
        subst p; exact ir x last

def permutation (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)}
    {s : TruncatedPrim.Site n} (r : Rooted (tagged es) ids s) : Position es mark r.tree ≃ TruncatedPrim.Site n := by
  have has (v : TruncatedPrim.Site n) : (find es mark v r.tree).isSome=true :=
    (find_exists es mark r.tree v).mpr (r.allSites ▸ Finset.mem_univ v)
  let inv := fun v => (find es mark v r.tree).get (has v)
  have right (v : TruncatedPrim.Site n) : location es mark r.tree (inv v)=v :=
    find_location es mark v _ _ (Option.some_get (has v)).symm
  exact ⟨location es mark r.tree,inv,fun x => location_injective es mark r.valid (right _),right⟩

private theorem id_chosen {es : Original n m} {ids : List (Fin m)} {t : Named n m}
    (good : Good (tagged es) ids t) : t.ids⊆ids := by
  induction good with
  | vertex => simp [Named.ids]
  | join _ _ d kept _ _ _ il ir =>
    intro i h
    rcases List.mem_cons.mp h with rfl | rest; exact kept
    exact (List.mem_append.mp rest).elim (fun h => il h) (fun h => ir h)

/-- Each literal weighted join is an original edge in the indicated physical
orientation, including its unchanged real numerical weight. -/
theorem physical_edge (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)}
    {t : Named n m} (good : Good (tagged es) ids t) {x y : Position es mark t} {w : W}
    (edge : TreeUpper.Edge x w y) : ∃d : Dart m,d.1∈t.ids ∧ tail (tagged es) d=location es mark t x ∧
      head (tagged es) d=location es mark t y ∧ (es d.1).cost=w := by
  induction good with
  | vertex v => cases edge
  | @join l r gl gr d used parent child separate il ir =>
    cases edge with
    | left e =>
      obtain ⟨q,inq,a,b,c⟩ := il e
      exact ⟨q,List.mem_cons_of_mem _ (List.mem_append_left _ inq),a,b,c⟩
    | right e =>
      obtain ⟨q,inq,a,b,c⟩ := ir e
      exact ⟨q,List.mem_cons_of_mem _ (List.mem_append_right _ inq),a,b,c⟩
    | forward => exact ⟨d,List.mem_cons_self,parent.trans (at_root es mark l).symm,child.trans (at_root es mark r).symm,rfl⟩
    | backward =>
      let rev : Dart m := (d.1,!d.2)
      have switch : tail (tagged es) rev=head (tagged es) d ∧ head (tagged es) rev=tail (tagged es) d := by
        cases dir : d.2 <;> simp [rev,tail,head,dir]
      exact ⟨rev,List.mem_cons_self,switch.1.trans (child.trans (at_root es mark r).symm),
        switch.2.trans (parent.trans (at_root es mark l).symm),rfl⟩

/-- Every named tree ID occurs at its physical endpoints as a literal tree
incidence. The statement accepts either orientation of that same multigraph ID. -/
theorem tree_incidence (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)}
    {t : Named n m} (good : Good (tagged es) ids t) (z : Dart m) (used : z.1∈t.ids) :
    ∃ x y : Position es mark t, location es mark t x=tail (tagged es) z ∧
      location es mark t y=head (tagged es) z ∧ TreeUpper.Edge x (es z.1).cost y := by
  induction good with
  | vertex v => simp [Named.ids] at used
  | @join l r _ _ d _ pe ce _ il ir =>
    rcases List.mem_cons.mp used with join | child
    · obtain ⟨i,idir⟩ := z; obtain ⟨j,jdir⟩ := d; change i=j at join; subst j
      cases idir <;> cases jdir
      · exact ⟨.left (MarkTree.root _),.right (MarkTree.root _),(at_root es mark l).trans pe.symm,
          (at_root es mark r).trans ce.symm,.forward _ _ _⟩
      · exact ⟨.right (MarkTree.root _),.left (MarkTree.root _),(at_root es mark r).trans ce.symm,
          (at_root es mark l).trans pe.symm,.backward _ _ _⟩
      · exact ⟨.right (MarkTree.root _),.left (MarkTree.root _),(at_root es mark r).trans ce.symm,
          (at_root es mark l).trans pe.symm,.backward _ _ _⟩
      · exact ⟨.left (MarkTree.root _),.right (MarkTree.root _),(at_root es mark l).trans pe.symm,
          (at_root es mark r).trans ce.symm,.forward _ _ _⟩
    · rcases List.mem_append.mp child with branch | branch
      · obtain ⟨x,y,a,b,e⟩ := il branch; exact ⟨.left x,.left y,a,b,.left e⟩
      · obtain ⟨x,y,a,b,e⟩ := ir branch; exact ⟨.right x,.right y,a,b,.right e⟩

def addresses (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)}
    {s : TruncatedPrim.Site n} (r : Rooted (tagged es) ids s) :
    TruncatedPrim.Site n ≃ NearGraph.V (erase es mark r.tree) :=
  (permutation es mark r).symm.trans (NearGraph.number _)

private theorem address_location (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)}
    {s : TruncatedPrim.Site n} (r : Rooted (tagged es) ids s) (x : Position es mark r.tree) :
    addresses es mark r (location es mark r.tree x) = NearGraph.number _ x := by
  change NearGraph.number _ ((permutation es mark r).symm ((permutation es mark r) x))=_
  rw [Equiv.symm_apply_apply]

/-- Every original input position is kept in the same order. Only vertex
addresses are transported to the nearest-mark module's tree numbering. -/
def reindex (es : Original n m) (f : TruncatedPrim.Site n→Fin k) : List (Kruskal.Edge (Fin k) W) :=
  (List.finRange m).map (fun i => ⟨f (es i).x,(es i).cost,f (es i).y⟩)

private theorem reindexed (es : Original n m) (f : TruncatedPrim.Site n→Fin k) (x y : Fin k) (w : W) :
    Kruskal.edges (reindex es f) x w y ↔ ∃d : Dart m,
    x=f (tail (tagged es) d) ∧ y=f (head (tagged es) d) ∧ w=(es d.1).cost := by
  constructor
  · rintro ⟨e,member,rfl,orientation⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(i,false),rfl,rfl,rfl⟩
    · exact ⟨(i,true),rfl,rfl,rfl⟩
  · rintro ⟨⟨i,side⟩,rfl,rfl,rfl⟩
    let physical : Kruskal.Edge (Fin k) W := ⟨f (es i).x,(es i).cost,f (es i).y⟩
    refine ⟨physical,List.mem_map.mpr ⟨i,by simp,rfl⟩,rfl,?_⟩
    cases side; exact Or.inl ⟨rfl,rfl⟩; exact Or.inr ⟨rfl,rfl⟩

private theorem all_ids_connected (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)}
    {s : TruncatedPrim.Site n} (r : Rooted (tagged es) ids s) (a b : TruncatedPrim.Site n) :
    MSTCutReplacement.Reach (tagged es) r.tree.ids.toFinset a b := by
  let E := permutation es mark r
  have lift {x y : Position es mark r.tree} {k : Nat} {c : W} (q : TreeUpper.Route TreeUpper.Edge x y k c) :
      MSTCutReplacement.Reach (tagged es) r.tree.ids.toFinset (location es mark _ x) (location es mark _ y) := by
    induction q with
    | nil => exact .nil _
    | cons edge _ ih =>
      obtain ⟨d,mem,src,dst,_⟩ := physical_edge es mark r.valid edge
      exact .cons ⟨d,List.mem_toFinset.mpr mem,src,dst⟩ ih
  obtain ⟨_,p⟩ := TreeUpper.distance_attained (E.symm a) (E.symm b)
  have result := lift p
  change MSTCutReplacement.Reach _ _ (E (E.symm a)) (E (E.symm b)) at result
  simpa using result

private theorem reverse_reach {g : Graph n m A} {L : Finset (Fin m)} {x y : TruncatedPrim.Site n}
    (path : MSTCutReplacement.Reach g L x y) : MSTCutReplacement.Reach g L y x := by
  apply Kruskal.reverse_path (r:=MSTCutReplacement.Arc g L) _ path
  rintro u v ⟨⟨i,side⟩,member,rfl,rfl⟩
  refine ⟨(i,!side),member,?_,?_⟩ <;> cases side <;> rfl

private theorem threshold_route (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)}
    {s : TruncatedPrim.Site n} (r : Rooted (tagged es) ids s) (f : Fin m) {x y : TruncatedPrim.Site n}
    (route : MSTCutReplacement.Reach (tagged es)
      (r.tree.ids.toFinset.filter (fun i => ((tagged es).edge i).cost≤((tagged es).edge f).cost)) x y) :
    Bottleneck.Path (Bottleneck.Below (NearGraph.treeEdge (erase es mark r.tree)) (es f).cost)
      (addresses es mark r x) (addresses es mark r y) := by
  induction route with
  | nil => exact .nil _
  | cons ed _ ih =>
    obtain ⟨d,valid,rfl,rfl⟩ := ed
    obtain ⟨used,price⟩ := Finset.mem_filter.mp valid
    obtain ⟨a,b,src,dst,edge⟩ := tree_incidence es mark r.valid d (List.mem_toFinset.mp used)
    have low : (es d.1).cost≤(es f).cost := Prod.Lex.monotone_fst _ _ price
    refine Bottleneck.Path.cons ?_ ih
    refine ⟨(es d.1).cost,?_,low⟩
    rw [←src,←dst,address_location,address_location]
    simpa [NearGraph.treeEdge] using edge

/-- Rooted-tree correctness on a selected input-ID certificate. `r` can be
generated by `rooted`; no monotone ordering of the selected edges is needed. -/
theorem interface (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)}
    {s : TruncatedPrim.Site n} (r : Rooted (tagged es) ids s)
    (cuts : ∀i∈ids,CutWitness (tagged es) i) :
    NearGraph.MSTInput (erase es mark r.tree) (reindex es (addresses es mark r)) := by
  let f := addresses es mark r
  let tree := erase es mark r.tree
  let L := r.tree.ids.toFinset
  constructor
  · intro x w y edge
    obtain ⟨d,_,src,dst,price⟩ := physical_edge es mark r.valid edge
    apply (reindexed es f x y w).mpr
    refine ⟨d,?_,?_,price.symm⟩
    · rw [src,address_location]; exact (Equiv.apply_symm_apply _ _).symm
    · rw [dst,address_location]; exact (Equiv.apply_symm_apply _ _).symm
  · intro x w y present
    obtain ⟨⟨i,dir⟩,rfl,rfl,rfl⟩ := (reindexed es f x y w).mp present
    have treeCut : ∀z∈L,CutWitness (tagged es) z := fun z hz => cuts z (id_chosen r.valid (List.mem_toFinset.mp hz))
    have result := MSTCutReplacement.replacement (tagged es) L i treeCut
      (all_ids_connected es mark r (es i).x (es i).y)
    cases dir
    · exact threshold_route es mark r i result
    · exact threshold_route es mark r i (reverse_reach result)

/-- A single preorder pass writes both directions of the representation
permutation. The array's current length supplies the next discrete address. -/
structure AddressTable (n : Nat) where
  byOriginal : Vector Nat n
  byTree : Array (TruncatedPrim.Site n)

def writeAddresses (t : Named n m) (a : AddressTable n) : AddressTable n :=
  match t with
  | .vertex v => ⟨a.byOriginal.set v.val a.byTree.size v.isLt,a.byTree.push v⟩
  | .join l _ r => writeAddresses r (writeAddresses l a)

private theorem address_count (es : Original n m) (mark : TruncatedPrim.Site n→Bool) (t : Named n m)
    (a : AddressTable n) : (writeAddresses t a).byTree.size=a.byTree.size+MarkTree.vertices (erase es mark t) := by
  induction t generalizing a with
  | vertex v => simp [writeAddresses,erase,MarkTree.vertices]
  | join l e r il ir => simp only [writeAddresses,ir,il,erase,MarkTree.vertices,Nat.add_assoc]

private theorem preserve_prior (es : Original n m) (mark : TruncatedPrim.Site n→Bool) (t : Named n m)
    (a : AddressTable n) (i : Nat) (before : i<a.byTree.size) :
    (writeAddresses t a).byTree[i]?=a.byTree[i]? := by
  induction t generalizing a with
  | vertex v => simp [writeAddresses,Array.getElem?_push,ne_of_lt before]
  | join l d r il ir =>
    simp only [writeAddresses]
    have old : i<(writeAddresses l a).byTree.size := by rw [address_count es mark]; omega
    rw [ir _ old,il a before]

private theorem preserve_outside (t : Named n m) (a : AddressTable n) (x : TruncatedPrim.Site n) (hx : x∉t.sites) :
    (writeAddresses t a).byOriginal[x.val]'x.isLt=a.byOriginal[x.val]'x.isLt := by
  induction t generalizing a with
  | vertex v =>
    have ne : v.val≠x.val := by intro e; exact hx (by simpa [Named.sites] using (Fin.ext e).symm)
    simp [writeAddresses,Vector.getElem_set,ne]
  | join l d r il ir =>
    have h := Finset.notMem_union.mp hx
    rw [writeAddresses,ir _ h.2,il _ h.1]

private theorem populated (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)} {t : Named n m}
    (good : Good (tagged es) ids t) (a : AddressTable n) (p : Position es mark t) :
    let v := location es mark t p
    let i := a.byTree.size+(NearGraph.number (erase es mark t) p).val
    (writeAddresses t a).byOriginal[v.val]'v.isLt=i ∧ (writeAddresses t a).byTree[i]?=some v := by
  induction good generalizing a with
  | vertex v =>
    cases p
    change (a.byOriginal.set v.val a.byTree.size v.isLt)[v.val]'v.isLt=a.byTree.size+0 ∧
      (a.byTree.push v)[a.byTree.size+0]?=some v
    simp [Vector.getElem_set,Array.getElem?_push]
  | @join l r gl gr d _ _ _ dis il ir =>
    let mid := writeAddresses l a
    have midSize : mid.byTree.size=a.byTree.size+MarkTree.vertices (erase es mark l) := address_count es mark _ _
    cases p with
    | left x =>
      let v := location es mark l x
      let i := a.byTree.size+(NearGraph.number _ x).val
      have leftV : v∈l.sites := located es mark l x
      have outside : v∉r.sites := Finset.disjoint_left.mp dis leftV
      have leftData := il a x
      change mid.byOriginal[v.val]'v.isLt=i ∧ mid.byTree[i]?=some v at leftData
      have old : i<mid.byTree.size := (Array.getElem?_eq_some_iff.mp leftData.2).1
      change (writeAddresses r mid).byOriginal[v.val]'v.isLt=i ∧ (writeAddresses r mid).byTree[i]?=some v
      rw [preserve_outside r mid v outside,preserve_prior es mark r mid i old]; exact leftData
    | right x =>
      have h := ir mid x
      let v := location es mark r x
      let i := (NearGraph.number _ x).val
      change (writeAddresses r mid).byOriginal[v.val]'v.isLt=mid.byTree.size+i ∧
        (writeAddresses r mid).byTree[mid.byTree.size+i]?=some v at h
      change (writeAddresses r mid).byOriginal[v.val]'v.isLt=a.byTree.size+(MarkTree.vertices (erase es mark l)+i) ∧
        (writeAddresses r mid).byTree[a.byTree.size+(MarkTree.vertices (erase es mark l)+i)]?=some v
      simpa only [midSize,Nat.add_assoc] using h

/-- Both functions of the final equivalence are indexed integer-array reads.
The logical `find` inverse only occurs in erased proofs of their agreement. -/
def cachedAddresses (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)}
    {s : TruncatedPrim.Site n} (r : Rooted (tagged es) ids s) :
    TruncatedPrim.Site n ≃ NearGraph.V (erase es mark r.tree) := by
  let zero : AddressTable n := ⟨Vector.replicate n 0,#[]⟩
  let data := writeAddresses r.tree zero
  let spec := addresses es mark r
  let positions := permutation es mark r
  have width : data.byTree.size=MarkTree.vertices (erase es mark r.tree) := by
    simpa [data,zero] using address_count es mark r.tree zero
  let back : Vector (TruncatedPrim.Site n) (MarkTree.vertices (erase es mark r.tree)) := ⟨data.byTree,width⟩
  have first (v : TruncatedPrim.Site n) : data.byOriginal[v.val]'v.isLt=(spec v).val := by
    let p := positions.symm v
    have localInfo := (populated es mark r.valid zero p).1
    have orig : location es mark r.tree p=v := positions.apply_symm_apply v
    simp only [orig,zero,Array.size_empty,Nat.zero_add] at localInfo
    exact localInfo
  have second (i : NearGraph.V (erase es mark r.tree)) : back[i.val]'i.isLt=spec.symm i := by
    let pos := (NearGraph.number _).symm i
    have localInfo := (populated es mark r.valid zero pos).2
    change data.byTree[0+((NearGraph.number _) pos).val]?=some (spec.symm i) at localInfo
    have same : NearGraph.number _ pos=i := Equiv.apply_symm_apply _ _
    rw [same,Nat.zero_add] at localInfo
    obtain ⟨_,eq⟩ := Array.getElem?_eq_some_iff.mp localInfo
    exact eq
  let forward (x : TruncatedPrim.Site n) : NearGraph.V (erase es mark r.tree) :=
    ⟨data.byOriginal[x.val]'x.isLt,by rw [first]; exact (spec x).isLt⟩
  have same (x : TruncatedPrim.Site n) : forward x=spec x := Fin.ext (first x)
  refine ⟨forward,(fun i => back[i.val]'i.isLt),?_,?_⟩
  · intro x
    exact (second (forward x)).trans ((congrArg spec.symm (same x)).trans (spec.symm_apply_apply x))
  · intro x
    exact (same _).trans ((congrArg spec (second x)).trans (spec.apply_symm_apply x))

private theorem cached_same (es : Original n m) (mark : TruncatedPrim.Site n→Bool) {ids : List (Fin m)}
    {s : TruncatedPrim.Site n} (r : Rooted (tagged es) ids s) : cachedAddresses es mark r=addresses es mark r := by
  apply Equiv.ext
  intro v
  let p := (permutation es mark r).symm v
  let zero : AddressTable n := ⟨Vector.replicate n 0,#[]⟩
  have localInfo := (populated es mark r.valid zero p).1
  have orig : location es mark r.tree p=v := (permutation es mark r).apply_symm_apply v
  simp only [orig,zero,Array.size_empty,Nat.zero_add] at localInfo
  exact Fin.ext localInfo

structure Output (es : Original n m) (mark : TruncatedPrim.Site n→Bool) (s : TruncatedPrim.Site n) where
  tree : MarkTree.Tree W
  address : TruncatedPrim.Site n ≃ NearGraph.V tree
  root : address s=NearGraph.number tree (MarkTree.root tree)
  marks : ∀x,NearGraph.marked tree (address x) ↔ mark x=true
  mst : NearGraph.MSTInput tree (reindex es address)

/-- The one shared original-ID spanning tree, assembled before either
nearest-mark run. -/
noncomputable def selectedTree (es : Original n m) (conn : Connected (tagged es)) (s : Fin n) :
    Rooted (tagged es) (HandledPrimMST.four (tagged es) conn).kept s :=
  HandledPrimMST.rooted (tagged es) conn s

theorem selectedCuts (es : Original n m) (conn : Connected (tagged es))
    (i : Fin m) (mem : i∈(HandledPrimMST.four (tagged es) conn).kept) : CutWitness (tagged es) i :=
  (HandledPrimMST.four (tagged es) conn).witnessed i mem

/-- Refill the mark bits on an already assembled physical tree. All cuts
refer to the same retained original edge IDs for every marking. -/
def withMarks (es : Original n m) (mark : Fin n→Bool) {ids : List (Fin m)} {s : Fin n}
    (r : Rooted (tagged es) ids s) (cuts : ∀i∈ids,CutWitness (tagged es) i) : Output es mark s := by
  refine ⟨erase es mark r.tree,cachedAddresses es mark r,?_,?_,?_⟩
  all_goals rw [cached_same]
  · have same := (at_root es mark r.tree).trans r.root
    exact (congrArg (addresses es mark r) same).symm.trans (address_location _ _ _ _)
  · intro x
    let e := permutation es mark r
    have pop : location es mark r.tree (e.symm x)=x := e.apply_symm_apply x
    have m := marking es mark r.tree (e.symm x)
    change MarkTree.mark ((NearGraph.number _).symm ((NearGraph.number _) (e.symm x))) ↔ _
    rw [Equiv.symm_apply_apply]
    rwa [pop] at m
  · exact interface es mark r cuts

/-- Computational construction from just an original connected multigraph,
source and mark bits. The output is ready for `NearGraph.original_minimax`.
Original parallel-edge positions, equal real weights, and loops are retained. -/
noncomputable def generate (es : Original n m) (conn : Connected (tagged es))
    (s : TruncatedPrim.Site n) (mark : TruncatedPrim.Site n→Bool) : Output es mark s :=
  withMarks es mark (selectedTree es conn s) (selectedCuts es conn)

end UndirectedSSSP.MarkedMST
