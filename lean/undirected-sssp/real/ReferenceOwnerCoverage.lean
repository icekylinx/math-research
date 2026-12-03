import ReferenceOwners

/-! The weighted branching pass leaves at most one live child arm at every
nonpivot. Turn this property into a statement on the actual oriented
reference-tree shape and bitmap used for corridor discovery. -/

noncomputable section

namespace UndirectedSSSP.ReferenceOwnerCoverage

open TreeMarks (Forest)
open PostorderMarks (labels flags)
open GlobalCost (branch sealHosts)

variable {A B : Type*}

/-- Count the roots of child subtrees containing a marked vertex. -/
def active : Forest (A × Bool) → Nat
  | .nil => 0
  | .node (_,b) c s => (if b || decide (0<active c) then 1 else 0)+active s

/-- At an unmarked node, at most one child subtree contains a mark. -/
def Narrow : Forest (A × Bool) → Prop
  | .nil => True
  | .node (_,b) c s => (b=false → active c≤1) ∧ Narrow c ∧ Narrow s

theorem branch_narrow (f : Forest (A × Bool)) :
    Narrow (branch f).1 ∧ active (branch f).1=(branch f).2 := by
  induction f with
  | nil => simp [branch,Narrow,active]
  | node a c s ic is =>
    rcases a with ⟨v,b⟩
    generalize ec : branch c=pc at ic ⊢
    generalize es : branch s=ps at is ⊢
    rcases pc with ⟨cs,cc⟩
    rcases ps with ⟨ss,sc⟩
    obtain ⟨nc,ac⟩ := ic
    obtain ⟨ns,as⟩ := is
    simp only [branch,ec,es]
    split <;> rename_i chosen
    · simp [Narrow,active,nc,ns,as]
    · have one : cc≤1 := by
        have falseBit := Bool.eq_false_of_not_eq_true chosen
        rw [Bool.or_eq_false_iff] at falseBit
        have lt : ¬2≤cc := by simpa using falseBit.2
        omega
      change active cs=cc at ac
      change active ss=sc at as
      refine ⟨⟨fun _ => ac.symm ▸ one,nc,ns⟩,?_⟩
      change (if false || decide (0<active cs) then 1 else 0)+active ss=cc+sc
      simp only [ac,as,Bool.false_or,decide_eq_true_eq]
      split <;> omega

/-- The root is the only place where the separately registered source bit
needs to be added to an already narrowed tree. -/
def forceRoot : Forest (A × Bool) → Forest (A × Bool)
  | .nil => .nil
  | .node (v,_) c s => .node (v,true) c s

theorem force_narrow {f : Forest (A × Bool)} (h : Narrow f) : Narrow (forceRoot f) := by
  cases f with
  | nil => exact h
  | node a c s =>
    rcases a with ⟨v,b⟩
    exact ⟨by simp,h.2.1,h.2.2⟩

/-- Change physical labels without changing branch activity. -/
def rename (name : A → B) : Forest (A × Bool) → Forest (B × Bool) :=
  Forest.map (fun x => (name x.1,x.2))

theorem active_rename (name : A → B) (f : Forest (A × Bool)) :
    active (rename name f)=active f := by
  induction f with
  | nil => rfl
  | node a c s ic is =>
    rcases a with ⟨v,b⟩
    simp only [rename,Forest.map,active] at ic is ⊢
    rw [ic,is]

theorem narrow_rename (name : A → B) (f : Forest (A × Bool)) :
    Narrow (rename name f) ↔ Narrow f := by
  induction f with
  | nil => rfl
  | node a c s ic is =>
    rcases a with ⟨v,b⟩
    change ((b=false → active (rename name c)≤1) ∧ Narrow (rename name c) ∧ Narrow (rename name s)) ↔ _
    change _ ↔ ((b=false → active c≤1) ∧ Narrow c ∧ Narrow s)
    rw [active_rename,ic,is]

theorem flag_pair (f : Forest (A × Bool)) (v : A) :
    v∈flags f ↔ (v,true)∈labels id f := by
  induction f with
  | nil => simp [flags,labels]
  | node a c s ic is =>
    rcases a with ⟨a,b⟩
    cases b <;> simp [flags,labels,ic,is]

private theorem labels_projection (key : A → B) (f : Forest A) :
    (labels id f).map key=labels key f := by
  induction f with
  | nil => rfl
  | node a c s ic is =>
    simp only [labels,List.map_cons,List.map_append,ic,is,id_eq]

private theorem map_id (f : Forest A) : f.map id=f := by
  induction f <;> simp_all [Forest.map]

theorem flag_of_label (f : Forest (A × Bool)) (distinct : (labels Prod.fst f).Nodup)
    {a : A} {b : Bool} (on : (a,b)∈labels id f) :
    b=true ↔ a∈flags f := by
  rw [flag_pair]
  constructor
  · intro same
    subst b
    exact on
  · intro marked
    have all : ((labels id f).map Prod.fst).Nodup := labels_projection Prod.fst f ▸ distinct
    have equal := List.inj_on_of_nodup_map all on marked (show (a,b).1=(a,true).1 from rfl)
    exact congrArg Prod.snd equal

private theorem map_comp (f : Forest A) (a : A → B) (b : B → C) :
    (f.map a).map b=f.map (b ∘ a) := by
  induction f <;> simp_all [Forest.map]

private theorem map_congr_labels (f : Forest A) (lhs rhs : A → B)
    (agree : ∀ v∈labels id f,lhs v=rhs v) :
    f.map lhs=f.map rhs := by
  induction f with
  | nil => rfl
  | node v c s ic is =>
    have atRoot : lhs v=rhs v := agree v List.mem_cons_self
    have child : c.map lhs=c.map rhs :=
      ic (fun v h => agree v (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h))))
    have sibling : s.map lhs=s.map rhs :=
      is (fun v h => agree v (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h))))
    simp only [Forest.map,atRoot,child,sibling]

private theorem fold_force (source : A) [DecidableEq A] (f : Forest (A × Bool))
    (roots : PostorderMarks.roots Prod.fst f=[source]) (distinct : (labels Prod.fst f).Nodup) :
    f.map (fun x => (x.1,decide (x.1=source)||x.2))=forceRoot f := by
  cases f with
  | nil => simp [PostorderMarks.roots] at roots
  | node a c s =>
    rcases a with ⟨v,b⟩
    simp only [PostorderMarks.roots,List.cons.injEq] at roots
    obtain ⟨same,_⟩ := roots
    subst v
    have nowhere : source∉labels Prod.fst c++labels Prod.fst s := (List.nodup_cons.mp distinct).1
    have branchFix (f : Forest (A × Bool)) (absent : source∉labels Prod.fst f) :
        f.map (fun x => (x.1,decide (x.1=source)||x.2))=f := by
      calc
        _ = f.map id := map_congr_labels f _ _ (fun v h => by
          have other : v.1≠source := by
            intro e
            apply absent
            rw [←e]
            rw [←labels_projection]
            exact List.mem_map.mpr ⟨v,h,rfl⟩
          simp [other])
        _ = f := map_id f
    simp only [Forest.map,forceRoot,decide_true,Bool.true_or]
    rw [branchFix c (fun h => nowhere (List.mem_append.mpr (.inl h))),
      branchFix s (fun h => nowhere (List.mem_append.mpr (.inr h)))]

theorem flag_tag_eq [DecidableEq A] (f : Forest (A × Bool)) (source : A)
    (distinct : (labels Prod.fst f).Nodup) :
    f.map (fun x => (x.1,decide (x.1=source ∨ x.1∈flags f)))=
      f.map (fun x => (x.1,decide (x.1=source)||x.2)) := by
  apply map_congr_labels
  intro x whereAt
  refine Prod.ext (by rfl) ?_
  apply Bool.eq_iff_iff.mpr
  have visible : x.2=true ↔ x.1∈flags f := flag_of_label f distinct (by cases x; exact whereAt)
  simp only [decide_eq_true_eq,Bool.or_eq_true,visible]

private theorem erase_seal (weight : A → Nat) (cap : Nat) (f : Forest A) :
    (sealHosts weight cap f).1.map Prod.fst=f := by
  induction f with
  | nil => rfl
  | node a c s ic is =>
    generalize ec : sealHosts weight cap c=pc at ic ⊢
    generalize es : sealHosts weight cap s=ps at is ⊢
    rcases pc with ⟨cs,cn⟩
    rcases ps with ⟨ss,sn⟩
    simp only [sealHosts,ec,es]
    split <;> simp only [Forest.map,ic,is]

private theorem erase_branch (f : Forest (A × Bool)) :
    (branch f).1.map Prod.fst=f.map Prod.fst := by
  induction f with
  | nil => rfl
  | node a c s ic is =>
    rcases a with ⟨a,b⟩
    generalize ec : branch c=pc at ic ⊢
    generalize es : branch s=ps at is ⊢
    rcases pc with ⟨cs,cn⟩
    rcases ps with ⟨ss,sn⟩
    simp only [branch,ec,es]
    split <;> simp only [Forest.map,ic,is]

private theorem named_root {n m : Nat} (t : MSTTreeBuilder.Named n m) (c s : Forest (Fin n)) :
    PostorderMarks.roots id (AutomaticMarkedMST.shape t c s)= t.root::PostorderMarks.roots id s := by
  induction t generalizing c s with
  | vertex => rfl
  | join l d r il ir => exact il _ _

section DisjointRoutes

open ReferenceCorridors (Request requests extend)

variable {V E K : Type*} [BEq K]

private def listCount (key : E → K) (target : K) (edges : List E) : Nat :=
  (edges.map key).count target

private def written (key : E → K) (target : K) (rows : List (Request V E)) : Nat :=
  listCount key target (rows.flatMap Request.route)

private def incomingCount (key : E → K) (target : K) (incoming : Option E) : Nat :=
  incoming.elim 0 (fun e => if key e == target then 1 else 0)

private def carried (key : E → K) (target : K) (arm : Option (V × List E)) : Nat :=
  arm.elim 0 (fun (_,route) => listCount key target route)

private def inventory (key : E → K) (target : K) : Forest (V × Option E) → Nat
  | .nil => 0
  | .node (_,inc) c s => incomingCount key target inc+inventory key target c+inventory key target s

private theorem carried_ext (key : E → K) (target : K) (arm : Option (V × List E)) (inc : Option E) :
    carried key target (extend arm inc)≤carried key target arm+incomingCount key target inc := by
  rcases arm with _ | ⟨v,route⟩ <;> cases inc <;>
    simp [carried,extend,incomingCount,listCount,List.count_cons]

private theorem written_emission (key : E → K) (target : K) (v : V)
    (arm : Option (V × List E)) (tail : List (Request V E)) :
    written key target (match arm with
      | some (upper,d::rest) => (⟨upper,v,d::rest⟩ : Request V E)::tail
      | _ => tail)=carried key target arm+written key target tail := by
  rcases arm with _ | ⟨upper,route⟩
  · simp [written,carried]
  · cases route with
    | nil => simp [written,carried,listCount]
    | cons d ds => simp only [written,carried,listCount,List.flatMap_cons,List.map_append,List.count_append,
        Option.elim_some]

private def tag (mark : V → Bool) (f : Forest (V × Option E)) := f.map (fun a => (a,mark a.1))

/-- An inherited dart is charged only to the first pivot of an active
child branch. Each dart owned by the scanned shape contributes one
unit to its own ledger. -/
private theorem spending (key : E → K) (target : K) (mark : V → Bool)
    (f : Forest (V × Option E)) (narrow : Narrow (tag mark f))
    (arm : Option (V × List E)) (tail : List (Request V E)) :
    written key target (requests mark f arm tail) ≤
      inventory key target f+active (tag mark f)*carried key target arm+written key target tail := by
  induction f generalizing arm tail with
  | nil => simp [requests,inventory,active,tag,Forest.map]
  | node a c s ic is =>
    rcases a with ⟨v,inc⟩
    change (mark v=false → active (tag mark c)≤1) ∧ Narrow (tag mark c) ∧ Narrow (tag mark s) at narrow
    rcases narrow with ⟨one,child,sibling⟩
    have later := is sibling arm tail
    have ext := carried_ext key target arm inc
    cases bit : mark v with
    | false =>
      have here := ic child (extend arm inc) (requests mark s arm tail)
      have childSmall := one bit
      simp only [requests,bit,Bool.false_eq_true,ite_false,inventory,tag,Forest.map,active,Bool.false_or]
      change _ ≤ incomingCount key target inc+inventory key target c+inventory key target s+
        ((if decide (0<active (tag mark c)) then 1 else 0)+active (tag mark s))*carried key target arm+
        written key target tail
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp childSmall with zero | one'
      · simp only [zero,Nat.zero_mul,Nat.add_zero] at here
        simp [zero]
        omega
      · simp only [one',Nat.one_mul] at here
        simp only [one',Nat.zero_lt_one,decide_true,ite_true,Nat.add_mul,Nat.one_mul]
        omega
    | true =>
      let pending := match extend arm inc with
        | some (upper,d::rest) => (⟨upper,v,d::rest⟩ : Request V E)::requests mark s arm tail
        | _ => requests mark s arm tail
      have here := ic child (some (v,[])) pending
      have pay := written_emission key target v (extend arm inc) (requests mark s arm tail)
      have reset : carried key target (some (v,[]))=0 := rfl
      rw [reset,Nat.mul_zero,Nat.add_zero] at here
      change written key target pending= _ at pay
      simp only [requests,bit,ite_true,inventory,tag,Forest.map,active,Bool.true_or,Nat.add_mul,Nat.one_mul]
      change written key target (requests mark c (some (v,[])) pending) ≤
        incomingCount key target inc+inventory key target c+inventory key target s+
        (carried key target arm+active (tag mark s)*carried key target arm)+written key target tail
      omega

private def darts : Forest (V × Option E) → List E
  | .nil => []
  | .node (_,e) c s => e.toList++darts c++darts s

private theorem inventory_count (key : E → K) (target : K) (f : Forest (V × Option E)) :
    inventory key target f=listCount key target (darts f) := by
  induction f with
  | nil => rfl
  | node a c s ic is =>
    rcases a with ⟨a,e⟩
    cases e <;>
      simp [inventory,incomingCount,darts,listCount,List.count_cons,List.count_append,ic,is,Nat.add_assoc]
    omega

theorem requests_disjoint_keys [LawfulBEq K] (key : E → K) (mark : V → Bool)
    (f : Forest (V × Option E)) (narrow : Narrow (tag mark f))
    (unique : ((darts f).map key).Nodup) :
    (((requests mark f none []).flatMap Request.route).map key).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro x
  have h := spending key x mark f narrow none []
  have total := List.nodup_iff_count_le_one.mp unique x
  simp only [inventory_count,listCount,carried,Option.elim_none,Nat.mul_zero,Nat.add_zero,written,
    List.flatMap_nil,List.map_nil,List.count_nil] at h
  exact h.trans total

private theorem requests_key_in_shape [LawfulBEq K] (key : E → K) (mark : V → Bool)
    (f : Forest (V × Option E)) (narrow : Narrow (tag mark f))
    {r : Request V E} (routed : r∈requests mark f none []) {d : E} (on : d∈r.route) :
    key d∈(darts f).map key := by
  have h := spending key (key d) mark f narrow none []
  simp only [inventory_count,listCount,carried,Option.elim_none,Nat.mul_zero,Nat.add_zero,written,
    List.flatMap_nil,List.map_nil,List.count_nil] at h
  have pos : 0<((requests mark f none []).flatMap Request.route |>.map key).count (key d) := by
    apply List.count_pos_iff.mpr
    exact List.mem_map.mpr ⟨d,List.mem_flatMap.mpr ⟨r,routed,on⟩,rfl⟩
  exact List.count_pos_iff.mp (pos.trans_le h)

omit [BEq K] in
private theorem route_key_unique (key : E → K) (rs : List (Request V E))
    (unique : ((rs.flatMap Request.route).map key).Nodup) {r q : Request V E} (hr : r∈rs) (hq : q∈rs)
    {d e : E} (rd : d∈r.route) (qe : e∈q.route) (same : key d=key e) :
    r=q := by
  induction rs with
  | nil => contradiction
  | cons r₀ rs ih =>
    rw [List.flatMap_cons,List.map_append] at unique
    have separate := (List.nodup_append.mp unique).2.2
    rcases List.mem_cons.mp hr with rfl | laterR <;> rcases List.mem_cons.mp hq with rfl | laterQ
    · rfl
    · have left : key d∈r.route.map key := List.mem_map.mpr ⟨d,rd,rfl⟩
      have right : key d∈(rs.flatMap Request.route).map key :=
        List.mem_map.mpr ⟨e,List.mem_flatMap.mpr ⟨q,laterQ,qe⟩,same.symm⟩
      exact (separate _ left _ right rfl).elim
    · have left : key e∈q.route.map key := List.mem_map.mpr ⟨e,qe,rfl⟩
      have right : key e∈(rs.flatMap Request.route).map key :=
        List.mem_map.mpr ⟨d,List.mem_flatMap.mpr ⟨r,laterR,rd⟩,same⟩
      exact (separate _ left _ right rfl).elim
    · exact ih (List.nodup_append.mp unique).2.1 laterR laterQ

end DisjointRoutes

open TruncatedPrim (Graph tail head Dart Walk)
open MSTTreeBuilder (Named Good)

private theorem named_dart_count (t : Named n m) (inc : Option (Dart m))
    (c s : Forest (Fin n × Option (Dart m))) (i : Fin m) :
    ((darts (ReferenceCorridors.shape t inc c s)).map Prod.fst).count i =
      t.ids.count i+(inc.toList.map Prod.fst).count i+
        ((darts c).map Prod.fst).count i+((darts s).map Prod.fst).count i := by
  induction t generalizing inc c s with
  | vertex =>
    simp [ReferenceCorridors.shape,darts,Named.ids,List.count_append,Nat.add_assoc]
  | join l d r il ir =>
    simp only [ReferenceCorridors.shape,il,ir,Named.ids,List.count_cons,List.count_append,Option.toList_some,
      List.map_cons,List.map_nil,darts,List.count_nil,Nat.add_zero]
    split <;> omega

private theorem ids_endpoints {W : Type*} {g : Graph n m W} {full : List (Fin m)} {t : Named n m}
    (good : Good g full t) {id : Fin m} (found : id∈t.ids) :
    (g.edge id).x∈t.sites ∧ (g.edge id).y∈t.sites := by
  induction good with
  | vertex => simp [Named.ids] at found
  | @join l r gl gr d retained left right separate il ir =>
    rcases List.mem_cons.mp found with eq | sub
    · subst id
      have first := left ▸ MSTTreeBuilder.root_mem l
      have last := right ▸ MSTTreeBuilder.root_mem r
      rcases d with ⟨id,face⟩
      cases face
      · exact ⟨Finset.mem_union_left _ first,Finset.mem_union_right _ last⟩
      · exact ⟨Finset.mem_union_right _ last,Finset.mem_union_left _ first⟩
    · rcases List.mem_append.mp sub with here | there
      · have ends := il here
        exact ⟨Finset.mem_union_left _ ends.1,Finset.mem_union_left _ ends.2⟩
      · have ends := ir there
        exact ⟨Finset.mem_union_right _ ends.1,Finset.mem_union_right _ ends.2⟩

private theorem named_ids_unique {W : Type*} {g : Graph n m W} {full : List (Fin m)} {t : Named n m}
    (good : Good g full t) : t.ids.Nodup := by
  induction good with
  | vertex => simp [Named.ids]
  | @join l r gl gr d retained left right separate il ir =>
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨il,ir,?_⟩⟩
    · intro prior
      have leftRoot : tail g d∈l.sites := left ▸ MSTTreeBuilder.root_mem l
      have rightRoot : head g d∈r.sites := right ▸ MSTTreeBuilder.root_mem r
      rcases List.mem_append.mp prior with prevLeft | prevRight
      · obtain ⟨a,b⟩ := ids_endpoints gl prevLeft
        have wrong : head g d∈l.sites := by
          rcases d with ⟨id,face⟩
          cases face <;> assumption
        exact Finset.disjoint_left.mp separate wrong rightRoot
      · obtain ⟨a,b⟩ := ids_endpoints gr prevRight
        have wrong : tail g d∈r.sites := by
          rcases d with ⟨id,face⟩
          cases face <;> assumption
        exact Finset.disjoint_left.mp separate leftRoot wrong
    · intro i occurrence j both same
      subst j
      exact Finset.disjoint_left.mp separate (ids_endpoints gl occurrence).1 (ids_endpoints gr both).1

private theorem actual_darts_unique {W : Type*} {g : Graph n m W} {full : List (Fin m)} {t : Named n m}
    (good : Good g full t) :
    ((darts (ReferenceCorridors.shape t none .nil .nil)).map Prod.fst).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro i
  simpa only [named_dart_count,Option.toList_none,List.map_nil,darts,List.count_nil,Nat.add_zero] using
    List.nodup_iff_count_le_one.mp (named_ids_unique good) i

private theorem one_step {W : Type*} (g : Graph n m W) (ids : List (Fin m)) (d : Dart m)
    (kept : d.1∈ids) : Walk g ids (tail g d) (head g d) :=
  .cons ⟨d,kept,rfl,rfl⟩ (.nil _)

private theorem one_back {W : Type*} (g : Graph n m W) (ids : List (Fin m)) (d : Dart m)
    (kept : d.1∈ids) : Walk g ids (head g d) (tail g d) := by
  rcases d with ⟨i,face⟩
  have backwards := one_step g ids (i,!face) kept
  cases face <;> exact backwards

private theorem named_span {W : Type*} {g : Graph n m W} {full : List (Fin m)} {t : Named n m}
    (good : Good g full t) {x : Fin n} (site : x∈t.sites) : Walk g t.ids t.root x := by
  induction good with
  | vertex v =>
    have same : x=v := Finset.mem_singleton.mp site
    subst x
    exact .nil _
  | @join l r gl gr d retained left right separate il ir =>
    rcases Finset.mem_union.mp site with hin | hin
    · exact TruncatedPrim.widen (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)) (il hin)
    · have step : Walk g (Named.join l d r).ids l.root r.root :=
        left ▸ right ▸ one_step g _ d List.mem_cons_self
      exact step.append (TruncatedPrim.widen (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) (ir hin))

private theorem trail_source {W : Type*} {g : Graph n m W} {ids : List (Fin m)}
    {mark : Fin n → Bool} {x y ds} (p : ReferenceCorridors.Trail g ids mark x ds y) :
    mark x=true := by induction p <;> assumption

private theorem trail_keep {W : Type*} {g : Graph n m W} {ids keep : List (Fin m)}
    {mark : Fin n → Bool} {x y ds} (p : ReferenceCorridors.Trail g ids mark x ds y)
    (alive : ∀ d∈ds,d.1∈keep) : Walk g keep x y := by
  induction p with
  | start => exact .nil _
  | @step ds d prior inside kept ih =>
    exact (ih (fun rare on => alive rare (List.mem_cons_of_mem _ on))).append
      (one_step g keep d (alive d List.mem_cons_self))

private theorem trail_break {W : Type*} {g : Graph n m W} {ids keep : List (Fin m)}
    {mark : Fin n → Bool} {x y ds} (p : ReferenceCorridors.Trail g ids mark x ds y)
    (distinct : (ds.map Prod.fst).Nodup) (j : Fin m)
    (alive : ∀ d∈ds,d.1≠j → d.1∈keep) (deleted : j∈ds.map Prod.fst) :
    ∃ d : Dart m, d∈ds ∧ d.1=j ∧ Walk g keep x (tail g d) ∧ Walk g keep y (head g d) := by
  induction p with
  | start => simp at deleted
  | @step ds e prior inside kept ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp deleted with same | earlier
    · have pre : Walk g keep x (tail g e) := trail_keep prior (fun d inDs => alive d (List.mem_cons_of_mem _ inDs)
        (fun eq => fresh (List.mem_map.mpr ⟨d,inDs,eq.trans same⟩)))
      exact ⟨e,List.mem_cons_self,same.symm,pre,.nil _⟩
    · have safe : e.1≠j := fun same => fresh (same.symm ▸ earlier)
      obtain ⟨d,on,key,first,last⟩ := ih nodup (fun e h => alive e (List.mem_cons_of_mem _ h)) earlier
      exact ⟨d,List.mem_cons_of_mem _ on,key,first,(one_back g keep e (alive e List.mem_cons_self safe)).append last⟩

section Geometry

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included
open ReferenceDetours (Host)
open ReferenceCorridors (EdgeId shapeOf pivotBits)

private def shapeLabel (out : Result) (a : Host out × Option (EdgeId out × Bool)) : Fin n :=
  HostReference.site out.reference.index a.1

private theorem shape_labels (out : Result) :
    (shapeOf out).map (shapeLabel out)=ReferencePivots.physicalShape out.reference.index out.tree.tree := by
  unfold shapeLabel ReferencePivots.physicalShape
  change (shapeOf out).map ((HostReference.site out.reference.index) ∘ Prod.fst)=_
  rw [←map_comp,shapeOf,ReferenceCorridors.shape_sites]
  rfl

private theorem marked_erased (out : Result) :
    out.selection.marked.map Prod.fst=ReferencePivots.physicalShape out.reference.index out.tree.tree := by
  rw [out.selection_exact]
  exact (erase_branch _).trans (erase_seal _ _ _)

private theorem marked_unique (out : Result) : (labels Prod.fst out.selection.marked).Nodup := by
  have same : labels Prod.fst out.selection.marked =
      (labels Prod.fst (shapeOf out)).map (HostReference.site out.reference.index) := by
    have left := congrArg (labels id) (marked_erased out)
    rw [PostorderMarks.labels_map,Function.id_comp] at left
    rw [left,←shape_labels,PostorderMarks.labels_map,Function.id_comp]
    calc
      _ = (labels id (shapeOf out)).map (shapeLabel out) := (labels_projection _ _).symm
      _ = ((labels id (shapeOf out)).map Prod.fst).map (HostReference.site out.reference.index) := by
        rw [List.map_map]
        rfl
      _ = _ := by rw [labels_projection]
  rw [same]
  exact (ReferenceCorridors.shape_nodup out.tree.valid).map (fun _ _ eq => out.reference.index.unique eq)

private theorem marked_root (out : Result) :
    PostorderMarks.roots Prod.fst out.selection.marked=[s] := by
  have root := congrArg (PostorderMarks.roots id) (marked_erased out)
  rw [PostorderMarks.roots_map,Function.id_comp] at root
  rw [root,ReferencePivots.physicalShape]
  have mapRoots (t : Forest (Host out)) :
      PostorderMarks.roots id (t.map (HostReference.site out.reference.index)) =
        (PostorderMarks.roots id t).map (HostReference.site out.reference.index) := by
    induction t <;> simp_all [Forest.map,PostorderMarks.roots]
  rw [mapRoots,named_root,out.tree.root]
  simp only [PostorderMarks.roots,List.map_cons,List.map_nil]
  rw [ReferenceMarkedForest.oldSource,HostReference.site_address]

private theorem aligned_pivot (out : Result) (h : Host out) :
    pivotBits out h=decide (HostReference.site out.reference.index h=s ∨
      HostReference.site out.reference.index h∈flags out.selection.marked) := by
  apply Bool.eq_iff_iff.mpr
  rw [ReferenceCorridors.pivot_at,decide_eq_true_eq]
  have nodes : out.selection.pivots=ReferencePivots.nodes out.selection.marked s := by
    rw [out.selection_exact]
    rfl
  rw [nodes,ReferencePivots.node_mem]

/-- The actual dart-labelled shape has one active downward corridor at
every nonpivot, even after adding the distinguished source to the pivot set. -/
theorem actual_narrow (out : Result) :
    Narrow ((shapeOf out).map (fun a => (a,pivotBits out a.1))) := by
  let tag : Fin n → Fin n × Bool := fun v => (v,decide (v=s ∨ v∈flags out.selection.marked))
  apply (narrow_rename (shapeLabel out) _).mp
  have exactTag : rename (shapeLabel out) ((shapeOf out).map (fun a => (a,pivotBits out a.1))) =
      (shapeOf out).map (tag ∘ shapeLabel out) := by
    rw [rename,map_comp]
    apply map_congr_labels
    intro a _
    change (shapeLabel out a,pivotBits out a.1)=(shapeLabel out a,_)
    rw [aligned_pivot]
    rfl
  rw [exactTag,←map_comp,shape_labels,←marked_erased,map_comp]
  change Narrow (out.selection.marked.map (fun x => (x.1,decide (x.1=s ∨ x.1∈flags out.selection.marked))))
  rw [flag_tag_eq _ _ (marked_unique out),fold_force _ _ (marked_root out) (marked_unique out)]
  apply force_narrow
  rw [out.selection_exact]
  exact (branch_narrow _).1

private theorem actual_routes_unique (out : Result) :
    (((ReferenceCorridors.requests (pivotBits out) (shapeOf out) none []).flatMap
      ReferenceCorridors.Request.route).map Prod.fst).Nodup :=
  requests_disjoint_keys Prod.fst _ _ (actual_narrow out) (actual_darts_unique out.tree.valid)

private theorem route_kept_in_tree (out : Result) {r}
    (requested : r∈ReferenceCorridors.requests (pivotBits out) (shapeOf out) none [])
    {d} (on : d∈r.route) : d.1∈out.tree.tree.ids := by
  have seen := requests_key_in_shape Prod.fst (pivotBits out) (shapeOf out) (actual_narrow out) requested on
  apply List.count_pos_iff.mp
  have count := List.count_pos_iff.mpr seen
  simpa only [shapeOf,named_dart_count,Option.toList_none,List.map_nil,darts,List.count_nil,Nat.add_zero] using count

/-- Each emitted cut retains a different original reduced tree-edge ID. -/
theorem cut_id_unique (out : Result) {c d}
    (hc : c∈ReferenceCorridors.compile out) (hd : d∈ReferenceCorridors.compile out)
    (same : c.edge.1=d.edge.1) : c=d := by
  obtain ⟨r,hr,_,lowerC,onC,_,_⟩ := ReferenceCorridors.compiled_cut out hc
  obtain ⟨q,hq,_,lowerD,onD,_,_⟩ := ReferenceCorridors.compiled_cut out hd
  have sameRoute := route_key_unique Prod.fst _ (actual_routes_unique out) hr hq onC onD same
  subst q
  obtain ⟨chosen,_,_,_,_,_,unique⟩ := ReferenceCorridors.compiled_request out hr
  exact (unique _ hc lowerC).trans (unique _ hd lowerD).symm

/-- Every dart of an actual corridor other than its own chosen cut stays
in the after-cut tree. The result follows from branch narrowing and
the physical ID accounting, with no assumed disjointness. -/
theorem corridor_only_cut (out : Result) {cut r} (found : cut∈ReferenceCorridors.compile out)
    (requested : r∈ReferenceCorridors.requests (pivotBits out) (shapeOf out) none [])
    (lower : cut.lower=r.lower) {d} (along : d∈r.route) (different : d.1≠cut.edge.1) :
    d.1∈ReferenceOwners.uncut out := by
  apply (ReferenceOwners.uncut_iff out d.1).mpr
  refine ⟨route_kept_in_tree out requested along,?_⟩
  intro deleted
  obtain ⟨other,emitted,same⟩ := List.mem_map.mp deleted
  obtain ⟨q,req,_,otherLower,onCut,_,_⟩ := ReferenceCorridors.compiled_cut out emitted
  have sameRoute := route_key_unique Prod.fst _ (actual_routes_unique out) req requested onCut along same
  subst q
  obtain ⟨chosen,_,_,chosenLower,_,_,unique⟩ := ReferenceCorridors.compiled_request out requested
  have first := unique _ found lower
  have second := unique _ emitted otherLower
  exact different (same.symm.trans (congrArg (fun c => c.edge.1) (second.trans first.symm)))

private abbrev Reduced (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev Tagged (out : Result) := ReferenceMarkedForest.graph (Reduced out)

private def PostCut (out : Result) (a b : Host out) : Prop :=
  ∃ id,(b,id)∈ReferenceOwners.adjacency out a

private def Covered (out : Result) (x : Host out) : Prop :=
  ∃ root : ReferenceDetours.Pivot out,
    Bottleneck.Path (PostCut out) (ReferenceDetours.pivotHost out root) x

private theorem seed_cover (out : Result) (x : Host out) (marked : pivotBits out x=true) :
    Covered out x := by
  obtain ⟨i,bound,hit⟩ := List.mem_iff_getElem.mp ((ReferenceCorridors.pivot_at out x).mp marked)
  let j : ReferenceDetours.Pivot out := ⟨i,bound⟩
  have there : (ReferenceDetours.pivotSites out).get j=HostReference.site out.reference.index x := hit
  have root : ReferenceDetours.pivotHost out j=x := out.reference.index.unique
    ((ReferenceDetours.pivot_host_site out j).trans there)
  exact ⟨j,root ▸ .nil _⟩

private theorem extend_cover (out : Result) {x y : Host out} (haveX : Covered out x)
    {d : Dart (HostReferencePairs.representatives out.reference.edges).length}
    (retained : d.1∈ReferenceOwners.uncut out) (start : tail (Tagged out) d=x)
    (finish : head (Tagged out) d=y) : Covered out y := by
  cases marked : pivotBits out y
  · obtain ⟨root,walk⟩ := haveX
    have step : OriginalOutput.Incident (OriginalRows.graph (Reduced out)) d.1 x ((Reduced out).get d.1).weight y := by
      refine ⟨(Reduced out).get d.1,rfl,rfl,?_⟩
      rcases d with ⟨i,face⟩
      cases face
      · exact .inl ⟨start,finish⟩
      · exact .inr ⟨finish,start⟩
    have there : (y,d.1)∈ReferenceOwners.adjacency out x :=
      (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mpr ⟨step,retained,marked⟩
    exact ⟨root,walk.append (.cons ⟨d.1,there⟩ (.nil _))⟩
  · exact seed_cover out y marked

private theorem uncut_paths (out : Result) {x y : Host out} (covered : Covered out x)
    (route : Walk (Tagged out) (ReferenceOwners.uncut out) x y) : Covered out y := by
  induction route with
  | nil => exact covered
  | cons step rest ih =>
    obtain ⟨d,kept,src,dst⟩ := step
    exact ih (extend_cover out covered kept src dst)

/-- The edges that remain after cutting the actual corridors, restricted
to prices at most the price of this particular cut. -/
def belowCut (out : Result)
    (cut : ReferenceCorridors.Cut (Host out) (Dart (HostReferencePairs.representatives out.reference.edges).length)) :
    List (EdgeId out) :=
  let price := ReferenceCorridors.price out
  (ReferenceOwners.uncut out).filter (fun id => decide (price (id,false)≤price cut.edge))

/-- The two ends of an emitted cut have actual retained walks to the two
corresponding corridor pivots. Every dart on both walks is no heavier
than the cut. -/
theorem cut_retained_walks (out : Result) {cut} (emitted : cut∈ReferenceCorridors.compile out) :
    pivotBits out cut.upper=true ∧ pivotBits out cut.lower=true ∧
    Walk (Tagged out) (belowCut out cut) cut.upper (tail (Tagged out) cut.edge) ∧
    Walk (Tagged out) (belowCut out cut) cut.lower (head (Tagged out) cut.edge) := by
  obtain ⟨r,requested,upper,lower,on,maximal,certified⟩ := ReferenceCorridors.compiled_cut out emitted
  have every : ((ReferenceCorridors.requests (pivotBits out) (shapeOf out) none []).flatMap
      (fun (r : ReferenceCorridors.Request _ _) => r.route.map Prod.fst)).Nodup := by
    rw [←List.map_flatMap]
    exact actual_routes_unique out
  have localUnique : (r.route.map Prod.fst).Nodup :=
    (List.nodup_flatMap.mp every).1 r requested
  have available : ∀ d∈r.route, d.1≠cut.edge.1 → d.1∈belowCut out cut := by
    intro d used distinct
    exact List.mem_filter.mpr ⟨corridor_only_cut out emitted requested lower used distinct,
      decide_eq_true_eq.mpr (maximal d used)⟩
  obtain ⟨d,used,key,first,last⟩ := trail_break certified.2.2 localUnique cut.edge.1 available
    (List.mem_map.mpr ⟨cut.edge,on,rfl⟩)
  have same : d=cut.edge := List.inj_on_of_nodup_map localUnique used on key
  rw [upper,lower]
  exact ⟨trail_source certified.2.2,certified.1,same ▸ first,same ▸ last⟩

theorem cut_repaired (out : Result) {cut} (emitted : cut∈ReferenceCorridors.compile out) :
    Covered out (tail (Tagged out) cut.edge) ∧ Covered out (head (Tagged out) cut.edge) := by
  obtain ⟨upper,lower,first,last⟩ := cut_retained_walks out emitted
  have wide : belowCut out cut⊆ReferenceOwners.uncut out :=
    fun _ h => (List.mem_filter.mp h).1
  exact ⟨uncut_paths out (seed_cover out _ upper) (TruncatedPrim.widen wide first),
    uncut_paths out (seed_cover out _ lower) (TruncatedPrim.widen wide last)⟩

/-- Every actual hard reference site is reached by the post-cut owner
traversal. Deleted edges do not strand a subtree because their two
endpoints have uncut walks to the two pivots of the broken corridor. -/
theorem complete (out : Result) (x : Host out) :
    ∃ item, (ReferenceOwners.recover out).get x=some item := by
  have start : pivotBits out out.tree.tree.root=true := by
    apply (ReferenceCorridors.pivot_at out _).mpr
    rw [out.tree.root,ReferenceMarkedForest.oldSource,HostReference.site_address]
    exact out.source_pivot
  have route : Walk (Tagged out) out.tree.tree.ids out.tree.tree.root x :=
    named_span out.tree.valid (out.tree.allSites ▸ Finset.mem_univ x)
  have along {a b} (path : Walk (Tagged out) out.tree.tree.ids a b) :
      Covered out a → Covered out b := by
    induction path with
    | nil => exact id
    | cons edge rest ih =>
      intro previous
      obtain ⟨d,existsId,src,dst⟩ := edge
      by_cases blocked : d.1∈ReferenceOwners.cutIds out
      · obtain ⟨c,emitted,eq⟩ := List.mem_map.mp blocked
        have repaired := cut_repaired out emitted
        generalize cp : c.edge=removed at eq repaired
        rcases removed with ⟨i,o⟩
        rcases d with ⟨j,p⟩
        change i=j at eq
        subst j
        cases o <;> cases p
        · exact ih (dst ▸ repaired.2)
        · exact ih (dst ▸ repaired.1)
        · exact ih (dst ▸ repaired.1)
        · exact ih (dst ▸ repaired.2)
      · apply ih
        exact extend_cover out previous ((ReferenceOwners.uncut_iff out d.1).mpr ⟨existsId,blocked⟩) src dst
  obtain ⟨root,walk⟩ := along route (seed_cover out _ start)
  exact ReferenceOwners.covered out root x walk

theorem arms_total (out : Result) (x : Host out) : (ReferenceOwners.arms out x).isSome=true := by
  obtain ⟨item,read⟩ := complete out x
  unfold ReferenceOwners.arms
  split <;> simp_all

/-- On the actual geometry every arm lookup succeeds. This retains the
same direct-address traversal and exact certificates. -/
def arm (out : Result) : (x : Host out) → ReferenceDetours.Arm out x :=
  let bank := ReferenceOwners.arms out
  fun x => (bank x).get (arms_total out x)

theorem read_arm (out : Result) (x : Host out) : ReferenceOwners.arms out x=some (arm out x) :=
  (Option.some_get _).symm

/-- Every actual full reference row between different recovered owners is
present in the real dictionary request bank, with its original full ID. -/
theorem crossing_registered (out : Result) (positive : ∀ j, 0<(es j).cost)
    (i : ReferenceDetours.FullId out)
    (different : (arm out (out.reference.edges.get i).left).owner≠(arm out (out.reference.edges.get i).right).owner) :
    let batch := ReferenceOwners.compileDetours out positive
    ∃ j : Fin batch.count, (batch.jobs.get j).id=i ∧
      (batch.keys.edges.get j).left=(arm out (out.reference.edges.get i).left).owner ∧
      (batch.keys.edges.get j).right=(arm out (out.reference.edges.get i).right).owner := by
  let arms := ReferenceOwners.arms out
  let batch := ReferenceOwners.compileDetours out positive
  obtain ⟨r,registered,identity,left,right⟩ := ReferenceDetours.register_crossing out arms i
    (read_arm out _) (read_arm out _) different
  have found : r∈ReferenceDetours.requests out arms :=
    List.mem_filterMap.mpr ⟨i,List.mem_finRange _,registered⟩
  obtain ⟨j,within,read⟩ := List.mem_iff_getElem.mp found
  let slot : Fin batch.count := ⟨j,within⟩
  have job : batch.jobs.get slot=r := read
  refine ⟨slot,?_,?_,?_⟩
  · rwa [job]
  · rw [batch.exactRow,job]
    exact left
  · rw [batch.exactRow,job]
    exact right

end Geometry

end UndirectedSSSP.ReferenceOwnerCoverage
