import NativeStagedLocal
import ReferenceFineMinimax

/-! Every semantic multi-source Prim parent belongs to the handled
minimum tree after identifying all local pivots. This comparison uses
the physical row ordinal to settle every tie. An original threshold
replacement shows that filtering to the original MST before the
multi-source run does not alter any selected parent. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalQuotientParent

open scoped NNReal
open LocalArms (Uses)
open TruncatedPrim (Graph Dart Walk tail head Connected)
open OriginalSSSP (Edges)
open OwnerPrim (State Row Eligible)
open ReferenceMarkedForest (initialName initialNumber firstGraph first_connected)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m)

private def key (i : Fin m) : ℝ≥0 ×ₗ Fin m := toLex ((es.get i).weight,i)

/-- The source list is ordered by physical row ID. Its stable numerical
minimum is therefore also its lexicographic minimum. -/
private theorem stable (ok : Row n m → Bool) (ls : List (Row n m))
    (ordered : ls.Pairwise (fun a b => a.id≤b.id)) {d : Row n m}
    (picked : Geometry.cheapest ok (fun p => (es.get p.id).weight) ls=some d) :
    ∀e∈ls,ok e=true → key es d.id≤key es e.id := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp ordered
    let price := fun p : Row n m => (es.get p.id).weight
    change Geometry.cheapest ok price (x::xs)=some d at picked
    have byFirst (chosen : d=x) : ∀e∈x::xs,ok e=true → key es d.id≤key es e.id := by
      intro e found active
      obtain ⟨y,real,small⟩ := (Geometry.cheapest_spec ok price (x::xs)).2 e found active
      obtain rfl := Option.some.inj (picked.symm.trans real)
      rcases List.mem_cons.mp found with eq | inside
      · rw [chosen,eq]
      · apply Prod.Lex.toLex_le_toLex.mpr
        rcases lt_or_eq_of_le small with lower | same
        · exact .inl lower
        · exact .inr ⟨same,chosen ▸ ord.1 e inside⟩
    cases admits : ok x with
    | false =>
      have chosen : Geometry.cheapest ok price xs=some d := by
        simpa only [Geometry.cheapest,admits,Bool.false_eq_true,ite_false] using picked
      intro e member yes
      apply ih ord.2 chosen e _ yes
      exact (List.mem_cons.mp member).resolve_left (fun eq => Bool.noConfusion ((eq ▸ yes).symm.trans admits))
    | true =>
      cases other : Geometry.cheapest ok price xs with
      | none =>
        have same : d=x := (Option.some.inj (by simpa only [Geometry.cheapest,admits,ite_true,other] using picked : some x=some d)).symm
        exact byFirst same
      | some y =>
        by_cases xy : price x≤price y
        · have same : d=x := (Option.some.inj (by simpa only [Geometry.cheapest,admits,ite_true,other,xy] using picked : some x=some d)).symm
          exact byFirst same
        · have same : d=y := (Option.some.inj (by simpa only [Geometry.cheapest,admits,ite_true,other,xy,ite_false] using picked : some y=some d)).symm
          subst d
          intro e mem yes
          rcases List.mem_cons.mp mem with rfl | later
          · exact Prod.Lex.toLex_le_toLex.mpr (.inl (lt_of_not_ge xy))
          · exact ih ord.2 other e later yes

private theorem sorted_rows (active : Fin m→Bool) :
    (OwnerPrim.rows es active).Pairwise (fun a b => a.id≤b.id) := by
  let sides := fun i : Fin m => ([⟨(es.get i).left,(es.get i).right,i⟩,⟨(es.get i).right,(es.get i).left,i⟩] : List (Row n m))
  have flatOrder (ls : List (Fin m)) (ord : ls.Pairwise (·≤·)) : (ls.flatMap sides).Pairwise (fun a b => a.id≤b.id) := by
    induction ls with
    | nil => simp
    | cons i rest ih =>
      have order := List.pairwise_cons.mp ord
      have future (e : Row n m) (member : e∈rest.flatMap sides) : i≤e.id := by
        obtain ⟨j,listed,atJ⟩ := List.mem_flatMap.mp member
        have low := order.1 j listed
        simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at atJ
        rcases atJ with rfl | rfl <;> exact low
      simpa only [List.flatMap_cons,sides,List.cons_append,List.nil_append,List.pairwise_cons,List.mem_cons] using
        (show (∀z, z=(⟨(es.get i).right,(es.get i).left,i⟩ : Row n m) ∨ z∈rest.flatMap sides → i≤z.id) ∧
          (∀z∈rest.flatMap sides,i≤z.id) ∧ (rest.flatMap sides).Pairwise (fun a b => a.id≤b.id) from
          ⟨fun z h => h.elim (fun eq => eq ▸ le_rfl) (future z),future,ih order.2⟩)
  exact flatOrder _ (((List.pairwise_lt_finRange _).imp (fun h => h.le)).filter _)

private def MarkedStep (cap : ℝ≥0 ×ₗ Fin m) (x v : Fin n) : Prop :=
  ∃ i,OriginalLocal.active es i=true ∧ Uses es x i v ∧ key es i≤cap

private theorem replacement (i : Fin m) : Path (MarkedStep es (key es i)) (es.get i).left (es.get i).right := by
  let g := OriginalLocal.tagged es
  apply (Kruskal.path_for_edge (TruncatedPrim.input g) (TruncatedPrim.in_input g i)).mono
  rintro u v ⟨_,⟨e,kept,rfl,ends⟩,paid⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (Kruskal.forest_in_input _ kept)
  have real : j∈OriginalLocal.mstIds es := List.mem_map.mpr ⟨_,kept,rfl⟩
  refine ⟨j,decide_eq_true real,⟨_,rfl,rfl,?_⟩,paid⟩
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨a.symm,b.symm⟩
  · exact .inr ⟨b.symm,a.symm⟩

private theorem frontier {st : State n m} {cap : ℝ≥0 ×ₗ Fin m} {x y : Fin n}
    (p : Path (MarkedStep es cap) x y) (inside : x∈st.seen) (away : y∉st.seen) :
    ∃d∈OwnerPrim.rows es (OriginalLocal.active es),Eligible st d ∧ key es d.id≤cap := by
  induction p with
  | nil => contradiction
  | @cons a b c row rest ih =>
    by_cases mid : b∈st.seen
    · exact ih mid away
    · obtain ⟨i,yes,edge,cheaper⟩ := row
      exact ⟨⟨a,b,i⟩,(OwnerPrim.rows_iff _ _ _).mpr ⟨yes,edge⟩,⟨inside,mid⟩,cheaper⟩

private theorem actual_dart {a b : Fin n} {i : Fin m} (inc : Uses es a i b) :
    ∃d : Dart m,d.1=i ∧ tail (OriginalLocal.tagged es) d=a ∧ head (OriginalLocal.tagged es) d=b := by
  obtain ⟨e,read,_,ways⟩ := inc
  obtain rfl := Option.some.inj read
  rcases ways with ⟨l,r⟩ | ⟨l,r⟩
  · exact ⟨(i,false),rfl,l,r⟩
  · exact ⟨(i,true),rfl,r,l⟩

private theorem endpoints {q : Nat} {W : Type*} (g : Graph n m W) (f : Fin n→Fin q) (d : Dart m) :
    tail (TruncatedPrim.quotient g f) d=f (tail g d) ∧ head (TruncatedPrim.quotient g f) d=f (head g d) := by
  rcases d with ⟨i,b⟩
  cases b <;> exact ⟨rfl,rfl⟩

theorem picked {mark : Fin n→Bool} {root : Fin n} (rooted : mark root=true)
    (conn : Connected (OriginalLocal.tagged es)) {st : State n m} (seeds : ∀v,mark v=true→v∈st.seen)
    {d : Row n m} (take : OwnerPrim.pick es (OriginalLocal.active es) st=some d) :
    d.id∈(ReferenceMarkedForest.first es mark root conn).kept := by
  classical
  let g := OriginalLocal.tagged es
  let f := initialNumber mark root
  let Q := firstGraph es mark root
  let S := st.seen.toFinset.image f
  have fiber (x : Fin n) : f x∈S ↔ x∈st.seen := by
    refine ⟨?_,fun h => Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr h,rfl⟩⟩
    rintro h
    obtain ⟨y,old,same⟩ := Finset.mem_image.mp h
    by_cases flag : mark x=true
    · exact seeds x flag
    · have ex := Bool.eq_false_of_not_eq_true flag
      have eq := (ReferenceMarkedForest.number_eq (initialName mark root) y x).mp same
      by_cases hy : mark y=true
      · have xr : root=x := by simpa [initialName,hy,ex] using eq
        exact False.elim (flag (xr ▸ rooted))
      · have yx : y=x := by simpa [initialName,hy,ex] using eq
        exact yx ▸ List.mem_toFinset.mp old
  obtain ⟨member,⟨seen,fresh⟩,_⟩ := OwnerPrim.picked take
  obtain ⟨z,idZ,a,b⟩ := actual_dart es ((OwnerPrim.rows_iff _ _ _).mp member).2
  have edge (p : Dart m) : TruncatedPrim.eligible Q S p ↔ tail g p∈st.seen ∧ head g p∉st.seen := by
    change tail (TruncatedPrim.quotient g f) p∈S ∧ head (TruncatedPrim.quotient g f) p∉S ↔ _
    rw [(endpoints g f p).1,(endpoints g f p).2,fiber,fiber]
  have ok := (edge z).mpr ⟨a ▸ seen,b ▸ fresh⟩
  have best := stable es (fun t => decide (Eligible st t)) _ (sorted_rows es _) take
  have cheap (p : Dart m) (eligible : TruncatedPrim.eligible Q S p) : TruncatedPrim.price Q z≤TruncatedPrim.price Q p := by
    obtain ⟨start,finish⟩ := (edge p).mp eligible
    have repr :=  replacement es p.1
    have route : Path (MarkedStep es (key es p.1)) (tail g p) (head g p) := by
      obtain ⟨i,rev⟩ := p
      cases rev
      · exact repr
      · apply Kruskal.reverse_path _ repr
        rintro u v ⟨j,y,arc,h⟩
        exact ⟨j,y,arc.reverse,h⟩
    obtain ⟨e,real,openCut,paid⟩ := frontier es route start finish
    change key es z.1≤key es p.1
    rw [idZ]
    exact (best e real (decide_eq_true openCut)).trans paid
  have original := TruncatedPrim.safe_minimum Q S z ok cheap
  exact idZ ▸ (HandledPrimMST.exact_forest Q (first_connected es mark root conn) z.1).mpr original

variable (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
def selected := (ReferenceMarkedForest.first es (NativeLocalPivots.bits es conn s).get s conn).kept

theorem parent {u v : Fin n} {i : Fin m} (p : (NativeLocalArmBounds.forest es conn s).parent.get u=some (v,i)) :
    i∈selected es conn s := by
  let mark := (NativeLocalPivots.bits es conn s).get
  let flag := NativeLocalPivots.pivot_source es conn s
  have step (k : Nat) : let st := OwnerPrim.run es (OriginalLocal.active es) mark k
      (∀ x,mark x=true → x∈st.seen) ∧ (∀ {a b j},st.parent a=some (b,j) → j∈selected es conn s) := by
    induction k with
    | zero => exact ⟨fun x h => List.mem_filter.mpr ⟨List.mem_finRange _,h⟩,fun h => by cases h⟩
    | succ k ih =>
      let old := OwnerPrim.run es (OriginalLocal.active es) mark k
      change (∀ x,mark x=true → x∈(OwnerPrim.pass es (OriginalLocal.active es) old).seen) ∧
        (∀ {a b j},(OwnerPrim.pass es (OriginalLocal.active es) old).parent a=some (b,j) → j∈selected es conn s)
      unfold OwnerPrim.pass
      split
      · exact ih
      · rename_i d h
        refine ⟨fun x b => List.mem_append_left _ (ih.1 x b),?_⟩
        intro a b j read
        change Function.update old.parent d.head (some (d.tail,d.id)) a = some (b,j) at read
        by_cases same : a=d.head
        · rw [same,Function.update_self] at read
          exact (Prod.mk.inj (Option.some.inj read)).2 ▸ picked es flag conn ih.1 h
        · rw [Function.update_of_ne same] at read
          exact ih.2 read
  have before := (OwnerForest.parents (OwnerForest.run_sound es (NativeLocalEntrance.keep es conn).get mark n) u).symm.trans p
  rw [NativeLocalEntrance.keep_exact] at before
  exact (step n).2 before

end UndirectedSSSP.NativeLocalQuotientParent
