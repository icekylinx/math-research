import NativeGateTreePaths

/-! Physical gate propagation on a connected numbered local block. Two
handled Prim passes produce its tree. The two min/max walks emit a dense
array and cost seven comparisons per vertex, less six for the root.
Each strict or inclusive test refers back to the original multigraph. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalGatePass

open scoped NNReal
open OriginalSSSP (Edges)
open NativeTreeGates (Port)
open Bottleneck (Path)
open NativeGateTreePaths (Step)
open TruncatedPrim (Graph Connected Walk)
variable {n m : Nat} (es : Edges n m)
abbrev Price := WithTop ℝ≥0
variable (connected : Connected (OriginalLocal.tagged es)) (source : Fin n)

def tree := MSTTreeBuilder.rooted (OriginalLocal.tagged es) (TruncatedPrim.rows (OriginalLocal.tagged es)) (NativeTwoPass.run (OriginalLocal.tagged es) connected).kept source (NativeTwoPass.spanning (OriginalLocal.tagged es) connected source)


private theorem reverse {W : Type*} {net : Graph n m W} {mem : List (Fin m)} {x y : Fin n} (w : Walk net mem x y) :
    Walk net mem y x := by
  apply Kruskal.reverse_path _ w
  rintro u v ⟨⟨i,d⟩,seen,a,b⟩
  exact ⟨(i,!d),seen,by cases d <;> exact b,by cases d <;> exact a⟩

theorem real_id (i : Fin m) : i ∈ ((tree es connected source).tree).ids ↔ i∈HandledSpanningForest.selected es := by
  let root := tree es connected source
  have all (x : Fin n) : Walk (OriginalLocal.tagged es) root.tree.ids root.tree.root x :=
    ReferenceOwnerCoverage.named_span root.valid (root.allSites ▸ Finset.mem_univ x)
  have id := ForestCuts.fixed (OriginalLocal.tagged es) root.tree.ids (fun j mem =>
    (NativeTwoPass.correct (OriginalLocal.tagged es) connected j).mp (ReferenceOwnerRadii.named_in_selected root.valid mem))
    (fun j => (reverse (all _)).append (all _)) i
  apply id.trans
  rw [HandledSpanningForest.mem_iff]
  constructor
  · intro kept
    exact List.mem_map.mpr ⟨_,kept,rfl⟩
  · rintro member
    obtain ⟨e,kept,eq⟩ := List.mem_map.mp member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (Kruskal.forest_in_input _ kept)
    change j=i at eq
    exact eq ▸ kept

def weights (i : Fin m) : Price := (es.get i).weight

private theorem corresponds (allow : Price → Prop) (x y : Fin n) :
    Step (weights es) allow (OriginalLocal.tagged es) ((tree es connected source).tree).ids x y ↔ HandledSpanningForest.Step es (fun w => allow (w:Price)) x y := by
  constructor
  · rintro ⟨⟨i,d⟩,kept,ok,src,dst⟩
    refine ⟨i,(real_id es connected source i).mp kept,⟨_,rfl,rfl,?_⟩,ok⟩
    cases d
    · exact .inl ⟨src,dst⟩
    · exact .inr ⟨dst,src⟩
  · rintro ⟨i,listed,⟨e,read,_,ends⟩,cheap⟩
    obtain rfl := Option.some.inj read
    have kept := (real_id es connected source i).mpr listed
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨(i,false),kept,cheap,a,b⟩
    · exact ⟨(i,true),kept,cheap,b,a⟩

def prepared (seed : Vector Price n) := NativeTreeGates.prepare (weights es) seed.get (tree es connected source).tree

private def put (v : Vector Price n) (row : Fin n×Price) := v.set row.1.val row.2 row.1.isLt
def output (seed : Vector Price n) : Vector Price n :=
  (NativeTreeGates.emit (prepared es connected source seed) ⊤ []).foldl put (Vector.replicate n ⊤)

theorem read (seed : Vector Price n) (x : Port (tree es connected source).tree) :
    (output es connected source seed).get x.site = NativeTreeGates.value (prepared es connected source seed) ⊤ x := by
  let c := prepared es connected source seed
  let value := NativeTreeGates.value c ⊤ x
  have store (ls : List (Fin n×Price)) (v : Vector Price n)
      (same : ∀ row∈ls,row.1=x.site → row.2=value)
      (seen : (x.site,value)∈ls ∨ v.get x.site=value) : (ls.foldl put v).get x.site=value := by
    induction ls generalizing v with
    | nil => simpa using seen
    | cons e rest ih =>
      apply ih _ (fun row mem => same row (List.mem_cons_of_mem _ mem))
      by_cases eq : e.1=x.site
      · right
        have ev := same _ List.mem_cons_self eq
        change (v.set e.1.val e.2 e.1.isLt)[x.site.val]=value
        simp only [Vector.getElem_set,eq,ite_true,ev]
      · rw [show (put v e).get x.site=v.get x.site from Vector.getElem_set_ne _ _ (fun h => eq (Fin.ext h))]
        rcases seen with member | start
        · exact .inl ((List.mem_cons.mp member).resolve_left (fun h => eq (congrArg Prod.fst h.symm)))
        · exact .inr start
  apply store
  · intro row found eq
    obtain ⟨y,atY,pay⟩ := ((NativeTreeGates.emitted c ⊤ [] row.1 row.2).mp found).resolve_right (by simp)
    obtain rfl := NativeGateTreePaths.unique (tree es connected source).valid (atY.trans eq)
    exact pay.symm
  · exact .inl ((NativeTreeGates.emitted c ⊤ [] x.site value).mpr (.inl ⟨x,rfl,rfl⟩))

/-- An unseeded block has no finite output. At every other vertex the
computed value is the minimum over the maximum seed-and-route price.
Either strict or inclusive inequalities are allowed. -/
theorem exact (seed : Vector Price n) (allow : Price → Prop) (down : ∀ {a b},a≤b → allow b → allow a)
    (finite : ¬allow ⊤) (y : Fin n) :
    allow ((output es connected source seed).get y) ↔
      ∃ x,allow (seed.get x) ∧ Path (fun u v => ∃ i,LocalArms.Uses es u i v ∧ allow ((es.get i).weight:Price)) x y := by
  let rt := tree es connected source
  let port (v : Fin n) : ∃ a : Port rt.tree, a.site=v := NativeGateTreePaths.port_of (t:=rt.tree) (x:=v) (rt.allSites ▸ Finset.mem_univ v)
  obtain ⟨py,atY⟩ := port y
  rw [←atY,read]
  rw [show allow (NativeTreeGates.value (prepared es connected source seed) ⊤ py) ↔ _ from
    NativeTreeGates.value_exact (weights es) seed.get allow down _ ⊤ py]
  simp only [finite,false_and,or_false]
  have same (a b : Port (tree es connected source).tree) :
      NativeTreeGates.between (weights es) allow a b ↔
        Path (fun u v => ∃ i,LocalArms.Uses es u i v ∧ allow ((es.get i).weight:Price)) a.site b.site := by
    apply (NativeGateTreePaths.exact_path _ _ rt.valid a b).trans
    apply Iff.trans _ (HandledSpanningForest.threshold es (fun w => allow (w:Price))
      (fun h v => down (WithTop.coe_le_coe.mpr h) v))
    exact ⟨Path.mono (fun e => (corresponds es connected source allow _ _).mp e),
      Path.mono (fun e => (corresponds es connected source allow _ _).mpr e)⟩
  constructor
  · rintro ⟨px,sx,paid⟩; exact ⟨_,sx,(same px py).mp paid⟩
  · rintro ⟨x,sx,paid⟩
    obtain ⟨px,atX⟩ := port x
    rw [←atX] at sx paid
    exact ⟨px,sx,(same px py).mpr paid⟩

theorem comparisons : NativeTreeGates.comparisons (tree es connected source).tree+6=7*n := by
  rw [NativeTreeGates.counted]
  have all : (AutomaticMarkedMST.vertices (tree es connected source).tree).toFinset=Finset.univ := by
    ext x
    rw [List.mem_toFinset,AutomaticMarkedMST.vertex_mem,(tree es connected source).allSites]
  have distinct := AutomaticMarkedMST.vertex_unique (tree es connected source).valid
  rw [←List.toFinset_card_of_nodup distinct,all,Finset.card_univ,Fintype.card_fin]

end UndirectedSSSP.NativeLocalGatePass
