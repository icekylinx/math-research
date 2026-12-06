import NativeLargeAuxiliary
import NativeSmallBranchPairs

/-! The corrected radial quotient inherits a genuine minimum spanning
tree from the marked physical forest. Ordinary rows carry their
original weight or a larger corrected price, while every retained row
has exactly its original weight. The strict branch bound survives the
pivot projection and cheapest-parallel reduction. -/
noncomputable section
namespace UndirectedSSSP.NativeAuxiliaryForest
open scoped NNReal
open NativeLargePivots (Stage)
open NativeLargeOwners (kept)
open NativeLargeAuxiliary (V site Row raw originals)
open NativeSmallBranchInput (Step)
open TruncatedPrim (Connected Dart tail head Walk)
open Bottleneck (Path)
open OriginalSSSP (Edges)
open ReferenceMarkedForest (initialName)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)

abbrev Q := ReferenceMarkedForest.firstGraph es p.marked.get s
abbrev size := (ReferenceMarkedForest.dense (initialName p.marked.get s)).size
abbrev root := site p s

def treeRows :=
  let mask := MSTTreeBuilder.flagIds m (kept p)
  let physical := originals p pos
  (List.finRange (NativeLargeAuxiliary.ids p pos).length).filter (fun r => mask.get (physical.get r))

theorem stored (r : Row p pos) : r∈treeRows p pos ↔ (originals p pos).get r∈kept p := by
  rw [treeRows,List.mem_filter]
  exact (and_iff_right (List.mem_finRange _)).trans (MSTTreeBuilder.flagged _ _)

private theorem named_size {v k : Nat} {W : Type*} {g : TruncatedPrim.Graph v k W} {ids : List (Fin k)}
    {t : MSTTreeBuilder.Named v k} (valid : MSTTreeBuilder.Good g ids t) : t.ids.length+1=t.sites.card := by
  induction valid with
  | vertex _ => simp [MSTTreeBuilder.Named.ids,MSTTreeBuilder.Named.sites]
  | join _ _ d _ _ _ dis l r =>
    rw [MSTTreeBuilder.Named.ids,List.length_cons,List.length_append,MSTTreeBuilder.Named.sites,Finset.card_union_of_disjoint dis]
    omega

theorem count : (treeRows p pos).length≤size p-1 := by
  let graph := Q p
  let t := NativePhysicalRoot.rooted graph (TruncatedPrim.rows graph) (kept p) (root p)
    (HandledPrimMST.spanning graph (ReferenceMarkedForest.first_connected es p.marked.get s conn) (root p))
  have all (x : V p) : Walk graph t.tree.ids t.tree.root x := ReferenceOwnerCoverage.named_span t.valid (t.allSites ▸ Finset.mem_univ x)
  have flip {x y} (w : Walk graph t.tree.ids x y) : Walk graph t.tree.ids y x := by
    apply Kruskal.reverse_path _ w
    rintro a b ⟨⟨i,dir⟩,member,rfl,rfl⟩
    exact ⟨(i,!dir),member,by cases dir <;> rfl,by cases dir <;> rfl⟩
  have iff := fun i => ForestCuts.fixed graph t.tree.ids (fun k mem =>
    (HandledPrimMST.exact_forest graph _ k).mp (ReferenceOwnerRadii.named_in_selected t.valid mem))
    (fun k => (flip (all (graph.edge k).x)).append (all (graph.edge k).y)) i
  have injective : Function.Injective (originals p pos).get := by
    intro x y eq
    rw [NativeLargeAuxiliary.id_at,NativeLargeAuxiliary.id_at] at eq
    exact ((List.nodup_finRange _).filter _).get_inj_iff.mp eq
  have nd : (treeRows p pos).Nodup := (List.nodup_finRange _).filter _
  have bound := (nd.map injective).length_le_of_subset (l₂:=t.tree.ids) (by
    rintro i hi
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp hi
    exact (iff _).mpr ((HandledPrimMST.exact_forest graph _ _).mp ((stored p pos r).mp member)))
  have exactly := named_size t.valid
  rw [t.allSites,Finset.card_univ,Fintype.card_fin] at exactly
  simp only [List.length_map] at bound
  unfold size; omega

private theorem packedStep {d : Dart m} {x y : V p} (mem : d.1∈kept p)
    (left : tail (Q p) d=x) (right : head (Q p) d=y) :
    ∃r∈treeRows p pos,LocalArms.Uses (raw p pos) x r y ∧ ((raw p pos).get r).weight=(es.get d.1).weight := by
  obtain ⟨alive,free⟩ := NativeLargeAuxiliary.tree_row p pos mem
  obtain ⟨r,_,atR⟩ := NativeLargeAuxiliary.present p pos alive
  have read := NativeLargeAuxiliary.row p pos r
  simp only [atR,free,add_zero] at read
  refine ⟨r,(stored p pos r).mpr (atR.symm ▸ mem),⟨_,rfl,rfl,?_⟩,congrArg OriginalOutput.Edge.weight read⟩
  rw [read]
  obtain ⟨i,way⟩ := d
  cases way
  · exact .inl ⟨left,right⟩
  · exact .inr ⟨right,left⟩

theorem reaches (x : V p) : Path (Step (raw p pos) (treeRows p pos) (fun _ => True)) (root p) x := by
  apply (HandledPrimMST.spanning (Q p) (ReferenceMarkedForest.first_connected es p.marked.get s conn) (root p) x).mono
  rintro a b ⟨d,mem,left,right⟩
  obtain ⟨r,keep,hop,_⟩ := packedStep p pos mem left right
  exact ⟨r,keep,hop,trivial⟩

theorem minimax (r : Row p pos) :
    Path (Step (raw p pos) (treeRows p pos) (·≤((raw p pos).get r).weight)) ((raw p pos).get r).left ((raw p pos).get r).right := by
  let graph := Q p
  let i := (originals p pos).get r
  let c := ReferenceMarkedForest.first_connected es p.marked.get s conn
  let run := HandledPrimMST.four graph c
  have walk := HandledPrimMST.spanning graph c (graph.edge i).x (graph.edge i).y
  have cheap := MSTCutReplacement.replacement graph run.kept.toFinset i (fun k mem => run.witnessed k (List.mem_toFinset.mp mem))
    (walk.mono (fun ⟨d,k,x,y⟩ => ⟨d,List.mem_toFinset.mpr k,x,y⟩))
  rw [NativeLargeAuxiliary.row]
  apply cheap.mono
  rintro x y ⟨d,mem,src,dst⟩
  obtain ⟨inside,order⟩ := Finset.mem_filter.mp mem
  obtain ⟨id,selected,step,unpaid⟩ := packedStep p pos (List.mem_toFinset.mp inside) src dst
  change toLex ((es.get d.1).weight,d.1)≤toLex ((es.get i).weight,i) at order
  have low : (es.get d.1).weight≤(es.get i).weight := by
    rcases Prod.Lex.toLex_le_toLex.mp order with l|⟨e,_⟩
    · exact l.le
    · exact e.le
  exact ⟨id,selected,step,unpaid ▸ low.trans (le_add_of_nonneg_right zero_le)⟩

def old (x : V p) := (ReferenceMarkedForest.dense (initialName p.marked.get s)).roots.get x

theorem ordinary (x : Fin n) (away : site p x≠root p) : p.marked.get x=false ∧ old p (site p x)=x := by
  have free : p.marked.get x=false := by
    by_contra! flag
    apply away
    exact (ReferenceMarkedForest.number_eq _ _ _).mpr (by simp [initialName,flag,NativeLargePivots.source p])
  have value := ReferenceMarkedForest.number_rep (initialName p.marked.get s) x
  exact ⟨free,by simpa [old,site,ReferenceMarkedForest.initialNumber,initialName,free] using value⟩

private theorem restore (x : V p) (away : x≠root p) : p.marked.get (old p x)=false ∧ site p (old p x)=x := by
  obtain ⟨u,eq⟩ := ReferenceMarkedForest.number_surjective (initialName p.marked.get s) x
  have here : site p u=x := eq
  have non := ordinary p u (fun equal => away (here.symm.trans equal))
  rw [←here,non.2]; exact ⟨non.1,rfl⟩

private theorem projected {x y : V p} (e : Step (raw p pos) (treeRows p pos) (fun _ => True) x y)
    (nx : x≠root p) (ny : y≠root p) : NativeLargePivots.Step p (old p x) (old p y) := by
  obtain ⟨r,selected,⟨_,read,_,ways⟩,_⟩ := e
  obtain rfl := Option.some.inj read
  let i := (originals p pos).get r
  have kept := NativeLargeOwners.first_subset p i ((stored p pos r).mp selected)
  rw [NativeLargeAuxiliary.row] at ways
  rcases ways with ⟨a,b⟩|⟨a,b⟩
  · change site p (es.get i).left=x at a
    change site p (es.get i).right=y at b
    have l := ordinary p (es.get i).left (fun e => nx (a.symm.trans e))
    have h := ordinary p (es.get i).right (fun e => ny (b.symm.trans e))
    rw [←a,←b,l.2,h.2]
    exact ⟨(i,false),kept,rfl,rfl,l.1,h.1⟩
  · change site p (es.get i).left=y at a
    change site p (es.get i).right=x at b
    have l := ordinary p (es.get i).left (fun e => ny (a.symm.trans e))
    have h := ordinary p (es.get i).right (fun e => nx (b.symm.trans e))
    rw [←b,←a,h.2,l.2]
    exact ⟨(i,true),kept,rfl,rfl,h.1,l.1⟩

theorem branch (x : V p) (away : x≠root p) :
    ∃G : List (V p),G.length<NativeLargePivots.limit n ∧ ∀y,Path
      (fun u v => Step (raw p pos) (treeRows p pos) (fun _ => True) u v ∧ u≠root p ∧ v≠root p) x y → y∈G := by
  obtain ⟨G,small,cover⟩ := NativeLargePivots.branch p (old p x) (restore p x away).1
  refine ⟨G.map (site p),by simpa using small,fun y walk => ?_⟩
  have lift {u v} (w : Path (fun a b => Step (raw p pos) (treeRows p pos) (fun _ => True) a b ∧ a≠root p ∧ b≠root p) u v) :
      Path (NativeLargePivots.Step p) (old p u) (old p v) ∧ (u≠root p → v≠root p) := by
    induction w with
    | nil => exact ⟨.nil _,id⟩
    | cons e _ ih => exact ⟨.cons (projected p pos e.1 e.2.1 e.2.2) ih.1,fun _ => ih.2 e.2.2⟩
  have parts := lift walk
  exact List.mem_map.mpr ⟨old p y,cover _ parts.1,(restore p y (parts.2 away)).2⟩

def original : NativeSmallBranchInput.Input (size p) (NativeLargeAuxiliary.ids p pos).length (NativeLargePivots.limit n) :=
  ⟨raw p pos,root p,treeRows p pos,count p pos,reaches p pos,minimax p pos,branch p pos⟩

def input := NativeSmallBranchPairs.pack (original p pos)

end UndirectedSSSP.NativeAuxiliaryForest
