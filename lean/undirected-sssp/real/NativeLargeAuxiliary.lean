import NativeLargePrices
import NativeLargeOwnerPaths
import NativeRetainedCosts

/-! The actual positive auxiliary graph after the large local radial
test. Pivots are identified and every qualifying original row is
numbered before parallel rows compete. The selected owner forest
connects this graph and all its genuine arms have zero correction. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeAuxiliary
open scoped NNReal
open OriginalSSSP (Edges)
open NativeLargePivots (Stage)
open NativeLargeOwners (arms kept)
open OriginalOutput (OriginalWalk)
open LocalArms (Uses)
open TruncatedPrim (Connected Dart Walk eligible tail head)
open ReferenceMarkedForest (initialName initialNumber)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)

abbrev V := ReferenceMarkedForest.Slot (initialName p.marked.get s)
abbrev site := initialNumber p.marked.get s
def ids :=
  let allowed := NativeLargePrices.radial p pos
  (List.finRange m).filter allowed.get
abbrev Row := Fin (ids p pos).length
def originals : Vector (Fin m) (ids p pos).length := ⟨(ids p pos).toArray,by simp⟩
theorem id_at (r : Row p pos) : (originals p pos).get r=(ids p pos).get r := by simp [originals,Vector.get]
def inverse :=
  let rows := originals p pos
  NativeMergePointers.scatter (List.ofFn (fun r : Row p pos => (rows.get r,r)))

theorem position (r : Row p pos) : (inverse p pos).get ((originals p pos).get r)=some r := by
  apply NativeMergePointers.scatter_read
  · exact List.mem_ofFn.mpr ⟨r,rfl⟩
  · intro u mem
    obtain ⟨t,eq⟩ := List.mem_ofFn.mp mem
    obtain ⟨atT,rfl⟩ := Prod.mk.inj eq
    rw [id_at,id_at] at atT
    exact ((List.nodup_finRange _).filter _).get_inj_iff.mp atT

theorem present {i : Fin m} (yes : (NativeLargePrices.radial p pos).get i=true) :
    ∃r : Row p pos,(inverse p pos).get i=some r ∧ (originals p pos).get r=i := by
  have listed : i∈ids p pos := List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩
  obtain ⟨b,h,where_⟩ := List.mem_iff_getElem.mp listed
  let r : Row p pos := ⟨b,h⟩
  have eq : (originals p pos).get r=i := (id_at p pos r).trans where_
  exact ⟨r,eq ▸ position p pos r,eq⟩

def raw : Edges (ReferenceMarkedForest.dense (initialName p.marked.get s)).size (ids p pos).length :=
  let data := NativeLargePrices.entries p pos
  let name := site p
  (originals p pos).map (fun i =>
    let e := es.get i
    ⟨name e.left,name e.right,e.weight+(data.get i).correction⟩)

theorem row (r : Row p pos) :
    let i := (originals p pos).get r
    ((raw p pos).get r)=⟨site p (es.get i).left,site p (es.get i).right,(es.get i).weight+((NativeLargePrices.entries p pos).get i).correction⟩ :=
  Vector.getElem_map _ r.isLt

theorem tree_row {i : Fin m} (mem : i∈kept p) :
    (NativeLargePrices.radial p pos).get i=true ∧ ((NativeLargePrices.entries p pos).get i).correction=0 := by
  have original := NativeLargeOwners.first_subset p i mem
  have keep := NativeRetainedCosts.keep p original
  have free := NativeLargePrices.same p pos i (NativeLargeOwnerPaths.constant p i mem)
  exact ⟨(NativeLargePrices.eligible p pos i).mpr ⟨keep,by rw [free,mul_zero]; exact zero_le⟩,free⟩

theorem endpoints {i : Fin m} (yes : (NativeLargePrices.radial p pos).get i=true) {x y}
    (uses : Uses es x i y) :
    ∃r : Row p pos,(originals p pos).get r=i ∧ Uses (raw p pos) (site p x) r (site p y) ∧
      ((raw p pos).get r).weight=(es.get i).weight+((NativeLargePrices.entries p pos).get i).correction := by
  obtain ⟨r,_,atR⟩ := present p pos yes
  obtain ⟨_,read,_,way⟩ := uses
  obtain rfl := Option.some.inj read
  have spec := row p pos r
  rw [atR] at spec
  refine ⟨r,atR,⟨_,rfl,rfl,?_⟩,congrArg OriginalOutput.Edge.weight spec⟩
  rw [spec]
  rcases way with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨congrArg (site p) a,congrArg (site p) b⟩
  · exact .inr ⟨congrArg (site p) a,congrArg (site p) b⟩

theorem root_reach (x y : V p) : Walk (OriginalLocal.tagged (raw p pos)) (List.finRange (ids p pos).length) x y := by
  let g := ReferenceMarkedForest.firstGraph es p.marked.get s
  have route := HandledPrimMST.spanning g (ReferenceMarkedForest.first_connected es p.marked.get s conn) x y
  apply route.mono
  rintro u v ⟨⟨i,side⟩,selected,hx,hy⟩
  obtain ⟨r,_,atR⟩ := present p pos (tree_row p pos selected).1
  have spec := row p pos r
  rw [atR] at spec
  refine ⟨(r,side),List.mem_finRange _,?_,?_⟩
  · cases side <;> simpa [g,ReferenceMarkedForest.firstGraph,ReferenceMarkedForest.graph,TruncatedPrim.quotient,tail,OriginalLocal.tagged,TruncatedPrim.tagged,NativeGrid.record,site,spec] using hx
  · cases side <;> simpa [g,ReferenceMarkedForest.firstGraph,ReferenceMarkedForest.graph,TruncatedPrim.quotient,head,OriginalLocal.tagged,TruncatedPrim.tagged,NativeGrid.record,site,spec] using hy

theorem connected : Connected (OriginalLocal.tagged (raw p pos)) := by
  intro S nonempty proper
  obtain ⟨x,inside⟩ := nonempty
  obtain ⟨y,outside⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr proper)
  have cross {u v} (r : Walk (OriginalLocal.tagged (raw p pos)) (List.finRange (ids p pos).length) u v)
      (lo : u∈S) (hi : v∉S) : ∃d, eligible (OriginalLocal.tagged (raw p pos)) S d := by
    induction r with
    | nil => contradiction
    | @cons u z v e _ ih =>
      by_cases inZ : z∈S
      · exact ih inZ hi
      · obtain ⟨d,_,a,b⟩ := e; exact ⟨d,a ▸ lo,b ▸ inZ⟩
  exact cross (root_reach p pos x y) inside outside

theorem positive (r : Row p pos) : 0<((raw p pos).get r).weight := by
  rw [row]; exact lt_of_lt_of_le (pos _) (le_add_of_nonneg_right zero_le)

end UndirectedSSSP.NativeLargeAuxiliary
