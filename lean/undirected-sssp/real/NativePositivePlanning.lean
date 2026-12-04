import NativeCenterMask
import NativeMergePointers

/-! Positive local planning graphs after filtering by the inherited atom
anchor and contracting zero edges. Dense vertex names and surviving
parallel rows come from the physical input arrays. An inverse array
returns the packed position of an original row in constant time. -/
noncomputable section
namespace UndirectedSSSP.NativePositivePlanning
open scoped NNReal
open OriginalSSSP (Edges)
open ExecutableFrontend (SourceMask fixedPoints inputGraph)
open OriginalOutput (OriginalWalk Incident)
variable {n m : Nat} {es : Edges n m} {s : Fin n} (mask : SourceMask es s)
abbrev Size := (fixedPoints mask.projection).length
abbrev site (x : Fin n) : Fin (Size mask) := mask.addresses.owner x
abbrev Id := Fin mask.pack.size

def edges : Edges (Size mask) mask.pack.size := mask.pack.rows.map Prod.snd

theorem edge (i : Id mask) : (edges mask).get i=mask.pack.edge i := Vector.getElem_map _ i.isLt

theorem positive (i : Id mask) : 0<((edges mask).get i).weight := by
  rw [edge]
  exact lt_of_le_of_ne zero_le (Ne.symm (mask.retained_nonzero (mask.pack.edge_at i)))

theorem connected : TruncatedPrim.Connected (OriginalLocal.tagged (edges mask)) := by
  have input : NativeGrid.record (edges mask)=mask.pack.numerical := by
    funext i; unfold NativeGrid.record; rw [edge]; rfl
  rw [OriginalLocal.tagged,input]
  exact mask.numerical_connected

def inverse :=
  let pairs := mask.pack.rows
  NativeMergePointers.scatter (List.ofFn (fun i : Id mask => ((pairs.get i).1,i)))

theorem address (i : Id mask) : (inverse mask).get (mask.pack.originalId i)=some i := by
  apply NativeMergePointers.scatter_read
  · exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · intro j has
    obtain ⟨b,eq⟩ := List.mem_ofFn.mp has
    obtain ⟨n,k⟩ := Prod.mk.inj eq
    exact k ▸ mask.pack.increasing.injective n

theorem kept (i : Fin m) (live : mask.active (es.get i).left) (apart : site mask (es.get i).left≠site mask (es.get i).right) :
    ∃j,(inverse mask).get i=some j ∧ mask.pack.originalId j=i ∧ (edges mask).get j=⟨site mask (es.get i).left,site mask (es.get i).right,(es.get i).weight⟩ := by
  let e : OriginalOutput.Edge (Fin (Size mask)) ℝ≥0 := ⟨site mask (es.get i).left,site mask (es.get i).right,(es.get i).weight⟩
  obtain ⟨j,eq⟩ := (mask.pack.complete i e).mp ((mask.retained_iff i e).mpr ⟨live,apart,rfl⟩)
  have id : mask.pack.originalId j=i := congrArg Prod.fst eq
  exact ⟨j,id ▸ address mask j,id,(edge mask j).trans (congrArg Prod.snd eq)⟩

theorem fiber {x y : Fin n} (hx : mask.active x) (hy : mask.active y) (same : site mask x=site mask y) :
    OriginalWalk (inputGraph es) x y 0 := by
  have eq := (mask.addresses.owner_iff x y).mp same
  have together : ExecutableFrontend.zeroRepresentative es x=ExecutableFrontend.zeroRepresentative es y := by
    simpa only [SourceMask.projection,ite_eq_left hx,ite_eq_left hy] using eq
  exact (ExecutableFrontend.zeroRepresentative_iff (fun _ _ => add_eq_zero.mp) es x y).mp together

theorem active_edge {x y : Fin n} {i : Fin m} (used : LocalArms.Uses es x i y) (old : mask.active x) : mask.active y :=
  mask.edge_forward old used

theorem lifted_row {u v : Fin (Size mask)} {j : Id mask} (inc : LocalArms.Uses (edges mask) u j v) :
    let i := mask.pack.originalId j
    ∃x y,mask.active x ∧ mask.active y ∧ site mask x=u ∧ site mask y=v ∧
      LocalArms.Uses es x i y ∧ (es.get i).weight=((edges mask).get j).weight := by
  let i := mask.pack.originalId j
  let e := es.get i
  obtain ⟨on,_,saved⟩ := (mask.retained_iff i (mask.pack.edge j)).mp (mask.pack.edge_at j)
  have inRow : LocalArms.Uses es e.left i e.right := ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  have right := active_edge mask inRow on
  have eq := (edge mask j).trans saved
  obtain ⟨_,read,_,way⟩ := inc
  obtain rfl := Option.some.inj read
  rw [eq] at way
  have weight : e.weight=((edges mask).get j).weight := (congrArg OriginalOutput.Edge.weight eq).symm
  rcases way with ⟨src,dst⟩|⟨src,dst⟩
  · exact ⟨e.left,e.right,on,right,src,dst,inRow,weight⟩
  · exact ⟨e.right,e.left,right,on,dst,src,inRow.reverse,weight⟩

theorem lift {u v : Fin (Size mask)} {c : ℝ} (walk : PathBound.Weighted (LocalArms.physical (edges mask)) u v c) :
    ∀{x y : Fin n},mask.active x → mask.active y → site mask x=u → site mask y=v →
      ∃d : ℝ≥0,(d:ℝ)=c ∧ OriginalWalk (inputGraph es) x y d := by
  induction walk with
  | nil =>
    intro x y xa ya xx yy
    exact ⟨0,rfl,fiber mask xa ya (xx.trans yy.symm)⟩
  | @cons u v z w c e _ ih =>
    intro x y xa ya xx yy
    obtain ⟨j,inc,price⟩ := e
    obtain ⟨a,b,ha,hb,src,dst,physical,same⟩ := lifted_row mask inc
    obtain ⟨g,cost,rest⟩ := ih hb ya dst yy
    have pre := fiber mask xa ha (xx.trans src.symm)
    have hop := OriginalOutput.Walk.snoc pre physical trivial
    have full := hop.append rest
    refine ⟨(es.get (mask.pack.originalId j)).weight+g,?_,?_⟩
    · rw [NNReal.coe_add,cost,same,←price]
    · simpa only [zero_add] using full

end UndirectedSSSP.NativePositivePlanning
