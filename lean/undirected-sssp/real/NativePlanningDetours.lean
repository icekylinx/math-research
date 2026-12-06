import NativePlanningRoutes
import NativeNearComponents

/-! Keep each original numbered planning row if its weight is at most
its scaled physical MST detour. All scaled root distances are cached
once per vertex. The row test uses one actual LCA and three additions. -/
noncomputable section
namespace UndirectedSSSP.NativePlanningDetours
open scoped NNReal
open OriginalSSSP (Edges)
open MSTTreeBuilder (Named Good)
open LocalArms (Uses Price physical)
open TruncatedPrim (Connected)
open PathBound (Weighted)
variable {n m : Nat} (es : Edges n m)
structure Cache (n m : Nat) where
  t : Named n m
  index : IndexedLCA.Index n m
  scaled : Vector ℝ≥0 n

def prepare (t : Named n m) (j : Nat) : Cache n m :=
  ⟨t,IndexedLCA.build t,(NativePlanningDepths.table es t).map (NativeNearComponents.twice j)⟩

def test (a : Cache n m) (e : OriginalOutput.Edge (Fin n) ℝ≥0) :=
  let u := IndexedLCA.query a.t a.index e.left e.right
  let z := a.scaled.get u
  decide (e.weight+(z+z)≤a.scaled.get e.left+a.scaled.get e.right)

def flags (a : Cache n m) := es.map (test a)

theorem scaled {t : Named n m} (good : EulerAncestors.Proper t) (j : Nat) {x : Fin n} (here : x∈t.sites) :
    (prepare es t j).scaled.get x=(2:ℝ≥0)^j*NativePlanningDepths.value es t x := by
  have read : (prepare es t j).scaled.get x=NativeNearComponents.twice j ((NativePlanningDepths.table es t).get x) := Vector.getElem_map _ x.isLt
  rw [read,NativeNearComponents.twice_eq,NativePlanningDepths.read es good here]

theorem exact_test {t : Named n m} {ids : List (Fin m)} (ok : Good (OriginalLocal.tagged es) ids t) (j : Nat) (i : Fin m)
    (l : (es.get i).left∈t.sites) (r : (es.get i).right∈t.sites) :
    ∃d : ℝ≥0,Weighted (NativePlanningRoutes.Kept es ids) (es.get i).left (es.get i).right (d:ℝ) ∧
      ((flags es (prepare es t j)).get i=true ↔ (es.get i).weight≤2^j*d) := by
  let x := (es.get i).left
  let y := (es.get i).right
  let u := IndexedLCA.query t (IndexedLCA.build t) x y
  have pivot := IndexedLCA.original ok l r
  have um : u∈t.sites := (EulerAncestors.supports pivot.1).1
  obtain ⟨d,dist,path⟩ := NativePlanningRoutes.detour es ok x y l r
  change (NativePlanningDepths.value es t u+NativePlanningDepths.value es t u)+d=NativePlanningDepths.value es t x+NativePlanningDepths.value es t y at dist
  let c := prepare es t j
  have sum : (c.scaled.get u+c.scaled.get u)+2^j*d=c.scaled.get x+c.scaled.get y := by
    rw [scaled es (EulerAncestors.from_graph ok) j um,scaled es (EulerAncestors.from_graph ok) j l,scaled es (EulerAncestors.from_graph ok) j r]
    simpa only [mul_add] using congrArg ((2:ℝ≥0)^j*·) dist
  have read : (flags es c).get i=test c (es.get i) := Vector.getElem_map _ i.isLt
  refine ⟨d,path,?_⟩
  rw [read]
  change decide ((es.get i).weight+(c.scaled.get u+c.scaled.get u)≤c.scaled.get x+c.scaled.get y)=true ↔ _
  rw [decide_eq_true_eq,←sum,add_comm (es.get i).weight,add_le_add_iff_left]

variable (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
def original (j : Nat) :=
  let mst := NativeLocalGatePass.tree es conn s
  flags es (prepare es mst.tree j)

theorem route (j : Nat) (i : Fin m) {x y : Fin n} (inc : Uses es x i y) :
    ∃d : ℝ≥0,Weighted (physical es) x y (d:ℝ) ∧
      ((original es conn s j).get i=true ↔ (es.get i).weight≤2^j*d) := by
  let t := NativeLocalGatePass.tree es conn s
  have all (x : Fin n) : x∈t.tree.sites := t.allSites ▸ Finset.mem_univ x
  obtain ⟨d,w,kept⟩ := exact_test es t.valid j i (all _) (all _)
  obtain ⟨e,read,_,ways⟩ := inc
  obtain rfl := Option.some.inj read
  rcases ways with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨d,NativePlanningRoutes.original es w,kept⟩
  · have reverse {x y : Fin n} {a : ℝ} (e : physical es x a y) : physical es y a x := by
      obtain ⟨i,inc,c⟩ := e; exact ⟨i,inc.reverse,c⟩
    exact ⟨d,PaddedBalls.reverse_walk (edge:=physical es) (fun e => reverse e) (NativePlanningRoutes.original es w),kept⟩

theorem survives (j : Nat) {C : ℝ} (bounded : C≤2^j) (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat)
    (used : ∀i<N,Uses es (v i) (id i) (v (i+1))) (protectedWord : LocalWords.Protected es v id N C)
    {i : Nat} (present : i<N) : (original es conn s j).get (id i)=true := by
  obtain ⟨d,path,exact⟩ := route es conn s j (id i) (used i present)
  have keep := protectedWord i 1 (by omega) d path
  simp only [RadialPaths.total,Nat.add_zero,zero_add] at keep
  apply exact.mpr
  exact_mod_cast keep.trans (mul_le_mul_of_nonneg_right bounded (NNReal.coe_nonneg d))

theorem setup (j : Nat) :
    NativePlanningDepths.additions (NativeLocalGatePass.tree es conn s).tree+n*j+1=n*(j+1) := by
  let t := NativeLocalGatePass.tree es conn s
  have init := (NativePlanningDepths.visits es (EulerAncestors.from_graph t.valid) 0).2
  rw [t.allSites,Finset.card_univ,Fintype.card_fin] at init
  change NativePlanningDepths.additions t.tree+n*j+1=n*(j+1)
  rw [Nat.mul_succ]; omega

end UndirectedSSSP.NativePlanningDetours
