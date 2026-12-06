import NativeOrdinaryHeaderSource
import NativeCertificateMetricCache

/-! A connected ordinary certificate has no shifts or artificial
lengths. Its cached LCA quote itself is the horizontal amount of
a genuine walk. A packet therefore reads the numerical index even
when the Lean witness for the walk is opaque. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryMetricRoads
open scoped NNReal
open NativeMergeHierarchy (Tree Link State Class)
open NativeClockGaps (Route Leg Anchors)
open OriginalSSSP (Edges)
open NativeCertificateGraph (Row entries edges)
open NativeCertificateOrder (start)
open OriginalOutput (Graph)
open PathBound (Weighted)
variable {n m : Nat} {V J : Type} (G : Graph V ℝ≥0 J)

theorem walk (es : Edges n m) (site : Fin n→V) (real_ : ∀i,Nonempty (Route G (site (es.get i).left) (site (es.get i).right) (es.get i).weight))
    {ids : List (Fin m)} {x y : Fin n} {price : ℝ} (travel : Weighted (NativePlanningRoutes.Kept es ids) x y price) :
    ∃z : ℝ≥0,(z:ℝ)=price ∧ Nonempty (Route G (site x) (site y) z) := by
  induction travel with
  | nil x => exact ⟨0,rfl,⟨.point _⟩⟩
  | @cons x y z w v edge rest ih =>
    obtain ⟨i,_,used,cost⟩ := edge
    obtain ⟨row,read,_,direction⟩ := used
    obtain rfl := Option.some.inj read
    obtain ⟨a,ea,⟨tail⟩⟩ := ih
    obtain ⟨head⟩ := real_ i
    refine ⟨(es.get i).weight+a,by rw [NNReal.coe_add,ea];exact congrArg (·+v) cost,?_⟩
    rcases direction with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨head.join tail⟩
    · exact ⟨head.back.join tail⟩

variable {I W : Type} (state : State n I W) (valid : NativeMergeHierarchy.Valid state)
    (fee : Link n I W→ℝ≥0) (site : Fin n→V)
    (real_ : ∀r t,state.trees.get r=some t → ∀e∈t.links,Nonempty (Route G (site e.tail) (site e.head) (fee e)))
    (connected : ∀x y,Class state (fun _ => True) x y)
local notation "forest" => NativeMergeHierarchy.forest state
local notation "rs" => entries forest
local notation "input" => edges fee rs

include connected valid in
theorem whole (base : Fin n) : ∃r t,state.trees.get r=some t ∧ ∀x,x∈t.leaves := by
  obtain ⟨r,t,stored,cut⟩ := connected base base
  have own := (valid.cells r base).mp ⟨t,stored,(Tree.cut_inside _ _ cut).1⟩
  refine ⟨r,t,stored,?_⟩
  intro x
  obtain ⟨u,v,read,paired⟩ := connected base x
  obtain ⟨atBase,atX⟩ := Tree.cut_inside _ _ paired
  obtain rfl := ((valid.cells u base).mp ⟨v,read,atBase⟩).symm.trans own
  obtain rfl := Option.some.inj (read.symm.trans stored)
  exact atX

include valid real_ connected in
theorem quote (x y : Fin n) : Nonempty (Route G (site x) (site y) (NativeCertificateMetricCache.query state valid fee x y)) := by
  obtain ⟨root,t,stored,all⟩ := whole state valid connected x
  let point : Fin (n+1)→V := Fin.lastCases (site (start t).val) site
  have row (i : Fin (rs).length) : Nonempty (Route G (point ((input).get i).left) (point ((input).get i).right) ((input).get i).weight) := by
    rw [NativeCertificateGraph.get]
    obtain ⟨u,inU,desc⟩ := NativeCertificateRetraction.stored forest ((rs).get i) (List.get_mem _ i)
    obtain ⟨r,read⟩ := (NativeMergeHierarchy.mem_forest state u).mp inU
    have rootEq := ((valid.cells r (start u).val).mp ⟨u,read,(start u).property⟩).symm.trans
      ((valid.cells root (start u).val).mp ⟨t,stored,all _⟩)
    obtain rfl := rootEq
    obtain rfl := Option.some.inj (read.symm.trans stored)
    rcases desc with eq|⟨e,inE,eq⟩
    · rw [eq]
      change Nonempty (Route G (point (Fin.last n)) (point (start u).val.castSucc) 0)
      simp only [point,Fin.lastCases_last,Fin.lastCases_castSucc]
      exact ⟨.point _⟩
    · rw [eq]
      change Nonempty (Route G (point e.tail.castSucc) (point e.head.castSucc) (fee e))
      simpa only [point,Fin.lastCases_castSucc] using real_ r u read e inE
  let book := NativeCertificateMetricCache.rooted state valid fee
  have atPoint (v : Fin (n+1)) : v∈book.tree.sites := book.allSites ▸ Finset.mem_univ _
  obtain ⟨z,actual,⟨path⟩⟩ := walk G input point row (NativeTreeMetricIndex.realized input book.valid x.castSucc y.castSucc (atPoint _) (atPoint _))
  have eq : z=NativeCertificateMetricCache.query state valid fee x y := NNReal.eq actual
  rw [←eq]
  simpa only [point,Fin.lastCases_castSucc] using Nonempty.intro path

def roads (pts : Anchors (Fin n) V) (same : ∀x,site x=pts.site x) (flat : ∀x,pts.offset x=0) : ∀a b,Leg G pts a b :=
  let cache := NativeCertificateMetricCache.query state valid fee
  fun a b => ⟨cache a b,by
    rw [←same,←same]
    exact Classical.choice (quote G state valid fee site real_ connected a b),0,by simp [flat]⟩

theorem priced (pts : Anchors (Fin n) V) (same : ∀x,site x=pts.site x) (flat : ∀x,pts.offset x=0) (a b : Fin n) :
    (roads G state valid fee site real_ connected pts same flat a b).cost=(NativeCertificateMetricCache.query state valid fee a b:ℝ) := by
  simp only [roads,Leg.cost,NNReal.coe_zero,add_zero]

end UndirectedSSSP.NativeOrdinaryMetricRoads
