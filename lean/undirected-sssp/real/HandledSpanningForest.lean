import SpanningForest
import HandledPrimFourCost
import BandSites
import LocalArms

/-! Actual handled four-pass minimum spanning forests for disconnected
nonnegative multigraphs. The dense mask drops the auxiliary star, preserves
input IDs and supports every downward-closed price predicate. -/
noncomputable section
namespace UndirectedSSSP.HandledSpanningForest
open scoped NNReal
open OriginalSSSP (Edges)
open OriginalOutput (Incident)
open Bottleneck (Path)
variable {n m : Nat}

private def star (es : Edges n m) (cap : ℝ≥0) (i : Fin (m+n)) : Kruskal.Edge (Fin (n+1)) ℝ≥0 :=
  Fin.addCases (fun j => ⟨(es.get j).left.castSucc,(es.get j).weight,(es.get j).right.castSucc⟩)
    (fun x => ⟨Fin.last n,cap,x.castSucc⟩) i

def graph (es : Edges n m) := TruncatedPrim.tagged (star es (SpanningForest.cap es))

def raw (es : Edges n m) := (HandledPrimMST.four (graph es) (SpanningForest.connected es)).kept

def selected (es : Edges n m) : List (Fin m) :=
  let flags := MSTTreeBuilder.flagIds (m+n) (raw es)
  (List.finRange m).filter (fun i => flags.get (Fin.castAdd n i))

theorem mem_iff (es : Edges n m) (i : Fin m) : i∈selected es ↔ i∈PermanentBands.handles es := by
  have raw_eq : Fin.castAdd n i∈raw es ↔ Fin.castAdd n i∈SpanningForest.rawIds es := by
    exact (HandledPrimMST.exact_forest (SpanningForest.graph es) (SpanningForest.connected es) _).trans
      (((ForestCuts.prim (SpanningForest.graph es) (SpanningForest.connected es) (Nat.zero_lt_succ n)).1 _).symm)
  have flags := MSTTreeBuilder.flagged (raw es) (Fin.castAdd n i)
  have spec := (SpanningForest.exact_forest es).1
  have same : i∈SpanningForest.ids es ↔ i∈PermanentBands.handles es := by
    simpa only [List.mem_toFinset] using (show i∈(SpanningForest.ids es).toFinset ↔
      i∈(PermanentBands.handles es).toFinset by rw [spec])
  rw [selected,List.mem_filter]
  exact (and_iff_right (FiniteMetric.member_range i)).trans
    (flags.trans (raw_eq.trans ((SpanningForest.projected es i).symm.trans same)))

theorem size (es : Edges n m) : (selected es).length≤n := by
  have nodup : (selected es).Nodup := (List.nodup_finRange m).filter _
  have subset : (selected es).toFinset⊆(PermanentBands.handles es).toFinset := by
    intro i found
    exact List.mem_toFinset.mpr ((mem_iff es i).mp (List.mem_toFinset.mp found))
  calc
    _ = (selected es).toFinset.card := (List.toFinset_card_of_nodup nodup).symm
    _ ≤ _ := Finset.card_le_card subset
    _ ≤ (PermanentBands.handles es).length := List.toFinset_card_le _
    _ ≤ n := BandSites.tree_size es

def work (es : Edges n m) := HandledPrimFourCost.fourWork (graph es) (SpanningForest.connected es)

theorem prim_work (es : Edges n m) : work es≤1000*(m+n+(n+1)*Accounting.L (n+1)) :=
  HandledPrimFourCost.fourWork_le _ _

def Step (es : Edges n m) (allow : ℝ≥0 → Prop) (x y : Fin n) :=
  ∃ i, i∈selected es ∧ LocalArms.Uses es x i y ∧ allow (es.get i).weight

theorem threshold (es : Edges n m) (allow : ℝ≥0 → Prop)
    (down : ∀ {u v},u≤v → allow v → allow u) {x y : Fin n} :
    Path (Step es allow) x y ↔
      Path (fun a b => ∃ i, LocalArms.Uses es a i b ∧ allow (es.get i).weight) x y := by
  constructor
  · exact Path.mono (fun ⟨i,_,inc,ok⟩ => ⟨i,inc,ok⟩)
  · intro p
    apply p.replace
    rintro a b ⟨i,inc,ok⟩
    have path := PermanentBands.tree_threshold es (es.get i).weight
      (.cons ⟨i,_,inc,le_rfl⟩ (.nil _))
    apply path.mono
    rintro u v ⟨j,w,⟨e,look,weight,ends⟩,le⟩
    by_cases mem : j∈PermanentBands.handles es
    · have eq : es.get j=e := by simpa [PhysicalSpanner.mask,mem] using look
      subst e
      exact ⟨j,(mem_iff es j).mpr mem,⟨_,rfl,rfl,ends⟩,down (weight.symm ▸ le) ok⟩
    · simp [PhysicalSpanner.mask,mem] at look

end UndirectedSSSP.HandledSpanningForest
