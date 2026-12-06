import NativeSmallBranchTree
import NativeBareAncestry

/-! Root-distance intervals for the actual input to the small-branch
evaluator. A single marked traversal produces the tables. The branch
bound counts distinct nonroot vertices on each emitted source trail. -/

noncomputable section
namespace UndirectedSSSP.NativeSmallBranchMetrics
open scoped NNReal
open NativeSmallBranchInput (Input Step)
open ReferenceFineMetrics (Entry Trail)
open LocalArms (Uses)
open Bottleneck (Path)
variable {n m h : Nat} (P : Input n m h)

def mark (x : Fin n) := decide (x=P.source)

def table :=
  let raw := ReferenceFineMetrics.table P.edges P.retained (mark P)
  raw.map (fun r => r.getD (ReferenceFineMetrics.seed ⟨⟨P.source,none,0⟩,P.source⟩))

def radius (x : Fin n) := ((table P).get x).radius
def length (x : Fin n) := ((table P).get x).length

theorem read (x : Fin n) : (ReferenceFineMetrics.table P.edges P.retained (mark P)).get x=some ((table P).get x) := by
  have reaches (y : Fin n) : ∃r,mark P r=true ∧
      TruncatedPrim.Walk (ReferenceMarkedForest.graph P.edges) P.retained y r := by
    refine ⟨P.source,by simp [mark],Kruskal.reverse_path ?_ (NativeSmallBranchInput.walks P y)⟩
    rintro a b ⟨⟨i,d⟩,held,src,dst⟩
    exact ⟨(i,!d),held,by cases d <;> exact dst,by cases d <;> exact src⟩
  obtain ⟨r,found⟩ := ReferenceFineMetrics.table_complete _ _ _ reaches x
  have val : ((table P).get x) = ((ReferenceFineMetrics.table P.edges P.retained (mark P)).get x).getD _ := Vector.getElem_map _ x.isLt
  rw [val,found]
  rfl

theorem traced (x : Fin n) : ((table P).get x).item.record.site=x ∧ ((table P).get x).item.host=P.source ∧
    ∃vs ds,Trail P.edges P.retained (mark P) ((table P).get x) vs ds ∧ vs.Nodup := by
  obtain ⟨_,atX,vs,ds,path,nd⟩ := ReferenceFineMetrics.table_read (read P x)
  exact ⟨atX,by simpa only [mark,decide_eq_true_eq] using path.marked,vs,ds,path,nd⟩

def Branch (x y : Fin n) := Step P.edges P.retained (fun _ => True) x y ∧ x≠P.source ∧ y≠P.source

private theorem ancestors {r vs ds} (t : Trail P.edges P.retained (mark P) r vs ds) :
    ∃xs : List (Fin n),vs=xs++[r.item.host] ∧ ∀x∈xs,x≠P.source ∧ Path (Branch P) r.item.record.site x := by
  induction t with
  | root => exact ⟨[],rfl,by simp⟩
  | @step prev verts edges x i old row keep free ih =>
    obtain ⟨xs,listed,paths⟩ := ih
    have nx : x≠P.source := by simpa [mark] using free
    refine ⟨x::xs,congrArg (x::·) listed,?_⟩
    intro v here
    rcases List.mem_cons.mp here with rfl|prior
    · exact ⟨nx,.nil _⟩
    · obtain ⟨rest,head⟩ := old.head
      have prevMem : prev.item.record.site∈xs := by
        cases xs with
        | nil => contradiction
        | cons a rest =>
          exact (List.cons.inj (listed.symm.trans head)).1 ▸ List.mem_cons_self
      exact ⟨(paths v prior).1,.cons ⟨⟨i,keep,row.reverse,trivial⟩,nx,(paths _ prevMem).1⟩ (paths v prior).2⟩

theorem depth (x : Fin n) : ((table P).get x).item.record.depth≤h := by
  obtain ⟨atX,_,vs,ds,path,nd⟩ := traced P x
  obtain ⟨xs,eq,body⟩ := ancestors P path
  have count := path.depth.2
  rw [eq,List.length_append,List.length_singleton] at count
  by_cases empty : xs=[]
  · simp [empty] at count
    omega
  · have present : ((table P).get x).item.record.site∈xs := by
      obtain ⟨tail,hd⟩ := path.head
      cases xs with
      | nil => contradiction
      | cons a rest => exact (List.cons.inj (eq.symm.trans hd)).1 ▸ List.mem_cons_self
    obtain ⟨group,strict,inside⟩ := P.branch _ (body _ present).1
    have bound := (List.nodup_append.mp (eq ▸ nd)).1.length_le_of_subset (l₂:=group)
      (fun _ mem => inside _ (body _ mem).2)
    omega

theorem span (x : Fin n) : radius P x≤length P x ∧ length P x≤(h:ℝ≥0)*radius P x := by
  obtain ⟨_,_,_,_,w,_⟩ := traced P x
  have lo {r vs ds} (t : Trail P.edges P.retained (mark P) r vs ds) : r.radius≤r.length := by
    induction t with
    | root => rfl
    | step _ _ _ _ ih => exact max_le (ih.trans (le_add_of_nonneg_right zero_le)) (le_add_of_nonneg_left zero_le)
  have dep : (((table P).get x).item.record.depth:ℝ≥0)≤(h:ℝ≥0) := by exact_mod_cast depth P x
  exact ⟨lo w,w.length_le.trans (mul_le_mul_of_nonneg_right dep zero_le)⟩

theorem brackets {x : Fin n} {d : ℝ≥0} (best : OriginalOutput.IsDistance (OriginalSSSP.Graph P.edges) P.source x d) :
    radius P x≤d ∧ d≤length P x := by
  obtain ⟨site,host,_,_,w,nd⟩ := traced P x
  exact NativeFundamentalPrices.distances w nd (NativeSmallBranchTree.cuts P) (host.symm ▸ site.symm ▸ best)

end UndirectedSSSP.NativeSmallBranchMetrics
