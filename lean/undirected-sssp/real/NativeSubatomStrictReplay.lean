import NativeSubatomPositiveCertificate

/-! At a retained parent, every earlier descendant of strictly smaller
rounded height has true price below that parent's height. In the other
direction, every path of strictly cheap true events has a path of
strictly cheap rounded retained links, including paths leaving a
particular parent. These two facts identify its service children. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomStrictReplay
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link Arc)
open NativeSubatomPhysicalForest (Row Branch source rows forest)
open NativeSubatomPricedForest (fee item zone)
open NativeSubatomMergeEdges (events Point real)
open NativeSubatomIsolatedReplay (priced tails)
open NativeSubatomReplayExchange (Step kept)
open NativeLocalGatePass (Price)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "src" => source es conn s j
local notation "R" => Row es conn s j
local notation "H" => fee es conn s j
local notation "E" => rows es conn s j
local notation "F" => forest es conn s j
local notation "raw" => events es conn s j

def cut (h : ℝ≥0) (p : Price) := decide (p<(h:Price))

theorem down (h : ℝ≥0) {a b : Price} (le : a≤b) (low : cut h b=true) : cut h a=true :=
  decide_eq_true (le.trans_lt (of_decide_eq_true low))

theorem finite (h : ℝ≥0) : cut h ⊤=false := decide_eq_false (not_top_lt)

theorem bridge {x y h} (one : Arc raw (·<h) x y) : Step E (fun a => H a<h) x y := by
  obtain ⟨r,orig,lo,ends⟩ := one
  obtain ⟨z,stored⟩ := NativeSubatomEventStream.covers es conn s j r orig
  obtain ⟨i,read⟩ := List.mem_iff_get.mp stored
  change (src).get i=(r,z) at read
  let a : R := ⟨((src).get i).1.tail,((src).get i).1.head,i,i.val⟩
  have source_ : a∈E := List.mem_ofFn.mpr ⟨i,rfl⟩
  have hi : z≤r.height := by
    rcases (NativeSubatomEventStream.source es conn s j _ stored).2 with ⟨l,b⟩|⟨b,_⟩
    · change r.height=0 at l
      change z=0 at b
      rw [l,b]
    · exact b
  refine ⟨a,source_,?_,?_⟩
  · change ((src).get i).2<h
    rw [read];exact hi.trans_lt lo
  · simpa only [a,read] using ends

theorem recover (h : ℝ≥0) {x y} (w : Path (Arc raw (·<h)) x y) :
    Path (Step (kept E) (fun a => H a<h)) x y :=
  (NativeSubatomPricedForest.cuts es conn s j (·<h) (fun le less => le.trans_lt less) _ _).mpr (w.mono (fun one => bridge es conn s j one))

theorem names (h : ℝ≥0) {x y : Fin (4*n)} (same : NativeSubatomCutOrder.name es conn s j (cut h) x=NativeSubatomCutOrder.name es conn s j (cut h) y) :
    Path (Step (kept E) (fun a => H a<h)) (real x) (real y) := by
  have p := (NativeSubatomMergeCuts.exact es conn s j (cut h) (down h) (finite h) x y).mpr same
  apply recover es conn s j h (p.mono ?_)
  rintro _ _ ⟨e,mem,cheap,dirs⟩
  exact ⟨e,mem,WithTop.coe_lt_coe.mp (of_decide_eq_true cheap),dirs⟩

theorem reflected (l r : Branch es conn s j) (q : R) (joined : (Tree.join l q r).Joined)
    (order : (Tree.join l q r).Ordered) (sub : (Tree.join l q r).links⊆E)
    (a : R) (mem : a∈(Tree.join l q r).links) (smaller : H a<H q) : ((src).get a.id).1.height<H q := by
  let t := Tree.join l q r
  have all (e : R) (occurs : e∈t.links) : e.height<q.height+1 := by
    rcases List.mem_cons.mp occurs with rfl|child
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_le (order.2.2 e child)
  have qmem := sub (a:=q) List.mem_cons_self
  have bounds := NativeSubatomPricedForest.controls es conn s j q qmem
  have w := NativeForestLinkCuts.connect t joined (q.height+1) all q.tail a.tail
    (List.mem_append_left _ joined.1) (tails t joined a mem)
  have owns := NativeSubatomIsolatedReplay.travel (zone es conn s j q)
    (fun e seen h => (bounds.2 e (sub seen) (Nat.le_of_lt_succ h)).1) w bounds.1
  obtain ⟨inout,away⟩ := NativeSubatomPricedForest.guarded es conn s j a q (sub mem) qmem (Nat.le_of_lt_succ (all a mem))
  have tail := (NativeSubatomPricedForest.registered es conn s j a (sub mem)).1
  have small : (item es conn s j a.id).2.2<(item es conn s j q.id).2.2 := by
    simp only [NativeSubatomPricedForest.actual];exact smaller
  have reflected := (away (tail ▸ owns)).2 small
  simpa only [NativeSubatomPricedForest.actual,fee] using reflected

end UndirectedSSSP.NativeSubatomStrictReplay
