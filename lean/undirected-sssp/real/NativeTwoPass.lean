import HandledSpanningForest
import OriginalLocal

/-! The two-pass local forest primitive. The first pass limits the live
boundary to a logarithmic number of distinct vertices. Its actual quotient
size pays for an unrestricted final pass. Original multigraph IDs are
recovered in a dense mask. -/
noncomputable section
namespace UndirectedSSSP.NativeTwoPass

open scoped NNReal
open Accounting (bits)
open TruncatedPrim (Graph Walk Connected Site)
open HandledPrimMST (State initial advance advance_count)
open HandledPrimFourCost (advanceWork advance_work_le advance_sizes)
open OriginalSSSP (Edges)
variable {n m : Nat} {W : Type*} [LinearOrder W]

def budget (n : Nat) := bits (n+2)

def first (g : Graph n m W) (conn : Connected g) := advance g conn (initial g) (budget n)
def run (g : Graph n m W) (conn : Connected g) := advance g conn (first g conn) n

theorem one (g : Graph n m W) (conn : Connected g) : (run g conn).count≤1 :=
  (advance_count g conn _ n).2 (advance_count g conn _ (budget n)).1

theorem spanning (g : Graph n m W) (conn : Connected g) (x y : Site n) :
    Walk g (run g conn).kept x y := by
  let done := run g conn
  have cap := one g conn
  have eq : done.contract.owner x=done.contract.owner y := by
    apply Fin.ext
    have l := (done.contract.owner x).isLt
    have r := (done.contract.owner y).isLt
    change done.count≤1 at cap
    omega
  have left := done.contract.path x
  rw [eq] at left
  apply left.append (Kruskal.reverse_path _ (done.contract.path y))
  rintro a b ⟨⟨i,d⟩,mem,rfl,rfl⟩
  exact ⟨(i,!d),mem,by cases d <;> rfl,by cases d <;> rfl⟩

theorem correct (g : Graph n m W) (conn : Connected g) (i : Fin m) :
    i∈(run g conn).kept ↔ g.edge i∈Kruskal.forest (TruncatedPrim.input g) := by
  apply ForestCuts.fixed g _ _ (fun _ => spanning g conn _ _) i
  intro j kept
  obtain ⟨cut,d,rfl,cross,least⟩ := (run g conn).witnessed j kept
  exact TruncatedPrim.safe_minimum g cut d cross least

def work (g : Graph n m W) (conn : Connected g) :=
  advanceWork g (initial g) (budget n) + advanceWork g (first g conn) n

theorem charged (g : Graph n m W) (conn : Connected g) :
    work g conn ≤ 500*(m+(n+2)*bits (budget n)) := by
  let B := budget n
  let f := first g conn
  have done := advance_sizes g conn (initial g) B
  change f.count≤n ∧ (f.count-1)*B≤2*m at done
  have logle : bits n≤B := by
    apply Nat.succ_le_succ
    apply (Nat.le_log2 (by omega : n+2≠0)).mpr
    by_cases h : n=0
    · simp [h]
    · exact (Nat.log2_self_le h).trans (by omega)
  have bp : 1≤B := Accounting.bits_pos _
  have bsz : B≤n+2 := Accounting.bits_le (by omega)
  have logp : 1≤bits B := Accounting.bits_pos _
  have fin : f.count*B≤2*m+B := by
    cases eq : f.count with
    | zero => simp
    | succ k =>
      have charge := done.2
      rw [eq] at charge
      simp only [Nat.succ_sub_one] at charge
      rw [Nat.succ_mul]
      omega
  have wid : 48*bits n+36≤84*B := by omega
  have endFee : (48*bits n+36)*f.count≤84*(2*m+B) := by
    calc
      _ ≤ (84*B)*f.count := Nat.mul_le_mul_right _ wid
      _ = 84*(f.count*B) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ fin
  have startFee : (48*bits B+36)*n≤84*((n+2)*bits B) := by
    have a := Nat.mul_le_mul_right n (show 48*bits B+36≤84*bits B by omega)
    have b := Nat.mul_le_mul_left (bits B) (show n≤n+2 by omega)
    calc
      _ ≤ (84*bits B)*n := a
      _ ≤ _ := by simpa [Nat.mul_assoc,Nat.mul_comm (bits B) n,Nat.mul_comm (bits B) (n+2)] using Nat.mul_le_mul_left 84 b
  have left := advance_work_le g conn (initial g) B
  change advanceWork g (initial g) B≤112*m+(48*bits B+36)*n at left
  have right := advance_work_le g conn f n
  have room : n+2 ≤ (n+2)*bits B := by simpa using Nat.mul_le_mul_left (n+2) logp
  change advanceWork g (initial g) B+advanceWork g f n ≤ 500*(m+(n+2)*bits B)
  omega

def raw (es : Edges n m) := (run (HandledSpanningForest.graph es) (SpanningForest.connected es)).kept

def mask (es : Edges n m) : Vector Bool m :=
  let marked := MSTTreeBuilder.flagIds (m+n) (raw es)
  Vector.ofFn (fun i => marked.get (Fin.castAdd n i))

def selected (es : Edges n m) := (List.finRange m).filter (mask es).get

theorem flagged (es : Edges n m) (i : Fin m) : (mask es).get i=true ↔ i∈PermanentBands.handles es := by
  apply Iff.trans _ (HandledSpanningForest.mem_iff es i)
  have read := Vector.getElem_ofFn (f:=fun i : Fin m => (MSTTreeBuilder.flagIds (m+n) (raw es)).get (Fin.castAdd n i)) i.isLt
  change (Vector.ofFn _).get i=true ↔ _
  rw [show (Vector.ofFn (fun i : Fin m => (MSTTreeBuilder.flagIds (m+n) (raw es)).get (Fin.castAdd n i))).get i=_ from read]
  rw [HandledSpanningForest.selected,List.mem_filter,and_iff_right (List.mem_finRange i)]
  exact (MSTTreeBuilder.flagged (raw es) (Fin.castAdd n i)).trans
    ((correct _ _ _).trans ((HandledPrimMST.exact_forest _ _ _).symm.trans
      (MSTTreeBuilder.flagged (HandledSpanningForest.raw es) (Fin.castAdd n i)).symm))

theorem exact_mask (es : Edges n m) : (mask es).get = OriginalLocal.active es := by
  funext i
  apply Bool.eq_iff_iff.mpr
  exact (flagged es i).trans (by simp only [OriginalLocal.active,decide_eq_true_eq]; rfl)

theorem same_handles (es : Edges n m) : selected es=HandledSpanningForest.selected es := by
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [flagged]
  exact (HandledSpanningForest.mem_iff es i).symm.trans (by simp [HandledSpanningForest.selected])

def measured (es : Edges n m) := work (HandledSpanningForest.graph es) (SpanningForest.connected es) +
  (raw es).length+(m+n)+2*m

theorem raw_size (es : Edges n m) : (raw es).length≤2*(n+1) := by
  let g := HandledSpanningForest.graph es
  let conn := SpanningForest.connected es
  let f := first g conn
  have bound (s : State g) (b : Nat) : (advance g conn s b).kept.length ≤ s.count+s.kept.length := by
    let h := TruncatedPrim.quotient g s.contract.owner
    have connected := TruncatedPrim.connected_quotient g conn s.contract.owner (fun y => ⟨_,s.contract.inverse y⟩)
    have paid := (HandledPrimFourCost.runPass_sizes h connected b).2.1
    change ((HandledPrimMST.runPass h b).edges++s.kept).length ≤ _
    simpa only [List.length_append] using Nat.add_le_add_right paid s.kept.length
  have l := bound (initial g) (budget (n+1))
  have r := bound f (n+1)
  have c := (advance_count g conn (initial g) (budget (n+1))).1
  change f.kept.length≤n+1+0 at l
  change f.count≤n+1 at c
  change (run g conn).kept.length≤f.count+f.kept.length at r
  change (run g conn).kept.length≤2*(n+1)
  omega

theorem measured_le (es : Edges n m) :
    measured es ≤ 1200*(m+(n+3)*bits (budget (n+1))) := by
  have p := charged (HandledSpanningForest.graph es) (SpanningForest.connected es)
  have size := raw_size es
  have pos := Accounting.bits_pos (budget (n+1))
  have room := Nat.mul_le_mul_left (n+3) pos
  change work _ _≤500*((m+n)+(n+3)*bits (budget (n+1))) at p
  unfold measured
  simp only [Nat.mul_one] at room
  omega

end UndirectedSSSP.NativeTwoPass
