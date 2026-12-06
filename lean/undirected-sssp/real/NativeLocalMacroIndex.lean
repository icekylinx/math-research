import NativePivotRMQ

/-! The local macro mask from the real owner partition and a single
compressed pivot index. Multiply only the sparse corridor prices by
the cube of the vertex count, using binary additions. Every raw input
row then performs two owner reads and one shared pivot query. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalMacroIndex

open scoped NNReal
open Accounting (bits)
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)
open NativeMergeHierarchy (Link Arc)
open LocalArms (Uses Datum Price)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLocalArmBounds (owner forest)
open Bottleneck (Path)
variable {n m : Nat}

/-- Read one integer bit on each iteration. Only the first component
of the result participates in real comparisons. -/
def times : Nat → Nat → ℝ → ℝ × Nat
  | 0,_,_ => (0,0)
  | f+1,k,x =>
    let y := times f (k/2) x
    if k%2=0 then (y.1+y.1,y.2+1) else (y.1+y.1+x,y.2+2)

theorem times_work (fuel k : Nat) (x : ℝ) : (times fuel k x).2≤2*fuel := by
  induction fuel generalizing k with
  | zero => rfl
  | succ f ih =>
    have small := ih (k/2)
    unfold times
    split <;> simp only <;> omega

theorem times_eq (fuel k : Nat) (x : ℝ) (fit : k<2^fuel) : (times fuel k x).1=(k:ℝ)*x := by
  induction fuel generalizing k with
  | zero => have eq : k=0 := by simpa using fit
            simp [eq,times]
  | succ f ih =>
    have next : k/2<2^f := by rw [Nat.pow_succ] at fit; omega
    simp only [times,ih (k/2) next]
    split <;> rename_i bit
    · have eq : k=2*(k/2) := by omega
      have re : (k:ℝ)=2*((k/2:Nat):ℝ) := by exact_mod_cast eq
      simp only
      linarith only [congrArg (fun y : ℝ => y*x) re]
    · have eq : k=2*(k/2)+1 := by omega
      have re : (k:ℝ)=2*((k/2:Nat):ℝ)+1 := by exact_mod_cast eq
      simp only
      linarith only [congrArg (fun y : ℝ => y*x) re]

def cubed (n : Nat) (x : ℝ) : ℝ × Nat :=
  let a := times (bits n) n x
  let b := times (bits n) n a.1
  let c := times (bits n) n b.1
  (c.1,a.2+b.2+c.2)

theorem scale_eq (n : Nat) (x : ℝ) : (cubed n x).1=x*(n:ℝ)^3 := by
  change (times (bits n) n (times (bits n) n (times (bits n) n x).1).1).1=_
  simp only [times_eq (bits n) n _ Nat.lt_log2_self]
  ring

theorem scale_work (n : Nat) (x : ℝ) : (cubed n x).2 ≤ 6*bits n :=
  ((Nat.add_le_add (Nat.add_le_add (times_work ..) (times_work ..)) (times_work ..))).trans_eq (by ring)

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

private def scale (e : Link n (Fin m) ℝ) : Link n (Fin m) ℝ :=
  {e with height := (cubed n e.height).1}

def input : List (Link n (Fin m) ℝ) :=
  let arm := LocalArms.fill es (forest es conn s) n le_rfl
  let retained := NativeLocalEntrance.keep es conn
  (List.finRange m).filterMap (fun i =>
    if retained.get i then
      let e := es.get i
      let a := (arm.get e.left).owner
      let b := (arm.get e.right).owner
      if a≠b then some ⟨a,b,i,(cubed n e.weight).1⟩ else none
    else none)

theorem input_exact : input es conn s=(NativeLocalCorridorRows.rows es conn s).map scale := by
  change (List.finRange m).filterMap (fun i => if (NativeLocalEntrance.keep es conn).get i then
    if NativeLocalCorridorRows.cross es conn s i then some (scale (NativeLocalCorridorRows.link es conn s i))
      else none else none)=_
  simp only [NativeLocalCorridorRows.rows,NativeLocalCorridorRows.ids,List.map_map]
  generalize List.finRange m=items
  induction items with
  | nil => rfl
  | cons i rest ih =>
    cases kept : (NativeLocalEntrance.keep es conn).get i <;> by_cases cut : NativeLocalCorridorRows.cross es conn s i <;>
      simp [kept,cut,ih,Function.comp]

private def cmp (a b : Link n (Fin m) ℝ) := decide (a.height≤b.height)
def order := sort cmp (input es conn s)

theorem perm : (order es conn s).1.Perm (input es conn s) := by
  rw [order,sort_correct]; exact List.mergeSort_perm ..

theorem ordered : (order es conn s).1.Pairwise (fun a b => a.height≤b.height) := by
  rw [order,sort_correct]
  have tr (a b c : Link n (Fin m) ℝ) (h : cmp a b=true) (k : cmp b c=true) :
      cmp a c=true := decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k))
  have total (a b : Link n (Fin m) ℝ) : (cmp a b || cmp b a)=true := by
    simpa only [cmp,Bool.or_eq_true,decide_eq_true_eq] using le_total a.height b.height
  exact (List.pairwise_mergeSort tr total _).imp of_decide_eq_true

def prepare := NativePivotRMQ.prepare (NativeMergeHierarchy.build (order es conn s).1)

def mask : Vector Bool m :=
  let index := prepare es conn s
  let arm := LocalArms.fill es (forest es conn s) n le_rfl
  es.map (fun row => !NativePivotRMQ.test index (fun a => decide (a < (row.weight:ℝ)))
    (arm.get row.left).owner (arm.get row.right).owner)

private theorem scaled_step (i : Fin m) (u v : Fin n) :
    Arc (order es conn s).1 (fun w => w<(es.get i).weight) u v ↔
      Arc (NativeLocalCorridorRows.rows es conn s) (fun w => w<Price es i/(n:ℝ)^3) u v := by
  have one : 0<(n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt s.isLt)
  have divisor : 0<(n:ℝ)^3 := pow_pos one _
  have fees (w : ℝ) : (cubed n w).1 < ((es.get i).weight:ℝ) ↔ w < Price es i/(n:ℝ)^3 := by
    rw [scale_eq,lt_div_iff₀ divisor]
  constructor
  · rintro ⟨e,listed,below,ways⟩
    have mem := (perm es conn s).mem_iff.mp listed
    rw [input_exact] at mem
    obtain ⟨p,found,rfl⟩ := List.mem_map.mp mem
    exact ⟨p,found,(fees p.height).mp below,ways⟩
  · rintro ⟨p,found,below,ways⟩
    refine ⟨scale p,(perm es conn s).mem_iff.mpr ?_,(fees p.height).mpr below,ways⟩
    rw [input_exact]
    exact List.mem_map_of_mem found

theorem correct (i : Fin m) : (mask es conn s).get i=LocalAdmission.macroRow es (forest es conn s) i := by
  let f := forest es conn s
  let x := (es.get i).left
  let y := (es.get i).right
  let a := owner es conn s x
  let b := owner es conn s y
  let w := (es.get i).weight
  let small := fun v : ℝ => v<Price es i/(n:ℝ)^3
  have inc : Uses es x i y := ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  have read : (mask es conn s).get i= !NativePivotRMQ.test (prepare es conn s) (fun v => decide (v<(w:ℝ))) a b :=
    Vector.getElem_map _ _
  have checked : NativePivotRMQ.test (prepare es conn s) (fun v => decide (v<(w:ℝ))) a b=true ↔
      Path (fun u z => ∃v,LocalArms.physical es u v z ∧ small v) a b := by
    unfold prepare
    rw [NativePivotRMQ.exact _ (ordered es conn s) (fun z => decide (z<(w:ℝ)))
      (fun h ok => decide_eq_true (h.trans_lt (of_decide_eq_true ok))) a b]
    simp only [decide_eq_true_eq]
    apply Iff.trans _ (Iff.trans (NativeLocalCorridorRows.threshold es conn s small (fun h z => h.trans_lt z) a b
      (NativeLocalArmBounds.marked_owner es conn s x) (NativeLocalArmBounds.marked_owner es conn s y)) ?_)
    · exact ⟨Path.mono (fun e => (scaled_step es conn s i _ _).mp e),Path.mono (fun e => (scaled_step es conn s i _ _).mpr e)⟩
    · constructor
      · apply Path.mono
        rintro u z ⟨j,row,ok⟩
        exact ⟨_,⟨j,row,rfl⟩,ok⟩
      · apply Path.mono
        rintro u z ⟨_,⟨j,row,rfl⟩,ok⟩
        exact ⟨j,row,ok⟩
  have reference := LocalAdmission.macro_exact f inc
  rw [read]
  cases val : NativePivotRMQ.test (prepare es conn s) (fun v => decide (v<(w:ℝ))) a b <;>
    cases ref : LocalAdmission.macroRow es f i <;> try rfl
  · exact False.elim (Bool.noConfusion (val.symm.trans (checked.mpr (reference.mp ref))))
  · exact False.elim (Bool.noConfusion (ref.symm.trans (reference.mpr (checked.mp val))))

theorem mask_exact : (mask es conn s).get=(NativeLocalEntrance.macroTable es conn s).get := by
  funext i
  exact (correct es conn s i).trans (congrFun (NativeLocalEntrance.macro_read es conn s).symm i)

private theorem charge : (NativeLocalCorridorRows.ids es conn s).length*bits n≤3*n := by
  let k := (NativeLocalCorridorRows.ids es conn s).length
  let B := NativeLocalPivots.limit n
  have positive := Nat.zero_lt_of_lt s.isLt
  have logle : bits n≤bits (n+2) := by
    apply Nat.succ_le_succ
    apply (Nat.le_log2 (by omega : n+2≠0)).mpr
    exact (Nat.log2_self_le (Nat.ne_of_gt positive)).trans (by omega)
  have width : bits n≤B := logle.trans (Nat.le_self_pow (by decide : 4≠0) _)
  have paid : n/B*bits n ≤ n := (Nat.mul_le_mul_left _ width).trans (Nat.div_mul_le_self n B)
  have size : k≤1+2*(n/B) := NativeLocalCorridorRows.local_size es conn s
  have le := Nat.mul_le_mul_right (bits n) size
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at le
  have room := Accounting.bits_le positive
  change k*bits n≤3*n
  omega

theorem sort_work : (order es conn s).2≤3*n := by
  let p := (NativeLocalCorridorRows.ids es conn s).length
  have len : (input es conn s).length=p := by rw [input_exact]; simp [NativeLocalCorridorRows.rows,p]
  have ncap : p≤n := (NativeLocalCorridorRows.size es conn s).trans (by
    apply Nat.le_trans (List.length_filter_le _ _)
    exact (List.length_finRange (n:=n)).le)
  have upper : (input es conn s).length≤2^bits n := by rw [len]; exact ncap.trans Nat.lt_log2_self.le
  have fee := sort_comparisons cmp (bits n) (input es conn s) upper
  rw [len] at fee
  exact fee.trans (charge es conn s)

def additions := ((NativeLocalCorridorRows.rows es conn s).map (fun e => (cubed n e.height).2)).sum

theorem scale_all : additions es conn s≤18*n := by
  let xs := NativeLocalCorridorRows.rows es conn s
  have fees : (xs.map (fun e => (cubed n e.height).2)).sum≤xs.length*(6*bits n) := by
    calc
      _ ≤ (xs.map (fun _ => 6*bits n)).sum := List.sum_le_sum (fun x _ => scale_work n x.height)
      _ = _ := by simp
  change _≤18*n
  have len : xs.length=(NativeLocalCorridorRows.ids es conn s).length := List.length_map _
  rw [len] at fees
  have cap := Nat.mul_le_mul_left 6 (charge es conn s)
  apply fees.trans
  calc
    _ = 6*((NativeLocalCorridorRows.ids es conn s).length*bits n) := by ring
    _ ≤ 6*(3*n) := cap
    _ = 18*n := by ring

end UndirectedSSSP.NativeLocalMacroIndex
