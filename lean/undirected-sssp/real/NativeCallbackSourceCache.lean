import NativeCallbackOrigins

/-! Materialize callback origins by a single prefix traversal.  The
running old-leaf index selects one source array per old leaf; padded
micro-leaves keep `none`.  Later origin queries use one physical rank
and one array entry, without recovering an old typed path. -/

noncomputable section
namespace UndirectedSSSP.NativeCallbackSourceCache
open NativeCallbackLeaves (Slot number output)
open NativeCappedForest (ClockTree cap capSite)
open NativeZeroGraft (put)
open MarkTree (Site)
open OrderedCuts (rank)
variable {n : Nat} {V : Type*} (data : Nat → Slot n) (sources : Nat → Array V)

def block (lo : Nat) : List (Option V) :=
  let stored := sources lo
  List.ofFn (fun i : Fin (rank.lpack (data lo).tree) => stored[i.val]?)

/-- A simple specification; the implementation below threads the
prefix and accumulates reversed rows instead of appending subtrees. -/
def rows : ClockTree → Nat → List (Option V)
  | .vertex _,lo => block data sources lo
  | .join l _ r,lo => rows l lo ++ rows r (number data l lo).1

structure Pass (V : Type*) where
  next : Nat
  values : List (Option V)
  sourceReads : Nat
  elementReads : Nat
  visits : Nat

def scan : ClockTree → Nat → List (Option V) → Pass V
  | .vertex _,lo,tail =>
    let values := block data sources lo
    ⟨lo+1,values.reverse ++ tail,1,values.length,1⟩
  | .join l _ r,lo,tail =>
    let left := scan l lo tail
    let right := scan r left.next left.values
    ⟨right.next,right.values,left.sourceReads+right.sourceReads,
      left.elementReads+right.elementReads,1+left.visits+right.visits⟩

def prepare (t : ClockTree) (lo : Nat) : Array (Option V) :=
  (scan data sources t lo []).values.reverse.toArray

/-- The physical rank is supplied by the shared integer leaf directory. -/
def reader (t : ClockTree) (lo : Nat) : Nat → Option V :=
  let stored := prepare data sources t lo
  fun i => stored[i]?.join

theorem next (t : ClockTree) (lo : Nat) (tail : List (Option V)) :
    (scan data sources t lo tail).next=(number data t lo).1 := by
  induction t generalizing lo tail with
  | vertex => rfl
  | join l h r il ir =>
    simp only [scan,number]
    rw [ir,il]

theorem values (t : ClockTree) (lo : Nat) (tail : List (Option V)) :
    (scan data sources t lo tail).values=(rows data sources t lo).reverse ++ tail := by
  induction t generalizing lo tail with
  | vertex => rfl
  | join l h r il ir =>
    simp only [scan,rows]
    rw [ir,il,next,List.reverse_append,List.append_assoc]

theorem prepared (t : ClockTree) (lo : Nat) :
    prepare data sources t lo=(rows data sources t lo).toArray := by
  simp only [prepare,values,List.append_nil,List.reverse_reverse]

theorem length (t : ClockTree) (lo : Nat) (b : Option ℝ) :
    (rows data sources t lo).length=rank.lpack (put Slot.tree (number data t lo).2 b) := by
  induction t generalizing lo b with
  | vertex v =>
    simp only [rows,block,List.length_ofFn,number,put]
    cases b with
    | none => rfl
    | some h => exact (NativeGraftRanks.cap_count h _).symm
  | join l h r il ir =>
    simp only [rows,List.length_append,number,put,rank.lpack]
    rw [il,ir]

private theorem undo_rank (h : ℝ) (t : ClockTree) (u : Site (cap h t)) :
    rank (NativePocketOrigin.undo h t u)=rank u := by
  induction t with
  | vertex v => cases u; rfl
  | join l w r il ir =>
    cases u with
    | left x => exact il x
    | right y =>
      change rank.lpack l+rank (NativePocketOrigin.undo h r y)=rank.lpack (cap h l)+rank y
      rw [NativeGraftRanks.cap_count,ir]

private theorem back_rank (b : Option ℝ) (t : ClockTree) (u : Site (NativeZeroGraft.clip b t)) :
    rank (NativePocketOrigin.back b t u)=rank u := by
  cases b with
  | none => rfl
  | some h => exact undo_rank h t u

def read (t : ClockTree) (lo : Nat) (b : Option ℝ)
    (u : Site (put Slot.tree (number data t lo).2 b)) : Option V :=
  let pos := NativePocketOrigin.find Slot.tree (number data t lo).2 b u
  (sources (lo+rank (NativeCallbackOrigins.old data t lo pos.1)))[rank pos.2]?

theorem lookup (t : ClockTree) (lo : Nat) (b : Option ℝ)
    (u : Site (put Slot.tree (number data t lo).2 b)) :
    (rows data sources t lo)[rank u]?=some (read data sources t lo b u) := by
  induction t generalizing lo b with
  | vertex v =>
    change Site (NativeZeroGraft.clip b (data lo).tree) at u
    have bound : rank u<rank.lpack (data lo).tree := by
      have h := OrderedCuts.rank_lt u
      cases b with
      | none => exact h
      | some ceiling => simpa only [number,put,NativeZeroGraft.clip,NativeGraftRanks.cap_count] using h
    change (List.ofFn (fun i : Fin (rank.lpack (data lo).tree) => (sources lo)[i.val]?))[rank u]?=
      some (sources (lo+0))[rank (NativePocketOrigin.back b (data lo).tree u)]?
    rw [List.getElem?_ofFn,dite_eq_left bound,Nat.add_zero,back_rank]
  | join l h r il ir =>
    cases u with
    | left x =>
      rw [rows,List.getElem?_append_left]
      · exact il lo (some (NativeZeroGraft.roof b h)) x
      · rw [length data sources l lo (some (NativeZeroGraft.roof b h))]
        exact OrderedCuts.rank_lt x
    | right y =>
      have len := length data sources l lo (some (NativeZeroGraft.roof b h))
      change (rows data sources l lo ++ rows data sources r (number data l lo).1)[rank.lpack (put Slot.tree (number data l lo).2 (some (NativeZeroGraft.roof b h)))+rank y]?=_
      rw [List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,ir]
      apply congrArg some
      let pos := NativePocketOrigin.find Slot.tree (number data r (number data l lo).1).2
        (some (NativeZeroGraft.roof b h)) y
      let leaf := NativeCallbackOrigins.old data r (number data l lo).1 pos.1
      change (sources ((number data l lo).1+rank leaf))[rank pos.2]?=
        (sources (lo+(rank.lpack l+rank leaf)))[rank pos.2]?
      apply congrArg (fun k => (sources k)[rank pos.2]?)
      exact (congrArg (fun k => k+rank leaf) (NativeCallbackLeaves.extent data l lo)).trans (Nat.add_assoc ..)

theorem actual (t : ClockTree) (lo : Nat) (u : Site (output (number data t lo).2)) :
    (prepare data sources t lo)[rank u]?=some (NativeCallbackOrigins.read data sources t lo u) := by
  rw [prepared,List.getElem?_toArray]
  exact lookup data sources t lo none u

theorem reader_at (t : ClockTree) (lo : Nat) (u : Site (output (number data t lo).2)) :
    reader data sources t lo (rank u)=NativeCallbackOrigins.read data sources t lo u := by
  unfold reader
  rw [actual]
  rfl

theorem named (label : V → NativeRoles.Address n)
    (same : ∀j,(sources j).map label=(data j).names)
    (t : ClockTree) (lo : Nat) (u : Site (output (number data t lo).2)) :
    (reader data sources t lo (rank u)).map label=
      NativeCallbackLeaves.name (number data t lo).2 u := by
  rw [reader_at]
  exact NativeCallbackOrigins.named data sources label same t lo u

theorem source_reads (t : ClockTree) (lo : Nat) (tail : List (Option V)) :
    (scan data sources t lo tail).sourceReads=rank.lpack t := by
  induction t generalizing lo tail with
  | vertex => rfl
  | join l h r il ir => simp only [scan,il,ir,rank.lpack]

theorem element_reads (t : ClockTree) (lo : Nat) (tail : List (Option V)) :
    (scan data sources t lo tail).elementReads=(rows data sources t lo).length := by
  induction t generalizing lo tail with
  | vertex => rfl
  | join l h r il ir => simp only [scan,rows,List.length_append,il,ir,next]

theorem visits (t : ClockTree) (lo : Nat) (tail : List (Option V)) :
    (scan data sources t lo tail).visits+1=2*rank.lpack t := by
  induction t generalizing lo tail with
  | vertex => rfl
  | join l h r il ir =>
    simp only [scan,rank.lpack]
    have left := il lo tail
    have right := ir (scan data sources l lo tail).next (scan data sources l lo tail).values
    omega

theorem volume (t : ClockTree) (lo : Nat) :
    (prepare data sources t lo).size=rank.lpack (output (number data t lo).2) := by
  rw [prepared,List.size_toArray]
  exact length data sources t lo none

theorem expansion (t : ClockTree) (lo : Nat) :
    rank.lpack t≤(rows data sources t lo).length := by
  induction t generalizing lo with
  | vertex v =>
    simp only [rank.lpack,rows,block,List.length_ofFn,Slot.tree,NativeFiberRefinement.leaves]
    exact Nat.one_le_two_pow
  | join l h r il ir =>
    simp only [rank.lpack,rows,List.length_append]
    exact Nat.add_le_add (il lo) (ir (number data l lo).1)

/-- Traversal, bucket reads and element reads are bounded by four
times the retained array size.  The local reverse/cons passes and the
final reverse/array conversion each traverse those same entries once. -/
theorem work (t : ClockTree) (lo : Nat) :
    let pass := scan data sources t lo []
    pass.visits+pass.sourceReads+pass.elementReads≤4*(prepare data sources t lo).size := by
  intro pass
  have visitCount := visits data sources t lo []
  have oldCount := expansion data sources t lo
  have sizeEq : (prepare data sources t lo).size=(rows data sources t lo).length := by
    rw [prepared,List.size_toArray]
  change (scan data sources t lo []).visits+_+_≤_
  rw [source_reads,element_reads,sizeEq]
  omega

end UndirectedSSSP.NativeCallbackSourceCache
