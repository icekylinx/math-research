import NativeZeroGraft
import NativeFiberRefinement

/-! Pass cumulative leaf counts down the installed forest. Emitting
a state's global rank needs only its local slot and the pocket offset;
the prefix is counted once, even for a long chain of outer joins. -/

namespace UndirectedSSSP.NativeGraftRanks
open NativeCappedForest (ClockTree cap capSite)
open NativeZeroGraft (Shell clip point put plain port item)
open MarkTree (Site)
open OrderedCuts (rank)
variable {A X : Type*} (patch : A→ClockTree)

theorem cap_count (h : ℝ) (t : ClockTree) : rank.lpack (cap h t)=rank.lpack t := by
  induction t with
  | vertex => rfl
  | join l w r il ir => simp only [cap,rank.lpack,il,ir]

theorem cap_rank (h : ℝ) {t : ClockTree} (u : Site t) : rank (capSite h u)=rank u := by
  induction u with
  | vertex => rfl
  | left _ ih => exact ih
  | @right l r w x ih =>
    change rank.lpack (cap h l)+rank (capSite h x)=rank.lpack l+rank x
    rw [cap_count,ih]

def size : Shell A→Nat
  | .pocket a => rank.lpack (patch a)
  | .branch l _ r => size l+size r

theorem count (t : Shell A) (b : Option ℝ) : rank.lpack (put patch t b)=size patch t := by
  induction t generalizing b with
  | pocket a => cases b with
    | none => rfl
    | some price => exact cap_count _ _
  | branch l h r il ir => simp only [put,rank.lpack,il,ir,size]

def offset : (t : Shell A)→Site (plain t)→Nat
  | .pocket _,.vertex _ => 0
  | .branch l _ _,.left x => offset l x
  | .branch l _ r,.right y => size patch l+offset r y

theorem quote (t : Shell A) (b : Option ℝ) (x : Site (plain t)) (u : Site (patch (item t x))) :
    rank (port patch t b x u)=offset patch t x+rank u := by
  induction t generalizing b with
  | pocket a =>
    cases x
    cases b with
    | none => exact (zero_add _).symm
    | some h =>
      change rank (capSite h u)=0+rank u
      rw [zero_add,cap_rank]
  | branch l h r il ir =>
    cases x with
    | left x => exact il _ x u
    | right y =>
      change Site (patch (item r y)) at u
      change rank.lpack (put patch l (some (NativeZeroGraft.roof b h)))+rank (port patch r (some (NativeZeroGraft.roof b h)) y u)=
        (size patch l+offset patch r y)+rank u
      rw [count,ir (some (NativeZeroGraft.roof b h)) y u,Nat.add_assoc]

variable (labels : A→List X) (index : (a : A)→X→Site (patch a))
def emit (a : A) (lo : Nat) (tail : List (X×Nat)) :=
  (labels a).foldr (fun x rest => (x,lo+rank (index a x))::rest) tail

theorem emitted (a : A) (lo : Nat) (tail : List (X×Nat)) :
    emit patch labels index a lo tail=(labels a).map (fun x => (x,lo+rank (index a x)))++tail := by
  unfold emit
  induction labels a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,List.map_cons,List.cons_append,ih]

/-- Each pocket appends its own marks to the accumulated rows. -/
def scan : Shell A→Nat→List (X×Nat)→Nat×List (X×Nat)
  | .pocket a,lo,rows => (lo+rank.lpack (patch a),emit patch labels index a lo rows)
  | .branch l _ r,lo,rows =>
    let left := scan l lo rows
    scan r left.1 left.2

theorem extent (t : Shell A) (lo : Nat) (rows : List (X×Nat)) :
    (scan patch labels index t lo rows).1=lo+size patch t := by
  induction t generalizing lo rows with
  | pocket => rfl
  | branch l h r il ir => simp [scan,ir,il,size,Nat.add_assoc]

theorem carries (t : Shell A) (lo : Nat) (rows : List (X×Nat)) :
    rows⊆(scan patch labels index t lo rows).2 := by
  induction t generalizing lo rows with
  | pocket a => simp only [scan,emitted];exact List.subset_append_right _ _
  | branch l h r il ir => exact fun _ seen => ir _ _ (il _ _ seen)

theorem source (t : Shell A) (lo : Nat) (rows : List (X×Nat)) (x : Site (plain t)) (v : X)
    (held : v∈labels (item t x)) :
    (v,lo+offset patch t x+rank (index (item t x) v))∈(scan patch labels index t lo rows).2 := by
  induction t generalizing lo rows with
  | pocket a =>
    cases x
    simp only [scan,emitted,offset,Nat.add_zero]
    exact List.mem_append_left _ (List.mem_map_of_mem held)
  | branch l h r il ir =>
    cases x with
    | left x => exact carries patch labels index r _ _ (il _ _ x held)
    | right y =>
      have found := ir (scan patch labels index l lo rows).1 (scan patch labels index l lo rows).2 y held
      change (v,lo+(size patch l+offset patch r y)+rank (index (item r y) v))∈
        (scan patch labels index r (scan patch labels index l lo rows).1 (scan patch labels index l lo rows).2).2
      simpa only [extent,Nat.add_assoc] using found

theorem injective (t : ClockTree) : Function.Injective (fun i : Site t => rank i) := by
  intro x y eq
  induction t with
  | vertex => cases x;cases y;rfl
  | join l h r il ir =>
    cases x with
    | left x =>
      cases y with
      | left y => exact congrArg Site.left (il eq)
      | right y => exact ((ne_of_lt ((OrderedCuts.rank_lt x).trans_le (Nat.le_add_right _ _))) eq).elim
    | right x =>
      cases y with
      | left y => exact ((ne_of_lt ((OrderedCuts.rank_lt y).trans_le (Nat.le_add_right _ _))) eq.symm).elim
      | right y => exact congrArg Site.right (ir (Nat.add_left_cancel eq))

end UndirectedSSSP.NativeGraftRanks
