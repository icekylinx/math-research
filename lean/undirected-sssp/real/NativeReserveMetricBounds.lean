import NativeNumericReserves

/-! A cached metric bounds the existing physical postorder radius by
the adjacent-price sum of its actual named leaf stream. The proof uses
only local agreement on named endpoints, so unoccupied fallback addresses
and other certificate components do not enter the radius budget. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeReserveMetricBounds
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeClockGaps (Anchors Leg)
open NativePhysicalReserveTree (Cell bill data merge)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (dist : A→A→ℝ≥0)

def span : List A→ℝ≥0
  | [] => 0
  | a::rest => match rest with
    | [] => 0
    | b::_ => dist a b+span rest

theorem zipped (xs : List A) : span dist xs=((xs.zip xs.tail).map (fun p => dist p.1 p.2)).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest => simpa only [span,List.tail_cons,List.zip_cons_cons,List.map_cons,List.sum_cons] using congrArg (dist a b+·) ih

theorem append_left (xs ys : List A) : span dist xs≤span dist (xs++ys) := by
  induction xs with
  | nil => exact zero_le
  | cons a xs ih =>
    cases xs with
    | nil => exact zero_le
    | cons b xs => simpa only [List.cons_append,span] using add_le_add le_rfl ih

variable (triangle : ∀a b c,dist a c≤dist a b+dist b c)

include triangle in
theorem heads (a b : A) (xs ys : List A) : dist a b+span dist (b::ys)≤span dist ((a::xs)++b::ys) := by
  induction xs generalizing a with
  | nil => rfl
  | cons c xs ih =>
    calc
      dist a b+span dist (b::ys)≤(dist a c+dist c b)+span dist (b::ys) := add_le_add (triangle a c b) le_rfl
      _=dist a c+(dist c b+span dist (b::ys)) := add_assoc ..
      _≤dist a c+span dist ((c::xs)++b::ys) := add_le_add le_rfl (ih c)
      _=_ := rfl

variable (roads : ∀a b,Leg G pts a b)

include triangle in
private theorem merge_bound (l r : Cell A) (xs ys : List A)
    (firstL : l.first=xs.head?) (firstR : r.first=ys.head?)
    (boundL : l.radius≤span dist xs) (boundR : r.radius≤span dist ys)
    (priced : ∀a∈xs,∀b∈ys,bill (roads a b)=dist a b) :
    (merge roads l r).radius≤span dist (xs++ys) := by
  cases xs with
  | nil => simpa only [List.head?_nil,merge,firstL,List.nil_append] using boundR
  | cons a xs =>
    cases ys with
    | nil => simpa only [List.head?_cons,List.head?_nil,merge,firstL,firstR,List.append_nil] using boundL
    | cons b ys =>
      simp only [List.head?_cons] at firstL firstR
      simp only [merge,firstL,firstR]
      apply max_le
      · exact boundL.trans (append_left dist _ _)
      · rw [priced a List.mem_cons_self b List.mem_cons_self]
        exact (add_le_add boundR le_rfl).trans
          ((add_comm (span dist (b::ys)) (dist a b)).le.trans (heads dist triangle a b xs ys))

def names (t : ClockTree) (name : Site t→Option A) := (NativeColdLeaves.listed t name).filterMap id

include triangle in
theorem radius (t : ClockTree) (name : Site t→Option A)
    (priced : ∀a∈names t name,∀b∈names t name,bill (roads a b)=dist a b) :
    (data roads t name).radius≤span dist (names t name) := by
  induction t with
  | vertex b => exact zero_le
  | join l w r il ir =>
    have listed : names (.join l w r) name=names l (name ∘ Site.left)++names r (name ∘ Site.right) := by
      simp only [names,NativeColdLeaves.listed,List.filterMap_append]
    have left (a : A) (member : a∈names l (name ∘ Site.left)) : a∈names (.join l w r) name :=
      listed ▸ List.mem_append_left _ member
    have right (a : A) (member : a∈names r (name ∘ Site.right)) : a∈names (.join l w r) name :=
      listed ▸ List.mem_append_right _ member
    have boundL := il (name ∘ Site.left) (fun a ha b hb => priced a (left a ha) b (left b hb))
    have boundR := ir (name ∘ Site.right) (fun a ha b hb => priced a (right a ha) b (right b hb))
    rw [listed]
    exact merge_bound dist triangle roads _ _ _ _ (NativePhysicalReserveTree.first roads _ _)
      (NativePhysicalReserveTree.first roads _ _) boundL boundR
      (fun a ha b hb => priced a (left a ha) b (right b hb))

include triangle in
theorem table (t : ClockTree) (name : Site t→Option A) (c : AffordablePlacement.Container t)
    (priced : ∀a∈names (NativePhysicalReserveTable.subtree c) (name ∘ NativePhysicalReserveTable.embed c),
      ∀b∈names (NativePhysicalReserveTable.subtree c) (name ∘ NativePhysicalReserveTable.embed c),
        bill (roads a b)=dist a b) :
    (NativePhysicalReserveTable.lookup roads t name (NativePhysicalReserveTable.number c)).radius≤
      span dist (names (NativePhysicalReserveTable.subtree c) (name ∘ NativePhysicalReserveTable.embed c)) := by
  rw [NativePhysicalReserveTable.located]
  exact radius dist triangle roads _ _ priced

end UndirectedSSSP.NativeReserveMetricBounds
