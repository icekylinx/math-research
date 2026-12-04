import NativeBarePriceEdges
import NativeNearComponents

/-! Linear undirected component passes on the original fine bare row
ordinals. Comparison edges are selected by the actual intersecting
price windows, after four doublings per vertex. -/
noncomputable section
namespace UndirectedSSSP.NativeBareComponents

open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open LocalArms (Uses)
open NativeRadialEnvelope (Directed Link)
open Bottleneck (Path)
variable {n m : Nat}

def pair (E : Edges n m) (i : Fin m) : List (Link n m) :=
  let e := E.get i
  [⟨e.left,e.right,0,.physical (i,false)⟩,⟨e.right,e.left,0,.physical (i,true)⟩]

def links (E : Edges n m) (sel : Vector Bool m) :=
  ((List.finRange m).filter sel.get).flatMap (pair E)

def Step (E : Edges n m) (sel : Vector Bool m) (x y : Fin n) : Prop := ∃i,Uses E x i y ∧ sel.get i=true

theorem exact_step (E : Edges n m) (sel : Vector Bool m) (x y : Fin n) :
    Directed (links E sel) x y ↔ Step E sel x y := by
  constructor
  · rintro ⟨e,listed,src,dst⟩
    obtain ⟨i,h,d⟩ := List.mem_flatMap.mp listed
    have yes := (List.mem_filter.mp h).2
    rcases List.mem_cons.mp d with rfl|other
    · exact ⟨i,⟨_,rfl,rfl,.inl ⟨src,dst⟩⟩,yes⟩
    · obtain rfl := List.mem_singleton.mp other
      exact ⟨i,⟨_,rfl,rfl,.inr ⟨dst,src⟩⟩,yes⟩
  · rintro ⟨i,⟨e,read,_,inc⟩,yes⟩
    obtain rfl := Option.some.inj read
    have stored := List.mem_filter.mpr ⟨FiniteMetric.member_range i,yes⟩
    rcases inc with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨i,stored,List.mem_cons_self⟩,u,v⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨i,stored,List.mem_cons_of_mem _ List.mem_cons_self⟩,v,u⟩

def partition (E : Edges n m) (sel : Vector Bool m) := NativeRadialSCC.components (links E sel)
abbrev Block (E : Edges n m) (sel : Vector Bool m) := Fin (partition E sel).1
abbrev block (E : Edges n m) (sel : Vector Bool m) (x : Fin n) := (partition E sel).2.owner.get x

theorem connected (E : Edges n m) (sel : Vector Bool m) (x y : Fin n) :
    block E sel x=block E sel y ↔ Path (Step E sel) x y := by
  change (NativeRadialSCC.components (links E sel)).2.owner.get x=(NativeRadialSCC.components (links E sel)).2.owner.get y ↔ _
  rw [NativeRadialSCC.exact_classes]
  constructor
  · exact fun p => p.1.mono (fun h => (exact_step E sel _ _).mp h)
  · intro p
    have rev : Path (Step E sel) y x := Kruskal.reverse_path (fun ⟨i,e,h⟩ => ⟨i,e.reverse,h⟩) p
    exact ⟨p.mono (fun h => (exact_step E sel _ _).mpr h),rev.mono (fun h => (exact_step E sel _ _).mpr h)⟩

def groups (E : Edges n m) (sel : Vector Bool m) := BusinessIndex.bucketed
  (fun x => some (block E sel x)) (List.finRange n)

theorem group_at (E : Edges n m) (sel : Vector Bool m) (c : Block E sel) (x : Fin n) :
    x∈(groups E sel).get c ↔ block E sel x=c := by
  simp only [groups,BusinessIndex.bucketed_at,List.mem_filter,FiniteMetric.member_range,true_and,decide_eq_true_eq,Option.some.injEq]

theorem unique (E : Edges n m) (sel : Vector Bool m) (c : Block E sel) : ((groups E sel).get c).Nodup := by
  rw [groups,BusinessIndex.bucketed_at]
  exact (List.nodup_finRange n).filter _

theorem size (E : Edges n m) (sel : Vector Bool m) : (links E sel).length≤2*m := by
  have cards (xs : List (Fin m)) : (xs.flatMap (pair E)).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,pair,List.length_nil]; omega
  unfold links
  rw [cards]
  exact Nat.mul_le_mul_left 2 ((List.length_filter_le ..).trans_eq List.length_finRange)

theorem work (E : Edges n m) (sel : Vector Bool m) : NativeRadialSCC.traversalWork (links E sel)≤4*m+6*n := by
  have a := NativeRadialSCC.traversalWork_le (links E sel)
  have b := size E sel
  omega

variable {k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "src" => (F).host 0
local notation "bare" => (F).bare
local notation "rad" => NativeBarePriceEdges.radius out eta positive limit nonzero
local notation "len" => NativeBarePriceEdges.length out eta positive limit nonzero
local notation "row" => NativeBarePriceEdges.data out eta positive limit nonzero

def Comparison (x y : Fin Q) : Prop := rad x≤16*len y ∧ rad y≤16*len x
local notation "near" => Comparison out eta positive limit nonzero

def flags :=
  let E := NativeBareMetrics.rows out eta positive limit nonzero
  let scale := (row).map (fun r => NativeNearComponents.twice 4 r.length)
  E.map (fun e => decide (((row).get e.left).radius≤scale.get e.right ∧ ((row).get e.right).radius≤scale.get e.left))
local notation "compareRows" => flags out eta positive limit nonzero

theorem flag_at {i} {x y : Fin Q} (e : Uses bare x i y) : (compareRows).get i=true ↔ near x y := by
  obtain ⟨r,read,_,ways⟩ := e
  obtain rfl := Option.some.inj read
  rw [flags,NativeBareMetrics.rows_eq,show ((_ : Vector _ _).map _).get i=_ from Vector.getElem_map _ i.isLt]
  have scaled (x : Fin Q) : ((row).map (fun r => NativeNearComponents.twice 4 r.length)).get x=16*len x := by
    rw [show ((_ : Vector _ _).map _).get x=_ from Vector.getElem_map _ x.isLt,NativeNearComponents.twice_eq]
    norm_num [NativeBarePriceEdges.length]
    rfl
  simp only [decide_eq_true_eq,scaled,Comparison,NativeBarePriceEdges.radius]
  change (rad ((bare).get i).left≤16*len ((bare).get i).right ∧ rad ((bare).get i).right≤16*len ((bare).get i).left) ↔ _
  rcases ways with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> first | exact Iff.rfl | exact and_comm

def comparison := partition (NativeBareMetrics.rows out eta positive limit nonzero) compareRows

def comparisonAt (x : Fin Q) := (comparison out eta positive limit nonzero).2.owner.get x

theorem comparison_exact (x y : Fin Q) : comparisonAt out eta positive limit nonzero x=comparisonAt out eta positive limit nonzero y ↔
    Path (fun u v => ∃i,Uses bare u i v ∧ near u v) x y := by
  change block _ _ x=block _ _ y ↔ _
  rw [NativeBareMetrics.rows_eq,connected]
  exact ⟨fun p => p.mono (fun ⟨i,e,h⟩ => ⟨i,e,(flag_at out eta positive limit nonzero e).mp h⟩),
    fun p => p.mono (fun ⟨i,e,h⟩ => ⟨i,e,(flag_at out eta positive limit nonzero e).mpr h⟩)⟩

theorem disjoint {x y : Fin Q} {i} (e : Uses bare x i y)
    (different : comparisonAt out eta positive limit nonzero x≠comparisonAt out eta positive limit nonzero y) :
    (16*len x<rad y ∧ rad y≤((bare).get i).weight) ∨ (16*len y<rad x ∧ rad x≤((bare).get i).weight) := by
  have gap : ¬near x y := fun h => different ((comparison_exact out eta positive limit nonzero x y).mpr (.cons ⟨i,e,h⟩ (.nil _)))
  have dom (x : Fin Q) : rad x≤16*len x := (NativeBarePriceEdges.span out eta positive limit nonzero x).1.trans
    (le_mul_of_one_le_left' (by norm_num))
  by_cases left : rad x≤16*len y
  · have high := lt_of_not_ge (fun right => gap ⟨left,right⟩)
    have rise := (dom x).trans_lt high
    exact .inl ⟨high,(le_max_right _ _).trans (NativeBarePriceEdges.change out eta positive limit nonzero e rise.ne)⟩
  · have high := lt_of_not_ge left
    have fall := (dom y).trans_lt high
    exact .inr ⟨high,(le_max_left _ _).trans (NativeBarePriceEdges.change out eta positive limit nonzero e fall.ne')⟩

end UndirectedSSSP.NativeBareComponents
