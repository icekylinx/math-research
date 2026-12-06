import NativeBranchAtomTrees
import NativeGroupedSlots
import NativeSplitSetup

/-! Cut the retained MST at nonoverlapping comparison windows and isolate the
source. The resulting actual tree pieces fit the branch bound even if
horizontal edges make one comparison component arbitrarily large. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchPieces
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchDispatch (Atom atom)
open NativeBranchCalendarGeometry (ofInput)
open LocalArms (Uses)
open Bottleneck (Path)
set_option quotPrecheck false
variable {n m h : Nat} (P : Input n m h)
local notation "G" => ofInput P
local notation "near" => NativeBranchComponents.Comparison G
local notation "component" => NativeBranchComponents.comparisonAt G

def flags :=
  let keep := MSTTreeBuilder.flagIds m P.retained
  let windows := NativeBranchComponents.flags G
  Vector.ofFn (fun i => keep.get i && windows.get i && decide ((P.edges.get i).left≠P.source ∧ (P.edges.get i).right≠P.source))

abbrev Piece := NativeBareComponents.Block P.edges (flags P)
abbrev piece := NativeBareComponents.block P.edges (flags P)
abbrev groups := NativeBareComponents.groups P.edges (flags P)
abbrev root (a : Piece P) := (NativeBareComponents.partition P.edges (flags P)).2.roots.get a
abbrev size (a : Piece P) := ((groups P).get a).length

theorem flag {x y : Fin n} {i : Fin m} (edge : Uses P.edges x i y) :
    (flags P).get i=true ↔ i∈P.retained ∧ near x y ∧ x≠P.source ∧ y≠P.source := by
  rw [flags,show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt]
  simp only [Bool.and_eq_true,NativeBranchComponents.flag_at G edge,decide_eq_true_eq,and_assoc]
  have mark : (MSTTreeBuilder.flagIds m P.retained).get i=true ↔ i∈P.retained := MSTTreeBuilder.flagged P.retained i
  rw [mark]
  obtain ⟨e,read,_,dir⟩ := edge
  obtain rfl := Option.some.inj read
  rcases dir with ⟨l,r⟩|⟨r,l⟩ <;> rw [l,r] <;> tauto

theorem member (a : Piece P) (x : Fin n) : x∈(groups P).get a ↔ piece P x=a := NativeBareComponents.group_at ..

theorem nonempty (a : Piece P) : 0<size P a :=
  List.length_pos_of_mem ((member P a (root P a)).mpr ((NativeRadialSCC.valid _).root a))

theorem volume (a : Piece P) : size P a≤max 1 h := by
  let z := root P a
  have paths {x} (member_ : x∈(groups P).get a) : Path (NativeSmallBranchMetrics.Branch P) z x := by
    have path := (NativeBareComponents.connected P.edges (flags P) z x).mp
      (((NativeRadialSCC.valid _).root a).trans ((member P a x).mp member_).symm)
    apply path.mono
    rintro u v ⟨i,inc,yes⟩
    obtain ⟨stored,_,left,right⟩ := (flag P inc).mp yes
    exact ⟨⟨i,stored,inc,trivial⟩,left,right⟩
  have nd := NativeBareComponents.unique P.edges (flags P) a
  by_cases eq : z=P.source
  · have singleton : (groups P).get a⊆[z] := by
      intro x inA
      have path := paths inA
      cases path with
      | nil => simp
      | cons edge _ => exact False.elim (edge.2.1 eq)
    exact (nd.length_le_of_subset singleton).trans (le_max_left _ _)
  · obtain ⟨ls,small,all⟩ := P.branch z eq
    exact (nd.length_le_of_subset (l₂:=ls) (fun x here => all x (paths here))).trans (small.le.trans (le_max_right _ _))

theorem mass : (∑a : Piece P,size P a)≤n :=
  (NativeGroupedSlots.bucket_mass (fun x => some (piece P x)) (List.finRange n)).trans_eq List.length_finRange

theorem compared {x y : Fin n} (eq : piece P x=piece P y) : component x=component y := by
  apply (NativeBranchComponents.comparison_exact G x y).mpr
  apply ((NativeBareComponents.connected P.edges (flags P) x y).mp eq).mono
  rintro u v ⟨i,inc,yes⟩
  exact ⟨i,inc,((flag P inc).mp yes).2.1⟩

theorem atomic {x y : Fin n} (same : atom P x=atom P y) : piece P x=piece P y := by
  apply (NativeBareComponents.connected P.edges (flags P) x y).mpr
  apply ((NativeBranchAtomTrees.spanning P).mp same).mono
  rintro u v ⟨i,held,inc,l,r⟩
  have yes := (List.mem_filter.mp held).2
  have pay := (NativeBranchDispatch.internal P inc).mp yes
  have radEq : NativeSmallBranchMetrics.radius P u=NativeSmallBranchMetrics.radius P v := by
    by_contra different
    have heavy := (G).change inc different
    have low := NativeBranchWindows.low_le G u
    have high := NativeBranchWindows.low_le G v
    have bound := (max_le_max low high).trans heavy
    have scale : (P.edges.get i).weight≤16*(P.edges.get i).weight := le_mul_of_one_le_left' (by norm_num)
    exact pay.not_ge (bound.trans scale)
  have span (a : Fin n) : NativeBranchCalendarGeometry.radius G a≤16*NativeBranchCalendarGeometry.length G a :=
    ((G).span a).1.trans (le_mul_of_one_le_left' (by norm_num))
  change NativeBranchCalendarGeometry.radius G u=NativeBranchCalendarGeometry.radius G v at radEq
  exact ⟨i,inc,(flag P inc).mpr ⟨(List.mem_filter.mp held).1,⟨radEq ▸ span v,radEq.symm ▸ span u⟩,l,r⟩⟩

end UndirectedSSSP.NativeBranchPieces
