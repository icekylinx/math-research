import NativeSmallBranchInput
import NativeNamedCuts
import NativeFundamentalPrices

/-! The small-branch input's actual retained IDs are exactly the
rooted spanning tree IDs. Each has a physical cut whose crossing input
rows pay its numerical weight, including arbitrary equal-weight ties. -/
noncomputable section
namespace UndirectedSSSP.NativeSmallBranchTree
open scoped NNReal
open NativeSmallBranchInput (Input Step rooted)
open TruncatedPrim (Dart tail head Walk)
open Bottleneck (Path)
open NativeFundamentalPrices (Cut)
variable {n m h : Nat} (P : Input n m h)

theorem ids : P.retained.toFinset=(rooted P).tree.ids.toFinset := by
  have count := NativeSpanningIds.cardinal (rooted P).valid
  rw [(rooted P).allSites,Finset.card_univ,Fintype.card_fin] at count
  have sub : (rooted P).tree.ids.toFinset⊆P.retained.toFinset := by
    intro i held
    exact List.mem_toFinset.mpr (ReferenceOwnerRadii.named_in_selected (rooted P).valid (List.mem_toFinset.mp held))
  have bound : P.retained.toFinset.card≤(rooted P).tree.ids.toFinset.card := by
    rw [List.toFinset_card_of_nodup (NativeSpanningIds.separate (rooted P).valid)]
    have left := (List.toFinset_card_le P.retained).trans P.count
    omega
  exact (Finset.eq_of_subset_of_card_le sub bound).symm

theorem member (i : Fin m) : i∈P.retained ↔ i∈(rooted P).tree.ids := by
  simpa only [List.mem_toFinset] using (show i∈P.retained.toFinset ↔ i∈(rooted P).tree.ids.toFinset from by rw [ids P])

theorem unique : P.retained.Nodup := by
  have count := NativeSpanningIds.cardinal (rooted P).valid
  rw [(rooted P).allSites,Finset.card_univ,Fintype.card_fin] at count
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(P.retained:Multiset (Fin m)))).mp
  change P.retained.toFinset.card=P.retained.length
  rw [ids P,List.toFinset_card_of_nodup (NativeSpanningIds.separate (rooted P).valid)]
  have upper := P.count
  have lower := List.toFinset_card_le P.retained
  rw [ids P,List.toFinset_card_of_nodup (NativeSpanningIds.separate (rooted P).valid)] at lower
  omega

theorem partition (i : Fin m) (listed : i∈P.retained) :
    Nonempty (ReferenceOwnerSeparation.Fundamental (OriginalLocal.tagged P.edges) P.retained i) := by
  obtain ⟨part⟩ := NativeNamedCuts.actual (rooted P).valid i ((member P i).mp listed)
  exact ⟨⟨part.side,part.separates,fun j held cross => part.only j ((member P j).mp held) cross⟩⟩

theorem lower (i : Fin m) (part : ReferenceOwnerSeparation.Fundamental (OriginalLocal.tagged P.edges) P.retained i)
    {x y : Fin n} {bound : ℝ≥0} (walk : Path (Step P.edges P.retained (·≤bound)) x y)
    (crossing : part.side x≠part.side y) : (P.edges.get i).weight≤bound := by
  induction walk with
  | nil => contradiction
  | @cons x y z edge _ ih =>
    obtain ⟨j,held,⟨row,read,_,ends⟩,paid⟩ := edge
    obtain rfl := Option.some.inj read
    by_cases constant : part.side x=part.side y
    · exact ih (fun eq => crossing (constant.trans eq))
    · have cross : part.side ((OriginalLocal.tagged P.edges).edge j).x≠
          part.side ((OriginalLocal.tagged P.edges).edge j).y := by
        change part.side (P.edges.get j).left≠part.side (P.edges.get j).right
        rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> first | exact constant | exact Ne.symm constant
      exact part.only j held cross ▸ paid

theorem cuts (i : Fin m) (listed : i∈P.retained) : Nonempty (Cut P.edges P.retained i) := by
  obtain ⟨part⟩ := partition P i listed
  refine ⟨⟨part.side,part.separates,?_,?_⟩⟩
  · intro j held cross
    exact congrArg P.edges.get (part.only j held cross)
  · intro j cross
    exact lower P i part (P.minimax j) cross

theorem threshold {bound : ℝ≥0} {x y : Fin n}
    (walk : Path (fun u v => ∃i,LocalArms.Uses P.edges u i v ∧ (P.edges.get i).weight≤bound) x y) :
    Path (Step P.edges P.retained (·≤bound)) x y := by
  induction walk with
  | nil => exact .nil _
  | @cons x y z first _ ih =>
    obtain ⟨i,⟨row,read,_,ends⟩,paid⟩ := first
    obtain rfl := Option.some.inj read
    have selected : Path (Step P.edges P.retained (·≤bound)) (P.edges.get i).left (P.edges.get i).right :=
      (P.minimax i).mono (fun ⟨j,held,inc,small⟩ => ⟨j,held,inc,small.trans paid⟩)
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · exact (a ▸ b ▸ selected).append ih
    · have back := Kruskal.reverse_path (r:=Step P.edges P.retained (·≤bound))
        (fun ⟨j,held,inc,small⟩ => ⟨j,held,inc.reverse,small⟩) selected
      exact (b ▸ a ▸ back).append ih

end UndirectedSSSP.NativeSmallBranchTree
