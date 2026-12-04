import NativeLargeBottlenecks
import NativeAuxiliaryCoordinates
import NativeSpanningIds

/-! Read the genuine owner changes of the physical MST in one traversal.
The resulting sparse pivot links retain the crossing edge's original ID
and price, including ties. Every input row crosses a path of such links
within its price, and the number of links is paid by the actual pivots. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeCutRows
open scoped NNReal
open OriginalSSSP (Edges)
open NativeLargePivots (Stage)
open NativeLargeOwnerPaths (host)
open NativeLargeOwners (arms kept Pivot)
open NativeLargeBottlenecks (TreeStep)
open TruncatedPrim (Connected)
open LocalArms (Uses)
open Bottleneck (Path)
open MSTTreeBuilder (Named)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j)

def emit (different : Fin m → Bool) : Named n m → List (Fin m) → List (Fin m)
  | .vertex _, rest => rest
  | .join l d r, rest =>
    let later := emit different l (emit different r rest)
    if different d.1 then d.1::later else later

theorem emit_eq (different : Fin m→Bool) (t : Named n m) (rest : List (Fin m)) :
    emit different t rest=t.ids.filter different++rest := by
  induction t generalizing rest with
  | vertex => rfl
  | join l d r il ir => simp only [emit,Named.ids,List.filter_cons,List.filter_append,il,ir]; split <;> simp only [List.cons_append,List.append_assoc]

def crosses (i : Fin m) := (arms p (es.get i).left).owner≠(arms p (es.get i).right).owner
instance (i : Fin m) : Decidable (crosses p i) := inferInstanceAs (Decidable (_≠_))

def ids :=
  let owner := arms p
  emit (fun i => decide ((owner (es.get i).left).owner≠(owner (es.get i).right).owner)) p.mst.tree []

theorem ids_eq : ids p=p.mst.tree.ids.filter (fun i => decide (crosses p i)) := by
  rw [ids,emit_eq,List.append_nil]; rfl

theorem listed (i : Fin m) : i∈ids p ↔ i∈p.mst.tree.ids ∧ crosses p i := by simp [ids_eq]

def Side (b : ℝ≥0) (x y : Fin n) : Prop := ∃i∈ids p,(es.get i).weight≤b ∧
  ((host p (es.get i).left=x ∧ host p (es.get i).right=y) ∨ (host p (es.get i).left=y ∧ host p (es.get i).right=x))

theorem projected {b : ℝ≥0} {x y : Fin n} (step : TreeStep p b x y) : Path (Side p b) (host p x) (host p y) := by
  obtain ⟨⟨i,face⟩,selected,affordable,l,r⟩ := step
  by_cases same : host p x=host p y
  · rw [same]; exact .nil _
  · cases face
    · change (es.get i).left=x at l
      change (es.get i).right=y at r
      subst x y
      exact .cons ⟨i,(listed p i).mpr ⟨selected,fun h => same (congrArg (NativeLargeOwners.sites p).get h)⟩,
        affordable,.inl ⟨rfl,rfl⟩⟩ (.nil _)
    · change (es.get i).right=x at l
      change (es.get i).left=y at r
      subst x y
      exact .cons ⟨i,(listed p i).mpr ⟨selected,fun h => same (congrArg (NativeLargeOwners.sites p).get h.symm)⟩,
        affordable,.inr ⟨rfl,rfl⟩⟩ (.nil _)

theorem paid (i : Fin m) : Path (Side p (es.get i).weight) (host p (es.get i).left) (host p (es.get i).right) := by
  have lift {b : ℝ≥0} {x y} (path : Path (TreeStep p b) x y) : Path (Side p b) (host p x) (host p y) := by
    induction path with
    | nil => exact .nil _
    | cons e _ ih => exact (projected p e).append ih
  exact lift (NativeLargeBottlenecks.replacement p i)

theorem oriented {i : Fin m} {x y} (inc : Uses es x i y) : Path (Side p (es.get i).weight) (host p x) (host p y) := by
  obtain ⟨_,read,_,ends⟩ := inc
  obtain rfl := Option.some.inj read
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact paid p i
  · exact Kruskal.reverse_path (fun ⟨i,h,ok,d⟩ => ⟨i,h,ok,d.symm⟩) (paid p i)

private theorem partition_size : n≤NativeAuxiliaryForest.size p+p.selection.pivots.length := by
  let addr (x : Fin n) : (NativeLargeAuxiliary.V p) ⊕ Pivot p :=
    if p.marked.get x then .inr (arms p x).owner else .inl (NativeLargeAuxiliary.site p x)
  have inject : Function.Injective addr := by
    intro x y same
    cases a : p.marked.get x <;> cases b : p.marked.get y <;> simp [addr,a,b] at same
    · exact NativeAuxiliaryCoordinates.unique p a same
    · exact (NativeLargeOwnerPaths.marked p a).symm.trans
        ((congrArg (NativeLargeOwners.sites p).get same).trans (NativeLargeOwnerPaths.marked p b))
  simpa only [Fintype.card_fin,Fintype.card_sum] using Fintype.card_le_of_injective addr inject

theorem size : (ids p).length≤p.selection.pivots.length := by
  classical
  let graph := NativeAuxiliaryForest.Q p
  let q := NativePhysicalRoot.rooted graph (TruncatedPrim.rows graph) (kept p) (NativeAuxiliaryForest.root p)
    (HandledPrimMST.spanning graph (ReferenceMarkedForest.first_connected es p.marked.get s conn) (NativeAuxiliaryForest.root p))
  have short := NativeSpanningIds.cardinal q.valid
  have full := NativeSpanningIds.cardinal p.mst.valid
  rw [q.allSites,Finset.card_univ,Fintype.card_fin] at short
  rw [p.mst.allSites,Finset.card_univ,Fintype.card_fin] at full
  change q.tree.ids.length+1=NativeAuxiliaryForest.size p at short
  let inside := p.mst.tree.ids.toFinset.filter (fun i => ¬crosses p i)
  have subset : q.tree.ids.toFinset⊆inside := by
    intro i member
    have listed := ReferenceOwnerRadii.named_in_selected q.valid (List.mem_toFinset.mp member)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (NativeLargeOwners.first_subset p i listed),
      fun bad => bad (NativeLargeOwnerPaths.constant p i listed)⟩
  have low := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup (NativeSpanningIds.separate q.valid)] at low
  have sum := Finset.card_filter_add_card_filter_not (s:=p.mst.tree.ids.toFinset) (crosses p)
  have actual : p.mst.tree.ids.toFinset.filter (crosses p)=(ids p).toFinset := by
    ext i
    simpa only [Finset.mem_filter,List.mem_toFinset] using (listed p i).symm
  have distinct : (ids p).Nodup := ids_eq p ▸ (NativeSpanningIds.separate p.mst.valid).filter _
  rw [actual,List.toFinset_card_of_nodup distinct,List.toFinset_card_of_nodup (NativeSpanningIds.separate p.mst.valid)] at sum
  change (ids p).length+inside.card=p.mst.tree.ids.length at sum
  have bound := partition_size p
  omega

theorem sparse : (ids p).length≤17*(1+n/NativeLargePivots.limit n) := (size p).trans (NativeLargePivots.count p)

end UndirectedSSSP.NativeLargeCutRows
