import NativeBranchPieceEvents
import NativeGapRelease

/-! The sparse scanner's neighbors are the actual consecutive positive atom
representatives. Each message uses a cached original-tree LCA distance, the
sending atom's measured reserve and a certificate of original-edge incidence. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchPieceChildren
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows key)
open NativeBranchDispatch (atom representative)
open NativeClockGaps (Anchors Leg Route)
open NativeBranchGapCharges (pairs)
open OriginalSSSP (Edges)
variable {n m h : Nat}

def points (n : Nat) : Anchors (Fin n) (Fin n) := ⟨id,fun _ => 0⟩

private theorem numbered (es : Edges n m) {u v : Fin n} {z : ℝ}
    (walk : PathBound.Weighted (LocalArms.physical es) u v z) :
    ∃p : ℝ≥0,(p:ℝ)=z ∧ Nonempty (Route (OriginalSSSP.Graph es) u v p) := by
  induction walk with
  | nil x => exact ⟨0,rfl,⟨.point _⟩⟩
  | @cons x y v w d edge _ ih =>
    obtain ⟨i,inc,rfl⟩ := edge
    obtain ⟨p,rfl,⟨path⟩⟩ := ih
    exact ⟨_,rfl,⟨.join (.edge i (es.get i).weight inc) path⟩⟩

variable (P : Input n m h)
private theorem routed (x y : Fin n) : Nonempty (Route (OriginalSSSP.Graph P.edges) x y (NativeBranchGapDistances.quote P x y)) := by
  obtain ⟨p,eq,route⟩ := numbered P.edges (NativeBranchGapDistances.realized P x y)
  exact (NNReal.coe_injective eq) ▸ route

def leg : (x y : Fin n) → Leg (OriginalSSSP.Graph P.edges) (points n) x y :=
  let quote := NativeBranchGapDistances.quote P
  fun x y => ⟨quote x y,Classical.choice (routed P x y),0,by simp [points]⟩

theorem cost (x y : Fin n) : (leg P x y).cost=(NativeBranchGapDistances.quote P x y:ℝ) := by simp [leg,NativeClockGaps.Leg.cost]

def anchors (r : Packet P) : Vector (Fin n) (r.2.tail.length+1) := ⟨r.2.sites.toArray,by simp [NativeBranchWidthRuns.Run.sites]⟩

def build : (r : Packet P) → NativeGapRelease.Children (OriginalSSSP.Graph P.edges) (points n) r.2.tail.length :=
  let charges := NativeBranchReserves.table P
  let owners := (NativeBareComponents.partition P.edges (NativeBranchDispatch.flags P)).2.owner
  let route := leg P
  fun r =>
    let names := anchors P r
    let reserves := names.map (fun x => (charges.get (owners.get x):ℝ))
    ⟨names,reserves,fun i => by
        change 0≤((names.map (fun x => (charges.get (owners.get x):ℝ))).get i)
        rw [show ((names.map (fun x => (charges.get (owners.get x):ℝ))).get i)=(charges.get (owners.get (names.get i)):ℝ) from Vector.getElem_map _ i.isLt]
        exact NNReal.coe_nonneg _,fun i => route (names.get i.castSucc) (names.get i.succ)⟩

theorem reserve (r : Packet P) (i : Fin (r.2.tail.length+1)) :
    ((build P r).reserve.get i)=( (NativeBranchReserves.table P).get (atom P ((anchors P r).get i)):ℝ) :=
  Vector.getElem_map _ i.isLt

theorem diameter (r : Packet P) (i : Fin (r.2.tail.length+1)) (x : Fin n)
    (same : atom P x=atom P ((anchors P r).get i)) : (leg P x ((anchors P r).get i)).cost≤(build P r).reserve.get i := by
  rw [cost,reserve]
  exact_mod_cast (same ▸ (NativeBranchReserves.diameter P same))

private theorem adjacent (f : Fin n → Fin n → ℝ≥0) (x : Fin n) (xs : List (Fin n)) :
    (∑i : Fin xs.length,f (x::xs)[i.val] (x::xs)[i.val+1])=pairs f (x::xs) := by
  induction xs generalizing x with
  | nil => simp [pairs]
  | cons y ys ih =>
    have split : (Finset.univ : Finset (Fin (ys.length+1)))=insert 0 (Finset.univ.image Fin.succ) := by
      ext i
      refine Fin.cases ?_ (fun e => ?_) i <;> simp
    have away : (0 : Fin (ys.length+1))∉Finset.univ.image Fin.succ := by simp
    let fee (i : Fin (ys.length+1)) := f (x::y::ys)[i.val] (x::y::ys)[i.val+1]
    change (∑i : Fin (ys.length+1),fee i)=_
    rw [split,Finset.sum_insert away,Finset.sum_image (fun _ _ _ _ eq => Fin.succ_injective _ eq)]
    change f x y+(∑i : Fin ys.length, f (y::ys)[i.val] (y::ys)[i.val+1])=_
    rw [ih]
    rfl

theorem gap (r : Packet P) :
    (∑i : Fin r.2.tail.length,((build P r).between i).cost)=(pairs (NativeBranchGapDistances.quote P) r.2.sites:ℝ) := by
  have eq (i : Fin r.2.tail.length) : ((build P r).between i).cost=
      (NativeBranchGapDistances.quote P (r.2.first::r.2.tail)[i.val] (r.2.first::r.2.tail)[i.val+1]:ℝ) := cost P _ _
  rw [Finset.sum_congr rfl (fun i _ => eq i),←NNReal.coe_sum,adjacent]
  rfl

end UndirectedSSSP.NativeBranchPieceChildren
