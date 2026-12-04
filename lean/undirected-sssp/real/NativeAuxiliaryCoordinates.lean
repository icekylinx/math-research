import NativeAuxiliaryForest

/-! Root distances on the actual cheapest-eligible auxiliary graph
supply feasible physical arms to each vertex's own pivot. A path may
switch representatives at the identified root. Every other quotient
vertex has exactly one original site, and every pivot change is paid by
the same dictionary entry used by that original row. -/
noncomputable section
namespace UndirectedSSSP.NativeAuxiliaryCoordinates
open scoped NNReal
open NativeLargePivots (Stage)
open NativeLargeOwners (arms sites)
open NativeLargeOwnerPaths (host)
open NativeLargeAuxiliary (V site Row raw originals)
open NativeAuxiliaryForest (root input original)
open TruncatedPrim (Connected)
open OriginalSSSP (Edges)
open OriginalOutput (OriginalWalk IsDistance)
open LocalArms (Uses)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)

theorem at_root (x : Fin n) : site p x=root p ↔ p.marked.get x=true := by
  rw [show site p x=root p ↔ _ from ReferenceMarkedForest.number_eq _ x s]
  change (if p.marked.get x then s else x)=(if p.marked.get s then s else s) ↔ _
  rw [NativeLargePivots.source p]
  cases flag : p.marked.get x with
  | true => simp
  | false =>
    have diff : x≠s := fun eq => Bool.noConfusion ((eq ▸ flag).symm.trans (NativeLargePivots.source p))
    simp [diff]

theorem unique {x y : Fin n} (ordinary : p.marked.get x=false) (match_ : site p x=site p y) : x=y := by
  have nx : site p x≠root p := fun eq => Bool.noConfusion (ordinary.symm.trans ((at_root p x).mp eq))
  have ny : site p y≠root p := fun eq => nx (match_.trans eq)
  exact (NativeAuxiliaryForest.ordinary p x nx).2.symm.trans ((congrArg (NativeAuxiliaryForest.old p) match_).trans (NativeAuxiliaryForest.ordinary p y ny).2)

/-- Recover the old row in the observed orientation, its physical step,
and the reverse owner detour paid by the corrected auxiliary price. -/
private theorem physical {u v : V p} {r : Row p pos} {w : ℝ≥0}
    (e : OriginalOutput.Incident (OriginalSSSP.Graph (raw p pos)) r u w v) :
    ∃x y c t,site p x=u ∧ site p y=v ∧ OriginalWalk (OriginalSSSP.Graph es) x y c ∧
      OriginalWalk (OriginalSSSP.Graph es) (host p y) (host p x) t ∧ c+t≤w := by
  let i := (originals p pos).get r
  let q := es.get i
  have listed : i∈NativeLargeAuxiliary.ids p pos := by
    change (originals p pos).get r∈_; rw [NativeLargeAuxiliary.id_at]; exact List.get_mem ..
  have eligible : (NativeLargePrices.radial p pos).get i=true := (List.mem_filter.mp listed).2
  obtain ⟨d,bridge,paid⟩ := NativeLargePrices.route p pos i ((NativeLargePrices.eligible p pos i).mp eligible).1
  have one : OriginalWalk (OriginalSSSP.Graph es) q.left q.right q.weight := by
    have row : Uses es q.left i q.right := ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
    simpa only [zero_add] using (OriginalOutput.Walk.snoc (.nil : OriginalWalk (OriginalSSSP.Graph es) q.left q.left 0) row trivial)
  obtain ⟨_,found,cost,index⟩ := e
  obtain rfl := Option.some.inj found
  rw [NativeLargeAuxiliary.row] at cost index
  have budget : q.weight+d≤w := (add_le_add (le_refl q.weight) paid).trans_eq cost
  rcases index with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨q.left,q.right,q.weight,d,a,b,one,ZeroContraction.reverse_walk bridge,budget⟩
  · exact ⟨q.right,q.left,q.weight,d,b,a,ZeroContraction.reverse_walk one,bridge,budget⟩

theorem unwind {u : V p} {w : ℝ≥0} (walk : OriginalWalk (OriginalSSSP.Graph (raw p pos)) (root p) u w) :
    ∀x,site p x=u → ∃c≤w,OriginalWalk (OriginalSSSP.Graph es) (host p x) x c := by
  induction walk with
  | nil =>
    intro x hit
    rw [NativeLargeOwnerPaths.marked p ((at_root p x).mp hit)]
    exact ⟨0,le_rfl,.nil⟩
  | @snoc a b c t i _ e _ ih =>
    intro v hit
    by_cases atRoot : p.marked.get v=true
    · rw [NativeLargeOwnerPaths.marked p atRoot]
      exact ⟨0,zero_le,.nil⟩
    · obtain ⟨x,y,c',d,atX,atY,step,bridge,paid⟩ := physical p pos e
      obtain rfl := unique p (Bool.eq_false_of_not_eq_true atRoot) (hit.trans atY.symm)
      obtain ⟨a',onArm,pre⟩ := ih x atX
      have back := (bridge.append pre).append step
      refine ⟨(d+a')+c',?_,back⟩
      calc
        (d+a')+c' = a'+(c'+d) := by ring
        _ ≤ c+t := add_le_add onArm paid

variable (out : NativeSmallBranchInput.Result (input p pos))

def values : Vector ℝ≥0 n :=
  let names := site p
  let distances := out.labels
  Vector.ofFn (fun x => distances.get (names x))

theorem read (x : Fin n) : (values p pos out).get x=out.labels.get (site p x) := Vector.getElem_ofFn _

theorem correct (x : Fin n) : IsDistance (OriginalSSSP.Graph (raw p pos)) (root p) (site p x) ((values p pos out).get x) := by
  rw [read]; exact (NativeSmallBranchPairs.unpack (original p pos) out).exact _

theorem arm (x : Fin n) : ∃c≤(values p pos out).get x,OriginalWalk (OriginalSSSP.Graph es) (host p x) x c :=
  unwind p pos (correct p pos out x).1 x rfl

theorem triangle {i : Fin m} (survives : (NativeLargePrices.radial p pos).get i=true) {u v} (edge : Uses es u i v) :
    (values p pos out).get v≤(values p pos out).get u+(es.get i).weight+((NativeLargePrices.entries p pos).get i).correction := by
  obtain ⟨r,_,hop,cost⟩ := NativeLargeAuxiliary.endpoints p pos survives edge
  have route := OriginalOutput.Walk.snoc (correct p pos out u).1 hop trivial
  have low := (correct p pos out v).2 _ route
  rwa [cost,←add_assoc] at low

theorem adjacent {i : Fin m} (survives : (NativeLargePrices.radial p pos).get i=true) {u v} (edge : Uses es u i v) :
    (values p pos out).get v≤(values p pos out).get u+2*(es.get i).weight := by
  have low := ((NativeLargePrices.eligible p pos i).mp survives).2
  have paid : ((NativeLargePrices.entries p pos).get i).correction≤(es.get i).weight :=
    (le_mul_of_one_le_left' (one_le_pow_of_one_le' (by norm_num : (1:ℝ≥0)≤2) _)).trans low
  calc
    _ ≤ _ := triangle p pos out survives edge
    _ ≤ (values p pos out).get u+(es.get i).weight+(es.get i).weight := add_le_add le_rfl paid
    _ = _ := by rw [two_mul,add_assoc]
end UndirectedSSSP.NativeAuxiliaryCoordinates
