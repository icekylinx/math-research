import NativeMemorySparseRoots

/-! The actual memory plan prepares root RMQ indices once, shares one
sparse ancestor cache per occupied body/root pair, and retains the
integer leaf entries in a direct-address array. Its physical positions
are exactly those of the former reference plan. -/

noncomputable section
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeMemorySparsePlan
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativeRoles (Address Table)
open NativeMemorySparseBody (Body)
open NativeMemoryTargets (Target direction budget)
open OrderedCuts (Location)
open AffordablePlacement (Container front)
open BarrierOrder (HeightOrdered)
open MarkTree (Site)
variable {n b c count : Nat} {trees : Nat→ClockTree}

theorem bank_at {r : Nat} (ts : Fin r→ClockTree) (j : Fin r) :
    (NativeClockQueries.makeBank ts).get j=NativeClockLCA.prepare (ts j) := by
  have retag (p : (i : Fin r)×NativeClockLCA.Index (ts i)) (eq : p=⟨j,NativeClockLCA.prepare (ts j)⟩)
      (root : p.1=j) : (root ▸ p.2)=NativeClockLCA.prepare (ts j) := by
    subst p
    rfl
  exact retag _ (Vector.getElem_ofFn j.isLt) _

def indices (count : Nat) (trees : Nat→ClockTree) : ∀i,NativeClockLCA.Index (trees i) :=
  let shared := NativeClockQueries.makeBank (fun i : Fin count => trees i.val)
  fun i => if good : i<count then shared.get ⟨i,good⟩ else NativeClockLCA.prepare (trees i)

theorem prepared (count : Nat) (trees : Nat→ClockTree) (i : Nat) :
    indices count trees i=NativeClockLCA.prepare (trees i) := by
  unfold indices
  split
  · exact bank_at _ _
  · rfl

def entries (whereAt : Copy n c→Location trees) : Vector (Vector Nat c) (8*n) :=
  Vector.ofFn fun i =>
    let fallback : Fin n := ⟨i.val/8,by have := i.isLt;omega⟩
    let role := Address.decode fallback i.val
    Vector.ofFn fun slot => front (Container.leaf (whereAt ⟨role,slot⟩).site)

theorem entry (whereAt : Copy n c→Location trees) (a : Copy n c) :
    ((entries whereAt).get a.role.index).get a.slot=front (Container.leaf (whereAt a).site) := by
  change ((entries whereAt)[a.role.index.val])[a.slot.val]=_
  simp only [entries,Vector.getElem_ofFn]
  change front (Container.leaf (whereAt ⟨Address.decode _ a.role.index,a.slot⟩).site)=_
  rw [Address.decode_index]

def target {g : ClockTree} (body : Option (Body g)) (order : HeightOrdered g) (x : Site g)
    (entry : Nat) (correct : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ) : Target x :=
  match body with
  | none => ⟨NativePhysicalExtremes.fixed x,NativeScopedPlacements.old_anchor x,0⟩
  | some data => NativeMemorySparseBody.query data order x entry correct dir fee

theorem target_exact {g : ClockTree} (body : Option (Body g)) (order : HeightOrdered g) (x : Site g)
    (entry : Nat) (correct : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ) :
    (target body order x entry correct dir fee).position=
      (NativeMemoryTargets.target (body.bind NativeMemorySparseBody.reference) order x dir fee).position := by
  cases body with
  | none => cases dir <;> rfl
  | some data => exact NativeMemorySparseBody.exact data order x entry correct dir fee

def plan (data : Table n b) (memory : NativeBodyMemory.Table n ℝ) (ε : ℝ)
    (whereAt : Copy n (2*c)→Location trees) (xs : List (Copy n (2*c)))
    (geometry : ∀r : Fin count,HeightOrdered (trees r.val)) :
    (a : Copy n (2*c))→Target (whereAt a).site :=
  let roots := indices count trees
  let cache := NativeMemorySparseRoots.bank roots (prepared count trees) data whereAt xs
  let leaves := entries whereAt
  fun a =>
    let old := whereAt a
    if good : old.tree<count then
      let chosen := (data.get a.site).body.bind (fun body => (NativeMemorySparseRoots.lookup (cache.get body) old.tree).1)
      target chosen (geometry ⟨old.tree,good⟩) old.site ((leaves.get a.role.index).get a.slot)
        (entry whereAt a) (direction a.role.role) (budget memory ε a)
    else ⟨NativePhysicalExtremes.fixed old.site,NativeScopedPlacements.old_anchor old.site,0⟩

theorem position (data : Table n b) (memory : NativeBodyMemory.Table n ℝ) (ε : ℝ)
    (whereAt : Copy n (2*c)→Location trees) (xs : List (Copy n (2*c)))
    (geometry : ∀r : Fin count,HeightOrdered (trees r.val)) (a : Copy n (2*c)) :
    (plan data memory ε whereAt xs geometry a).position=
      (NativeMemoryPlan.plan data memory ε whereAt xs geometry a).position := by
  let cache := NativeMemorySparseRoots.bank (indices count trees) (prepared count trees) data whereAt xs
  have shared : ((data.get a.site).body.bind (fun body => (NativeMemorySparseRoots.lookup (cache.get body) (whereAt a).tree).1)).bind
      NativeMemorySparseBody.reference=
      (data.get a.site).body.bind (fun body => NativeMemoryPlan.atRoot ((NativeMemoryPlan.bank data whereAt xs).get body) (whereAt a).tree) := by
    cases owned : (data.get a.site).body with
    | none => rfl
    | some body => exact NativeMemorySparseRoots.bank_read (indices count trees) (prepared count trees) data whereAt xs body (whereAt a).tree
  unfold plan NativeMemoryPlan.plan
  dsimp only
  split
  · rw [target_exact]
    change (NativeMemoryTargets.target _ _ _ _ _).position=_
    rw [shared]
  · rfl

theorem entry_cells (whereAt : Copy n c→Location trees) :
    (((entries whereAt).toList.map (fun row => row.toArray.size)).sum)=8*n*c := by
  simp only [Vector.size_toArray,List.map_const',Vector.length_toList,List.sum_replicate,nsmul_eq_mul]
  simp

end UndirectedSSSP.NativeMemorySparsePlan
