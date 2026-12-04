import NativeMemorySparseBounds
import NativeMemoryRootCost

/-! Measured integer-directory and ancestor comparisons in the actual
shared memory plan. Initialization, physical path extraction and later
placement installation are separate operations from these queries. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeMemorySparseQueries
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeCappedForest (ClockTree)
open NativeRoles (Table)
open NativeCopiedRows (Copy)
open NativeMemoryTargets (byBody)
open NativeMemorySparseBody (Body)
open NativeMemorySparsePlan (indices prepared plan target)
open OrderedCuts (Location)
open AffordablePlacement (Container front)
open BarrierOrder (HeightOrdered)
open MarkTree (Site)
variable {n m N b c count : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n}
  {mask : SourceMask es s} {trees : Nat→ClockTree}

theorem target_bound {g : ClockTree} (body : Option (Body g)) (order : HeightOrdered g) (x : Site g)
    (entry : Nat) (correct : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ)
    (cap : Nat) (bound : ∀value,body=some value→value.bases.length≤cap) :
    (target body order x entry correct dir fee).comparisons≤2*Accounting.bits (2*cap)+2 := by
  cases body with
  | none => exact Nat.zero_le _
  | some value =>
    have queried := NativeMemorySparseBody.comparisons value order x entry correct dir fee
    have size := LocalCosts.bits_mono (Nat.mul_le_mul_left 2 (bound value rfl))
    change (NativeMemorySparseBody.query value order x entry correct dir fee).comparisons≤_
    omega

theorem each (data : Table N b) (memory : NativeBodyMemory.Table N ℝ) (ε : ℝ)
    (whereAt : Copy N (2*c)→Location trees) (xs : List (Copy N (2*c)))
    (geometry : ∀r : Fin count,HeightOrdered (trees r.val))
    (cap : Nat) (bound : ∀body,((byBody data xs).get body).length≤cap) (a : Copy N (2*c)) :
    (plan data memory ε whereAt xs geometry a).comparisons≤2*Accounting.bits (2*cap)+2 := by
  unfold plan
  dsimp only
  split
  · apply target_bound
    intro value hit
    cases owned : (data.get a.site).body with
    | none => simp only [owned,Option.bind_none] at hit;contradiction
    | some owner =>
      simp only [owned,Option.bind_some] at hit
      exact (NativeMemorySparseBounds.bank_population (indices count trees) (prepared count trees)
        data whereAt xs owner (whereAt a).tree value hit).trans (bound owner)
  · exact Nat.zero_le _

def queries (data : Table N b) (memory : NativeBodyMemory.Table N ℝ) (ε : ℝ)
    (whereAt : Copy N (2*c)→Location trees) (xs : List (Copy N (2*c)))
    (geometry : ∀r : Fin count,HeightOrdered (trees r.val)) : Nat :=
  let installed := plan data memory ε whereAt xs geometry
  (xs.map (fun a => (installed a).comparisons)).sum

theorem query_bound (data : Table N b) (memory : NativeBodyMemory.Table N ℝ) (ε : ℝ)
    (whereAt : Copy N (2*c)→Location trees) (xs : List (Copy N (2*c)))
    (geometry : ∀r : Fin count,HeightOrdered (trees r.val))
    (cap : Nat) (bound : ∀body,((byBody data xs).get body).length≤cap) :
    queries data memory ε whereAt xs geometry≤xs.length*(2*Accounting.bits (2*cap)+2) := by
  have sum (ys : List (Copy N (2*c))) :
      (ys.map (fun a => (plan data memory ε whereAt xs geometry a).comparisons)).sum≤
        ys.length*(2*Accounting.bits (2*cap)+2) := by
    induction ys with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      have head := each data memory ε whereAt xs geometry cap bound a
      omega
  exact sum xs

def rootQueries (data : Table N b) (whereAt : Copy N c→Location trees) (xs : List (Copy N c)) (count : Nat) : Nat :=
  let cache := NativeMemorySparseRoots.bank (indices count trees) (prepared count trees) data whereAt xs
  (xs.map fun a => (data.get a.site).body.elim 0
    (fun body => (NativeMemorySparseRoots.lookup (cache.get body) (whereAt a).tree).2)).sum

theorem roots_bound (data : Table N b) (whereAt : Copy N c→Location trees) (xs : List (Copy N c)) (count : Nat)
    (cap : Nat) (bound : ∀body,((byBody data xs).get body).length≤cap) :
    rootQueries data whereAt xs count≤xs.length*(Accounting.bits cap+1) := by
  let cache := NativeMemorySparseRoots.bank (indices count trees) (prepared count trees) data whereAt xs
  let fee (a : Copy N c) := (data.get a.site).body.elim 0
    (fun body => (NativeMemorySparseRoots.lookup (cache.get body) (whereAt a).tree).2)
  have each (a : Copy N c) : fee a≤Accounting.bits cap+1 := by
    cases owner : (data.get a.site).body with
    | none => simp [fee,owner]
    | some body =>
      have tests := NativeMemorySparseRoots.comparisons (cache.get body) (whereAt a).tree
      have size : (cache.get body).size≤cap := by
        rw [NativeMemorySparseRoots.bank_size]
        exact (NativeMemoryRootLookup.bank_size data whereAt xs body).trans (bound body)
      have bits := LocalCosts.bits_mono size
      simp only [Accounting.bits] at bits ⊢
      simpa only [fee,owner,Option.elim_some] using tests.trans (by omega)
  have sum (ys : List (Copy N c)) : (ys.map fee).sum≤ys.length*(Accounting.bits cap+1) := by
    induction ys with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      have head := each a
      omega
  exact sum xs

variable (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε)
local notation "D" => NativeMemoryGraft.run q limit ε eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "M" => NativeBodyMemory.fromGeometry (NativeGroupedSolve.geometry q P)

theorem actual (δ η : ℝ) :
    queries T M η (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D) (NativeMemoryJobs.height q P D δ)≤
      10752*(q.addresses.size*Accounting.L q.addresses.size) := by
  have first := query_bound T M η (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D)
    (NativeMemoryJobs.height q P D δ) (448*Accounting.blockSize q.addresses.size)
    (fun body => (NativeMemoryBodyVolume.actual_body_population q limit ε eps body).le)
  have count := NativeMemoryVolume.actual_roster q limit ε eps P
  have bits : Accounting.bits (2*(448*Accounting.blockSize q.addresses.size))≤Accounting.L q.addresses.size+10 := by
    have h := SSSP.OrderedGrouping.Costs.multiplicity_bits q.addresses.size 896
    have fit : 2*(448*Accounting.blockSize q.addresses.size)≤2+896*Accounting.blockSize q.addresses.size := by omega
    exact (LocalCosts.bits_mono fit).trans (by simpa [Accounting.bits] using h)
  have positive : 1≤Accounting.L q.addresses.size := Accounting.iter_pos 4 _
  have fee : 2*Accounting.bits (2*(448*Accounting.blockSize q.addresses.size))+2≤24*Accounting.L q.addresses.size := by omega
  exact first.trans ((Nat.mul_le_mul count fee).trans_eq (by ring))

theorem actual_roots (δ : ℝ) :
    rootQueries T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D) (D).count≤
      4928*(q.addresses.size*Accounting.L q.addresses.size) := by
  have first := roots_bound T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D) (D).count
    (448*Accounting.blockSize q.addresses.size)
    (fun body => (NativeMemoryBodyVolume.actual_body_population q limit ε eps body).le)
  have count := NativeMemoryVolume.actual_roster q limit ε eps P
  have bits : Accounting.bits (448*Accounting.blockSize q.addresses.size)≤Accounting.L q.addresses.size+9 := by
    have h := SSSP.OrderedGrouping.Costs.multiplicity_bits q.addresses.size 448
    exact (LocalCosts.bits_mono (show 448*Accounting.blockSize q.addresses.size≤2+448*Accounting.blockSize q.addresses.size by omega)).trans
      (by simpa [Accounting.bits] using h)
  have positive : 1≤Accounting.L q.addresses.size := Accounting.iter_pos 4 _
  have fee : Accounting.bits (448*Accounting.blockSize q.addresses.size)+1≤11*Accounting.L q.addresses.size := by omega
  exact first.trans ((Nat.mul_le_mul count fee).trans_eq (by ring))

theorem combined (δ η : ℝ) :
    queries T M η (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D) (NativeMemoryJobs.height q P D δ)+
      rootQueries T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D) (D).count≤
      15680*(q.addresses.size*Accounting.L q.addresses.size) := by
  have a := actual q limit ε eps δ η
  have b := actual_roots q limit ε eps δ
  omega

end UndirectedSSSP.NativeMemorySparseQueries
