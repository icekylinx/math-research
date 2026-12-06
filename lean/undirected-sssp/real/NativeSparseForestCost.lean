import NativeSparseJobCost

/-! Global Section 10 summation of matched-group donor work. A single sparse
body/root catalogue is bucketed by root. Only roots enabled by the actual
archive execute, and each starts with the previous job's physical book. -/

noncomputable section
namespace UndirectedSSSP.NativeSparseForestCost

open scoped NNReal
open BodyRootVolume (RoleId Run Ticket)
open NativeCompactRosters (Part byRoot)
open NativeSparseJobCost (volume)
open NativeRootForest (Job)
open ClosedPhysicalRoot (Book)
open Accounting (bits)

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {n c b r : Nat} {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

structure Result (A T : Type*) where
  book : Book A T
  donorWork : Nat

def runJobs (compare : DecidableLE ℝ) (decode : RoleId n c → T) (rows : PhysicalBusiness.GraphRows g point)
    (seeds : List Nat) (jobs : Fin r → Job A T) (table : Vector (List (Part n c b r)) r) :
    List (Fin r) → Book A T → Result A T
  | [],book => ⟨book,0⟩
  | i::ids,book =>
    let j := jobs i
    if GraphForest.rootEnabled seeds book j.id then
      let out := NativeSparseJobCost.run compare decode rows j book (table.get i)
      let later := runJobs compare decode rows seeds jobs table ids out.state.book
      ⟨later.book,NativeSparseJobCost.work out.acc+later.donorWork⟩
    else runJobs compare decode rows seeds jobs table ids book

private theorem jobs_exact (compare : DecidableLE ℝ) (decode : RoleId n c → T) (rows : PhysicalBusiness.GraphRows g point)
    (seeds : List Nat) (jobs : Fin r → Job A T) (table : Vector (List (Part n c b r)) r)
    (cap : Nat) (fits : ∀ i, ∀ p∈table.get i, p.members.length≤cap) (ids : List (Fin r)) (book : Book A T) :
    let out := runJobs compare decode rows seeds jobs table ids book
    out.book=(NativeRootForest.run rows seeds (ids.map jobs) book).book ∧
      out.donorWork ≤ 6523*((ids.map (fun i => volume (table.get i))).sum*bits cap) := by
  induction ids generalizing book with
  | nil => simp [runJobs,NativeRootForest.run]
  | cons i later ih =>
    let j := jobs i
    let s := NativeSparseJobCost.run compare decode rows j book (table.get i)
    have actual := NativeSparseJobCost.bounded compare decode rows j book (table.get i) cap (fits i)
    by_cases on : GraphForest.rootEnabled seeds book j.id=true
    · have yes : GraphForest.rootEnabled seeds book (jobs i).id=true := on
      simp only [runJobs,List.map_cons,NativeRootForest.run,yes,ite_true,List.sum_cons,Nat.add_mul,Nat.mul_add]
      have sync : s.state.book=(j.run rows book).after := congrArg NativePhysicalCalendar.State.book actual.1
      obtain ⟨book',cost⟩ := ih s.state.book
      refine ⟨book'.trans (congrArg (fun b => (NativeRootForest.run rows seeds (later.map jobs) b).book) sync),?_⟩
      exact Nat.add_le_add actual.2 cost
    · have no : GraphForest.rootEnabled seeds book (jobs i).id≠true := on
      simp only [runJobs,List.map_cons,NativeRootForest.run,ite_eq_right no,List.sum_cons,Nat.add_mul,Nat.mul_add]
      obtain ⟨eq,paid⟩ := ih book
      exact ⟨eq,by omega⟩

private theorem bucket_volume (parts : List (Part n c b r)) :
    ∑ i : Fin r, volume ((byRoot parts).get i)=volume parts := by
  induction parts with
  | nil => simp [NativeCompactRosters.byRoot_exact,volume]
  | cons p rest ih =>
    have each (i : Fin r) : volume ((byRoot (p::rest)).get i)=
        (if i=p.first.root then p.members.length else 0)+volume ((byRoot rest).get i) := by
      by_cases same : i=p.first.root
      · subst i; simp [NativeCompactRosters.byRoot_exact,volume]
      · simp [NativeCompactRosters.byRoot_exact,same,Ne.symm same,volume]
    simp_rw [each]
    rw [Finset.sum_add_distrib,ih]
    simp [volume]

/-- Exact native activation with the sparse pairs compiled from real owner
slots and root assignments. -/
def run (compare : DecidableLE ℝ) (decode : RoleId n c → T) (rows : PhysicalBusiness.GraphRows g point)
    (seeds : List Nat) (jobs : Fin r → Job A T) (owner : Vector (Option (Fin b)) n)
    (root : RoleId n c → Option (Fin r)) (book : Book A T) :=
  let cat := BodyRootVolume.fromOwners owner root
  runJobs compare decode rows seeds jobs (byRoot cat.groups) (List.finRange r) book

theorem global (compare : DecidableLE ℝ) (decode : RoleId n c → T) (rows : PhysicalBusiness.GraphRows g point)
    (seeds : List Nat) (jobs : Fin r → Job A T) (owner : Vector (Option (Fin b)) n)
    (root : RoleId n c → Option (Fin r)) (book : Book A T) (d : Nat)
    (localSize : ∀ i, (BodyRootVolume.vertices owner i).length<2*d) :
    let out := run compare decode rows seeds jobs owner root book
    out.book=(NativeRootForest.run rows seeds ((List.finRange r).map jobs) book).book ∧
      out.donorWork≤6523*((c*n)*bits (c*(2*d))) := by
  let parts := (BodyRootVolume.fromOwners owner root).groups
  have fit (i : Fin r) (p : Part n c b r) (found : p∈(byRoot parts).get i) : p.members.length≤c*(2*d) := by
    rw [NativeCompactRosters.byRoot_exact] at found
    exact (BodyRootVolume.occupied_pair_cap owner root d localSize (List.mem_filter.mp found).1).le
  have whole := jobs_exact compare decode rows seeds jobs (byRoot parts) (c*(2*d)) fit (List.finRange r) book
  have counts := whole.2
  rw [←List.sum_toFinset _ (List.nodup_finRange r),List.toFinset_finRange,bucket_volume] at counts
  exact ⟨whole.1,counts.trans (Nat.mul_le_mul_left 6523 (Nat.mul_le_mul_right _ (BodyRootVolume.volume_sum owner root)))⟩

/-- The hardening geometry proves the body cap and total population. Thus the
matched component of the actual forest costs O(n L(n)) without a supplied
per-body work ledger, callback list or sparse-volume inequality. -/
theorem geometry_fourth {m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    (p : OriginalMarks.Prepared es s k) (positive : ∀ i, 0<(es i).cost) (hk : 0<k) (d : Nat) (hd : 0<d)
    (G A₀ factor : ℝ≥0) (scale : ℝ≥0 → ℝ≥0) (width : 2*d=Accounting.blockSize n)
    (compare : DecidableLE ℝ) (decode : RoleId n c → T) (rows : PhysicalBusiness.GraphRows g point)
    (seeds : List Nat) (jobs : Fin r → Job A T) (root : RoleId n c → Option (Fin r)) (book : Book A T) :
    let geom := HardeningPipeline.geometry p positive hk d hd G A₀ factor scale
    let out := run compare decode rows seeds jobs geom.owner root book
    out.book=(NativeRootForest.run rows seeds ((List.finRange r).map jobs) book).book ∧
      out.donorWork≤6523*c*(1+bits (c+2))*(n*Accounting.L n) := by
  let geom := HardeningPipeline.geometry p positive hk d hd G A₀ factor scale
  have found := global compare decode rows seeds jobs geom.owner root book d
    (HardeningPipeline.geometry_body_size p positive hk d hd G A₀ factor 0 scale)
  have bit : bits (c*(2*d))≤Accounting.L n + bits (c+2) := by
    rw [width]
    exact (LocalCosts.bits_mono (show c*Accounting.blockSize n≤2+c*Accounting.blockSize n by omega)).trans
      (SSSP.OrderedGrouping.Costs.multiplicity_bits n c)
  have pos : 1≤Accounting.L n := Accounting.iter_pos 4 n
  have extra : bits (c+2)≤bits (c+2)*Accounting.L n := by simpa using Nat.mul_le_mul_left (bits (c+2)) pos
  have aligned : bits (c*(2*d))≤(1+bits (c+2))*Accounting.L n := by rw [Nat.add_mul,Nat.one_mul]; omega
  refine ⟨found.1,found.2.trans ?_⟩
  calc
    _ ≤ 6523*((c*n)*((1+bits (c+2))*Accounting.L n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ aligned)
    _ = _ := by ring

end UndirectedSSSP.NativeSparseForestCost
