import NativeSubatomGateThreshold

/-! Charge the actual two-pass Prim trees and the real comparisons of
the two tree-gate scans, send maxima, and receiver minima. The measured
pass returns the same register vector as the proved bottleneck sweep. -/
noncomputable section
namespace UndirectedSSSP.NativeGateBlockCost
open scoped NNReal BigOperators
open Accounting (bits)
open OriginalSSSP (Edges)
open NativeLocalGatePass (Price)
open NativeGateBlockSweep (Block count graph root)
open NativeGateBlockFlow (order offers install crossing)
variable {n m b : Nat} (es : Edges n m) (rank : Vector (Fin b) n)
set_option quotPrecheck false
local notation "mark" => NativeGateBlockSweep.flags es rank
local notation "Ab" => Block es rank

def treeOps (a : Ab) :=
  let g := graph es rank a
  let conn := NativeInducedParts.connected es mark a
  let t := NativeLocalGatePass.tree g conn (root es rank a)
  NativeTwoPass.work (OriginalLocal.tagged g) conn+NativeTreeGates.comparisons t.tree

def bill (rev : Bool) (a : Ab) :=
  treeOps es rank a+count es rank a+2*((crossing es rank rev).get a).length

def measured (rev : Bool) (seeds : Vector Price n) :=
  let emit := offers es rank rev
  let trees := treeOps es rank
  let bundles := crossing es rank rev
  (order es rank rev).foldl (fun st a =>
    let moves := emit a st.1
    (install st.1 moves,st.2+trees a+(bundles.get a).length+moves.length)) (seeds,0)

theorem trace (rev : Bool) (seeds : Vector Price n) :
    (measured es rank rev seeds).1=NativeGateBlockFlow.sweep es rank rev seeds ∧
      (measured es rank rev seeds).2=∑a : Ab,bill es rank rev a := by
  let emit := offers es rank rev
  let before := treeOps es rank
  let sent (a : Ab) := ((crossing es rank rev).get a).length
  have len (v : Vector Price n) (a : Ab) : (emit a v).length=count es rank a+sent a := by
    have size : (NativeGateBlockSweep.close es rank a v).toList.length=count es rank a := Vector.length_toList
    change (((NativeGateBlockSweep.members es rank).get a).zip (NativeGateBlockSweep.close es rank a v).toList ++ _).length=_
    rw [List.length_append,List.length_zip,size,List.length_map]
    exact congrArg (·+sent a) (Nat.min_self _)
  let move := fun (st : Vector Price n × Nat) (a : Ab) =>
    (install st.1 (emit a st.1),st.2+before a+sent a+(emit a st.1).length)
  let targets := order es rank rev
  have fold (xs : List Ab) (st : Vector Price n × Nat) :
      (xs.foldl move st).1=xs.foldl (fun v a => install v (emit a v)) st.1 ∧
      (xs.foldl move st).2=st.2+(xs.map (bill es rank rev)).sum := by
    induction xs generalizing st with
    | nil => simp
    | cons a as_ ih =>
      obtain ⟨one,two⟩ := ih (move st a)
      refine ⟨one,?_⟩
      rw [List.foldl_cons,two,List.map_cons,List.sum_cons]
      change (st.2+before a+sent a+(emit a st.1).length)+_=_
      rw [len]
      unfold bill
      change _=st.2+((before a+count es rank a+2*sent a)+_)
      omega
  obtain ⟨value,cost⟩ := fold targets (seeds,0)
  have perm := NativeIntegerBuckets.perm (NativeGateBlockFlow.priority es rank rev) (List.finRange (NativeBareComponents.partition es mark).1)
  have mapped : (targets.map (bill es rank rev)).sum=((List.finRange _).map (bill es rank rev)).sum := (perm.map _).sum_eq
  rw [mapped,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at cost
  refine ⟨value,?_⟩
  change (targets.foldl move (seeds,0)).2=_
  exact cost.trans (Nat.zero_add _)

theorem paid (rev : Bool) (seed : Vector Price n) :
    (measured es rank rev seed).2≤1600*(m+n*(bits (bits (n+2))+1)) := by
  let k := bits (bits (n+2))
  let v := count es rank
  let e := NativeInducedParts.edges es mark
  let out := fun a : Ab => ((crossing es rank rev).get a).length
  have countV : (∑a : Ab,v a)≤n := (NativeGroupedSlots.bucket_mass (fun x => some (NativeGateBlockSweep.owner es rank x)) (List.finRange n)).trans_eq List.length_finRange
  have countE : (∑a : Ab,e a)≤m := NativeInducedParts.mass es mark
  have countOut : (∑a : Ab,out a)≤m :=
    (NativeGroupedSlots.bucket_mass (fun i => let x := NativeGateBlockSweep.owner es rank (NativeGateBlockFlow.tail es rev i)
                                            if x=NativeGateBlockSweep.owner es rank (NativeGateBlockFlow.head es rev i) then none else some x)
      (List.finRange m)).trans_eq List.length_finRange
  have each (a : Ab) : bill es rank rev a≤500*e a+1500*(v a*k)+8*v a+2*out a := by
    let g := graph es rank a
    let conn := NativeInducedParts.connected es mark a
    let t := NativeLocalGatePass.tree g conn (root es rank a)
    have prim := NativeTwoPass.charged (OriginalLocal.tagged g) conn
    have scans := NativeLocalGatePass.comparisons g conn (root es rank a)
    have nonempty : 0<v a := NativeInducedParts.positiveV es mark a
    have vsize : v a≤n := (Finset.single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans countV
    have lim : bits (NativeTwoPass.budget (v a))≤k := LocalCosts.bits_mono (LocalCosts.bits_mono (Nat.add_le_add_right vsize _))
    have core : (v a+2)*bits (NativeTwoPass.budget (v a))≤3*(v a*k) := by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) lim
    change NativeTwoPass.work (OriginalLocal.tagged g) conn≤500*(e a+(v a+2)*bits (NativeTwoPass.budget (v a))) at prim
    change NativeTreeGates.comparisons t.tree+6=7*v a at scans
    change NativeTwoPass.work (OriginalLocal.tagged g) conn+NativeTreeGates.comparisons t.tree+v a+2*out a≤_
    omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => each a)
  rw [(trace es rank rev seed).2]
  apply total.trans
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  have dominated := Nat.mul_le_mul_right k countV
  change _≤1600*(m+n*(k+1))
  have eq : n*(k+1)=n*k+n := by ring
  rw [eq]
  omega

end UndirectedSSSP.NativeGateBlockCost
