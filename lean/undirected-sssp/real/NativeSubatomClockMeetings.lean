import NativeSubatomClockOrigins

/-! Recover the physical original subtree of each finite normalized
LCA. Its endpoints are separated by the raw strict cut at the
selected unit, while every occurrence at either incident child lies
in that same raw root and strict child. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockMeetings
open scoped NNReal
open NativeMergeHierarchy (Tree Link Class)
open NativeScaleRoots (Metric)
open NativeScaleDivergence (Diverges)
open NativeSubatomOrdinalBands (record)
open NativeSubatomIsolatedReplay (priced)
open NativeSubatomMergeEdges (Point real)
open NativeSubatomPhysicalForest (Branch Slot)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {n b m : Nat}

theorem restamp (u v : Fin b→ℝ≥0) (p q : Option (Fin b)) (t : Tree n (Fin b) Metric) {x y : Fin n} {e}
    (d : Diverges x y (record u p t) e) :
    ∃a,Diverges x y (record v q t) a ∧ a.id=e.id ∧ u e.height=u e.id := by
  induction t generalizing p q e with
  | leaf => cases d
  | join l f r il ir =>
    cases d with
    | left was =>
      obtain ⟨a,atA,id,h⟩ := il _ _ was
      exact ⟨a,.left atA,id,h⟩
    | right was =>
      obtain ⟨a,atA,id,h⟩ := ir _ _ was
      exact ⟨a,.right atA,id,h⟩
    | across l r =>
      rw [NativeSubatomOrdinalBands.leaves] at l r
      exact ⟨_,.across ((NativeSubatomOrdinalBands.leaves v _ _).symm ▸ l) ((NativeSubatomOrdinalBands.leaves v _ _).symm ▸ r),rfl,NativeSubatomOrdinalBands.price_at u p f.id⟩
    | back r l =>
      rw [NativeSubatomOrdinalBands.leaves] at l r
      exact ⟨_,.back ((NativeSubatomOrdinalBands.leaves v _ _).symm ▸ r) ((NativeSubatomOrdinalBands.leaves v _ _).symm ▸ l),rfl,NativeSubatomOrdinalBands.price_at u p f.id⟩

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
local notation "src" => NativeSubatomPhysicalForest.source es conn s j
local notation "F" => NativeSubatomPhysicalForest.forest es conn s j
local notation "H" => NativeSubatomPricedForest.fee es conn s j
local notation "P" => NativeSubatomSparseInput.price es conn s j
local notation "K" => NativeSubatomZeroNames.cell es conn s j
local notation "mv" => NativeSubatomPositiveProjection.build es conn s j
local notation "ts" => NativeSubatomClockRouting.forest es conn s j C pos
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "near" => NativeSubatomThresholdCycles.Near es conn s j
local notation "S" => Slot es conn s j
local notation "T" => Branch es conn s j
local notation "at_" => NativeSubatomSparseInput.place es conn s j

def stage (t : T) := record U none (mv t)
local notation "st" => stage es conn s j C pos

theorem present (t : T) (mem : t∈F) : st t∈ts := List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨t,mem,rfl⟩,rfl⟩

theorem raw (t : T) (mem : t∈F) (x : Point n) (inside : K x∈(st t).leaves) : x∈t.leaves := by
  apply NativeSubatomSparseDivergence.raw es conn s j t mem x
  change K x∈(record P none (mv t)).leaves
  change K x∈(record U none (mv t)).leaves at inside
  rw [NativeSubatomOrdinalBands.leaves] at inside ⊢;exact inside

theorem fee (t : T) (_mem : t∈F) (e : Link _ _ _) (occurs : e∈(mv t).links) : e.height.height=(P e.id:ℝ) := by
  rw [NativeSubatomPositiveProjection.actual] at occurs
  obtain ⟨a,_,match_⟩ := NativeSubatomPositiveProjection.original _ _ _ _ _ occurs
  rw [match_.2.2.1,match_.2.2.2.1];rfl

theorem original (t : T) (mem : t∈F) (x y : Fin (4*n)) {e} (d : Diverges (at_ x) (at_ y) (st t) e) :
    ∃a,Diverges (real x) (real y) t a ∧ 0<U e.height ∧ U e.height≤H a := by
  obtain ⟨a,da,id,value⟩ := restamp U P none none (mv t) d
  obtain ⟨z,dz,ids,_⟩ := NativeSubatomSparseDivergence.actual es conn s j t mem (real x) (real y) a da
  obtain ⟨raw,seen,_,_,same,_⟩ := NativeSubatomOrdinalBands.link U none (mv t) e d.member
  have u := NativeSubatomClockRouting.calibrated es conn s j C pos (mv t) (List.mem_map.mpr ⟨t,mem,rfl⟩) raw seen
  rw [fee es conn s j t mem raw seen] at u
  have last : U e.id≤P e.id := by rw [same];exact_mod_cast u.2.1
  have nonzero : 0<U e.id := same.symm ▸ u.1
  have origin : e.id=z.id := id.symm.trans ids
  exact ⟨z,dz,value.trans_gt nonzero,(value.le.trans last).trans_eq (congrArg P origin)⟩

theorem separated (t : T) (mem : t∈F) (x y : Fin (4*n)) {e} (d : Diverges (at_ x) (at_ y) (st t) e) :
    ¬near t (U e.height) x y := by
  obtain ⟨a,old,_,bound⟩ := original es conn s j C pos t mem x y d
  intro close
  have distinct := (NativeSubatomThresholdCycles.root es conn s j t mem).distinct
  have names := NativeSubatomThresholdCycles.leaves es conn s j t
  have under := (NativeSubatomMeetingCuts.divergence (NativeSubatomSparseSeparation.renamed old H)
    (NativeSubatomPricedForest.ordered es conn s j t mem) (names.symm ▸ distinct) (·<U e.height) (fun a b => a.trans_lt b)).mp close
  exact bound.not_gt under

theorem coherent (t : T) (mem : t∈F) (x y w : Fin (4*n)) {e} (d : Diverges (at_ x) (at_ y) (st t) e)
    (same : Class (NativeIntegerRouting.state E) (·<e.height.val) (at_ x) (at_ w)) :
    real w∈t.leaves ∧ near t (U e.height) x w := by
  let a := mv t
  have stored : a∈NativeSubatomPositiveCertificate.forest es conn s j := List.mem_map.mpr ⟨t,mem,rfl⟩
  obtain ⟨v,found,c⟩ := (NativeSubatomMeetingCuts.replay ts (NativeSubatomClockRouting.joined es conn s j C pos)
    (NativeSubatomClockRouting.ordered es conn s j C pos) (NativeSubatomClockRouting.partition es conn s j C pos) _ _ _).mp same
  have good := (NativeSubatomClockRouting.partition es conn s j C pos).nodup_iff.mpr (List.nodup_finRange _)
  have occurs := present es conn s j C pos t mem
  obtain rfl := NativeSubatomSparseDivergence.only ts Tree.leaves good found occurs (Tree.cut_inside _ _ c).1 (NativeSubatomMeetingCuts.ends d).1
  have ends := Tree.cut_inside _ _ c
  have xmem := raw es conn s j C pos t mem (real x) ends.1
  have wmem := raw es conn s j C pos t mem (real w) ends.2
  refine ⟨wmem,(NativeSubatomClockOrigins.cuts es conn s j none t (NativeSubatomSparseBranches.actual es conn s j t mem) _ (original es conn s j C pos t mem x y d).choose_spec.2.1 _ _ xmem wmem).mp ?_⟩
  have unique := (NativeSubatomPositiveCertificate.partition es conn s j).nodup_iff.mpr (List.nodup_finRange _)
  exact NativeSubatomClockCut.localCut U none none a (NativeSubatomClockSpacing.spaced es conn s j C pos a stored)
    (fun e z => (NativeSubatomClockRouting.calibrated es conn s j C pos a stored e z).2.2) ((List.nodup_flatMap.mp unique).1 a stored)
    (NativeSubatomClockRouting.ordered es conn s j C pos _ occurs) _ _ _ _ d c

theorem landing (x y : Fin (4*n)) (apart : at_ x≠at_ y) (i : S)
    (found : NativeIntegerRouting.locate E (at_ x) (at_ y)=some i.val) :
    ∃t∈F,∃e,Diverges (at_ x) (at_ y) (st t) e ∧ e.height=i := by
  have exact_ := NativeSubatomMeetingCuts.replay ts (NativeSubatomClockRouting.joined es conn s j C pos)
    (NativeSubatomClockRouting.ordered es conn s j C pos) (NativeSubatomClockRouting.partition es conn s j C pos)
  have hit := NativeIntegerRouting.meeting E _ _ apart i.val found
  obtain ⟨u,mem,c⟩ := (exact_ (i.val+1) _ _).mp hit.2
  obtain ⟨e,d⟩ := NativeScaleDivergence.exists_divergence u (Tree.cut_inside _ _ c).1 (Tree.cut_inside _ _ c).2 apart
  have clean := (NativeSubatomClockRouting.partition es conn s j C pos).nodup_iff.mpr (List.nodup_finRange _)
  have upper := (NativeSubatomMeetingCuts.divergence d (NativeSubatomClockRouting.ordered es conn s j C pos u mem) ((List.nodup_flatMap.mp clean).1 u mem)
    (fun w => w.val<i.val+1) (fun a b => Nat.lt_of_le_of_lt a b)).mp c
  have lower : i.val≤e.height.val := le_of_not_gt (fun low => hit.1 ((exact_ i.val _ _).mpr ⟨u,mem,d.cut (fun w => w.val<i.val) low⟩))
  obtain ⟨v,atV,rfl⟩ := List.mem_map.mp mem
  obtain ⟨t,atT,rfl⟩ := List.mem_map.mp atV
  exact ⟨t,atT,e,d,Fin.ext (by omega)⟩

end UndirectedSSSP.NativeSubatomClockMeetings
