import NativeSubatomMeetingCuts
import NativeSubatomStrictChildren

/-! Pull an actual divergent pair of compact integer names back to
the exact original physical merge bridge. The rounded price at the
returned physical row is the real interpretation of the integer LCA,
including all equal-band promotions and zero-class contractions. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomSparseDivergence
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleDivergence (Diverges)
open NativeSubatomPositiveProjection (metric)
open NativeSubatomOrdinalBands (record)
open NativeSubatomIsolatedReplay (priced)
open NativeScaleRoots (Metric)
variable {n b k : Nat} (group : Fin n→Fin k) (price : Fin b→ℝ≥0) (len : Link n (Fin b) Nat→ℝ≥0)

def combined (p : Option (Fin b)) (t : Tree n (Fin b) Nat) :=
  record price p (metric group (fun e => price e.id) len t)

theorem covers (p : Option (Fin b)) (t : Tree n (Fin b) Nat) (joined : t.Joined) (order : (priced (fun e => price e.id) t).Ordered)
    (free : ∀e∈t.links,price e.id=0 → group e.tail=group e.head) :
    ∀x∈t.leaves,group x∈(combined group price len p t).leaves := by
  rw [combined,NativeSubatomOrdinalBands.leaves]
  exact (NativeSubatomPositiveLeaves.projection group _ len t joined order free).1

theorem only {A B : Type*} (ts : List A) (f : A→List B) (good : (ts.flatMap f).Nodup)
    {t u} (tmem : t∈ts) (umem : u∈ts) {x} (a : x∈f t) (z : x∈f u) : t=u := by
  induction ts with
  | nil => contradiction
  | cons v ts ih =>
    obtain ⟨_,rest,apart⟩ := List.nodup_append.mp good
    rcases List.mem_cons.mp tmem with rfl|tseen <;> rcases List.mem_cons.mp umem with rfl|useen
    · rfl
    · exact (apart _ a _ (List.mem_flatMap.mpr ⟨u,useen,z⟩) rfl).elim
    · exact (apart _ z _ (List.mem_flatMap.mpr ⟨t,tseen,a⟩) rfl).elim
    · exact ih rest tseen useen

theorem pull (p : Option (Fin b)) (t : Tree n (Fin b) Nat) (joined : t.Joined) (order : (priced (fun e => price e.id) t).Ordered)
    (free : ∀e∈t.links,price e.id=0 → group e.tail=group e.head) (unique : (combined group price len p t).leaves.Nodup)
    (x y : Fin n) (lx : x∈t.leaves) (ly : y∈t.leaves) (e : Link k (Fin b) (Fin b))
    (atE : Diverges (group x) (group y) (combined group price len p t) e) :
    ∃a,Diverges x y t a ∧ e.id=a.id ∧ price e.height=price a.id := by
  induction t generalizing p e with
  | leaf u => cases atE
  | join l a r il ir =>
    unfold combined at atE unique
    rw [metric] at atE unique
    split at atE
    · rename_i pos
      simp only [dite_eq_left pos,record,Tree.leaves] at unique
      obtain ⟨ul,ur,sep⟩ := List.nodup_append.mp unique
      let h := NativeSubatomOrdinalBands.stamp price p a.id
      have fl := fun v (mem : v∈l.links) => free v (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
      have fr := fun v (mem : v∈r.links) => free v (List.mem_cons_of_mem _ (List.mem_append_right _ mem))
      have cl := covers group price len (some h) l joined.2.2.1 order.1 fl
      have cr := covers group price len (some h) r joined.2.2.2 order.2.1 fr
      have left (u : Fin n) (inside : u∈l.leaves++r.leaves) (hit : group u∈(combined group price len (some h) l).leaves) : u∈l.leaves :=
        (List.mem_append.mp inside).resolve_right (fun bad => sep _ hit _ (cr u bad) rfl)
      have right (u : Fin n) (inside : u∈l.leaves++r.leaves) (hit : group u∈(combined group price len (some h) r).leaves) : u∈r.leaves :=
        (List.mem_append.mp inside).resolve_left (fun bad => sep _ (cl u bad) _ hit rfl)
      cases atE with
      | left d =>
        have ends := NativeSubatomMeetingCuts.ends d
        obtain ⟨z,yes,id,eq⟩ := il (some h) joined.2.2.1 order.1 fl ul (left _ lx ends.1) (left _ ly ends.2) _ d
        exact ⟨z,.left yes,id,eq⟩
      | right d =>
        have ends := NativeSubatomMeetingCuts.ends d
        obtain ⟨z,yes,id,eq⟩ := ir (some h) joined.2.2.2 order.2.1 fr ur (right _ lx ends.1) (right _ ly ends.2) _ d
        exact ⟨z,.right yes,id,eq⟩
      | across u v => exact ⟨a,.across (left _ lx u) (right _ ly v),rfl,NativeSubatomOrdinalBands.price_at price p a.id⟩
      | back u v => exact ⟨a,.back (right _ lx u) (left _ ly v),rfl,NativeSubatomOrdinalBands.price_at price p a.id⟩
    · cases atE

open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomPhysicalForest (source Branch Row)
open NativeSubatomSparseInput (place)
open NativeSubatomMergeEdges (Point)
variable {m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "F" => NativeSubatomPhysicalForest.forest es conn s j
local notation "H" => NativeSubatomPricedForest.fee es conn s j
local notation "P" => NativeSubatomSparseInput.price es conn s j
local notation "K" => NativeSubatomZeroNames.cell es conn s j
local notation "L" => NativeSubatomPositiveProjection.length es conn s j
local notation "stage" => combined K P L none

theorem forest : NativeSubatomSparseInput.forest es conn s j=(F).map stage := by
  unfold NativeSubatomSparseInput.forest NativeSubatomPositiveCertificate.forest
  rw [List.map_map]
  rfl

theorem raw (t : Branch es conn s j) (mem : t∈F) (x : Point n) (atX : K x∈(stage t).leaves) : x∈t.leaves := by
  obtain ⟨u,inU,source_⟩ := List.mem_flatMap.mp ((NativeSubatomPhysicalForest.partition es conn s j).mem_iff.mpr (List.mem_finRange x))
  have clean := (NativeSubatomSparseInput.names es conn s j).nodup_iff.mpr (List.nodup_finRange _)
  rw [forest,List.flatMap_map] at clean
  have placed := (NativeSubatomPositiveLeaves.actual es conn s j u inU).1 x source_
  have seen : K x∈(stage u).leaves := by rw [combined,NativeSubatomOrdinalBands.leaves];exact placed
  exact only (F) (fun v => (stage v).leaves) clean mem inU atX seen ▸ source_

theorem actual (t : Branch es conn s j) (mem : t∈F) (x y : Point n) (e) (atE : Diverges (K x) (K y) (stage t) e) :
    ∃a,Diverges x y t a ∧ e.id=a.id ∧ P e.height=H a := by
  have clean := (NativeSubatomSparseInput.names es conn s j).nodup_iff.mpr (List.nodup_finRange _)
  rw [forest,List.flatMap_map] at clean
  have ends := NativeSubatomMeetingCuts.ends atE
  apply pull K P L none t (NativeSubatomPhysicalForest.joined es conn s j t mem) (NativeSubatomPricedForest.ordered es conn s j t mem) _ ((List.nodup_flatMap.mp clean).1 t mem) x y (raw es conn s j t mem x ends.1) (raw es conn s j t mem y ends.2) e atE
  intro a inside cheap
  obtain ⟨l,r,_⟩ := NativeSubatomPhysicalForest.known es conn s j mem inside
  rw [l,r]
  exact NativeSubatomZeroNames.pair es conn s j a.id cheap

end UndirectedSSSP.NativeSubatomSparseDivergence
