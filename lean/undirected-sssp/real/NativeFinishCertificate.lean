import NativeFinishSearch
import NativeCertificateOrder

/-! Derive the static tail and root sweeps of the directed discovery
program from the true certificate preorder. A planning row carries its
numbered original graph connection and target child membership. -/

noncomputable section
set_option maxHeartbeats 2500000
namespace UndirectedSSSP.NativeFinishCertificate
open scoped NNReal BigOperators
open NativeMergeHierarchy (Tree Link)
open NativeClockGaps (Leg Anchors)
open NativeCertificateTrace (Trace stationary)
open NativeCertificateTour (Certificate)
open NativeCertificateRestrictions (Node)
open NativeFinishProgram (Arc Program)
open OriginalOutput (Graph)
variable {n d : Nat} {I W V J : Type*} {G : Graph V ℝ≥0 J} {points : Anchors (Fin n) V}
variable {t : Tree n I W}

abbrev home (groups : Fin d→Node t) (i : Fin d) (x : Fin n) := x∈(groups i).tree.leaves

structure Target (G : Graph V ℝ≥0 J) (points : Anchors (Fin n) V) (groups : Fin d→Node t) (Q : ℝ) (x : Fin n) where
  group : Fin d
  entry : Fin n
  belongs : home groups group entry
  leg : Leg G points x entry
  short : leg.cost≤Q

abbrev Buckets (G : Graph V ℝ≥0 J) (points : Anchors (Fin n) V) (groups : Fin d→Node t) (Q : ℝ) :=
  Fin d → (x : Fin n) → List (Target G points groups Q x)

def Target.arc {groups : Fin d→Node t} {Q : ℝ} {x : Fin n} (r : Target G points groups Q x) : Arc G points (home groups) Q :=
  ⟨x,r.group,r.entry,r.belongs,r.leg,r.short⟩

variable (groups : Fin d→Node t) (cert : Certificate G points t) (joined : t.Joined)
    (clean : t.leaves.Nodup) (z : Fin n) (hz : z∈t.leaves) {Q : ℝ}

def sites (i : Fin d) := (cert.tour joined z hz).visits.filter (fun x => decide (home groups i x))

def rows (buckets : Buckets G points groups Q) (i : Fin d) :=
  (sites groups cert joined z hz i).flatMap (fun x => (buckets i x).map Target.arc)

def sweep (buckets : Buckets G points groups Q) (i : Fin d) (a : Fin n) (ha : home groups i a) :=
  NativeFinishSweeps.expand (fun x => (buckets i x).length) <|
    NativeCertificateGaps.between (groups i) cert joined z hz (fun _ => true) a a ha ha

private theorem const_map {B : Type*} (xs : List B) (x : Fin n) : xs.map (fun _ => x)=List.replicate xs.length x := by
  induction xs with | nil => rfl | cons b bs ih => simp [ih,List.replicate_succ]

include clean in
theorem sweep_sites (buckets : Buckets G points groups Q) (i : Fin d) (a : Fin n) (ha : home groups i a) :
    (sweep groups cert joined z hz buckets i a ha).visits=(rows groups cert joined z hz buckets i).map Arc.tail := by
  rw [sweep,NativeFinishSweeps.expand_visits,NativeCertificateGaps.between_visits _ _ _ clean, List.filter_true]
  simp only [rows,List.map_flatMap,List.map_map,sites,home]
  apply List.flatMap_congr
  intro x hx
  exact (const_map (buckets i x) x).symm

theorem sweep_cost (buckets : Buckets G points groups Q) (i : Fin d) (a : Fin n) (ha : home groups i a) :
    (sweep groups cert joined z hz buckets i a ha).cost≤4*((groups i).certificate cert).mass := by
  rw [sweep,NativeFinishSweeps.expand_cost]
  apply NativeCertificateGaps.between_cost

def program (buckets : Buckets G points groups Q) : Program G points (home groups) Q where
  rows := rows groups cert joined z hz buckets
  allowance := fun i => 4*((groups i).certificate cert).mass
  sweep := sweep groups cert joined z hz buckets
  sites := sweep_sites groups cert joined clean z hz buckets
  fee := sweep_cost groups cert joined z hz buckets

def rootSite (i : Fin d) := (NativeCertificateOrder.start (groups i).tree).val

theorem root_inside (i : Fin d) : home groups i (rootSite groups i) := (NativeCertificateOrder.start _).property

def rootBuckets := BusinessIndex.bucketed (fun i : Fin d => some (rootSite groups i)) (List.finRange d)

theorem root_bucketed (x : Fin n) (i : Fin d) : i∈(rootBuckets groups).get x ↔ rootSite groups i=x := by
  simp [rootBuckets,BusinessIndex.bucketed_at]

def rootArc (positive : 0≤Q) (i : Fin d) : Arc G points (home groups) Q :=
  ⟨rootSite groups i,i,rootSite groups i,root_inside groups i,stationary _,by simpa using positive⟩

def roots (positive : 0≤Q) := (cert.tour joined z hz).visits.flatMap (fun x =>
  ((rootBuckets groups).get x).map (rootArc (G := G) (points := points) groups positive))

def rootSweep := NativeFinishSweeps.expand (fun x => ((rootBuckets groups).get x).length) (cert.tour joined z hz)

theorem root_sites (positive : 0≤Q) : (rootSweep groups cert joined z hz).visits=(roots groups cert joined z hz positive).map Arc.tail := by
  rw [rootSweep,NativeFinishSweeps.expand_visits]
  simp only [roots,List.map_flatMap,List.map_map]
  apply List.flatMap_congr
  intro x hx
  have eq : ((rootBuckets groups).get x).map (Arc.tail ∘ rootArc (G := G) (points := points) groups positive)=
      ((rootBuckets groups).get x).map (fun _ => x) :=
    List.map_congr_left (fun i hi => (root_bucketed groups x i).mp hi)
  exact (eq.trans (const_map _ x)).symm

theorem root_cost : (rootSweep groups cert joined z hz).cost=2*cert.mass := by
  rw [rootSweep,NativeFinishSweeps.expand_cost,Certificate.tour_cost]

private theorem separated {B C : Type*} (xs : List B) (f : B→List C) (unique : xs.Nodup)
    (each : ∀x,(f x).Nodup) (one : ∀x y a,a∈f x → a∈f y → x=y) : (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨each x,ih (List.nodup_cons.mp unique).2,?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨s,hs,hb⟩ := List.mem_flatMap.mp hb
    exact (List.nodup_cons.mp unique).1 (one x s a ha hb ▸ hs)

theorem root_ids (positive : 0≤Q) : (roots groups cert joined z hz positive).map Arc.target=
    (cert.tour joined z hz).visits.flatMap (fun x => (rootBuckets groups).get x) := by
  simp [roots,rootArc,List.map_flatMap,List.map_map,Function.comp_def]

theorem root_cover (positive : 0≤Q) (i : Fin d) : i∈(roots groups cert joined z hz positive).map Arc.target := by
  rw [root_ids]
  exact List.mem_flatMap.mpr ⟨rootSite groups i,(cert.tour_visits joined z hz).mem_iff.mpr
    ((groups i).subset (root_inside groups i)),(root_bucketed groups _ i).mpr rfl⟩

include clean in
theorem root_once (positive : 0≤Q) : ((roots groups cert joined z hz positive).map Arc.target).Nodup := by
  rw [root_ids]
  apply separated _ _ (cert.tour_unique joined clean z hz)
  · intro x
    rw [rootBuckets,BusinessIndex.bucketed_at]
    exact (List.nodup_finRange d).filter _
  · intro x y i hx hy
    exact ((root_bucketed groups x i).mp hx).symm.trans ((root_bucketed groups y i).mp hy)

include clean in
theorem root_count (positive : 0≤Q) : (roots groups cert joined z hz positive).length=d := by
  let ls := (roots groups cert joined z hz positive).map Arc.target
  have all : ls.toFinset=Finset.univ := by ext i; simp [ls,root_cover groups cert joined z hz positive i]
  have eq := congrArg Finset.card all
  rw [List.toFinset_card_of_nodup (root_once groups cert joined clean z hz positive)] at eq
  simpa using eq

end UndirectedSSSP.NativeFinishCertificate
