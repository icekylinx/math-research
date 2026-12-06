import NativeCertificateNumerical
import NativeTreeMetricRoutes
import NativePhysicalPreorder

/-! Price real-copy groups from one shared certificate preorder and one
shared metric index. For every old subtree, selecting its front or rear
group preserves every requested copy and bounds the sum of actual LCA
quotes by twice the sum of that subtree's original certificate fees. -/

noncomputable section
set_option maxHeartbeats 2300000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCertificateCachedBills
open scoped NNReal
open NativeMergeHierarchy (Tree Link State Valid forest)
open NativeCertificateGraph (entries edges)
open NativeCertificateOrder (start)
open NativeCertificateRestrictions (Node)
open NativeCertificateGaps (Gap)
open NativeClockGaps (Anchors Leg)
open NativeCertificateCopies (roster)
variable {n : Nat} {A I W : Type*}
variable (state : State n I W) (valid : Valid state) (fee : Link n I W→ℝ≥0)
local notation "input" => edges fee (entries (forest state))
local notation "G" => OriginalSSSP.Graph input
local notation "points" => NativeCertificateNumerical.points n

def realEdges : NativeCertificateOrder.Edges state G points := NativeCertificateNumerical.leg state fee

def shared (origin : A→Fin n) (xs : List A) : List A :=
  roster origin xs (NativePhysicalPreorder.run state).sites

include valid fee in
theorem partition (origin : A→Fin n) (xs : List A) : (shared state origin xs).Perm xs := by
  have order := NativePhysicalPreorder.partition state valid (realEdges state fee)
  exact NativeCertificateCopyRoster.perm origin xs _ (order.nodup_iff.mpr (List.nodup_finRange _))
    (fun a _ => order.mem_iff.mpr (List.mem_finRange _))

variable (root : Fin n) (t : Tree n I W) (read : state.trees.get root=some t)
local notation "cert" => NativeCertificateNumerical.certificate state fee root t read
local notation "joined" => valid.joined root t read

def selected (origin : A→Fin n) (xs : List A) (keep : A→Bool) (u : Node t) :=
  ((shared state origin xs).filter (fun a => decide (origin a∈u.tree.leaves))).filter keep

include valid fee in
theorem selected_perm (origin : A→Fin n) (xs : List A) (keep : A→Bool) (u : Node t) :
    (selected state t origin xs keep u).Perm ((xs.filter (fun a => decide (origin a∈u.tree.leaves))).filter keep) :=
  ((partition state valid fee origin xs).filter _).filter _

def numerical (origin : A→Fin n) (xs : List A) (keep : A→Bool) (u : Node t) :=
  NativeCertificateCopyGaps.group origin xs keep u cert joined (start t).val (start t).property

theorem names (origin : A→Fin n) (xs : List A) (keep : A→Bool) (u : Node t) :
    (numerical state valid fee root t read origin xs keep u).map Gap.ends=
      (selected state t origin xs keep u).zip (selected state t origin xs keep u).tail := by
  have where_ (x : Fin n) (inside : decide (x∈u.tree.leaves)=true) :
      x∈NativeCertificateOrder.roster state valid (realEdges state fee) root := by
    rw [NativeCertificateOrder.roster_at state valid (realEdges state fee) root t read]
    exact (NativeCertificateTour.Certificate.tour_visits _ joined (start t).val (start t).property).mem_iff.mpr
      (u.subset (of_decide_eq_true inside))
  have restriction := NativePhysicalPreorder.restriction state valid (realEdges state fee) root
    (fun x => decide (x∈u.tree.leaves)) where_
  rw [NativeCertificateOrder.roster_at state valid (realEdges state fee) root t read] at restriction
  have local_names : ((shared state origin xs).filter (fun a => decide (origin a∈u.tree.leaves)))=
      (roster origin xs ((cert).tour joined (start t).val (start t).property).visits).filter
        (fun a => decide (origin a∈u.tree.leaves)) := by
    unfold shared
    rw [←NativeCertificateCopyRoster.restrict origin xs (NativePhysicalPreorder.run state).sites
      (fun x => decide (x∈u.tree.leaves)),
      ←NativeCertificateCopyRoster.restrict origin xs ((cert).tour joined (start t).val (start t).property).visits
      (fun x => decide (x∈u.tree.leaves))]
    exact congrArg (roster origin xs) restriction
  unfold numerical
  rw [NativeCertificateCopyGaps.named origin xs keep u cert joined (valid.unique root t read)]
  change _=((shared state origin xs).filter _ |>.filter keep).zip ((shared state origin xs).filter _ |>.filter keep).tail
  rw [local_names]

def bill (origin : A→Fin n) (xs : List A) : ℝ :=
  let cached := NativeCertificateMetricCache.query state valid fee
  ((xs.zip xs.tail).map (fun pair => (cached (origin pair.1) (origin pair.2):ℝ))).sum

theorem computed (origin : A→Fin n) (xs : List A) (keep : A→Bool) (u : Node t) :
    bill state valid fee origin (selected state t origin xs keep u)=
      NativeTreeMetricRoutes.total input (t:=(NativeCertificateMetricCache.rooted state valid fee).tree)
        (numerical state valid fee root t read origin xs keep u) := by
  unfold bill
  dsimp only
  rw [←names state valid fee root t read origin xs keep u,List.map_map]
  rfl

include read in
theorem local_budget (origin : A→Fin n) (xs : List A) (keep : A→Bool) (u : Node t) :
    bill state valid fee origin (selected state t origin xs keep u)≤2*(u.tree.links.map (fun e => (fee e:ℝ))).sum := by
  let rootTree := NativeCertificateMetricCache.rooted state valid fee
  have compared := NativeTreeMetricRoutes.gaps input rootTree.valid (NativeCertificateMetricCache.all_ids state valid fee)
    rootTree.allSites (numerical state valid fee root t read origin xs keep u)
  have walked := NativeCertificateCopyGaps.local_budget origin xs keep u cert joined (start t).val (start t).property
  rw [NativeCertificateNumerical.subtree] at walked
  rw [computed state valid fee root t read origin xs keep u]
  exact compared.trans walked

variable {V J : Type*} {graph : OriginalOutput.Graph V ℝ≥0 J} {physical : Anchors (Fin n) V}
    (legs : NativeCertificateOrder.Edges state graph physical)
    (paid : ∀r tree (stored : state.trees.get r=some tree) e (inside : e∈tree.links),
      (legs r tree stored e inside).cost≤(fee e:ℝ))

include paid read in
theorem realized (origin : A→Fin n) (xs : List A) (keep : A→Bool) (u : Node t) (a b : A)
    (left : a∈selected state t origin xs keep u) (right : b∈selected state t origin xs keep u) :
    ∃path : Leg graph (NativeCertificateCopyGaps.pointsAt origin physical) a b,
      path.cost=(NativeCertificateMetricCache.query state valid fee (origin a) (origin b):ℝ) := by
  have left' : origin a∈t.leaves := u.subset (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp left).1).2)
  have right' : origin b∈t.leaves := u.subset (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp right).1).2)
  obtain ⟨path,price⟩ := NativeCertificateMetricCache.realized state valid fee legs paid root t read (origin a) (origin b) left' right'
  exact ⟨⟨path.horizontal,path.path,path.vertical,path.shift⟩,price⟩

end UndirectedSSSP.NativeCertificateCachedBills
