import NativeHeightRosters
import NativeBucketReceipts
import NativeIntegerRouting

/-! A member of the genuine cut forest is exactly one observed native
component. No component is inferred from an arbitrary tree shape or an
unrelated representative table. -/
namespace UndirectedSSSP.NativeCutComponents
open NativeMergeHierarchy (Tree Link)
variable {n b : Nat} {I Q : Type*}

theorem unique (ts : List (Tree n I Nat)) (distinct : (ts.flatMap Tree.leaves).Nodup)
    (t u : Tree n I Nat) (atT : t∈ts) (atU : u∈ts) (x : Fin n)
    (left : x∈t.leaves) (right : x∈u.leaves) : t=u := by
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    obtain ⟨_,rest,apart⟩ := List.nodup_append.mp distinct
    rcases List.mem_cons.mp atT with rfl|inT
    · rcases List.mem_cons.mp atU with rfl|inU
      · rfl
      · exact (apart _ left _ (List.mem_flatMap.mpr ⟨u,inU,right⟩) rfl).elim
    · rcases List.mem_cons.mp atU with rfl|inU
      · exact (apart _ right _ (List.mem_flatMap.mpr ⟨t,inT,left⟩) rfl).elim
      · exact ih rest inT inU

def cuts (ts : List (Tree n I Nat)) (h : Nat) := ts.flatMap (Tree.cutSubtrees (fun x => decide (x<h)))

theorem names (ts : List (Tree n I Nat)) (h : Nat) : (cuts ts h).flatMap Tree.leaves=ts.flatMap Tree.leaves := by
  simp only [cuts,List.flatMap_assoc,NativeForestVolume.cut_names]

theorem relation (ts : List (Tree n I Nat)) (h : Nat) (x y : Fin n) :
    (∃t∈cuts ts h,x∈t.leaves ∧ y∈t.leaves) ↔ ∃t∈ts,t.Cut (·<h) x y := by
  constructor
  · rintro ⟨t,seen,atX,atY⟩
    obtain ⟨u,atU,atT⟩ := List.mem_flatMap.mp seen
    refine ⟨u,atU,?_⟩
    simpa only [decide_eq_true_eq] using (u.cutSubtrees_exact (fun x => decide (x<h)) x y).mp ⟨t,atT,atX,atY⟩
  · rintro ⟨u,atU,connected⟩
    have cut : u.Cut (fun x => decide (x<h)=true) x y := by simpa only [decide_eq_true_eq] using connected
    obtain ⟨t,atT,atX,atY⟩ := (u.cutSubtrees_exact _ x y).mpr cut
    exact ⟨t,List.mem_flatMap.mpr ⟨u,atU,atT⟩,atX,atY⟩

theorem component (ts : List (Tree n I Nat)) (distinct : (ts.flatMap Tree.leaves).Nodup)
    (h : Nat) (t : Tree n I Nat) (listed : t∈cuts ts h) (x : Fin n) (atX : x∈t.leaves) (y : Fin n) :
    (∃u∈ts,u.Cut (·<h) x y) ↔ y∈t.leaves := by
  rw [←relation]
  constructor
  · rintro ⟨u,atU,xin,yin⟩
    have uniq : ((cuts ts h).flatMap Tree.leaves).Nodup := by rwa [names]
    obtain rfl := unique (cuts ts h) uniq t u listed atU x atX xin
    exact yin
  · intro yin
    exact ⟨t,listed,atX,yin⟩

theorem native (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q))
    (h : Nat) (t : Tree n I Nat)
    (listed : t∈cuts (NativeMergeHierarchy.forest (NativeIntegerRouting.state rows)) h)
    (x : Fin n) (atX : x∈t.leaves) (y : Fin n) :
    NativeBucketReceipts.representative rows qs h x=NativeBucketReceipts.representative rows qs h y ↔
      y∈t.leaves := by
  rw [NativeBucketReceipts.same,NativeMergeHierarchy.class_in_forest]
  apply component _ _ h t listed x atX y
  exact (NativeForestVolume.all_names _ (NativeIntegerRouting.good rows)).nodup_iff.mpr (List.nodup_finRange n)

theorem roster (ts : List (Tree n I Nat)) (order : ∀t∈ts,t.Ordered)
    (h : Nat) (e : NativeGroupRosters.Entry n I)
    (present : e∈(NativeForestCatalog.build ts order).entries)
    (parent : e.parent.map Prod.snd=some h) : e.tree∈cuts ts h := by
  have mem : e.tree∈NativeHeightRosters.selected h (NativeForestCatalog.build ts order).entries :=
    List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨present,decide_eq_true parent⟩,rfl⟩
  have inside := (NativeHeightRosters.sublist ts order h).subset mem
  exact List.mem_reverse.mp inside

end UndirectedSSSP.NativeCutComponents
