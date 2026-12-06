import NativeFinishProgram
import NativeFinishTimeline
import NativeGroupedSlots

/-! Acyclicity makes this particular reverse finishing order topological,
for arbitrary prescribed root and row orders. The numbered, directed
search and its physical finish walk have the same actual discoveries. -/

noncomputable section
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeFinishSearch
open scoped NNReal BigOperators
open NativeSCCDFS (Rows Edge Seen State)
open NativeFinishProgram (Program Arc)
open NativeCertificateTrace (Trace)
open NativeClockGaps (Leg Anchors)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {points : Anchors A V} {d : Nat} {home : Fin d→A→Prop} {Q : ℝ}

theorem topological {rows : Rows d} {tag} {s r : State d} {todo post : List (Fin d)}
    (t : NativeSCCDFS.Trace rows tag s todo r post) (dag : NativeMergeHierarchy.Acyclic rows) :
    post.Pairwise (fun earlier later => ¬Edge rows later earlier) := by
  induction t with
  | nil => exact .nil
  | skip _ _ ih => exact ih
  | @visit s mid r x xs cp rp fresh child rest ic ir =>
    apply List.pairwise_append.mpr
    refine ⟨ir,List.pairwise_cons.mpr ⟨?_,ic⟩,?_⟩
    · intro y hy back
      obtain ⟨u,edge,path⟩ := child.reachable hy
      exact dag y x back (.cons edge path)
    · intro u hu v hv edge
      have unvisited := ((rest.post_mem u).mp hu).2
      rcases List.mem_cons.mp hv with rfl | old
      · exact unvisited (child.tasks edge)
      · exact unvisited (child.new_closed old edge)

theorem unique {rows : Rows d} {tag} {s r : State d} {todo post : List (Fin d)}
    (t : NativeSCCDFS.Trace rows tag s todo r post) : post.Nodup := by
  induction t with
  | nil => simp
  | skip _ _ ih => exact ih
  | @visit s mid r x xs cp rp fresh child rest ic ir =>
    have childFresh : x∉cp := fun hx => ((child.post_mem _).mp hx).2 ((NativeSCCDFS.seen_enter ..).mpr (.inl rfl))
    refine List.nodup_append.mpr ⟨ir,List.nodup_cons.mpr ⟨childFresh,ic⟩,?_⟩
    intro y hy u hu eq
    subst u
    have unvisited := ((rest.post_mem y).mp hy).2
    rcases List.mem_cons.mp hu with rfl | hc
    · exact unvisited (child.seen_mono ((NativeSCCDFS.seen_enter ..).mpr (.inl rfl)))
    · exact unvisited ((child.post_mem y).mp hc).1

variable (P : Program G points home Q)

def outcome (roots : List (Arc G points home Q)) :=
  NativeFinishProgram.scan P (NativeSCCDFS.budget (NativeFinishProgram.ids P)) (NativeSCCDFS.empty d) roots

def order (roots : List (Arc G points home Q)) := ((outcome P roots).finishes.map Prod.fst).reverse

theorem traced (roots : List (Arc G points home Q)) (small : roots.length≤d+1) :
    NativeSCCDFS.Trace (NativeFinishProgram.ids P) 0 (NativeSCCDFS.empty d) (roots.map Arc.target)
      (outcome P roots).state (order P roots) := by
  obtain ⟨post,t⟩ := NativeSCCDFS.budget_trace (NativeFinishProgram.ids P) 0 (NativeSCCDFS.empty d)
    (roots.map Arc.target) (by simpa using small)
  have eq := NativeFinishProgram.project P (NativeSCCDFS.budget (NativeFinishProgram.ids P)) (NativeSCCDFS.empty d) roots
  change (outcome P roots).state=_ at eq
  rw [←eq] at t
  have names : order P roots=post := by
    simpa only [order,NativeSCCDFS.empty,List.append_nil] using (outcome P roots).subjects.symm.trans t.finished
  exact names ▸ t

theorem legal (roots : List (Arc G points home Q)) (small : roots.length≤d+1)
    (dag : NativeMergeHierarchy.Acyclic (NativeFinishProgram.ids P)) :
    (order P roots).Nodup ∧ (order P roots).Pairwise (fun a b => ¬Edge (NativeFinishProgram.ids P) b a) :=
  ⟨unique (traced P roots small),topological (traced P roots small) dag⟩

theorem covers (roots : List (Arc G points home Q)) (small : roots.length≤d+1)
    (all : ∀i,i∈roots.map Arc.target) (x : Fin d) : x∈order P roots :=
  ((traced P roots small).post_mem x).mpr ⟨(traced P roots small).tasks (all x),by simp [NativeSCCDFS.Seen]⟩

def walk {z : A} (route : Trace G points z z) (roots : List (Arc G points home Q)) (aligned : route.visits=roots.map Arc.tail) :=
  let result := outcome P roots
  NativeFinishSweeps.weave route result.actions (aligned.trans result.sites.symm)

theorem finished {z : A} (route : Trace G points z z) (roots : List (Arc G points home Q)) (aligned : route.visits=roots.map Arc.tail) :
    (walk P route roots aligned).visits=(outcome P roots).finishes.map Prod.snd := by
  exact (NativeFinishSweeps.weave_visits ..).trans (outcome P roots).marked

theorem priced {z : A} (route : Trace G points z z) (roots : List (Arc G points home Q)) (aligned : route.visits=roots.map Arc.tail) :
    (walk P route roots aligned).cost≤route.cost+((outcome P roots).finishes.map (NativeFinishProgram.charge P)).sum := by
  rw [walk,NativeFinishSweeps.weave_cost]
  exact add_le_add le_rfl (outcome P roots).paid

theorem length (roots : List (Arc G points home Q)) (small : roots.length≤d+1) (all : ∀i,i∈roots.map Arc.target) :
    (outcome P roots).finishes.length=d := by
  have clean := unique (traced P roots small)
  have set : (order P roots).toFinset=Finset.univ := by ext i; simp [covers P roots small all i]
  have eq := congrArg Finset.card set
  rw [List.toFinset_card_of_nodup clean] at eq
  simpa [order] using eq

theorem total {z : A} (route : Trace G points z z) (roots : List (Arc G points home Q)) (aligned : route.visits=roots.map Arc.tail)
    (small : roots.length≤d+1) (all : ∀i,i∈roots.map Arc.target) :
    (walk P route roots aligned).cost≤route.cost+(∑i : Fin d,P.allowance i)+2*Q*d := by
  have clean := unique (traced P roots small)
  have original : ((outcome P roots).finishes.map Prod.fst).Nodup := by simpa [order] using clean
  let ids := (outcome P roots).finishes.map Prod.fst
  have full : ids.toFinset=Finset.univ := by ext i; simpa [ids,order] using covers P roots small all i
  have val : ((outcome P roots).finishes.map (NativeFinishProgram.charge P)).sum=(∑i : Fin d,P.allowance i)+2*Q*d := by
    change ((outcome P roots).finishes.map ((fun x : Fin d => P.allowance x+2*Q) ∘ Prod.fst)).sum=_
    rw [←List.map_map,←List.sum_toFinset _ original]
    change (∑ i∈ids.toFinset, (P.allowance i+2*Q))=_
    rw [full,Finset.sum_add_distrib]
    simp
    ring
  exact (priced P route roots aligned).trans_eq (by rw [val];ring)

end UndirectedSSSP.NativeFinishSearch
