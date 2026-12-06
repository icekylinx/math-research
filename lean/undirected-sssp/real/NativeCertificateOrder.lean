import NativeCertificateGaps
import NativeGroupedSlots

/-! A disjoint forest of native certificate roots uses one direct-address
rank table for the physical preorder. Every cut element can be passed
to the subtree gap theorem. Its metric budget is a sum of the actual
input link charges. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCertificateOrder
open scoped NNReal
open NativeMergeHierarchy (Tree Link State Valid)
open NativeClockGaps (Leg Anchors)
open NativeCertificateTour (Certificate attach)
open NativeCertificateRestrictions (Node)
open OriginalOutput (Graph)
variable {n : Nat} {V I J W : Type*} {G : Graph V ℝ≥0 J} {points : Anchors (Fin n) V}

def Costs : {t : Tree n I W} → Certificate G points t → (Link n I W→ℝ) → Prop
  | _,.leaf _,_ => True
  | _,@Certificate.fork _ _ _ _ _ _ _ _ _ e l edge r,f => Costs l f ∧ edge.cost=f e ∧ Costs r f

theorem sum_cost {t : Tree n I W} (cert : Certificate G points t) (f : Link n I W→ℝ)
    (agrees : Costs cert f) : cert.mass=(t.links.map f).sum := by
  induction cert with
  | leaf x => rfl
  | fork l e r il ir =>
    simp only [Certificate.mass,Tree.links,List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    rw [il agrees.1,ir agrees.2.2,agrees.2.1]
    ring

theorem attach_costs (t : Tree n I W) (legs : (e : Link n I W) → e∈t.links → Leg G points e.tail e.head)
    (f : Link n I W→ℝ) (exactCost : ∀ e he,(legs e he).cost=f e) : Costs (attach t legs) f := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    exact ⟨il _ (fun e he => exactCost e _),exactCost _ _,ir _ (fun e he => exactCost e _)⟩

/-- Every native cut element has a structural address in the original
merge tree, so the physical subsequence theorem applies to it. -/
theorem cut_node (accept : W→Bool) (t : Tree n I W) (s : Tree n I W) (inside : s∈t.cutSubtrees accept) :
    ∃ u : Node t,u.tree=s := by
  induction t with
  | leaf x => exact ⟨.root,(List.mem_singleton.mp inside).symm⟩
  | join l e r il ir =>
    cases which : accept e.height with
    | true =>
      have eq : s=Tree.join l e r := by simpa [Tree.cutSubtrees,which] using inside
      exact ⟨.root,eq.symm⟩
    | false =>
      have choice : s∈l.cutSubtrees accept ∨ s∈r.cutSubtrees accept := by simpa [Tree.cutSubtrees,which] using inside
      rcases choice with left | right
      · obtain ⟨u,eq⟩ := il left
        exact ⟨.left u,eq⟩
      · obtain ⟨u,eq⟩ := ir right
        exact ⟨.right u,eq⟩

def start : (t : Tree n I W) → {x : Fin n // x∈t.leaves}
  | .leaf a => ⟨a,List.mem_singleton_self _⟩
  | .join l _ _ => ⟨(start l).val,List.mem_append_left _ (start l).property⟩

abbrev Edges (s : State n I W) (G : Graph V ℝ≥0 J) (points : Anchors (Fin n) V) :=
  ∀ (r : Fin n) (t : Tree n I W),s.trees.get r=some t → (e : Link n I W) → e∈t.links → Leg G points e.tail e.head

def roster (s : State n I W) (ok : Valid s) (legs : Edges s G points) (r : Fin n) : List (Fin n) :=
  match read : s.trees.get r with
  | none => []
  | some t => ((attach t (legs r t read)).tour (ok.joined r t read) (start t).val (start t).property).visits

theorem roster_at (s : State n I W) (ok : Valid s) (legs : Edges s G points) (r : Fin n) (t : Tree n I W)
    (read : s.trees.get r=some t) : roster s ok legs r =
      ((attach t (legs r t read)).tour (ok.joined r t read) (start t).val (start t).property).visits := by
  unfold roster
  split
  next gone => simp [read] at gone
  next t' same =>
    obtain rfl := Option.some.inj (same.symm.trans read)
    rfl

theorem roster_empty (s : State n I W) (ok : Valid s) (legs : Edges s G points) (r : Fin n)
    (empty : s.trees.get r=none) : roster s ok legs r=[] := by
  unfold roster
  split
  next => rfl
  next t present => simp [empty] at present

theorem roster_mem (s : State n I W) (ok : Valid s) (legs : Edges s G points) (r x : Fin n) :
    x∈roster s ok legs r ↔ (RankedUnionFind.path s.uf.raw s.uf.valid x).root=r := by
  apply Iff.trans ?_ (ok.cells r x)
  cases read : s.trees.get r with
  | none => simp [roster_empty s ok legs r read,read,NativeMergeHierarchy.owns]
  | some t =>
    rw [roster_at s ok legs r t read,(Certificate.tour_visits ..).mem_iff]
    simp [NativeMergeHierarchy.owns,read]

theorem roster_nodup (s : State n I W) (ok : Valid s) (legs : Edges s G points) (r : Fin n) :
    (roster s ok legs r).Nodup := by
  cases read : s.trees.get r with
  | none => simp [roster_empty s ok legs r read]
  | some t =>
    rw [roster_at s ok legs r t read]
    exact Certificate.tour_unique _ _ (ok.unique r t read) _ _

def ranks (s : State n I W) (ok : Valid s) (legs : Edges s G points) : Vector Nat n :=
  NativeGroupedSlots.slots (Vector.ofFn (roster s ok legs))

/-- Reading a physical site in the shared table recovers its position
in its own root's actual certificate DFS. -/
theorem rank_at (s : State n I W) (ok : Valid s) (legs : Edges s G points) (r : Fin n)
    (i : Fin (roster s ok legs r).length) : (ranks s ok legs).get ((roster s ok legs r).get i)=i.val := by
  let gs := Vector.ofFn (roster s ok legs)
  have get (r : Fin n) : gs.get r=roster s ok legs r := Vector.getElem_ofFn r.isLt
  have distinct (r : Fin n) : (gs.get r).Nodup := (get r).symm ▸ roster_nodup s ok legs r
  have disjoint (r u x : Fin n) (a : x∈gs.get r) (b : x∈gs.get u) : r=u := by
    exact ((roster_mem s ok legs r x).mp (get r ▸ a)).symm.trans ((roster_mem s ok legs u x).mp (get u ▸ b))
  let j : Fin (gs.get r).length := ⟨i.val,by rw [get];exact i.isLt⟩
  have hit := NativeGroupedSlots.read gs distinct disjoint r j
  have transport (xs ys : List (Fin n)) (eq : xs=ys) (a : Fin xs.length) (b : Fin ys.length) (same : a.val=b.val) :
      xs.get a=ys.get b := by
    subst ys
    obtain rfl := Fin.ext same
    rfl
  have same := transport _ _ (get r) j i rfl
  rw [same] at hit
  exact hit

/-- The projected cost and endpoints are available directly from the
native root array and the physical preorder it wrote. -/
theorem internal (s : State n I W) (ok : Valid s) (legs : Edges s G points) (r : Fin n)
    (t : Tree n I W) (read : s.trees.get r=some t) (u : Node t) (tails : List (Fin n))
    (sorted : tails.Sublist (roster s ok legs r)) (inBlock : ∀x∈tails,x∈u.tree.leaves) :
    let cert := attach t (legs r t read)
    let out := NativeCertificateGaps.gaps u cert (ok.joined r t read) (start t).val (start t).property tails
    out.map NativeCertificateGaps.Gap.ends=tails.zip tails.tail ∧
      (out.map (fun g => g.leg.cost)).sum≤2*(u.certificate cert).mass := by
  rw [roster_at s ok legs r t read] at sorted
  exact NativeCertificateGaps.internal u _ _ (ok.unique r t read) _ _ tails sorted inBlock

end UndirectedSSSP.NativeCertificateOrder
