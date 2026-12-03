import SSSP.ThresholdCalendar

/-! The chronological multi-atom executor. A frame selects an actual atom
and its right cut. A settlement scans every original incident arc, including
crossings, into the shared permanent bank. The executable minimum scan is a
reference implementation of a handled priority queue. -/
namespace UndirectedSSSP.MultiBox
open UndirectedSSSP.Hardening
open UndirectedSSSP.Geometry
open UndirectedSSSP.ThresholdCalendar

variable {D : Type u} [Length D] [DecidableRel ((· ≤ ·) : D → D → Prop)]
variable {V : Type v} [DecidableEq V] {B : Type w} [DecidableEq B]

structure Frame (B : Type w) (D : Type u) where
  atom : B
  right : D
  inclusive : Bool

def visit (adj : V → List (V × D)) (owner : V → B) (f : Frame B D) :
    Nat → State V D → State V D
  | 0, s => s
  | n+1, s =>
    match cheapest (fun x => decide (owner x = f.atom)) s.label s.pending with
    | none => s
    | some x =>
      if within f.right f.inclusive (s.label x) then visit adj owner f n (finish adj s x)
      else s

def run (adj : V → List (V × D)) (owner : V → B) :
    List (Frame B D) → State V D → State V D
  | [], s => s
  | f::fs, s => run adj owner fs (visit adj owner f s.pending.length s)

/-- Tight source walks are used in the proof only. -/
inductive TightPath (adj : V → List (V × D)) (seed d : V → D) : V → Prop
  | start : seed x ≤ d x → TightPath adj seed d x
  | step : TightPath adj seed d x → (y,w) ∈ adj x → d x+w ≤ d y → TightPath adj seed d y

structure Metric (adj : V → List (V × D)) (seed d : V → D) : Prop where
  seedLower : ∀ x, d x ≤ seed x
  triangle : ∀ {u v w}, (v,w) ∈ adj u → d v ≤ d u+w
  attained : ∀ x, TightPath adj seed d x

structure CorrectState (adj : V → List (V × D)) (seed d : V → D) (s : State V D) : Prop where
  walk : Honest adj seed s.label (fun _ _ => False)
  seedBound : ∀ x, s.label x ≤ seed x
  complete : ∀ x, x ∉ s.pending →
    s.label x ≤ d x ∧ ∀ {y w}, (y,w) ∈ adj x → s.label y ≤ d x+w

omit [DecidableRel ((· ≤ ·) : D → D → Prop)] [DecidableEq V] in
private theorem lower {adj : V → List (V × D)} {seed d : V → D}
    (m : Metric adj seed d) {x : V} {p : D} (path : SeedPath adj seed x p) : d x ≤ p := by
  induction path with
  | start x => exact m.seedLower x
  | arrival impossible => exact impossible.elim
  | step _ e ih => exact Length.trans (m.triangle e) (Length.add_mono ih (Length.refl _))

def Fits (owner : V → B) (d : V → D) (f : Frame B D) (x : V) :=
  owner x = f.atom ∧ within f.right f.inclusive (d x) = true

/-- All tight exterior predecessors of prices eligible in this visit have
already run. This condition only concerns crossings; same-atom tight
suffixes can have arbitrary positive length. -/
def CrossInput (adj : V → List (V × D)) (owner : V → B) (d : V → D)
    (f : Frame B D) (s : State V D) :=
  ∀ {u v w}, (v,w) ∈ adj u → d u+w ≤ d v → Fits owner d f v →
    owner u ≠ f.atom → u ∉ s.pending

omit [DecidableEq B] in
theorem frontier {adj : V → List (V × D)} {seed d : V → D}
    {owner : V → B} {f : Frame B D} {s : State V D}
    (st : CorrectState adj seed d s) (cross : CrossInput adj owner d f s)
    {x : V} (path : TightPath adj seed d x) (inside : Fits owner d f x)
    (openX : x ∈ s.pending) :
    ∃ y ∈ s.pending, owner y = f.atom ∧ s.label y ≤ d x := by
  induction path with
  | start e => exact ⟨_,openX,inside.1,Length.trans (st.seedBound _) e⟩
  | @step u v w _ e tight ih =>
    have le : d u ≤ d v := by
      have h := Length.add_mono (Length.refl (d u)) (Length.nonneg w)
      rw [Length.add_zero] at h
      exact Length.trans h tight
    by_cases op : u ∈ s.pending
    · have same : owner u = f.atom := by
        apply Classical.byContradiction
        intro diff
        exact cross e tight inside diff op
      obtain ⟨y,hy,src,bound⟩ := ih ⟨same,within_downward _ _ le inside.2⟩ op
      exact ⟨y,hy,src,Length.trans bound le⟩
    · exact ⟨v,openX,inside.1,Length.trans ((st.complete u op).2 e) tight⟩

private theorem settle {adj : V → List (V × D)} {seed d : V → D}
    {s : State V D} (st : CorrectState adj seed d s) (x : V) (px : s.label x ≤ d x) :
    CorrectState adj seed d (finish adj s x) := by
  refine ⟨relax_honest st.walk x, fun y => Length.trans (relax_old _ _ _ _) (st.seedBound y), ?_⟩
  intro y closed
  by_cases same : y = x
  · subst y
    exact ⟨Length.trans (relax_old _ _ _ _) px,
      fun e => Length.trans (relax_edge _ _ e) (Length.add_mono px (Length.refl _))⟩
  · have prev : y ∉ s.pending := fun h => closed ((List.mem_erase_of_ne same).2 h)
    exact ⟨Length.trans (relax_old _ _ _ _) (st.complete y prev).1,
      fun e => Length.trans (relax_old _ _ _ _) ((st.complete y prev).2 e)⟩

/-- Every newly chosen local minimum is a true global distance. -/
theorem chosen_by_frame {adj : V → List (V × D)} {seed d : V → D}
    {owner : V → B} {f : Frame B D} {s : State V D} {x : V}
    (m : Metric adj seed d) (st : CorrectState adj seed d s)
    (cross : CrossInput adj owner d f s)
    (pick : cheapest (fun z => decide (owner z = f.atom)) s.label s.pending = some x)
    (affordable : within f.right f.inclusive (s.label x) = true) : s.label x ≤ d x := by
  have spec := cheapest_spec (fun z => decide (owner z = f.atom)) s.label s.pending
  obtain ⟨mem,region⟩ := spec.1 x pick
  have fits : Fits owner d f x :=
    ⟨of_decide_eq_true region, within_downward _ _ (lower m (st.walk x)) affordable⟩
  obtain ⟨y,hy,belongs,good⟩ := frontier st cross (m.attained x) fits mem
  obtain ⟨z,hz,bound⟩ := spec.2 y hy (decide_eq_true belongs)
  obtain rfl : x = z := Option.some.inj (pick.symm.trans hz)
  exact Length.trans bound good

/-- The complete numerical state after a frame, plus coverage of every true
price due at that frame and monotonicity of the pending set. -/
theorem visit_correct {adj : V → List (V × D)} {seed d : V → D}
    (owner : V → B) (f : Frame B D) (m : Metric adj seed d) (n : Nat)
    (s : State V D) (st : CorrectState adj seed d s) (cross : CrossInput adj owner d f s)
    (enough : s.pending.length ≤ n) :
    let out := visit adj owner f n s
    CorrectState adj seed d out ∧ out.pending ⊆ s.pending ∧
      ∀ y, Fits owner d f y → y ∉ out.pending := by
  induction n generalizing s with
  | zero =>
    have h : s.pending = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨st, fun _ h => h, fun y _ => by simp [visit,h]⟩
  | succ n ih =>
    have spec := cheapest_spec (fun z => decide (owner z = f.atom)) s.label s.pending
    cases pick : cheapest (fun z => decide (owner z = f.atom)) s.label s.pending with
    | none =>
      simp only [visit, pick]
      refine ⟨st, fun _ h => h, ?_⟩
      intro y fits pending
      obtain ⟨z,hz,_⟩ := spec.2 y pending (decide_eq_true fits.1)
      simp [pick] at hz
    | some x =>
      by_cases adm : within f.right f.inclusive (s.label x) = true
      · simp only [visit, pick, adm, ↓reduceIte]
        have next := settle st x (chosen_by_frame m st cross pick adm)
        have cross' : CrossInput adj owner d f (finish adj s x) :=
          fun edge tight fits ext hm => cross edge tight fits ext (List.mem_of_mem_erase hm)
        have size : (finish adj s x).pending.length ≤ n := by
          change (s.pending.erase x).length ≤ n
          rw [List.length_erase_of_mem (spec.1 x pick).1]
          omega
        obtain ⟨good,sub,covered⟩ := ih (finish adj s x) next cross' size
        exact ⟨good, fun _ h => List.mem_of_mem_erase (sub h), covered⟩
      · simp only [visit, pick, adm, ↓reduceIte]
        refine ⟨st,fun _ h => h,?_⟩
        intro y fits pending
        obtain ⟨v,hv,reg,bd⟩ := frontier st cross (m.attained y) fits pending
        obtain ⟨z,hz,cheap⟩ := spec.2 v hv (decide_eq_true reg)
        obtain rfl : x = z := Option.some.inj (pick.symm.trans hz)
        exact adm (within_downward _ _ (Length.trans cheap bd) fits.2)

def Seen (owner : V → B) (d : V → D) (past : List (Frame B D)) (v : V) :=
  ∃ f ∈ past, Fits owner d f v

def PriorCross (adj : V → List (V × D)) (owner : V → B) (d : V → D)
    (past : List (Frame B D)) (f : Frame B D) :=
  ∀ {u v w}, (v,w) ∈ adj u → d u+w ≤ d v → Fits owner d f v →
    owner u ≠ f.atom → Seen owner d past u

def Chronological (adj : V → List (V × D)) (owner : V → B) (d : V → D) :
    List (Frame B D) → List (Frame B D) → Prop
  | _, [] => True
  | past, f::fs => PriorCross adj owner d past f ∧ Chronological adj owner d (f::past) fs

/-- The actual sequence of atom visits settles every covered true key,
preserves every earlier settlement, and yields an attaining walk for each
label. Crossings are relaxed in the same fixed bank as ordinary edges. -/
theorem run_correct {adj : V → List (V × D)} {seed d : V → D}
    (owner : V → B) (m : Metric adj seed d) (past cells : List (Frame B D))
    (s : State V D) (st : CorrectState adj seed d s)
    (prior : ∀ y, Seen owner d past y → y ∉ s.pending)
    (order : Chronological adj owner d past cells) :
    let out := run adj owner cells s
    CorrectState adj seed d out ∧ out.pending ⊆ s.pending ∧
      ∀ y, Seen owner d cells y → y ∉ out.pending := by
  induction cells generalizing s past with
  | nil =>
    refine ⟨st, fun _ h => h, ?_⟩
    intro y seen
    obtain ⟨_,bad,_⟩ := seen
    simp at bad
  | cons f fs ih =>
    have incoming : CrossInput adj owner d f s :=
      fun e tight atV diff => prior _ (order.1 e tight atV diff)
    let mid := visit adj owner f s.pending.length s
    obtain ⟨afterFrame,sub,done⟩ := visit_correct owner f m s.pending.length s st
      incoming (Nat.le_refl _)
    have enlarged : ∀ y, Seen owner d (f::past) y → y ∉ mid.pending := by
      intro y seen openY
      obtain ⟨g,hg,fits⟩ := seen
      rcases List.mem_cons.mp hg with rfl | earlier
      · exact done y fits openY
      · exact prior y ⟨g,earlier,fits⟩ (sub openY)
    obtain ⟨good,lastSub,allCovered⟩ := ih (f::past) mid afterFrame enlarged order.2
    refine ⟨good,fun _ h => sub (lastSub h),?_⟩
    intro y seen openY
    obtain ⟨g,hg,fits⟩ := seen
    rcases List.mem_cons.mp hg with rfl | later
    · exact done y fits (lastSub openY)
    · exact allCovered y ⟨g,later,fits⟩ openY

private theorem within_bound {right p : D} {inclusive : Bool}
    (h : within right inclusive p = true) : p ≤ right := by
  cases inclusive with
  | false =>
    simp only [within, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    exact (Length.total _ _).resolve_right h
  | true => simpa only [within, ↓reduceIte, decide_eq_true_eq] using h

omit [DecidableRel ((· ≤ ·) : D → D → Prop)] in
/-- The concrete slack inequality used by the nearest-mark and bare-quotient
calendars. The tail's first covering deadline overshoots its true price by
at most lag, strictly less than the crossing weight. Thus that deadline is
strictly earlier than *every* target deadline covering the tight arrival. -/
theorem crossing_deadline {dTail dHead sender target lag w : D}
    (overshoot : sender ≤ dTail+lag) (fits : dHead ≤ target)
    (slack : Strict lag w) (tight : dTail+w ≤ dHead) : Strict sender target := by
  intro rev
  have h := Length.trans tight (Length.trans fits (Length.trans rev overshoot))
  rw [Length.comm dTail w, Length.comm dTail lag] at h
  exact slack (Length.cancel h)

omit [DecidableEq V] [DecidableEq B] in
/-- Verify an entire frame's crossing condition from the recorded source
deadline, its physical overshoot, the local merge order of same-component
barriers, and the two alternatives for a separated comparison component.
The reverse high-to-low alternative uses only the genuine upper arm. -/
theorem prior_cross_of_geometry {adj : V → List (V × D)} {owner : V → B} {d : V → D}
    (past : List (Frame B D)) (now : Frame B D) (probe : V → Frame B D)
    (lag arm : V → D) (sameComparison : V → V → Prop)
    (covers : ∀ u, Fits owner d (probe u) u)
    (overshoot : ∀ u, (probe u).right ≤ d u + lag u)
    (upper : ∀ u, d u ≤ arm u)
    (lighter : ∀ {u v w}, (v,w) ∈ adj u → owner u ≠ owner v →
      sameComparison u v → Strict (lag u) w)
    (merged : ∀ {u v}, owner v = now.atom → sameComparison u v →
      Strict (probe u).right now.right → probe u ∈ past)
    (separated : ∀ {u v w}, (v,w) ∈ adj u → Fits owner d now v →
      ¬ sameComparison u v → probe u ∈ past ∨ Strict (arm v) w) :
    PriorCross adj owner d past now := by
  intro u v w e tight fits diff
  by_cases localCmp : sameComparison u v
  · have distinct : owner u ≠ owner v := fun eq => diff (eq.trans fits.1)
    have previous := crossing_deadline (overshoot u) (within_bound fits.2)
      (lighter e distinct localCmp) tight
    exact ⟨probe u, merged fits.1 localCmp previous, covers u⟩
  · rcases separated e fits localCmp with early | reverseTooHeavy
    · exact ⟨probe u,early,covers u⟩
    · have h := Length.add_mono (Length.nonneg (d u)) (Length.refl w)
      rw [Length.zero_add] at h
      exact (reverseTooHeavy (Length.trans h (Length.trans tight (upper v)))).elim

/-- An exterior offer delivered after a target atom has serviced time b
preserves the single-atom invariant automatically when the sender's current
frame ends by b and the actual arrival is later than b. The proof uses the
target's actual last serviced boundary, not a global clock. -/
theorem deliver_from_clock {adj : V → List (V × D)} {seed : V → D}
    {s : State V D} {prior : V → D → Prop} (good : Invariant adj seed s prior)
    (x : V) (a last : D) (oldCut : ∀ y, y ∉ s.pending → s.label y ≤ last)
    (arrivesAfter : Strict last a) : Invariant adj seed (deliver s x a) (withOffer prior x a) :=
  deliver_invariant good x a (fun y done =>
    Length.trans (oldCut y done) ((Length.total _ _).resolve_right arrivesAfter))

private theorem countedVertex {n : Nat} (x : Fin n) : x ∈ List.finRange n :=
  List.mem_of_getElem (i := x.val) (h := by simp) (by apply Fin.ext; simp)

/-- A mathematical reference computed on the same original finite input.
It is used only to state the correctness of the faster chronological order. -/
def reference {n : Nat} (adj : Fin n → List (Fin n × D)) (seed : Fin n → D) :
    Fin n → D :=
  (sweep adj (fun _ => true) n ⟨List.finRange n,seed⟩).label

omit [DecidableRel ((· ≤ ·) : D → D → Prop)] [DecidableEq V] in
private theorem tight_from_optimum {adj : V → List (V × D)} {seed d : V → D}
    (shortest : ∀ {x p}, SeedPath adj seed x p → d x ≤ p)
    (triangle : ∀ {u v w}, (v,w) ∈ adj u → d v ≤ d u+w) {x : V} {p : D}
    (path : SeedPath adj seed x p) (exactP : p ≤ d x) : TightPath adj seed d x := by
  induction path with
  | start x => exact .start exactP
  | arrival bad => exact bad.elim
  | @step u q v w priorWalk e ih =>
    have prefixUpper := Length.cancel (Length.trans exactP (triangle e))
    exact .step (ih prefixUpper) e (Length.trans
      (Length.add_mono (shortest priorWalk) (Length.refl _)) exactP)

theorem reference_metric {n : Nat} (adj : Fin n → List (Fin n × D)) (seed : Fin n → D) :
    Metric adj seed (reference adj seed) := by
  let initial : State (Fin n) D := ⟨List.finRange n, seed⟩
  let out := sweep adj (fun _ => true) n initial
  have start : Invariant adj seed initial := by
    refine ⟨fun x => .start x,fun _ => Length.refl _,fun h => h.elim,?_⟩
    intro x notPending
    exact (notPending (countedVertex x)).elim
  have done : Invariant adj seed out := sweep_invariant adj _ _ start
  have noneLeft : ∀ x, x ∉ out.pending := by
    intro x openX
    have h := sweep_exhausts adj (fun _ => true) (fun _ _ => rfl) n initial
      (by simp [initial]) x openX
    contradiction
  have optimal : ∀ {x p}, SeedPath adj seed x p → out.label x ≤ p :=
    fun h => (done.done _ (noneLeft _) h).1
  have triangle : ∀ {u v w}, (v,w) ∈ adj u → out.label v ≤ out.label u+w :=
    fun {u _ _} e => (done.done u (noneLeft u) (done.honest u)).2 e
  exact ⟨done.initial, triangle, fun x =>
    tight_from_optimum optimal triangle (done.honest x) (Length.refl _)⟩

/-- Exact chronological multi-atom processing for an actual finite graph.
All numeric labels and even the reference metric are defined from the input.
The scheduling conditions above suffice for every actual graph density. -/
theorem exact_multi_atom {n : Nat} (adj : Fin n → List (Fin n × D)) (seed : Fin n → D)
    (owner : Fin n → B) (cells : List (Frame B D))
    (order : Chronological adj owner (reference adj seed) [] cells)
    (covers : ∀ x, Seen owner (reference adj seed) cells x) :
    let out := run adj owner cells ⟨List.finRange n,seed⟩
    ∀ x, x ∉ out.pending ∧ SeedPath adj seed x (out.label x) ∧
      ∀ {p}, SeedPath adj seed x p → out.label x ≤ p := by
  let m := reference_metric adj seed
  let initial : State (Fin n) D := ⟨List.finRange n,seed⟩
  have st : CorrectState adj seed (reference adj seed) initial := by
    refine ⟨fun x => .start x, fun _ => Length.refl _,?_⟩
    intro x missing
    exact (missing (countedVertex x)).elim
  have noPrior : ∀ x, Seen owner (reference adj seed) [] x → x ∉ initial.pending := by
    intro x seen
    obtain ⟨_,hm,_⟩ := seen
    simp at hm
  obtain ⟨good,_,done⟩ := run_correct owner m [] cells initial st noPrior order
  exact fun x => ⟨done x (covers x), good.walk x,
    fun path => Length.trans (good.complete x (done x (covers x))).1 (lower m path)⟩

end UndirectedSSSP.MultiBox
