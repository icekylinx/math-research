import NativeCutTable

/-! Each matched binary edge keeps the full physical frame stamp of its parent.
On a later callback of the same stateful plan, either that stamp persists or
every site in the exited child sees a cut including the old upper cap. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMatchedChronology
open MarkTree (Tree Site)
open NativeCutPatches (Index Width Path Visit run)
open NativeCutTable (Face fromCell)
open NativeSchedule (Plan lowerCut)
open NativeCuts (Cut Slice)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

inductive Edge : MarkTree.Tree ℝ → MarkTree.Tree ℝ → Type where
  | first {l r : MarkTree.Tree ℝ} {w : ℝ} : Edge (.join l w r) l
  | last {l r : MarkTree.Tree ℝ} {w : ℝ} : Edge (.join l w r) r
  | left {l r sub : MarkTree.Tree ℝ} {w : ℝ} (inner : Edge l sub) : Edge (.join l w r) sub
  | right {l r sub : MarkTree.Tree ℝ} {w : ℝ} (inner : Edge r sub) : Edge (.join l w r) sub

def Edge.embed : {g k : MarkTree.Tree ℝ} → Edge g k → Site k → Site g
  | _,_,.first,x => .left x
  | _,_,.last,x => .right x
  | _,_,.left e,x => .left (e.embed x)
  | _,_,.right e,x => .right (e.embed x)

def stamp : {g k : MarkTree.Tree ℝ} → Edge g k → Path g → Option Face
  | _,_,.first,.left c _ _ _ => some (fromCell c)
  | _,_,.last,.right c _ _ _ => some (fromCell c)
  | _,_,.left e,.left _ _ _ p => stamp e p
  | _,_,.right e,.right _ _ _ p => stamp e p
  | _,_,_,_ => none

def Bounded (p : Path g) (hi : Cut ℝ) :=
  ∀ {k} (e : Edge g k) (f : Face),stamp e p=some f → f.earlier.Included hi

theorem bounded_left (c : Slice ℝ) (lw : Width l) (rw : Width r) (p : Path l)
    (small : Bounded p c.rightCut) : Bounded (.left c lw rw p) c.rightCut := by
  intro k e f eq
  cases e with
  | first => have same : fromCell c=f := Option.some.inj eq;subst f;exact Cut.inc_refl _
  | last => simp [stamp] at eq
  | left i => exact small i f eq
  | right i => simp [stamp] at eq

theorem bounded_right (c : Slice ℝ) (lw : Width l) (rw : Width r) (p : Path r)
    (small : Bounded p c.rightCut) : Bounded (.right c lw rw p) c.rightCut := by
  intro k e f eq
  cases e with
  | first => simp [stamp] at eq
  | last => have same : fromCell c=f := Option.some.inj eq;subst f;exact Cut.inc_refl _
  | left i => simp [stamp] at eq
  | right i => exact small i f eq

theorem bounded (p : Plan σ g lo hi) (idx : Index g) (serial : Nat) (state : σ) :
    ∀ v∈(run p idx serial state).2, Bounded v.path hi := by
  classical
  induction p generalizing serial state with
  | skip => simp [run]
  | choose bounds current ih => exact ih state idx serial state
  | leaf _ _ _ => intro v _ k e;cases e
  | @cell l r c left right il ir =>
    cases idx with
    | node lw rw li ri =>
      let a := run left li serial state
      let b := run right ri (serial+a.2.length) a.1
      intro v member
      change v∈a.2.map (Visit.left c lw rw)++b.2.map (Visit.right c lw rw) at member
      rcases List.mem_append.mp member with first | later
      · obtain ⟨u,in_,rfl⟩ := List.mem_map.mp first
        exact bounded_left c lw rw u.path (il li serial state u in_)
      · obtain ⟨u,in_,rfl⟩ := List.mem_map.mp later
        exact bounded_right c lw rw u.path (ir ri (serial+a.2.length) a.1 u in_)
  | within low child high ih =>
    intro v seen k e f eq
    exact (ih idx serial state v seen e f eq).inc_trans high
  | next before sep after_ ib ia =>
    let a := run before idx serial state
    let b := run after_ idx (serial+a.2.length) a.1
    intro v seen k e f eq
    change v∈a.2++b.2 at seen
    rcases List.mem_append.mp seen with past | later
    · exact (ib idx serial state v past e f eq).inc_trans (sep.inc_trans after_.bounds)
    · exact ia idx (serial+a.2.length) a.1 v later e f eq

def Advances (p q : Path g) :=
  ∀ {k} (e : Edge g k) (f : Face), stamp e p=some f →
    stamp e q=some f ∨ ∀x : Site k, f.earlier.Included (q.cuts (e.embed x))

theorem left_lift (c : Slice ℝ) (lw : Width l) (rw : Width r) (p q : Path l)
    (h : Advances p q) : Advances (.left c lw rw p) (.left c lw rw q) := by
  intro k e f old
  cases e with
  | first => exact .inl old
  | last => simp [stamp] at old
  | left e =>
    rcases h e f old with same | later
    · exact .inl same
    · exact .inr later
  | right e => simp [stamp] at old

theorem right_lift (c : Slice ℝ) (lw : Width l) (rw : Width r) (p q : Path r)
    (h : Advances p q) : Advances (.right c lw rw p) (.right c lw rw q) := by
  intro k e f old
  cases e with
  | first => simp [stamp] at old
  | last => exact .inl old
  | left e => simp [stamp] at old
  | right e =>
    rcases h e f old with same | later
    · exact .inl same
    · exact .inr later

theorem across (c : Slice ℝ) (lw : Width l) (rw : Width r) (p : Path l) (q : Path r)
    (bound : Bounded p c.rightCut) : Advances (.left c lw rw p) (.right c lw rw q) := by
  intro k e f old
  cases e with
  | first =>
    have same : fromCell c=f := Option.some.inj old
    subst f
    exact .inr (fun _ => Cut.inc_refl _)
  | last => simp [stamp] at old
  | left e => exact .inr (fun _ => bound e f old)
  | right e => simp [stamp] at old

theorem ordered (p : Plan σ g lo hi) (idx : Index g) (serial : Nat) (state : σ) :
    (run p idx serial state).2.Pairwise (fun a b => Advances a.path b.path) := by
  classical
  induction p generalizing serial state with
  | skip => exact .nil
  | choose bounds next ih => exact ih state idx serial state
  | @leaf marked lo hi bounds action =>
    cases found : action.pending state with
    | none => simp [run,found]
    | some fire => by_cases in_ : NativeSchedule.Contains lo hi fire.key <;> simp [run,found,in_]
  | @cell l r c left right il ir =>
    cases idx with
    | node lw rw li ri =>
      let a := run left li serial state
      let b := run right ri (serial+a.2.length) a.1
      change (a.2.map (Visit.left c lw rw)++b.2.map (Visit.right c lw rw)).Pairwise _
      apply List.pairwise_append.mpr
      refine ⟨?_,?_,?_⟩
      · apply List.pairwise_map.mpr
        apply (il li serial state).imp
        intro u w h
        exact fun {k} => @left_lift _ _ c lw rw u.path w.path (@h) k
      · apply List.pairwise_map.mpr
        apply (ir ri (serial+a.2.length) a.1).imp
        intro u w h
        exact fun {k} => @right_lift _ _ c lw rw u.path w.path (@h) k
      · intro v av u bu
        obtain ⟨x,seen,rfl⟩ := List.mem_map.mp av
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp bu
        exact across c lw rw x.path y.path (bounded left li serial state x seen)
  | within low child high ih => exact ih idx serial state
  | next before sep after_ ib ia =>
    let a := run before idx serial state
    let b := run after_ idx (serial+a.2.length) a.1
    change (a.2++b.2).Pairwise _
    refine List.pairwise_append.mpr ⟨ib idx serial state,ia idx (serial+a.2.length) a.1,?_⟩
    intro v past u future k e f held
    exact .inr (fun x => (bounded before idx serial state v past e f held).inc_trans
      (sep.inc_trans (NativeCutPatches.entered_after_start after_ idx (serial+a.2.length) a.1 u future (e.embed x))))

end UndirectedSSSP.NativeSoftBodyMatchedChronology
