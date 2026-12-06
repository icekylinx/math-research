import NativeSchedule

/-! A positive permanent frame exhausts every registered address. This
explicit finite reference sweep supports dynamic callback decreases and
closed/interior boundary ties. Different subtrees may subdivide the same
inherited price interval in different ways. -/
noncomputable section
namespace UndirectedSSSP.WindowExhaustion

variable {A B : Type*} [DecidableEq A]

structure Machine (A B : Type*) where
  body : B
  key : A → ℝ
  reached : A → ℝ
  finished : A → Bool

def Ready (hi x : ℝ) (closed : Bool) : Prop := if closed then x ≤ hi else x < hi

def Admissible (cap : ℝ) (m : Machine A B) : Prop :=
  ∀ a, m.finished a=false → m.reached a ≤ m.key a ∧ m.key a ≤ cap

def Passed (m : Machine A B) (a : A) (boundary : ℝ) : Prop :=
  m.finished a=true ∨ boundary ≤ m.reached a

/-- A row can decrease its chosen target, but its offer is clamped at the
frontier reached by the last probe there. An additional native floor can
be higher; the initial forcing bound always remains available. -/
structure Offer (A : Type*) where
  destination : A
  candidate : ℝ
  nativeFloor : ℝ

def update (m : Machine A B) (o : Offer A) : Machine A B :=
  {m with key:=fun a => if a=o.destination then min (m.key a) (max (m.reached a) (max o.nativeFloor o.candidate))
                        else m.key a}

theorem update_sound {cap : ℝ} (m : Machine A B) (o : Offer A) (sound : Admissible cap m) :
    Admissible cap (update m o) := by
  intro a live
  have old := sound a live
  by_cases dest : a=o.destination
  · subst a
    simpa [update] using And.intro
      (le_min old.1 (le_max_left (m.reached o.destination) (max o.nativeFloor o.candidate)))
      ((min_le_left (m.key o.destination) (max (m.reached o.destination) (max o.nativeFloor o.candidate))).trans old.2)
  · simpa [update,dest] using old

theorem match_native (m : Machine A B) (o : Offer A) (native : m.reached o.destination ≤ o.nativeFloor) :
    (update m o).key o.destination = min (m.key o.destination) (max o.nativeFloor o.candidate) := by
  simp [update,max_eq_right (native.trans (le_max_left ..))]

theorem deliveries {cap : ℝ} (rows : List (Offer A)) (m : Machine A B) (valid : Admissible cap m) :
    Admissible cap (rows.foldl update m) ∧ (rows.foldl update m).reached = m.reached ∧
      (rows.foldl update m).finished = m.finished := by
  induction rows generalizing m with
  | nil => exact ⟨valid,rfl,rfl⟩
  | cons o tail ih =>
    exact ih (update m o) (update_sound m o valid)

structure Probe (A : Type*) where
  address : A
  lo : ℝ
  hi : ℝ
  closed : Bool

/-- Callbacks update arbitrary application data and issue fresh scalar rows.
An ordinary visit leaves equality for the next cell. A final visit includes
its own cap, including a singleton after a grid-boundary tie. -/
def probe (work : A → ℝ → B → B × List (Offer A)) (action : Probe A) (m : Machine A B) : Machine A B := by
  classical
  exact if m.finished action.address then m else
    if action.lo ≤ m.key action.address ∧ Ready action.hi (m.key action.address) action.closed then
      let result := work action.address (m.key action.address) m.body
      let next := {m with body:=result.1,finished:=fun a => a=action.address || m.finished a}
      result.2.foldl update next
    else {m with reached:=fun a => if a=action.address then max (m.reached a) action.hi else m.reached a}

def Finishes (m : Machine A B) (a : A) (hi : ℝ) (closed : Bool) :=
  if closed then m.finished a=true else Passed m a hi

theorem probe_spec (work : A → ℝ → B → B × List (Offer A)) (p : Probe A) (m : Machine A B)
    {cap : ℝ} (valid : Admissible cap m) (before : Passed m p.address p.lo)
    (terminal : p.closed=true → p.hi=cap) :
    Admissible cap (probe work p m) ∧ Finishes (probe work p m) p.address p.hi p.closed ∧
    (∀ a z, Passed m a z → Passed (probe work p m) a z) ∧
    (∀ a, m.finished a=true → (probe work p m).finished a=true) := by
  classical
  by_cases done : m.finished p.address = true
  · simp only [probe,done,if_true]
    refine ⟨valid,?_,fun _ _ h => h,fun _ h => h⟩
    cases closed : p.closed <;> simp [Finishes,closed,Passed,done]
  · have live : m.finished p.address=false := by simpa using done
    have hasFloor : p.lo ≤ m.key p.address :=
      ((before.resolve_left done).trans (valid _ live).1)
    by_cases ok : Ready p.hi (m.key p.address) p.closed
    · let result := work p.address (m.key p.address) m.body
      let next : Machine A B := {m with body:=result.1,finished:=fun a => a=p.address || m.finished a}
      have good : Admissible cap next := by
        intro a alive
        exact valid a (by simpa [next] using (Bool.or_eq_false_iff.mp alive).2)
      have d := deliveries result.2 next good
      have fired : (result.2.foldl update next).finished p.address=true := by rw [d.2.2]; simp [next]
      have keep : ∀ a, m.finished a=true → (result.2.foldl update next).finished a=true := by
        intro a h
        rw [d.2.2]
        simp [next,h]
      simp only [probe,live,Bool.false_eq_true,if_false,hasFloor,ok,and_self,if_true]
      refine ⟨d.1,?_,?_,keep⟩
      · cases closed : p.closed <;> simp only [Finishes,closed,if_false,if_true]
        · exact .inl fired
        · exact fired
      · intro a z hp
        rcases hp with old | paid
        · exact .inl (keep a old)
        · exact .inr (by rw [show (result.2.foldl update next).reached=m.reached from d.2.1]; exact paid)
    · have ordinary : p.closed=false := by
        cases cb : p.closed with
        | false => rfl
        | true =>
          have key := valid _ live
          exact False.elim (ok (by simpa [Ready,cb,terminal cb] using key.2))
      have later : p.hi ≤ m.key p.address := by simpa [Ready,ordinary] using ok
      have misses : ¬ (p.lo ≤ m.key p.address ∧ Ready p.hi (m.key p.address) p.closed) := fun h => ok h.2
      have result : probe work p m = {m with reached:=fun a => if a=p.address then max (m.reached a) p.hi else m.reached a} := by
        unfold probe
        rw [if_neg done,if_neg misses]
      rw [result]
      simp only [Finishes,ordinary,Bool.false_eq_true,if_false]
      refine ⟨?_,.inr (by simp),?_,fun _ h => h⟩
      · intro a alive
        by_cases same : a=p.address
        · subst a
          exact ⟨by simp [max_le_iff,(valid _ alive).1,later],(valid _ alive).2⟩
        · simpa [same] using valid a alive
      · intro a z hp
        rcases hp with old | paid
        · exact .inl old
        · apply Or.inr
          by_cases same : a=p.address
          · simpa [same] using paid.trans (le_max_left (m.reached a) p.hi)
          · simpa [same] using paid

/-- A finite scan covers all members of its tree. `cut` subdivides into
two consecutive native intervals in temporal order; `children` runs
different registered child groups on the same inherited interval. -/
inductive Sites (A : Type*) where
  | leaf (a : A)
  | children (left right : Sites A)

def Sites.Owns : Sites A → A → Prop
  | .leaf x, a => a=x
  | .children l r, a => l.Owns a ∨ r.Owns a

inductive Sweep (A : Type*) : Sites A → ℝ → ℝ → Bool → Type _ where
  | leaf (a : A) (lo hi : ℝ) (closed : Bool) : Sweep A (.leaf a) lo hi closed
  | children {l r lo hi closed} (left : Sweep A l lo hi closed) (right : Sweep A r lo hi closed) :
    Sweep A (.children l r) lo hi closed
  | cut {sites lo mid hi closed} (head : Sweep A sites lo mid false) (tail : Sweep A sites mid hi closed) :
    Sweep A sites lo hi closed

def run (work : A → ℝ → B → B × List (Offer A)) :
    {sites : Sites A} → {lo hi : ℝ} → {closed : Bool} → Sweep A sites lo hi closed → Machine A B → Machine A B
  | _, lo, hi, closed, .leaf a .., m => probe work ⟨a,lo,hi,closed⟩ m
  | _, _, _, _, .children left right, m => run work right (run work left m)
  | _, _, _, _, .cut first later, m => run work later (run work first m)

omit [DecidableEq A] in
theorem preserves_finish {m n : Machine A B} (pass : ∀ a z, Passed m a z → Passed n a z)
    (done : ∀ a, m.finished a=true → n.finished a=true) (a : A) (hi : ℝ) (closed : Bool) :
    Finishes m a hi closed → Finishes n a hi closed := by
  cases closed with
  | false => exact pass a hi
  | true => exact done a

theorem complete (work : A → ℝ → B → B × List (Offer A))
    {cap lo hi : ℝ} {sites : Sites A} {closed : Bool} (plan : Sweep A sites lo hi closed)
    (m : Machine A B) (safe : Admissible cap m) (covered : ∀ a, sites.Owns a → Passed m a lo)
    (terminal : closed=true → hi=cap) :
    let out := run work plan m
    Admissible cap out ∧ (∀ a, sites.Owns a → Finishes out a hi closed) ∧
      (∀ a z, Passed m a z → Passed out a z) ∧ (∀ a, m.finished a=true → out.finished a=true) := by
  induction plan generalizing m with
  | leaf a lo hi closed =>
    have h := probe_spec work ⟨a,lo,hi,closed⟩ m safe (covered a rfl) terminal
    exact ⟨h.1,fun b hb => (show b=a from hb) ▸ h.2.1,h.2.2⟩
  | @children l r lo hi closed left right il ir =>
    have first := il m safe (fun a ha => covered _ (.inl ha)) terminal
    have later := ir (run work left m) first.1
      (fun a ha => first.2.2.1 a lo (covered a (.inr ha))) terminal
    refine ⟨later.1,?_,fun a z h => later.2.2.1 _ _ (first.2.2.1 a z h),
      fun a h => later.2.2.2 a (first.2.2.2 a h)⟩
    intro a owner
    rcases owner with leftSite | rightSite
    · exact preserves_finish later.2.2.1 later.2.2.2 a hi closed (first.2.1 a leftSite)
    · exact later.2.1 a rightSite
  | @cut sites lo mid hi closed head tail ih it =>
    have first := ih m safe covered (fun h => by contradiction)
    have later := it (run work head m) first.1 first.2.1 terminal
    exact ⟨later.1,later.2.1,fun a z h => later.2.2.1 _ _ (first.2.2.1 a z h),
      fun a h => later.2.2.2 a (first.2.2.2 a h)⟩

def scanAll : (sites : Sites A) → (lo hi : ℝ) → (closed : Bool) → Sweep A sites lo hi closed
  | .leaf a, lo, hi, closed => .leaf a lo hi closed
  | .children l r, lo, hi, closed => .children (scanAll l lo hi closed) (scanAll r lo hi closed)

/-- Build a paid positive window by successive additions and comparisons.
If the cap is a grid boundary, the next cell is its included singleton.
The capacity proof is erased and the runtime has no floor/log operation. -/
def grid (sites : Sites A) (w cap : ℝ) (pos : 0<w)
    (sweepCell : ∀ lo hi closed, Sweep A sites lo hi closed) :
    (fuel : Nat) → (lo : ℝ) → cap ≤ lo+(fuel:ℝ)*w → Sweep A sites lo cap true
  | 0, lo, _ => sweepCell lo cap true
  | fuel+1, lo, bound => by
    classical
    by_cases ends : cap < lo+w
    · exact sweepCell lo cap true
    · have rem : cap ≤ lo+w+(fuel:ℝ)*w := by push_cast at bound; linarith
      exact .cut (sweepCell lo (lo+w) false) (grid sites w cap pos sweepCell fuel (lo+w) rem)

theorem budget_exists (lo cap w : ℝ) (pos : 0<w) : ∃ n : Nat, cap ≤ lo+(n:ℝ)*w := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((cap-lo)/w)
  have mul := (div_le_iff₀ pos).mp hn
  exact ⟨n,by linarith⟩

theorem positive_window (work : A → ℝ → B → B × List (Offer A)) (sites : Sites A)
    (lo cap w : ℝ) (pos : 0<w) (fuel : Nat) (budget : cap ≤ lo+(fuel:ℝ)*w)
    (m : Machine A B) (safe : Admissible cap m) (start : ∀ a, sites.Owns a → Passed m a lo) :
    ∀ a, sites.Owns a →
      (run work (grid sites w cap pos (scanAll sites) fuel lo budget) m).finished a=true :=
  (complete work (grid sites w cap pos (scanAll sites) fuel lo budget) m safe start (fun _ => rfl)).2.1

end UndirectedSSSP.WindowExhaustion
