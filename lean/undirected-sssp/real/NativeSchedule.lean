import ProxyCalendar

/-! A stateful native event interpreter. Temporal visits concatenate in
their geometric grid order. Within one cell the left child executes before
the right child, producing the actual tagged LCA cuts. -/
noncomputable section
namespace UndirectedSSSP.NativeSchedule
open ProxyCalendar (Fire)
open ProxyCalendar.ObservedForest (Cursor leftCut)
open NativeCuts (Cut Clock)
open MarkTree (Site)

local instance : Clock ℝ := ProxyCalendar.realClock

def lowerCut (z : ℝ) : Cut ℝ := ⟨z,false⟩

def Contains (lo : ℝ) (hi : Cut ℝ) (z : ℝ) : Prop := lo ≤ z ∧ hi.Admits z

/-- A leaf probes currently pending finite work and performs its business
only when selected inside the current inherited tagged interval. -/
structure Action (σ : Type*) where
  pending : σ → Option Fire
  business : Fire → σ → σ

structure Reading (g : MarkTree.Tree ℝ) where
  event : Fire
  address : Site g
  cut : Site g → Cut ℝ

def fromLeft {l r : MarkTree.Tree ℝ} (j : NativeCuts.Slice ℝ) (record : Reading l) :
    Reading (.join l j.width r) :=
  ⟨record.event,.left record.address,fun i => match i with | .left k => record.cut k | .right _ => leftCut j⟩

def fromRight {l r : MarkTree.Tree ℝ} (j : NativeCuts.Slice ℝ) (record : Reading r) :
    Reading (.join l j.width r) :=
  ⟨record.event,.right record.address,fun i => match i with | .left _ => j.rightCut | .right k => record.cut k⟩

/-- A finite tree of actual cells, empty visits, and leaf actions. `cell`
expresses the static child order. `next` accepts a disjoint later grid
interval; no order of resulting event keys or virtual cuts is an input. -/
inductive Plan (σ : Type*) : MarkTree.Tree ℝ → ℝ → Cut ℝ → Type _ where
  | skip {g lo hi} (bounds : (lowerCut lo).Included hi) : Plan σ g lo hi
  | choose {g lo hi} (bounds : (lowerCut lo).Included hi) (current : σ → Plan σ g lo hi) :
    Plan σ g lo hi
  | leaf (m : Bool) {lo hi} (bounds : (lowerCut lo).Included hi) (work : Action σ) :
    Plan σ (.vertex m) lo hi
  | cell {l r} (j : NativeCuts.Slice ℝ) (left : Plan σ l j.lower j.rightCut)
      (right : Plan σ r j.lower j.rightCut) : Plan σ (.join l j.width r) j.lower j.rightCut
  | within {g lo hi a b} (left : (lowerCut lo).Included (lowerCut a))
      (inside : Plan σ g a b) (right : b.Included hi) : Plan σ g lo hi
  | next {g lo a b hi} (first : Plan σ g lo a)
      (separate : a.Included (lowerCut b)) (later : Plan σ g b hi) : Plan σ g lo hi

/-- The serial counter advances by the number of callbacks issued by the
preceding child or cell. An unsuccessful probe changes no business state. -/
def run {σ : Type*} : {g : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} →
    Plan σ g lo hi → Nat → σ → σ × List (Reading g)
  | _, _, _, .skip _, _, state => (state,[])
  | _, _, _, .choose _ current, serial, state => run (current state) serial state
  | _, lo, hi, .leaf m _ action, serial, state => by
    classical
    exact match action.pending state with
      | none => (state,[])
      | some f =>
        if Contains lo hi f.key then
          let event := {f with serial := serial}
          (action.business event state,[⟨event,.vertex m,fun _ => hi⟩])
        else (state,[])
  | _, _, _, .cell j left right, serial, state =>
    let (middle,first) := run left serial state
    let (finish,later) := run right (serial+first.length) middle
    (finish,first.map (fromLeft j) ++ later.map (fromRight j))
  | _, _, _, .within _ inner _, serial, state => run inner serial state
  | _, _, _, .next first _ later, serial, state =>
    let (middle,early) := run first serial state
    let (finish,late) := run later (serial+early.length) middle
    (finish,early++late)

/-- Numerical cuts for successive grid cells follow by ordinary arithmetic
on their indices; equality of grid boundaries belongs to the later cell. -/
theorem open_le {a b : ℝ} (h : a ≤ b) : (lowerCut a).Included (lowerCut b) := by
  intro z hz
  change ¬ a ≤ z at hz
  exact fun hb => hz (h.trans hb)

theorem consecutive (origin width : ℝ) (n : Nat) :
    (lowerCut (origin+(n:ℝ)*width+width)).Included
      (lowerCut (origin+((n+1:Nat):ℝ)*width)) := by
  apply open_le
  push_cast
  linarith

/-- The cuts at the end of two distinct visits can be supplied by their
original unrounded real lattice and clipped endpoints. -/
def gridNext {σ : Type*} {g : MarkTree.Tree ℝ} {lo a b hi}
    (first : Plan σ g lo a) (later : Plan σ g b hi) (origin width : ℝ) (n : Nat)
    (endBefore : a.Included (lowerCut (origin+(n:ℝ)*width+width)))
    (startsAfter : origin+((n+1:Nat):ℝ)*width ≤ b) : Plan σ g lo hi :=
  .next first (endBefore.inc_trans ((consecutive origin width n).inc_trans (open_le startsAfter))) later

theorem repeats {α : Type*} (xs : List α) (cut : Cut ℝ) :
    NativeCuts.Occurrences cut cut (xs.map fun _ => cut) := by
  induction xs with
  | nil => exact .silent (Cut.inc_refl _)
  | cons x xs ih => exact .sequence (.observed cut) (Cut.inc_refl _) ih

/-- The full occurrence grammar at each ticket is a theorem about the
interpreter, including empty subtrees, callbacks with arbitrary changing
business state and the closed terminal singleton. -/
theorem occurrences {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (i : Site g) (serial : Nat) (state : σ) :
    NativeCuts.Occurrences (lowerCut lo) hi ((run p serial state).2.map fun r => r.cut i) := by
  classical
  induction p generalizing serial state with
  | skip bounds => exact .silent bounds
  | choose _ _ ih => exact ih state i serial state
  | @leaf m lo hi bounds act =>
    cases i
    cases found : act.pending state with
    | none => simpa [run,found] using NativeCuts.Occurrences.silent bounds
    | some f =>
      by_cases ok : Contains lo hi f.key
      · simpa [run,found,ok] using
          NativeCuts.Occurrences.nested bounds (.observed hi) (Cut.inc_refl _)
      · simpa [run,found,ok] using NativeCuts.Occurrences.silent bounds
  | @cell l r j left right il ir =>
    let prev := run left serial state
    let more := run right (serial+prev.2.length) prev.1
    cases i with
    | left i =>
      have a := il i serial state
      have b := repeats more.2 j.rightCut
      simpa [run,prev,more,Function.comp_def,fromLeft,fromRight]
        using NativeCuts.Occurrences.sequence a (Cut.inc_refl _) b
    | right i =>
      have a := repeats prev.2 (lowerCut j.lower)
      have b := ir i (serial+prev.2.length) prev.1
      simpa [run,prev,more,Function.comp_def,fromLeft,fromRight,leftCut,lowerCut]
        using NativeCuts.Occurrences.sequence a (Cut.inc_refl _) b
  | within lower _ upper ih => exact .nested lower (ih i serial state) upper
  | next first sep later il ir =>
    have x := il i serial state
    have y := ir i (serial+(run first serial state).2.length) (run first serial state).1
    simpa [run] using NativeCuts.Occurrences.sequence x sep y

/-- Apart from order, serial accounting is exact up to one past the final
serial. It allows the next child to begin after every actual predecessor. -/
structure Serial (start : Nat) (xs : List Fire) : Prop where
  sorted : xs.Pairwise (fun a b => a.serial < b.serial)
  range : ∀ x ∈ xs, start ≤ x.serial ∧ x.serial < start+xs.length

def Serial.empty (s : Nat) : Serial s [] :=
  ⟨.nil,fun _ h => by simp at h⟩

def Serial.one (s : Nat) (x : Fire) (h : x.serial=s) : Serial s [x] := by
  constructor
  · simp
  · intro a ha
    obtain rfl : a = x := by simpa using ha
    simp [h]

theorem Serial.append {s : Nat} {a b : List Fire} (first : Serial s a)
    (later : Serial (s+a.length) b) : Serial s (a++b) := by
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨first.sorted,later.sorted,?_⟩
    intro x hx y hy
    exact lt_of_lt_of_le (first.range x hx).2 (later.range y hy).1
  · intro x hx
    have len : (a++b).length=a.length+b.length := by simp
    rcases List.mem_append.mp hx with early | late
    · have h := first.range x early
      omega
    · have h := later.range x late
      omega

theorem serials {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (start : Nat) (state : σ) :
    Serial start ((run p start state).2.map Reading.event) := by
  classical
  induction p generalizing state start with
  | skip bounds => exact Serial.empty start
  | choose _ _ ih => exact ih state start state
  | @leaf m lo hi bounds act =>
    cases found : act.pending state with
    | none => simpa [run,found] using Serial.empty start
    | some f =>
      by_cases ok : Contains lo hi f.key
      · simpa [run,found,ok] using Serial.one start {f with serial:=start} rfl
      · simpa [run,found,ok] using Serial.empty start
  | cell j left right il ir =>
    let prev := run left start state
    have a := il start state
    have b := ir (start+prev.2.length) prev.1
    have b' : Serial (start+(prev.2.map Reading.event).length)
        ((run right (start+prev.2.length) prev.1).2.map Reading.event) := by simpa using b
    simpa [run,prev,Function.comp_def,fromLeft,fromRight]
      using Serial.append a b'
  | within _ _ _ ih => exact ih start state
  | next first sep later il ir =>
    let prev := run first start state
    have a := il start state
    have b := ir (start+prev.2.length) prev.1
    have b' : Serial (start+(prev.2.map Reading.event).length)
        ((run later (start+prev.2.length) prev.1).2.map Reading.event) := by simpa using b
    simpa [run,prev] using Serial.append a b'

theorem Plan.bounds {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) : (lowerCut lo).Included hi := by
  induction p with
  | skip bounds | leaf _ bounds _ | choose bounds _ _ => exact bounds
  | cell _ _ _ il _ => exact il
  | within l _ r ih => exact l.inc_trans (ih.inc_trans r)
  | next _ sep _ il ir => exact il.inc_trans (sep.inc_trans ir)

/-- Every reported observation carries exactly the spatial ancestor stack
used for its LCA cuts, as well as membership of its actual ambient interval. -/
def Positioned {g : MarkTree.Tree ℝ} (lo : ℝ) (hi : Cut ℝ) (r : Reading g) : Prop :=
  Contains lo hi r.event.key ∧ ∃ a b, ∃ cur : Cursor r.event.key g a b,
    (lowerCut lo).Included a ∧ b.Included hi ∧ (∀ i, r.cut i = cur.cut i) ∧ (cur.cut cur.site).Admits r.event.key ∧ cur.site = r.address

theorem Positioned.enclose {g : MarkTree.Tree ℝ} {lo a : ℝ} {hi b : Cut ℝ} {r : Reading g}
    (first : (lowerCut lo).Included (lowerCut a)) (last : b.Included hi)
    (inside : Positioned a b r) : Positioned lo hi r := by
  obtain ⟨⟨below,above⟩,x,y,cur,lower,upper,lookup,own,static⟩ := inside
  exact ⟨⟨(ProxyCalendar.endpoint_mono first).trans below,last above⟩,
    x,y,cur,first.inc_trans lower,upper.inc_trans last,lookup,own,static⟩

theorem Positioned.liftLeft {l r : MarkTree.Tree ℝ} (j : NativeCuts.Slice ℝ) {input : Reading l}
    (inside : Positioned j.lower j.rightCut input) :
    Positioned j.lower j.rightCut (fromLeft (r := r) j input) := by
  obtain ⟨bounds,a,b,child,lower,upper,agrees,own,static⟩ := inside
  refine ⟨bounds,leftCut j,j.rightCut,.left j bounds child lower upper,Cut.inc_refl _,Cut.inc_refl _,?_,own,congrArg Site.left static⟩
  intro i
  cases i with
  | left i => exact agrees i
  | right _ => rfl

theorem Positioned.liftRight {l r : MarkTree.Tree ℝ} (j : NativeCuts.Slice ℝ) {input : Reading r}
    (inside : Positioned j.lower j.rightCut input) :
    Positioned j.lower j.rightCut (fromRight (l := l) j input) := by
  obtain ⟨bounds,a,b,child,lower,upper,agrees,own,static⟩ := inside
  refine ⟨bounds,leftCut j,j.rightCut,.right j bounds child lower upper,Cut.inc_refl _,Cut.inc_refl _,?_,own,congrArg Site.right static⟩
  intro i
  cases i with
  | left _ => rfl
  | right i => exact agrees i

theorem positioned {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (start : Nat) (state : σ) :
    ∀ x ∈ (run p start state).2, Positioned lo hi x := by
  classical
  induction p generalizing state start with
  | skip bounds => simp [run]
  | choose _ _ ih => exact ih state start state
  | @leaf m lo hi bounds act =>
    intro x seen
    cases found : act.pending state with
    | none => simp [run,found] at seen
    | some f =>
      by_cases ok : Contains lo hi f.key
      · have eq : x = ⟨{f with serial:=start},.vertex m,fun _ => hi⟩ := by simpa [run,found,ok] using seen
        subst x
        refine ⟨ok,lowerCut lo,hi,.leaf m bounds,Cut.inc_refl _,Cut.inc_refl _,?_,ok.2,rfl⟩
        intro i
        cases i
        rfl
      · simp [run,found,ok] at seen
  | cell j left right il ir =>
    intro x seen
    rcases List.mem_append.mp seen with early | late
    · obtain ⟨rec,inLeft,rfl⟩ := List.mem_map.mp early
      exact (il start state rec inLeft).liftLeft j
    · obtain ⟨rec,inRight,rfl⟩ := List.mem_map.mp late
      exact (ir (start+(run left start state).2.length) (run left start state).1 rec inRight).liftRight j
  | within l _ r ih =>
    exact fun x hx => (ih start state x hx).enclose l r
  | next first sep later il ir =>
    intro x seen
    rcases List.mem_append.mp seen with early | late
    · exact (il start state x early).enclose (Cut.inc_refl _) (sep.inc_trans later.bounds)
    · exact (ir (start+(run first start state).2.length) (run first start state).1 x late).enclose
        (first.bounds.inc_trans sep) (Cut.inc_refl _)

/-- Tagged intersection. Two inclusive endpoints tied numerically retain
their point only when both inputs include that endpoint. -/
def meet (a b : Cut ℝ) : Cut ℝ :=
  if a.endpoint < b.endpoint then a else if b.endpoint < a.endpoint then b
  else ⟨a.endpoint,a.closed && b.closed⟩

theorem meet_iff (a b : Cut ℝ) (z : ℝ) :
    (meet a b).Admits z ↔ a.Admits z ∧ b.Admits z := by
  by_cases ab : a.endpoint < b.endpoint
  · simp only [meet,if_pos ab,iff_self_and]
    cases ha : a.closed <;> cases hb : b.closed <;> simp [NativeCuts.Cut.Admits,ha,hb] <;> intro <;> linarith
  · by_cases ba : b.endpoint < a.endpoint
    · simp only [meet,if_neg ab,if_pos ba,iff_and_self]
      cases ha : a.closed <;> cases hb : b.closed <;> simp [NativeCuts.Cut.Admits,ha,hb] <;> intro <;> linarith
    · have eq : a.endpoint=b.endpoint := le_antisymm (le_of_not_gt ba) (le_of_not_gt ab)
      cases ha : a.closed <;> cases hb : b.closed <;>
        simp [meet,ab,ba,NativeCuts.Cut.Admits,ha,hb,eq] <;> intros <;> linarith

/-- This computes the concrete clipped slice of one native grid cell.
The inherited parent boundary and the node's own permanent cap can be
open or closed independently. -/
def clipped (origin width : ℝ) (index : Nat) (parentLo : ℝ) (parentHi cap : Cut ℝ) :
    NativeCuts.Slice ℝ := by
  let a := origin+(index:ℝ)*width
  let b := a+width
  let upper := meet (lowerCut b) (meet parentHi cap)
  refine ⟨a,width,max a parentLo,upper,le_max_left ..,?_,?_⟩
  · exact ProxyCalendar.endpoint_mono (fun {_} h => (meet_iff (lowerCut b) (meet parentHi cap) _).mp h |>.1)
  · intro closed beyond
    have self : upper.Admits upper.endpoint := by simp [NativeCuts.Cut.Admits,closed]
    have strict := ((meet_iff (lowerCut b) (meet parentHi cap) _).mp self).1
    exact strict beyond

theorem clipped_contains (origin width : ℝ) (index : Nat) (parentLo : ℝ)
    (parentHi cap : Cut ℝ) (z : ℝ) :
    (clipped origin width index parentLo parentHi cap).Contains z ↔
      (origin+(index:ℝ)*width ≤ z ∧ z < origin+(index:ℝ)*width+width) ∧
      Contains parentLo parentHi z ∧ cap.Admits z := by
  let a := origin+(index:ℝ)*width
  change (max a parentLo ≤ z ∧ (meet (lowerCut (a+width)) (meet parentHi cap)).Admits z) ↔
    (a ≤ z ∧ z < a+width) ∧ (parentLo ≤ z ∧ parentHi.Admits z) ∧ cap.Admits z
  rw [max_le_iff,meet_iff,meet_iff]
  have bound : (lowerCut (a+width)).Admits z ↔ z < a+width := by
    change (¬ a+width ≤ z) ↔ z < a+width
    exact not_le
  rw [bound]
  tauto

/-- Actual-log lookup is by the serial assigned by the interpreter. -/
def readingAt {g : MarkTree.Tree ℝ} (log : List (Reading g)) (c : Fire) : Option (Reading g) :=
  log.find? (fun r => r.event.serial == c.serial)

theorem readingAt_this {g : MarkTree.Tree ℝ} (log : List (Reading g)) (r : Reading g)
    (order : (log.map Reading.event).Pairwise (fun a b => a.serial < b.serial)) (present : r ∈ log) :
    readingAt log r.event = some r := by
  induction log with
  | nil => simp at present
  | cons first tail ih =>
    rcases List.mem_cons.mp present with rfl | later
    · simp [readingAt]
    · have bound := (List.pairwise_cons.mp order).1 r.event (List.mem_map.mpr ⟨r,later,rfl⟩)
      have neq := ne_of_lt bound
      simpa [readingAt,neq] using ih (List.pairwise_cons.mp order).2 later

def cutAt {g : MarkTree.Tree ℝ} (log : List (Reading g)) (fallback : Cut ℝ)
    (i : Site g) (c : Fire) : Cut ℝ :=
  ((readingAt log c).map (fun r => r.cut i)).getD fallback

theorem cuts_of_log {g : MarkTree.Tree ℝ} (log : List (Reading g)) (fallback : Cut ℝ) (i : Site g)
    (order : (log.map Reading.event).Pairwise (fun a b => a.serial < b.serial)) :
    (log.map Reading.event).map (cutAt log fallback i) = log.map (fun r => r.cut i) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r mem
  simp [Function.comp_def,cutAt,readingAt_this log r order mem]

/-- The ticket demanded by the physical program comes directly from an
actual root execution. A multi-root ledger only identifies the subsequence
belonging to this root; no monotonicity assumption about that subsequence
is needed. -/
def actualTicket {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (start : Nat) (state : σ) (l : ProxyCalendar.Ledger) (root : Nat)
    (recorded : l.events.filter (fun c => c.root == root) = ((run p start state).2.map Reading.event))
    (i : Site g) : ProxyCalendar.Ticket l where
  root := root
  cut := cutAt (run p start state).2 (lowerCut lo) i
  lower := lowerCut lo
  upper := hi
  visits := by
    rw [recorded,cuts_of_log _ _ _ (serials p start state).sorted]
    exact occurrences p i start state

theorem openBelow {z : ℝ} {h : Cut ℝ} (included : h.Admits z) :
    (lowerCut z).Included h := by
  intro a ha
  change ¬ z ≤ a at ha
  exact h.downward (lt_of_not_ge ha).le included

/-- Compile actual grid visits from an unrounded origin, a first integer
index and a finite number of pending nominal cells. A cap on an ordinary
grid boundary can still be observed in the next cell's closed singleton.
Empty clipped cells issue no callbacks. -/
def scanGrid {σ : Type*} {g : MarkTree.Tree ℝ} (origin width : ℝ) (hi cap : Cut ℝ)
    (build : ∀ (index : Nat) (lo : ℝ),
      let j := clipped origin width index lo hi cap
      (lowerCut j.lower).Included j.rightCut → Plan σ g j.lower j.rightCut) :
    Nat → Nat → (lo : ℝ) → (lowerCut lo).Included hi → Plan σ g lo hi
  | 0, _, _, bounds => .skip bounds
  | fuel+1, index, lo, bounds => by
    classical
    let j := clipped origin width index lo hi cap
    let endpoint := origin+(index:ℝ)*width+width
    by_cases opens : j.rightCut.Admits j.lower
    · let current := build index lo (openBelow opens)
      have lower : (lowerCut lo).Included (lowerCut j.lower) := open_le (le_max_right ..)
      have upper : j.rightCut.Included hi := by
        intro z hz
        exact ((meet_iff hi cap z).mp ((meet_iff (lowerCut endpoint) (meet hi cap) z).mp hz).2).1
      by_cases more : (meet hi cap).Admits endpoint
      · have inherited : (lowerCut endpoint).Included hi := openBelow ((meet_iff ..).mp more).1
        let tail := scanGrid origin width hi cap build fuel (index+1) endpoint inherited
        have next : j.rightCut.Included (lowerCut endpoint) :=
          fun {_} h => ((meet_iff (lowerCut endpoint) (meet hi cap) _).mp h).1
        exact .within lower (.next current next tail) (Cut.inc_refl _)
      · exact .within lower current upper
    · exact scanGrid origin width hi cap build fuel (index+1) lo bounds

structure Window where
  origin : ℝ
  first : Nat
  count : Nat
  cap : Cut ℝ

/-- A state query supplies the actual finite native window on entry to a
node. The same state may carry its saved opening point and permanent cap
across outer pauses. A cold unopened node has no current window. -/
inductive Layout (σ : Type*) : MarkTree.Tree ℝ → Type _ where
  | leaf (m : Bool) (work : Action σ) : Layout σ (.vertex m)
  | node {l r : MarkTree.Tree ℝ} (width : ℝ) (positive : 0 < width)
      (window : σ → Option Window) (left : Layout σ l) (right : Layout σ r) :
      Layout σ (.join l width r)

def compile {σ : Type*} : {g : MarkTree.Tree ℝ} → Layout σ g →
    (lo : ℝ) → (hi : Cut ℝ) → (lowerCut lo).Included hi → Plan σ g lo hi
  | _, .leaf m work, _, _, bounds => .leaf m bounds work
  | _, .node w _ window left right, lo, hi, bounds => .choose bounds fun current =>
    match window current with
    | none => .skip bounds
    | some frame =>
      scanGrid frame.origin w hi frame.cap (fun index a valid =>
        let j := clipped frame.origin w index a hi frame.cap
        .cell j (compile left j.lower j.rightCut valid) (compile right j.lower j.rightCut valid))
        frame.count frame.first lo bounds

/-- The finite native executor, including dynamic opening and per-leaf
business actions. It computes all interval geometry from the windows. -/
def execute {σ : Type*} {g : MarkTree.Tree ℝ} (layout : Layout σ g)
    (lo : ℝ) (hi : Cut ℝ) (valid : (lowerCut lo).Included hi) (start : Nat) (state : σ) :=
  run (compile layout lo hi valid) start state

theorem execute_spec {σ : Type*} {g : MarkTree.Tree ℝ} (layout : Layout σ g)
    (lo : ℝ) (hi : Cut ℝ) (valid : (lowerCut lo).Included hi) (start : Nat) (state : σ) :
    let output := (execute layout lo hi valid start state).2
    Serial start (output.map Reading.event) ∧
      (∀ i : Site g, NativeCuts.Occurrences (lowerCut lo) hi (output.map fun r => r.cut i)) ∧
      ∀ r ∈ output, Positioned lo hi r := by
  let p := compile layout lo hi valid
  exact ⟨serials p start state,fun i => occurrences p i start state,positioned p start state⟩

theorem accepted_le {cut : Cut ℝ} {v : ℝ} (h : cut.Admits v) : v ≤ cut.endpoint := by
  cases closed : cut.closed with
  | false =>
    exact (lt_of_not_ge (show ¬ cut.endpoint ≤ v by simpa [NativeCuts.Cut.Admits,closed] using h)).le
  | true => simpa [NativeCuts.Cut.Admits,closed] using h

theorem encounter_floor {g : MarkTree.Tree ℝ} {k : ℝ} {lo hi : Cut ℝ} (cur : Cursor k g lo hi)
    (target : Site g) (apart : cur.site ≠ target) :
    (cur.cut target).endpoint ≤ k+ProxyCalendar.ObservedForest.barrier cur.site target := by
  let e := cur.encounter target apart
  rw [e.here,e.writerCharge]
  cases side : e.earlier with
  | false => simpa [NativeCuts.Slice.admission] using e.contains.1
  | true =>
    simp only [NativeCuts.Slice.admission,if_true]
    have starting := e.cell.start_le.trans e.contains.1
    linarith [e.cell.right_le]

theorem moves {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (start : Nat) (state : σ)
    (c y : Reading g) (current : c ∈ (run p start state).2) (target : y ∈ (run p start state).2)
    (apart : c.address ≠ y.address) :
    let μ := ProxyCalendar.ObservedForest.barrier c.address y.address
    (c.cut y.address).endpoint ≤ c.event.key+μ ∧
    (y.event.serial ≤ c.event.serial → y.event.key ≤ c.event.key+μ) := by
  let log := (run p start state).2
  let fallback := lowerCut lo
  have presentC : c.event ∈ log.map Reading.event := List.mem_map.mpr ⟨c,current,rfl⟩
  have presentY : y.event ∈ log.map Reading.event := List.mem_map.mpr ⟨y,target,rfl⟩
  have sorted := (serials p start state).sorted
  have cuts := (occurrences p y.address start state).chronological
  have placed : (log.map Reading.event).Pairwise (fun u v =>
      (cutAt log fallback y.address u).Included (cutAt log fallback y.address v)) := by
    apply List.pairwise_map.mp
    rw [cuts_of_log _ _ _ sorted]
    exact cuts
  obtain ⟨_,a,b,cur,_,_,look,_,id⟩ := positioned p start state c current
  have bound := encounter_floor cur y.address (fun yes => apart (id.symm.trans yes))
  rw [id,← look] at bound
  refine ⟨bound,?_⟩
  intro before
  obtain ⟨_,_,_,yr,_,_,readOwn,due,site⟩ := positioned p start state y target
  have allowed := ProxyCalendar.time_relation (log.map Reading.event) sorted placed
    (fun _ => Cut.inc_refl _) presentY presentC before
  have own : (y.cut y.address).Admits y.event.key := by
    rw [readOwn,← site]
    exact due
  have yDue : (cutAt log fallback y.address y.event).Admits y.event.key := by
    simpa [cutAt,readingAt_this log y sorted target] using own
  have cDue := allowed yDue
  have exactCut : cutAt log fallback y.address c.event = c.cut y.address := by
    simp [cutAt,readingAt_this log c sorted current]
  rw [exactCut] at cDue
  exact (accepted_le cDue).trans bound

/-- A genuine previously fired receiver is handled by the numerical bound
of the generated root program, without any supplied two-visit chronology.
The ledger's ordinary registered address only identifies its computed cut. -/
def localMove {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (start : Nat) (state : σ)
    (c y : Reading g) (current : c ∈ (run p start state).2) (target : y ∈ (run p start state).2)
    (apart : c.address ≠ y.address) (l : ProxyCalendar.Ledger) (lookup : l.cutAt y.event c.event = c.cut y.address) :
    ProxyCalendar.LocalMove l c.event y.event := by
  have actual := moves p start state c y current target apart
  exact ⟨ProxyCalendar.ObservedForest.barrier c.address y.address,lookup ▸ actual.1,actual.2⟩

end UndirectedSSSP.NativeSchedule
