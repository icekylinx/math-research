import NativeCertificateGaps

/-! A certificate tail may own several outgoing planning rows. Visiting
these copies consecutively adds zero cost. Replacing each inspection
with its actual returning discovery excursion preserves their chronological
finish markers and adds exactly the cost of the selected excursions. -/

noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeFinishSweeps
open scoped NNReal
open NativeClockGaps (Leg Anchors)
open NativeCertificateTrace (Trace stationary)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {points : Anchors A V}

def markers (x : A) : Nat → Trace G points x x
  | 0 => .finish (stationary x)
  | n+1 => .visit (stationary x) (markers x n)

theorem markers_cost (x : A) (n : Nat) : (markers (G := G) (points := points) x n).cost=0 := by
  induction n with
  | zero => simp [markers,Trace.cost]
  | succ n ih => simp [markers,Trace.cost,ih]

theorem markers_visits (x : A) (n : Nat) : (markers (G := G) (points := points) x n).visits=List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [markers,Trace.visits,List.replicate_succ,ih]

def expand (count : A→Nat) : {a b : A} → Trace G points a b → Trace G points a b
  | _,_,.finish leg => .finish leg
  | _,_,@Trace.visit _ _ _ _ _ _ u _ leg rest => Trace.prepend leg ((markers u (count u)).append (expand count rest))

theorem expand_cost (count : A→Nat) {a b : A} (p : Trace G points a b) : (expand count p).cost=p.cost := by
  induction p with
  | finish => rfl
  | visit leg rest ih => simp [expand,markers_cost,Trace.cost,ih]

theorem expand_visits (count : A→Nat) {a b : A} (p : Trace G points a b) :
    (expand count p).visits=p.visits.flatMap (fun x => List.replicate (count x) x) := by
  induction p with
  | finish => rfl
  | visit leg rest ih => simp [expand,markers_visits,Trace.visits,ih]

structure Stop (G : Graph V ℝ≥0 I) (points : Anchors A V) where
  site : A
  loop : Trace G points site site

def Stop.atSite (s : Stop G points) {x : A} (present : s.site=x) : Trace G points x x := present ▸ s.loop

theorem Stop.at_visits (s : Stop G points) {x : A} (present : s.site=x) :
    (s.atSite present).visits=s.loop.visits := by subst x; rfl

theorem Stop.at_cost (s : Stop G points) {x : A} (present : s.site=x) :
    (s.atSite present).cost=s.loop.cost := by subst x; rfl

def weave : {a b : A} → (p : Trace G points a b) → (actions : List (Stop G points)) →
    p.visits=actions.map Stop.site → Trace G points a b
  | _,_,.finish leg,[],_ => .finish leg
  | _,_,.visit _ _,[],h => nomatch h
  | _,_,.finish _,_::_,h => nomatch h
  | _,_,.visit leg rest,s::ss,h =>
    Trace.prepend leg ((s.atSite (List.cons.inj h).1.symm).append (weave rest ss (List.cons.inj h).2))

theorem weave_visits {a b : A} (p : Trace G points a b) (actions : List (Stop G points))
    (h : p.visits=actions.map Stop.site) : (weave p actions h).visits=actions.flatMap (fun s => s.loop.visits) := by
  induction p generalizing actions with
  | finish leg => cases actions with | nil => rfl | cons _ _ => contradiction
  | visit leg rest ih =>
    cases actions with
    | nil => contradiction
    | cons s ss => simp only [weave,Trace.prepend_visits,Trace.append_visits,Stop.at_visits,ih,List.flatMap_cons]

theorem weave_cost {a b : A} (p : Trace G points a b) (actions : List (Stop G points))
    (h : p.visits=actions.map Stop.site) : (weave p actions h).cost=p.cost+(actions.map (fun s => s.loop.cost)).sum := by
  induction p generalizing actions with
  | finish leg =>
    cases actions with | nil => simp [weave,Trace.cost] | cons _ _ => contradiction
  | visit leg rest ih =>
    cases actions with
    | nil => contradiction
    | cons s ss =>
      simp only [weave,Trace.prepend_cost,Trace.append_cost,Stop.at_cost,ih,Trace.cost,List.map_cons,List.sum_cons]
      ring

end UndirectedSSSP.NativeFinishSweeps
