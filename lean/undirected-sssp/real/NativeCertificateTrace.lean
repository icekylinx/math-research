import NativeClockGaps
import NativeMergeHierarchy

/-! Visits to physical certificate endpoints with a concrete original
edge route between each consecutive pair. A returning excursion can
be inserted at its own endpoint. Removing marked visits concatenates
the intervening routes, exactly preserving their total cost. -/

noncomputable section
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeCertificateTrace
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {points : Anchors A V}

def stationary (a : A) : Leg G points a a := ⟨0,.point _,0,by simp⟩

def join {a b c : A} (p : Leg G points a b) (q : Leg G points b c) : Leg G points a c :=
  ⟨p.horizontal+q.horizontal,.join p.path q.path,p.vertical+q.vertical,by
    calc
      |points.offset c-points.offset a| ≤ |points.offset b-points.offset a|+|points.offset c-points.offset b| := by
        rw [show points.offset c-points.offset a=(points.offset b-points.offset a)+(points.offset c-points.offset b) by ring]
        exact abs_add_le ..
      _ ≤ _ := by exact_mod_cast add_le_add p.shift q.shift⟩

@[simp] theorem stationary_cost (a : A) : (stationary (G := G) (points := points) a).cost=0 := by simp [stationary,Leg.cost]

@[simp] theorem join_cost {a b c : A} (p : Leg G points a b) (q : Leg G points b c) : (join p q).cost=p.cost+q.cost := by
  simp [join,Leg.cost]
  ring

@[simp] theorem back_cost {a b : A} (p : Leg G points a b) : p.back.cost=p.cost := rfl

theorem nonneg {a b : A} (p : Leg G points a b) : 0≤p.cost := add_nonneg p.horizontal.coe_nonneg p.vertical.coe_nonneg

/-- The end route returns to the designated endpoint. Each visit records
the actual path from the previous marked endpoint, including any
intervening unmarked original vertices. -/
inductive Trace (G : Graph V ℝ≥0 I) (points : Anchors A V) : A → A → Type _ where
  | finish {a b} (leg : Leg G points a b) : Trace G points a b
  | visit {a u b} (leg : Leg G points a u) (rest : Trace G points u b) : Trace G points a b

namespace Trace

def visits : {a b : A} → Trace G points a b → List A
  | _,_,.finish _ => []
  | _,_,@Trace.visit _ _ _ _ _ _ u _ _ rest => u::rest.visits

def cost : {a b : A} → Trace G points a b → ℝ
  | _,_,.finish leg => leg.cost
  | _,_,.visit leg rest => leg.cost+rest.cost

def prepend {a b c : A} (leg : Leg G points a b) : Trace G points b c → Trace G points a c
  | .finish tail => .finish (join leg tail)
  | .visit head rest => .visit (join leg head) rest

@[simp] theorem prepend_visits {a b c : A} (leg : Leg G points a b) (path : Trace G points b c) :
    (prepend leg path).visits=path.visits := by cases path <;> rfl

@[simp] theorem prepend_cost {a b c : A} (leg : Leg G points a b) (path : Trace G points b c) :
    (prepend leg path).cost=leg.cost+path.cost := by
  cases path <;> simp [prepend,cost,add_assoc]

def append : {a b c : A} → Trace G points a b → Trace G points b c → Trace G points a c
  | _,_,_,.finish leg,next => prepend leg next
  | _,_,_,.visit leg rest,next => .visit leg (rest.append next)

@[simp] theorem append_visits {a b c : A} (path : Trace G points a b) (next : Trace G points b c) :
    (path.append next).visits=path.visits++next.visits := by
  induction path with
  | finish => simp [append,visits]
  | visit leg rest ih => simp [append,visits,ih]

@[simp] theorem append_cost {a b c : A} (path : Trace G points a b) (next : Trace G points b c) :
    (path.append next).cost=path.cost+next.cost := by
  induction path with
  | finish => exact prepend_cost _ _
  | visit leg rest ih => simp [append,cost,ih,add_assoc]

def excursion {a b : A} (leg : Leg G points a b) (inside : Trace G points b b) : Trace G points a a :=
  prepend leg (inside.append (.finish leg.back))

@[simp] theorem excursion_visits {a b : A} (leg : Leg G points a b) (inside : Trace G points b b) :
    (excursion leg inside).visits=inside.visits := by simp [excursion,visits]

@[simp] theorem excursion_cost {a b : A} (leg : Leg G points a b) (inside : Trace G points b b) :
    (excursion leg inside).cost=inside.cost+2*leg.cost := by simp [excursion,cost]; ring

def insertAfter [DecidableEq A] (atSite : A) (ys : List A) : List A → List A
  | [] => []
  | x::xs => x::if x=atSite then ys++xs else insertAfter atSite ys xs

def splice [DecidableEq A] {atSite : A} (loop : Trace G points atSite atSite) :
    {a b : A} → Trace G points a b → Trace G points a b
  | _,_,.finish leg => .finish leg
  | _,_,@Trace.visit _ _ _ _ _ _ u _ leg rest =>
    .visit leg (if eq : u=atSite then (eq.symm ▸ loop).append rest else splice loop rest)

@[simp] theorem splice_visits [DecidableEq A] {a b atSite : A} (loop : Trace G points atSite atSite) (path : Trace G points a b) :
    (splice loop path).visits=insertAfter atSite loop.visits path.visits := by
  induction path with
  | finish => rfl
  | @visit a u b leg rest ih =>
    by_cases eq : u=atSite
    · subst u; simp [splice,visits,insertAfter]
    · simp [splice,visits,insertAfter,eq,ih]

theorem splice_cost [DecidableEq A] {a b atSite : A} (loop : Trace G points atSite atSite) (path : Trace G points a b)
    (reached : atSite∈path.visits) : (splice loop path).cost=path.cost+loop.cost := by
  induction path with
  | finish => contradiction
  | @visit a u b leg rest ih =>
    by_cases eq : u=atSite
    · subst u; simp [splice,cost]; ring
    · have later := (List.mem_cons.mp reached).resolve_left (Ne.symm eq)
      simp [splice,cost,eq,ih later,add_assoc]

def retain (keep : A→Bool) : {a b : A} → Trace G points a b → Trace G points a b
  | _,_,.finish leg => .finish leg
  | _,_,@Trace.visit _ _ _ _ _ _ u _ leg rest =>
    if keep u then .visit leg (retain keep rest) else prepend leg (retain keep rest)

@[simp] theorem retain_visits (keep : A→Bool) {a b : A} (path : Trace G points a b) :
    (retain keep path).visits=path.visits.filter keep := by
  induction path with
  | finish => rfl
  | @visit a u b leg rest ih => cases mode : keep u <;> simp [retain,visits,mode,ih]

@[simp] theorem retain_cost (keep : A→Bool) {a b : A} (path : Trace G points a b) :
    (retain keep path).cost=path.cost := by
  induction path with
  | finish => rfl
  | @visit a u b leg rest ih => cases mode : keep u <;> simp [retain,cost,mode,ih]

def single (a : A) : Trace G points a a := .visit (stationary a) (.finish (stationary a))

@[simp] theorem single_visits (a : A) : (single (G := G) (points := points) a).visits=[a] := rfl
@[simp] theorem single_cost (a : A) : (single (G := G) (points := points) a).cost=0 := by simp [single,cost]

end Trace
end UndirectedSSSP.NativeCertificateTrace
