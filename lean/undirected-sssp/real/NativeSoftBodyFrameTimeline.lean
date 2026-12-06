import NativeSoftBodyWarmTimeline
import NativeCappedRouteOrder

/-! Reconstruct one typed native frame from just the selected child
programs. Equal-width wrappers introduce the same source slice on both
sides. Joining ordered subtrees keeps every selected child's starting
serial, even if an earlier selected child emitted no leaf. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFrameTimeline
open NativeClockMachine (Frame)
open NativeCutPatches (Visit index)
open NativeSchedule (Plan lowerCut)
open NativeColdTerminal (Route)
open MarkTree (Site)
open OrderedCuts (rank)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

abbrev Tape (g : MarkTree.Tree ℝ) := Nat→List (Visit g)

def concat (a b : Tape g) : Tape g := fun s => a s ++ b (s+(a s).length)
def mapped (f : Visit g→Visit t) (a : Tape g) : Tape t := fun s => (a s).map f

private theorem assoc (a b c : Tape g) : concat (concat a b) c=concat a (concat b c) := by
  funext s;simp [concat,List.append_assoc,Nat.add_assoc]

private theorem map_concat (f : Visit g→Visit t) (a b : Tape g) :
    mapped f (concat a b)=concat (mapped f a) (mapped f b) := by
  funext s;simp [mapped,concat]

def prefixL {l r : MarkTree.Tree ℝ} (f : Frame w) : Visit l→Visit (.join l w r) :=
  Visit.left (l:=l) (r:=r) f.slice (index l).width (index r).width

def prefixR {l r : MarkTree.Tree ℝ} (f : Frame w) : Visit r→Visit (.join l w r) :=
  Visit.right (l:=l) (r:=r) f.slice (index l).width (index r).width

inductive Patch (f : Frame w) : MarkTree.Tree ℝ → Type where
  | payload {t} (plan : Plan Unit t f.slice.lower f.slice.rightCut) : Patch f t
  | left {l r} (p : Patch f l) : Patch f (.join l w r)
  | right {l r} (p : Patch f r) : Patch f (.join l w r)
  | fork {l r} (a : Patch f l) (b : Patch f r) : Patch f (.join l w r)

def Patch.tape {f : Frame w} : {g : MarkTree.Tree ℝ}→Patch f g→Tape g
  | _,.payload p => fun s => (NativeCutPatches.run p (index _) s ()).2
  | _,.left a => mapped (prefixL f) a.tape
  | _,.right b => mapped (prefixR f) b.tape
  | _,.fork a b => concat (mapped (prefixL f) a.tape) (mapped (prefixR f) b.tape)

def Patch.Holds {f : Frame w} : {g : MarkTree.Tree ℝ}→Patch f g→Site g→Prop
  | _,.payload _,_ => True
  | _,.left p,.left x => p.Holds x
  | _,.right p,.right x => p.Holds x
  | _,.fork a _,.left x => a.Holds x
  | _,.fork _ b,.right x => b.Holds x
  | _,.left _,.right _ | _,.right _,.left _ => False

theorem Patch.occupied {f : Frame w} (p : Patch f g) : ∃x,p.Holds x := by
  induction p with
  | @payload t _ => exact ⟨MarkTree.root t,trivial⟩
  | left p ih | fork p _ ih _ => obtain ⟨x,h⟩ := ih;exact ⟨.left x,h⟩
  | right p ih => obtain ⟨x,h⟩ := ih;exact ⟨.right x,h⟩

def Patch.plan {f : Frame w} (fit : (lowerCut f.slice.lower).Included f.slice.rightCut) :
    {g : MarkTree.Tree ℝ}→Patch f g→Plan Unit g f.slice.lower f.slice.rightCut
  | _,.payload p => p
  | _,.left a => .cell f.slice (a.plan fit) (.skip fit)
  | _,.right b => .cell f.slice (.skip fit) (b.plan fit)
  | _,.fork a b => .cell f.slice (a.plan fit) (b.plan fit)

theorem Patch.issued {f : Frame w} (p : Patch f g) (fit : (lowerCut f.slice.lower).Included f.slice.rightCut) (s : Nat) :
    (NativeCutPatches.run (p.plan fit) (index g) s ()).2=p.tape s := by
  induction p generalizing s with
  | payload => rfl
  | @left l r a ih =>
    exact (List.append_nil _).trans (congrArg (List.map (prefixL (r:=r) f)) (ih s))
  | @right l r b ih => exact congrArg (List.map (prefixR (l:=l) f)) (ih s)
  | @fork l r a b il ir =>
    let early := (NativeCutPatches.run (a.plan fit) (index l) s ()).2
    have count : s+early.length=s+((a.tape s).map (prefixL (r:=r) f)).length := by rw [List.length_map,←il s]
    exact congrArg₂ List.append (congrArg (List.map (prefixL (r:=r) f)) (il s))
      (congrArg (List.map (prefixR (l:=l) f)) ((ir _).trans (congrArg b.tape count)))

def Before {f : Frame w} (a b : Patch f g) := ∀x y,a.Holds x→b.Holds y→ rank x<rank y

private theorem cannot_cross {l r : MarkTree.Tree ℝ} {f : Frame w} {a b : Patch f (.join l w r)}
    (order : Before a b) (x : Site r) (y : Site l) (hx : a.Holds (.right x)) (hy : b.Holds (.left y)) : False := by
  have bad := order _ _ hx hy
  have limit := OrderedCuts.rank_lt y
  change rank.lpack l+rank x<rank y at bad
  omega

structure Joined {f : Frame w} (a b : Patch f g) (c : Patch f g) : Prop where
  support : ∀x,c.Holds x ↔ a.Holds x ∨ b.Holds x
  order : c.tape=concat a.tape b.tape

/-- Adjacent packets in the sparse sweep are strictly ordered at every
physical leaf of their subtrees. They therefore admit a single native
binary frame with the same concatenated output, including serials. -/
theorem merge {f : Frame w} (a b : Patch f g) (before : Before a b) : ∃c,Joined a b c := by
  induction a with
  | payload p =>
    obtain ⟨y,hy⟩ := b.occupied
    exact (Nat.lt_irrefl _ (before y y trivial hy)).elim
  | @left l r a ih =>
    cases b with
    | payload p =>
      obtain ⟨x,hx⟩ := a.occupied
      exact (Nat.lt_irrefl _ (before (.left x) (.left x) hx trivial)).elim
    | left b =>
      obtain ⟨c,joined⟩ := ih b (fun x y hx hy => before (.left x) (.left y) hx hy)
      refine ⟨.left c,fun x => ?_,(congrArg (mapped (prefixL f)) joined.order).trans (map_concat ..)⟩
      cases x with
      | left x => exact joined.support x
      | right => simp [Patch.Holds]
    | right b =>
      refine ⟨.fork a b,fun x => ?_,rfl⟩
      cases x <;> simp [Patch.Holds]
    | fork b d =>
      obtain ⟨c,joined⟩ := ih b (fun x y hx hy => before (.left x) (.left y) hx hy)
      refine ⟨.fork c d,fun x => ?_,?_⟩
      · cases x with
        | left x => exact joined.support x
        | right x => simp [Patch.Holds]
      · simp only [Patch.tape,joined.order]
        erw [map_concat,assoc]
  | @right l r a ih =>
    cases b with
    | payload p =>
      obtain ⟨x,hx⟩ := a.occupied
      exact (Nat.lt_irrefl _ (before (.right x) (.right x) hx trivial)).elim
    | left b | fork b _ =>
      obtain ⟨x,hx⟩ := a.occupied
      obtain ⟨y,hy⟩ := b.occupied
      exact (cannot_cross before x y hx hy).elim
    | right b =>
      obtain ⟨c,joined⟩ := ih b (fun x y hx hy => Nat.lt_of_add_lt_add_left (before (.right x) (.right y) hx hy))
      refine ⟨.right c,fun x => ?_,(congrArg (mapped (prefixR f)) joined.order).trans (map_concat ..)⟩
      cases x with
      | right x => exact joined.support x
      | left => simp [Patch.Holds]
  | @fork l r a d il ir =>
    cases b with
    | payload p =>
      obtain ⟨x,hx⟩ := a.occupied
      exact (Nat.lt_irrefl _ (before (.left x) (.left x) hx trivial)).elim
    | left b | fork b _ =>
      obtain ⟨x,hx⟩ := d.occupied
      obtain ⟨y,hy⟩ := b.occupied
      exact (cannot_cross before x y hx hy).elim
    | right b =>
      obtain ⟨c,joined⟩ := ir b (fun x y hx hy => Nat.lt_of_add_lt_add_left (before (.right x) (.right y) hx hy))
      refine ⟨.fork a c,fun x => ?_,?_⟩
      · cases x with
        | right x => exact joined.support x
        | left x => simp [Patch.Holds]
      · simp only [Patch.tape,joined.order]
        erw [map_concat,assoc]

/-- Install a selected child's program at its actual equal-width route. -/
def atRoute {f : Frame w} : (r : Route w g t) → Patch f t → Patch f g
  | .here _,p => p
  | .left r,p => atRoute r (.left p)
  | .right r,p => atRoute r (.right p)

theorem holds {f : Frame w} (r : Route w g t) (p : Patch f t) (x : Site g) :
    (atRoute r p).Holds x ↔ ∃y,NativeCappedShape.embed r y=x ∧ p.Holds y := by
  induction r with
  | here => simp [atRoute,NativeCappedShape.embed]
  | left r ih =>
    rw [atRoute,ih]
    constructor
    · rintro ⟨y,hit,inside⟩
      cases y with
      | left y => exact ⟨y,hit,inside⟩
      | right => exact inside.elim
    · rintro ⟨y,hit,inside⟩;exact ⟨.left y,hit,inside⟩
  | right r ih =>
    rw [atRoute,ih]
    constructor
    · rintro ⟨y,hit,inside⟩
      cases y with
      | right y => exact ⟨y,hit,inside⟩
      | left => exact inside.elim
    · rintro ⟨y,hit,inside⟩;exact ⟨.right y,hit,inside⟩

open NativeCappedPatchedPaths (Position down)
open NativeSoftBodyWarmTimeline (lift)
private theorem widths (r : Route w t u) (f : Frame w) (pos : Position full t) (layout : pos.widths=index t) :
    (down f r pos).widths=index u := by
  induction r with
  | here => exact layout
  | left r ih =>
    simp only [down]
    specialize ih pos layout
    generalize down f r pos=c at ih ⊢
    obtain ⟨idx,above⟩ := c
    change idx=_ at ih
    subst idx;rfl
  | right r ih =>
    simp only [down]
    specialize ih pos layout
    generalize down f r pos=c at ih ⊢
    obtain ⟨idx,above⟩ := c
    change idx=_ at ih
    subst idx;rfl

theorem routed (r : Route w t u) (f : Frame w) (pos : Position full t) (layout : pos.widths=index t) (p : Patch f u) :
    mapped (lift pos) (atRoute r p).tape=mapped (lift (down f r pos)) p.tape := by
  induction r with
  | here => rfl
  | left r ih =>
    rw [atRoute,ih pos layout]
    have exact_ := widths r f pos layout
    simp only [down]
    generalize down f r pos=c at exact_ ⊢
    obtain ⟨idx,above⟩ := c
    dsimp only at exact_
    subst idx
    funext s
    exact List.map_map ..
  | right r ih =>
    rw [atRoute,ih pos layout]
    have exact_ := widths r f pos layout
    simp only [down]
    generalize down f r pos=c at exact_ ⊢
    obtain ⟨idx,above⟩ := c
    dsimp only at exact_
    subst idx
    funext s
    exact List.map_map ..

def calls {f : Frame w} : List (Patch f g) → Tape g
  | [] => fun _ => []
  | p::ps => concat p.tape (calls ps)

private theorem merge_list {f : Frame w} (p : Patch f g) (ps : List (Patch f g))
    (sorted : (p::ps).Pairwise Before) : ∃q : Patch f g,
    (∀x,q.Holds x ↔ ∃row∈p::ps,row.Holds x) ∧ q.tape=calls (p::ps) := by
  induction ps generalizing p with
  | nil =>
    exact ⟨p,by simp,by funext s;simp [calls,concat]⟩
  | cons head rest ih =>
    obtain ⟨tail,roster,tape⟩ := ih head (List.pairwise_cons.mp sorted).2
    have first : Before p tail := by
      intro x y hx hy
      obtain ⟨r,mem,inside⟩ := (roster y).mp hy
      exact (List.pairwise_cons.mp sorted).1 r mem x y hx inside
    obtain ⟨whole,joined⟩ := merge p tail first
    refine ⟨whole,?_,?_⟩
    · intro x
      rw [joined.support,roster]
      simp only [List.mem_cons,exists_eq_or_imp]
    · exact joined.order.trans (congrArg (concat p.tape) tape)

theorem emitted {f : Frame w} (ps : List (Patch f g)) (sorted : ps.Pairwise Before)
    (fit : (lowerCut f.slice.lower).Included f.slice.rightCut) : ∃p : Plan Unit g f.slice.lower f.slice.rightCut,
    ∀serial,(NativeCutPatches.run p (index g) serial ()).2=calls ps serial := by
  cases ps with
  | nil => exact ⟨.skip fit,fun _ => rfl⟩
  | cons p ps =>
    obtain ⟨whole,_,eq⟩ := merge_list p ps sorted
    exact ⟨whole.plan fit,fun s => (whole.issued fit s).trans (congrFun eq s)⟩

open scoped NNReal
open NativeColdOffers (Handles)
open NativeColdProgram (Program Group)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

theorem physical_order (slots : Handles A h) (g : Group G pts h (Program G pts h k) t)
    (name : Site t→Option A) (layout : NativeCappedTemporalLayout.GroupData slots g name)
    (i j : Fin (g.count+1)) (ordered : i.val<j.val) (f : Frame g.width)
    (a : Patch f (g.target i)) (b : Patch f (g.target j)) : Before (atRoute (g.route i) a) (atRoute (g.route j) b) := by
  intro x y hx hy
  obtain ⟨u,rfl,_⟩ := (holds (g.route i) a x).mp hx
  obtain ⟨v,rfl,_⟩ := (holds (g.route j) b y).mp hy
  exact NativeCappedRouteOrder.physical slots g name layout i j ordered u v

end UndirectedSSSP.NativeSoftBodyFrameTimeline
