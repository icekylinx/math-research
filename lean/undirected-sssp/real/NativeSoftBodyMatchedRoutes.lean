import NativeSoftBodyMatchedFrames
import NativeCappedRouteOrder

/-! Distinct children served by the same physical capped frame are ordered
by their whole subtrees. Reverse-built native routes are read from the root
in this proof; traversal still uses its existing compiled route. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMatchedRoutes
open MarkTree (Tree Site)
open OrderedCuts (rank)
open NativeCappedPatchedPaths (Position down)
open NativeSoftBodyMatchedFrames (Window Preserves)
open NativeSoftBodyMatchedChronology (Advances)
open NativeColdTerminal (Route)
open NativeClockMachine (Frame)
open NativeSchedule (lowerCut)
open NativeCutPatches (Path)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

inductive Trail (w : ℝ) : Tree ℝ→Tree ℝ→Type where
  | here (t : Tree ℝ) : Trail w t t
  | left {l r t : Tree ℝ} (tail : Trail w l t) : Trail w (.join l w r) t
  | right {l r t : Tree ℝ} (tail : Trail w r t) : Trail w (.join l w r) t

def Trail.embed : {t u : Tree ℝ} → Trail w t u → Site u → Site t
  | _,_,.here _,x => x
  | _,_,.left p,x => .left (p.embed x)
  | _,_,.right p,x => .right (p.embed x)

def Trail.apply (f : Frame w) : {t u : Tree ℝ} → Trail w t u → Position g t → Position g u
  | _,_,.here _,pos => pos
  | _,_,.left p,pos => p.apply f (pos.left f)
  | _,_,.right p,pos => p.apply f (pos.right f)

def Trail.snocL : {t l r : Tree ℝ} → Trail w t (.join l w r) → Trail w t l
  | _,_,_,.here _ => .left (.here _)
  | _,_,_,.left p => .left p.snocL
  | _,_,_,.right p => .right p.snocL

def Trail.snocR : {t l r : Tree ℝ} → Trail w t (.join l w r) → Trail w t r
  | _,_,_,.here _ => .right (.here _)
  | _,_,_,.left p => .left p.snocR
  | _,_,_,.right p => .right p.snocR

private theorem snoc (p : Trail w t u) :
    ∀{l r : Tree ℝ} (eq : u=.join l w r) (pos : Position g t) (f : Frame w),
    let q : Trail w t (.join l w r) := eq ▸ p
    q.snocL.apply f pos=(q.apply f pos).left f ∧ q.snocR.apply f pos=(q.apply f pos).right f ∧
    (∀x,q.snocL.embed x=q.embed (.left x)) ∧ ∀y,q.snocR.embed y=q.embed (.right y) := by
  induction p with
  | here =>
    intro l r eq pos f
    subst_vars
    exact ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  | left p ih =>
    intro l r eq pos f
    subst_vars
    obtain ⟨a,b,c,d⟩ := ih rfl (pos.left f) f
    exact ⟨a,b,fun x => congrArg Site.left (c x),fun y => congrArg Site.left (d y)⟩
  | right p ih =>
    intro l r eq pos f
    subst_vars
    obtain ⟨a,b,c,d⟩ := ih rfl (pos.right f) f
    exact ⟨a,b,fun x => congrArg Site.right (c x),fun y => congrArg Site.right (d y)⟩

def trail : Route w t u → Trail w t u
  | .here t => .here t
  | .left p => (trail p).snocL
  | .right p => (trail p).snocR

theorem native (r : Route w t u) (pos : Position g t) (f : Frame w) :
    (trail r).apply f pos=down f r pos ∧ ∀x,(trail r).embed x=NativeCappedShape.embed r x := by
  induction r with
  | here => exact ⟨rfl,fun _ => rfl⟩
  | left r ih =>
    obtain ⟨left,_,sites,_⟩ := snoc (trail r) rfl pos f
    exact ⟨left.trans (congrArg (fun p => p.left f) ih.1),fun x => (sites x).trans (ih.2 (.left x))⟩
  | right r ih =>
    obtain ⟨_,right,_,sites⟩ := snoc (trail r) rfl pos f
    exact ⟨right.trans (congrArg (fun p => p.right f) ih.1),fun x => (sites x).trans (ih.2 (.right x))⟩

variable (f : Frame w) (span : (lowerCut f.slice.lower).Included f.slice.rightCut)

private theorem up (p : Trail w t u) (pos : Position g t) (x : Path g)
    (old : Window (p.apply f pos) f.slice.lower f.slice.rightCut x) :
    Window pos f.slice.lower f.slice.rightCut x := by
  induction p with
  | here => exact old
  | left p ih =>
    exact NativeSoftBodyMatchedFrames.fromLeft pos f x (ih (pos.left f) old)
  | right p ih =>
    exact NativeSoftBodyMatchedFrames.fromRight pos f x span (ih (pos.right f) old)

private theorem siblings (pos : Position g (.join l w r)) (old : Preserves pos) (x y : Path g)
    (a : Window (pos.left f) f.slice.lower f.slice.rightCut x) (b : Window (pos.right f) f.slice.lower f.slice.rightCut y) :
    Advances x y := by
  obtain ⟨idx,frame⟩ := pos
  cases idx with
  | node lw rw li ri =>
    obtain ⟨p,rfl,cap,_⟩ := a
    obtain ⟨q,rfl,_,_⟩ := b
    exact old _ _ (NativeSoftBodyMatchedChronology.across f.slice lw rw p q cap)

private theorem ordered (p : Trail w t u) :
    ∀{v : Tree ℝ} (q : Trail w t v) (pos : Position g t), Preserves pos →
      (∀x y,rank (p.embed x)<rank (q.embed y)) →
      ∀a b : Path g,Window (p.apply f pos) f.slice.lower f.slice.rightCut a →
        Window (q.apply f pos) f.slice.lower f.slice.rightCut b → Advances a b := by
  induction p with
  | here =>
    intro v q pos mono sep a b old now
    let y := MarkTree.root v
    exact (Nat.lt_irrefl _ (sep (q.embed y) y)).elim
  | left p ih =>
    intro v q pos mono sep a b old now
    cases q with
    | here =>
      let x := MarkTree.root _
      exact (Nat.lt_irrefl _ (sep x (.left (p.embed x)))).elim
    | left q =>
      exact ih q (pos.left f) (NativeSoftBodyMatchedFrames.left pos f mono) (fun x y => sep x y) a b old now
    | right q =>
      exact siblings f pos mono a b (up f span p (pos.left f) a old) (up f span q (pos.right f) b now)
  | right p ih =>
    intro v q pos mono sep a b old now
    cases q with
    | here =>
      let x := MarkTree.root _
      exact (Nat.lt_irrefl _ (sep x (.right (p.embed x)))).elim
    | left q =>
      have bad := sep (MarkTree.root _) (MarkTree.root _)
      have cap := OrderedCuts.rank_lt (q.embed (MarkTree.root _))
      simp only [Trail.embed,rank] at bad
      omega
    | right q =>
      apply ih q (pos.right f) (NativeSoftBodyMatchedFrames.right pos f mono) _ a b old now
      intro x y
      have h := sep x y
      simp only [Trail.embed,rank] at h
      omega

theorem spatial (p : Route w t u) (q : Route w t v) (pos : Position g t) (mono : Preserves pos)
    (sep : ∀x y,rank (NativeCappedShape.embed p x)<rank (NativeCappedShape.embed q y))
    (a b : Path g) (old : Window (down f p pos) f.slice.lower f.slice.rightCut a)
    (now : Window (down f q pos) f.slice.lower f.slice.rightCut b) : Advances a b := by
  obtain ⟨pp,pa⟩ := native p pos f
  obtain ⟨qq,qa⟩ := native q pos f
  apply ordered f span (trail p) (trail q) pos mono _ a b (pp.symm ▸ old) (qq.symm ▸ now)
  intro x y
  rw [pa,qa]
  exact sep x y

end UndirectedSSSP.NativeSoftBodyMatchedRoutes
