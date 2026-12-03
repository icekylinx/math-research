import SSSP.OrderedGrouping
import RealWeights
import Envelopes
import Mathlib.Tactic.Linarith

/-! Real-weighted physical hardening from the concrete finite grouping. The quantities
called nearest below are specified by an attaining physical walk and universal
minimality. The component marking and every budget assignment are defined here. -/
noncomputable section
namespace UndirectedSSSP.RealGroupingGuard
open scoped NNReal
open SSSP.OrderedGrouping
open UndirectedSSSP.Hardening (Walk Lipschitz)

structure Edge where
  left : Nat
  right : Nat
  weight : ℝ≥0

/-- The two possible physical incidences of an input record. -/
def Physical (es : List Edge) (x : Nat) (w : ℝ≥0) (y : Nat) :=
  ∃ e ∈ es, e.weight = w ∧ ((e.left=x ∧ e.right=y) ∨ (e.left=y ∧ e.right=x))

private theorem physical_reverse (h : Physical es x w y) : Physical es y w x := by
  obtain ⟨e,he,hw,hxy⟩ := h
  exact ⟨e,he,hw,hxy.symm⟩

structure Nearest (es : List Edge) (marks : Nat → Prop) (x : Nat) (r : ℝ≥0) : Prop where
  attain : ∃ h, marks h ∧ Walk (Physical es) x h r
  minimal : ∀ h z, marks h → Walk (Physical es) x h z → r ≤ z

private theorem walk_append {rel : Nat → ℝ≥0 → Nat → Prop}
    (a : Walk rel x y l) (b : Walk rel y z r) : Walk rel x z (l+r) := by
  induction b with
  | nil => simpa using a
  | snoc _ edge ih => simpa [add_assoc] using Walk.snoc ih edge

private theorem old_lipschitz (es : List Edge) (valid : ∀ e ∈ es, e.left<n ∧ e.right<n)
    (old : ∀ v < n, Nearest es Q v (u v)) : Lipschitz (Physical es) u := by
  intro x w y edge
  obtain ⟨e,he,hw,dirs⟩ := edge
  have pars := valid e he
  have limits : x<n ∧ y<n := by rcases dirs with ⟨a,b⟩ | ⟨a,b⟩ <;> omega
  have xy : Physical es x w y := ⟨e,he,hw,dirs⟩
  have xyWalk : Walk (Physical es) x y w := by simpa using Walk.snoc Walk.nil xy
  have yxWalk : Walk (Physical es) y x w := by simpa using Walk.snoc Walk.nil (physical_reverse xy)
  obtain ⟨hx,hQx,xpath⟩ := (old x limits.1).attain
  obtain ⟨hy,hQy,ypath⟩ := (old y limits.2).attain
  exact ⟨by simpa [add_comm] using (old x limits.1).minimal hy _ hQy (walk_append xyWalk ypath),
         by simpa [add_comm] using (old y limits.2).minimal hx _ hQx (walk_append yxWalk xpath)⟩

def Candidate (u : Nat → ℝ≥0) (G : ℝ) (x : Nat) (w : ℝ≥0) (y : Nat) :=
  0 < u x ∧ 0 < u y ∧ (w : ℝ) ≤ 4*G*max (u x : ℝ) (u y : ℝ)

def Near (es : List Edge) (u : Nat → ℝ≥0) (G A : ℝ) (x y : Nat) :=
  ∃ w, Physical es x w y ∧ Candidate u G x w y ∧
    (u x : ℝ) ≤ A*(u y : ℝ) ∧ (u y : ℝ) ≤ A*(u x : ℝ)

abbrev Connected (es : List Edge) (u : Nat → ℝ≥0) (G A : ℝ) :=
  Relation.ReflTransGen (Near es u G A)

/-- The old near-component of a vertex inside the original finite vertex set. -/
def nearComponent (n : Nat) (es : List Edge) (u : Nat → ℝ≥0) (G A : ℝ) (x : Nat) : List Nat := by
  classical
  exact (List.range n).filter (fun y => decide (Connected es u G A x y))

def large (n k : Nat) (es : List Edge) (u : Nat → ℝ≥0) (G A : ℝ) (x : Nat) : Prop :=
  k ≤ (nearComponent n es u G A x).length

/-- Direct physical proof with the paper's factor 1−2/A. -/
private theorem near_short {es : List Edge} {u : Nat → ℝ≥0} (lip : Lipschitz (Physical es) u)
    (g : 1 ≤ G) (a : 8 < A) (path : Walk (Physical es) s y total)
    (short : A*(total:ℝ) < (A-2)*(u s:ℝ)) : Connected es u G A s y := by
  induction path with
  | nil => exact .refl
  | @snoc x p w y earlier edge ih =>
    have Apos : 0 < A := by linarith
    have Anon : 0 ≤ A := le_of_lt Apos
    have wp : 0 ≤ (w:ℝ) := w.property
    have pp : 0 ≤ (p:ℝ) := p.property
    have su : 0 ≤ (u s:ℝ) := (u s).property
    change A*((p:ℝ)+(w:ℝ)) < (A-2)*(u s:ℝ) at short
    have prev : A*(p:ℝ) < (A-2)*(u s:ℝ) := by
      nlinarith only [short, mul_nonneg Anon wp]
    have px := Hardening.walk_prices (u:=u) lip earlier
    have py := Hardening.walk_prices (u:=u) lip (Walk.snoc earlier edge)
    have p1 : (u s:ℝ) ≤ (u x:ℝ)+(p:ℝ) := by exact_mod_cast px.1
    have p2 : (u x:ℝ) ≤ (u s:ℝ)+(p:ℝ) := by exact_mod_cast px.2
    have p3 : (u s:ℝ) ≤ (u y:ℝ)+((p:ℝ)+(w:ℝ)) := by exact_mod_cast py.1
    have p4 : (u y:ℝ) ≤ (u s:ℝ)+((p:ℝ)+(w:ℝ)) := by exact_mod_cast py.2
    have before : (p:ℝ)+(w:ℝ) < (u s:ℝ) :=
      lt_of_mul_lt_mul_left (lt_of_lt_of_le short (by nlinarith only [su])) Anon
    have xpos : 0 < (u x:ℝ) := by linarith
    have ypos : 0 < (u y:ℝ) := by linarith
    have farX : 2*(u s:ℝ) < A*(u x:ℝ) := by
      nlinarith only [prev, mul_le_mul_of_nonneg_left p1 Anon]
    have farY : 2*(u s:ℝ) < A*(u y:ℝ) := by
      nlinarith only [short, mul_le_mul_of_nonneg_left p3 Anon]
    have mx : (u x:ℝ) ≤ max (u x:ℝ) (u y:ℝ) := le_max_left _ _
    have mm : 0 ≤ max (u x:ℝ) (u y:ℝ) := le_trans (le_of_lt xpos) mx
    have wc : (w:ℝ) ≤ 4*G*max (u x:ℝ) (u y:ℝ) := by
      have hG : 1 ≤ 4*G := by linarith
      have big := mul_le_mul_of_nonneg_right hG mm
      linarith only [p1,before,mx,big]
    apply (ih prev).tail
    exact ⟨w,edge,⟨by exact_mod_cast xpos, by exact_mod_cast ypos,wc⟩,
      by linarith only [p2,before,wp,farY], by linarith only [p4,before,farX]⟩

end UndirectedSSSP.RealGroupingGuard

namespace UndirectedSSSP.RealGroupingGuard
open scoped NNReal
open SSSP.OrderedGrouping
open UndirectedSSSP.Hardening (Walk Lipschitz)

structure Input where
  n : Nat
  k : Nat
  d : Nat
  positiveHalf : 0 < d
  order : List Nat
  enumerates : order.Perm (List.range n)
  edges : List Edge
  valid : ∀ e ∈ edges, e.left<n ∧ e.right<n
  oldPrice : Nat → ℝ≥0
  G : ℝ
  A : ℝ
  M : ℝ
  H₀ : ℝ

namespace Input
variable {r : Nat → ℝ≥0} {id : Nat → Nat}

/-- The original identifiers break precisely the ties in the old real prices. -/
def StableOrder (I : Input) (id : Nat → Nat) :=
  ∀ x < I.n, ∀ y < I.n, x < y ↔ I.oldPrice x < I.oldPrice y ∨
    (I.oldPrice x = I.oldPrice y ∧ id x < id y)

private theorem key_mono (I : Input) (keys : I.StableOrder id) {x y : Nat}
    (hx : x<I.n) (hy : y<I.n) (xy : x≤y) : (I.oldPrice x:ℝ) ≤ (I.oldPrice y:ℝ) := by
  rcases lt_or_eq_of_le xy with less | eq
  · rcases (keys x hx y hy).mp less with h | h
    · exact_mod_cast le_of_lt h
    · simp [h.1]
  · simp [eq]

def live (I : Input) : List Nat := by
  classical
  exact I.order.filter (fun x => decide (0 < I.oldPrice x ∧
    ¬large I.n I.k I.edges I.oldPrice I.G I.A x))

private theorem live_data (I : Input) (h : x ∈ I.live) : x<I.n ∧ 0 < I.oldPrice x := by
  classical
  change x ∈ I.order.filter _ at h
  obtain ⟨ho,hm⟩ := List.mem_filter.mp h
  exact ⟨List.mem_range.mp (I.enumerates.mem_iff.mp ho), (of_decide_eq_true hm).1⟩

def pairs (I : Input) : List Incidence := by
  classical
  exact (I.edges.filter (fun e => decide (e.left∈I.live ∧ e.right∈I.live ∧
      Candidate I.oldPrice I.G e.left e.weight e.right))).map (fun e => (e.left,e.right))

def cover (I : Input) : Cover I.d I.n (adjacency I.pairs) I.live := by
  classical
  exact terminalCover I.positiveHalf _ (adjacency_symm _) _
    ((I.enumerates.nodup_iff.mpr List.nodup_range).filter _)
    (fun _ hx => (I.live_data hx).1)

structure Guard where
  low : Nat
  high : Nat
  pivot : Nat
  deriving DecidableEq, Repr

private def guardAt (I : Input) (x y : Nat) : Option Guard :=
  if x<y ∧ y∈I.live ∧ y∉I.cover.members x then
    (I.cover.closer x).map (fun p => ⟨x,y,p⟩) else none

def guards (I : Input) : List Guard :=
  I.live.flatMap (fun x => (adjacency I.pairs x).filterMap (I.guardAt x))

private theorem guardAt_iff (I : Input) : I.guardAt x y = some g ↔
    x=g.low ∧ y=g.high ∧ x<y ∧ y∈I.live ∧ y∉I.cover.members x ∧
      I.cover.closer x = some g.pivot := by
  unfold guardAt
  split <;> rename_i h
  · obtain ⟨xy,hy,d⟩ := h
    cases e : I.cover.closer x with
    | none => simp
    | some p => cases g; simp [xy,hy,d, Guard.mk.injEq, and_assoc]
  · constructor
    · simp
    · rintro ⟨_,_,xy,live,apart,_⟩; exact False.elim (h ⟨xy,live,apart⟩)

theorem guard_iff (I : Input) (g : Guard) : g ∈ I.guards ↔
    g.low∈I.live ∧ g.high∈I.live ∧ g.high∈adjacency I.pairs g.low ∧ g.low<g.high ∧
    g.high∉I.cover.members g.low ∧ I.cover.closer g.low = some g.pivot := by
  constructor
  · intro hg
    obtain ⟨x,hx,atX⟩ := List.mem_flatMap.mp hg
    obtain ⟨y,edge,ok⟩ := List.mem_filterMap.mp atX
    obtain ⟨a,b,xy,hy,diff,hp⟩ := I.guardAt_iff.mp ok
    subst x; subst y; exact ⟨hx,hy,edge,xy,diff,hp⟩
  · rintro ⟨hx,hy,edge,xy,diff,hp⟩
    exact List.mem_flatMap.mpr ⟨g.low,hx,List.mem_filterMap.mpr ⟨g.high,edge,
      I.guardAt_iff.mpr ⟨rfl,rfl,xy,hy,diff,hp⟩⟩⟩

theorem guard_of_crossing (I : Input) (hx : x∈I.live) (hy : y∈I.live)
    (edge : y∈adjacency I.pairs x) (xy : x<y) (diff : y∉I.cover.members x) :
    ∃ p, ⟨x,y,p⟩ ∈ I.guards := by
  obtain ⟨p,_,hp,_,_⟩ := I.cover.crossing (fun _ h => (I.live_data h).1) hx hy xy edge
    (fun e => diff ((I.cover.mem_members hy).mpr e.symm))
  exact ⟨p,(I.guard_iff _).mpr ⟨hx,hy,edge,xy,diff,hp⟩⟩

private theorem guard_prices (I : Input) (keys : I.StableOrder id) (g : Guard) (hg : g∈I.guards) :
    0 < I.oldPrice g.pivot ∧ (I.oldPrice g.pivot:ℝ) ≤ (I.oldPrice g.high:ℝ) ∧
    ∀ z ∈ I.cover.members g.low, (I.oldPrice z:ℝ) ≤ (I.oldPrice g.pivot:ℝ) := by
  obtain ⟨hx,hy,edge,xy,diff,chosen⟩ := (I.guard_iff g).mp hg
  obtain ⟨p,hp,hcl,py,all⟩ := I.cover.crossing (fun _ h => (I.live_data h).1) hx hy xy edge
    (fun e => diff ((I.cover.mem_members hy).mpr e.symm))
  have eq := Option.some.inj (hcl.symm.trans chosen)
  subst p
  have pb := I.live_data (I.cover.purchased_vertices _ hp)
  refine ⟨pb.2,I.key_mono keys pb.1 (I.live_data hy).1 py, ?_⟩
  intro z hz
  have zl := (I.cover.class_spec hx).2.2 z hz
  exact I.key_mono keys (I.live_data zl.1).1 pb.1 (all z hz)

def comparable (I : Input) (p x : Nat) : Prop :=
  (I.oldPrice p:ℝ) ≤ I.M*(I.oldPrice x:ℝ) ∧ (I.oldPrice x:ℝ) ≤ I.M*(I.oldPrice p:ℝ)

/-- Exact set of initial hardening seeds. -/
def seed (I : Input) (Q : Nat → Prop) (v : Nat) : Prop :=
  Q v ∨ large I.n I.k I.edges I.oldPrice I.G I.A v ∨ v ∈ I.cover.pivots ∨
    ∃ g ∈ I.guards, (v=g.low ∨ v=g.high) ∧ I.comparable g.pivot v

/-- A whole old near-component is hardened as soon as it contains a seed. -/
def hard (I : Input) (Q : Nat → Prop) (x : Nat) : Prop :=
  ∃ z, Connected I.edges I.oldPrice I.G I.A x z ∧ I.seed Q z

private theorem hard_from_seed (I : Input) (hz : I.seed Q z) : I.hard Q z := ⟨z,.refl,hz⟩
private theorem old_hard (I : Input) (hz : Q z) : I.hard Q z := I.hard_from_seed (.inl hz)

/-- The root-level constants are independent of the graph. -/
structure Constants (I : Input) : Prop where
  oneG : 1 ≤ I.G
  largeA : 8 < I.A
  largeM : 64 ≤ I.M
  positiveH : 0 < I.H₀
  slack : I.H₀ < ((I.A-2)/I.A)*I.M

def κ (I : Input) := (I.A-2)/I.A

/-- Exact old and new nearest-mark distances give actual hosts and the full radius bounds. -/
theorem radii (I : Input) (cn : Constants I)
    (old : ∀ v<I.n, Nearest I.edges Q v (I.oldPrice v))
    (newR : ∀ v<I.n, Nearest I.edges (I.hard Q) v (r v))
    (hx : x<I.n) (soft : ¬I.hard Q x) :
    I.κ*(I.oldPrice x:ℝ) ≤ (r x:ℝ) ∧ r x ≤ I.oldPrice x ∧
    ∃ h, I.hard Q h ∧ Walk (Physical I.edges) x h (r x) := by
  obtain ⟨h,hh,path⟩ := (newR x hx).attain
  obtain ⟨q,hq,oldPath⟩ := (old x hx).attain
  have upper := (newR x hx).minimal q _ (I.old_hard hq) oldPath
  refine ⟨?_,upper,h,hh,path⟩
  have Apos : 0<I.A := by linarith [cn.largeA]
  have lower : (I.A-2)*(I.oldPrice x:ℝ) ≤ I.A*(r x:ℝ) := by
    by_contra! short
    have reach := near_short (old_lipschitz I.edges I.valid old) cn.oneG cn.largeA path short
    obtain ⟨z,hz,se⟩ := hh
    exact soft ⟨z,reach.trans hz,se⟩
  unfold κ
  rw [div_mul_eq_mul_div, div_le_iff₀ Apos]
  linarith only [lower]

private theorem upper_radius (I : Input)
    (old : ∀ v<I.n, Nearest I.edges Q v (I.oldPrice v))
    (newR : ∀ v<I.n, Nearest I.edges (I.hard Q) v (r v)) (hx : x<I.n) : r x ≤ I.oldPrice x := by
  obtain ⟨q,hq,path⟩ := (old x hx).attain
  exact (newR x hx).minimal q _ (I.old_hard hq) path

end Input
end UndirectedSSSP.RealGroupingGuard

namespace UndirectedSSSP.RealGroupingGuard
open scoped NNReal
open SSSP.OrderedGrouping
open UndirectedSSSP.Hardening (Walk)
namespace Input
variable {r : Nat → ℝ≥0} {id : Nat → Nat}

private theorem eliminated_close (I : Input) (g : Guard) (hg : g∈I.guards)
    (endpt : x=g.low ∨ x=g.high) (soft : ¬I.hard Q x) : ¬I.comparable g.pivot x := by
  intro h
  exact soft (I.hard_from_seed (.inr (.inr (.inr ⟨g,hg,endpt,h⟩))))

/-- A surviving genuine crossing has a single purchased price above the small
radius, below the large radius, and above every old price in the lower bag. -/
theorem separation (I : Input) (cn : Constants I) (keys : I.StableOrder id)
    (old : ∀ v<I.n, Nearest I.edges Q v (I.oldPrice v))
    (newR : ∀ v<I.n, Nearest I.edges (I.hard Q) v (r v))
    (g : Guard) (hg : g∈I.guards) (sx : ¬I.hard Q g.low) (sy : ¬I.hard Q g.high) :
    I.M*(r g.low:ℝ) < (I.oldPrice g.pivot:ℝ) ∧
    I.κ*I.M*(I.oldPrice g.pivot:ℝ) < (r g.high:ℝ) ∧
    ∀ z ∈ I.cover.members g.low, I.κ*I.M*(r z:ℝ) < (r g.high:ℝ) := by
  obtain ⟨hx,hy,_,_,_,_⟩ := (I.guard_iff g).mp hg
  have xb := (I.live_data hx).1
  have yb := (I.live_data hy).1
  obtain ⟨pp,py,all⟩ := I.guard_prices keys g hg
  have xP := all g.low (I.cover.class_spec hx).1
  have nonP : 0 ≤ (I.oldPrice g.pivot:ℝ) := (I.oldPrice g.pivot).property
  have myn := (I.oldPrice g.high).property
  have oneM : 1 ≤ I.M := by linarith [cn.largeM]
  have Mnon : 0 ≤ I.M := by linarith only [oneM]
  have kpos : 0 < I.κ := div_pos (by linarith [cn.largeA]) (by linarith [cn.largeA])
  have pos : 0 ≤ I.κ*I.M := mul_nonneg (le_of_lt kpos) Mnon
  have pMp : (I.oldPrice g.pivot:ℝ) ≤ I.M*(I.oldPrice g.pivot:ℝ) := by
    simpa using mul_le_mul_of_nonneg_right oneM nonP
  have yMy : (I.oldPrice g.high:ℝ) ≤ I.M*(I.oldPrice g.high:ℝ) := by
    simpa using mul_le_mul_of_nonneg_right oneM myn
  have lo : I.M*(I.oldPrice g.low:ℝ) < (I.oldPrice g.pivot:ℝ) := by
    apply lt_of_not_ge
    intro bad
    exact I.eliminated_close g hg (.inl rfl) sx ⟨bad,le_trans xP pMp⟩
  have hi : I.M*(I.oldPrice g.pivot:ℝ) < (I.oldPrice g.high:ℝ) := by
    apply lt_of_not_ge
    intro bad
    exact I.eliminated_close g hg (.inr rfl) sy ⟨le_trans py yMy,bad⟩
  have small : (r g.low:ℝ) ≤ (I.oldPrice g.low:ℝ) := by exact_mod_cast I.upper_radius old newR xb
  have upper := (I.radii cn old newR yb sy).1
  have wide : I.κ*I.M*(I.oldPrice g.pivot:ℝ) < (r g.high:ℝ) := by
    simpa [mul_assoc] using lt_of_lt_of_le (mul_lt_mul_of_pos_left hi kpos) upper
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left small Mnon) lo,wide,?_⟩
  intro z hz
  have liveZ := (I.cover.class_spec hx).2.2 z hz
  have up : (r z:ℝ) ≤ (I.oldPrice z:ℝ) := by exact_mod_cast I.upper_radius old newR (I.live_data liveZ.1).1
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans up (all z hz)) pos) wide

private def minWith (initial : ℝ≥0) : List ℝ≥0 → ℝ≥0
  | [] => initial
  | y::ys => min y (minWith initial ys)

private theorem minWith_le_initial (x : ℝ≥0) (xs : List ℝ≥0) : minWith x xs ≤ x := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih => exact le_trans (min_le_right _ _) ih

private theorem minWith_le_mem (x : ℝ≥0) (h : y∈ys) : minWith x ys ≤ y := by
  induction ys with
  | nil => simp at h
  | cons z zs ih =>
    rcases List.mem_cons.mp h with yz | tail
    · subst y; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih tail)

private theorem minWith_positive (x : ℝ≥0) (hx : 0<x) (all : ∀z∈xs, 0<z) : 0 < minWith x xs := by
  induction xs with
  | nil => exact hx
  | cons z zs ih => exact lt_min (all _ (by simp)) (ih (fun v h => all v (by simp [h])))

def weights (I : Input) := (I.edges.filter (fun e => decide (e.left ≠ e.right))).map Edge.weight

def wmin (I : Input) : ℝ≥0 := match I.weights with
  | [] => 0
  | w::ws => minWith w ws

theorem wmin_fold (I : Input) :
    I.wmin = match I.weights with | [] => 0 | w::ws => ws.foldl min w := by
  have swap (xs : List ℝ≥0) (x y : ℝ≥0) :
      minWith (min x y) xs = min y (minWith x xs) := by
    induction xs with
    | nil => simp [minWith,min_comm]
    | cons z zs ih => simp [minWith,ih,min_left_comm]
  have fold (xs : List ℝ≥0) (x : ℝ≥0) : xs.foldl min x = minWith x xs := by
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => simp [List.foldl_cons,ih,swap,minWith]
  unfold wmin
  cases I.weights with
  | nil => rfl
  | cons x xs => exact (fold xs x).symm

private theorem wmin_le (I : Input) (hw : w ∈ I.weights) : I.wmin ≤ w := by
  unfold wmin
  cases h : I.weights with
  | nil => simp [h] at hw
  | cons z zs =>
    rw [h] at hw
    rcases List.mem_cons.mp hw with yz | rest
    · subst w; exact minWith_le_initial _ _
    · exact minWith_le_mem _ rest

private theorem nonloop_weight (I : Input) (edge : Physical I.edges x w y) (xy : x≠y) : w ∈ I.weights := by
  obtain ⟨e,he,ew,pair⟩ := edge
  apply List.mem_map.mpr
  refine ⟨e,List.mem_filter.mpr ⟨he,?_⟩,ew⟩
  apply decide_eq_true
  rcases pair with ⟨a,b⟩ | ⟨a,b⟩ <;> omega

private theorem walk_lower (I : Input) (p : Walk (Physical I.edges) x y t) (xy : x≠y) :
    I.wmin ≤ t ∧ ∃ w, w ∈ I.weights := by
  induction p with
  | nil => exact False.elim (xy rfl)
  | @snoc a len w b _ edge ih =>
    by_cases same : a=b
    · subst b
      have h := ih xy
      exact ⟨le_trans h.1 (le_add_of_nonneg_right w.property),h.2⟩
    · have hw := I.nonloop_weight edge same
      exact ⟨le_trans (I.wmin_le hw) (le_add_of_nonneg_left len.property),w,hw⟩

private theorem soft_floor_weight (I : Input)
    (newR : ∀ v<I.n, Nearest I.edges (I.hard Q) v (r v))
    (xv : x<I.n) (soft : ¬I.hard Q x) : I.wmin ≤ r x ∧ ∃ w, w ∈ I.weights := by
  obtain ⟨y,hy,path⟩ := (newR x xv).attain
  exact I.walk_lower path (fun e => soft (e ▸ hy))

/-- The common floor is zero only when there are no nonloop edges or a zero
nonloop has been retained; in the positive quotient every soft floor is positive. -/
def floorPrice (I : Input) : ℝ := (I.wmin:ℝ)/(2*I.H₀)

theorem floor_positive (I : Input) (cn : Constants I)
    (newR : ∀ v<I.n, Nearest I.edges (I.hard Q) v (r v))
    (positive : ∀ e∈I.edges, e.left ≠ e.right → 0 < e.weight)
    (xv : x<I.n) (soft : ¬I.hard Q x) : 0<I.floorPrice := by
  obtain ⟨_,w,hw⟩ := I.soft_floor_weight newR xv soft
  have all : ∀z∈I.weights,0<z := by
    intro z hz
    obtain ⟨e,ei,ew⟩ := List.mem_map.mp hz
    obtain ⟨he,diff⟩ := List.mem_filter.mp ei
    exact ew ▸ positive e he (of_decide_eq_true diff)
  have pos : 0<I.wmin := by
    unfold wmin
    cases h : I.weights with
    | nil => simp [h] at hw
    | cons a as =>
      exact minWith_positive a (all a (by simp [h])) (fun z hz => all z (by simp [h,hz]))
  exact div_pos (by exact_mod_cast pos) (by linarith [cn.positiveH])

private theorem floor_upper (I : Input) (cn : Constants I)
    (newR : ∀ v<I.n, Nearest I.edges (I.hard Q) v (r v))
    (xv : x<I.n) (soft : ¬I.hard Q x) : I.floorPrice ≤ (r x:ℝ)/I.H₀ := by
  unfold floorPrice
  have low : (I.wmin:ℝ) ≤ (r x:ℝ) := by exact_mod_cast (I.soft_floor_weight newR xv soft).1
  rw [div_le_div_iff₀ (by linarith [cn.positiveH]) cn.positiveH]
  have u := mul_le_mul_of_nonneg_right low (le_of_lt cn.positiveH)
  have v := mul_nonneg (r x).property (le_of_lt cn.positiveH)
  calc
    _ ≤ (r x:ℝ)*I.H₀ := u
    _ ≤ (r x:ℝ)*I.H₀+(r x:ℝ)*I.H₀ := le_add_of_nonneg_right v
    _ = _ := by ring

/-- Actual price assignments received from surviving oriented crossing edges. -/
def grants (I : Input) (Q : Nat → Prop) (y : Nat) : List ℝ := by
  classical
  exact (I.guards.filter (fun g => decide (g.high=y ∧ ¬I.hard Q g.low ∧ ¬I.hard Q g.high))).map
    (fun g => (I.oldPrice g.pivot:ℝ))

private def maxWith (floor : ℝ) : List ℝ → ℝ
  | [] => floor
  | x::xs => max x (maxWith floor xs)

def budget (I : Input) (Q : Nat → Prop) (y : Nat) := maxWith I.floorPrice (I.grants Q y)

private theorem maxWith_le (f : floor≤b) (all : ∀z∈xs,z≤b) : maxWith floor xs ≤ b := by
  induction xs with
  | nil => exact f
  | cons z zs ih => exact max_le (all _ (by simp)) (ih (fun v hv => all v (by simp [hv])))

private theorem mem_le_maxWith (f : ℝ) (hz : z∈xs) : z ≤ maxWith f xs := by
  induction xs with
  | nil => simp at hz
  | cons y ys ih =>
    rcases List.mem_cons.mp hz with e | tail
    · subst z; exact le_max_left _ _
    · exact le_trans (ih tail) (le_max_right _ _)

private theorem floor_le_maxWith (f : ℝ) (xs : List ℝ) : f ≤ maxWith f xs := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih => exact le_trans ih (le_max_right _ _)

/-- A common upper bound for a budget is exactly a bound for its floor and every grant. -/
theorem budget_le_iff (I : Input) (Q : Nat → Prop) (y : Nat) (value : ℝ) :
    I.budget Q y ≤ value ↔ I.floorPrice ≤ value ∧ ∀ grant ∈ I.grants Q y, grant ≤ value := by
  constructor
  · intro h
    exact ⟨(floor_le_maxWith _ _).trans h, fun _ member => (mem_le_maxWith _ member).trans h⟩
  · rintro ⟨floor,all⟩
    exact maxWith_le floor all

theorem budget_bounds (I : Input) (cn : Constants I) (keys : I.StableOrder id)
    (old : ∀ v<I.n, Nearest I.edges Q v (I.oldPrice v))
    (newR : ∀ v<I.n, Nearest I.edges (I.hard Q) v (r v))
    (yv : y<I.n) (sy : ¬I.hard Q y) :
    I.floorPrice ≤ I.budget Q y ∧ I.budget Q y ≤ (r y:ℝ)/I.H₀ := by
  classical
  refine ⟨floor_le_maxWith _ _,maxWith_le (I.floor_upper cn newR yv sy) ?_⟩
  intro z hz
  obtain ⟨g,member,eq⟩ := List.mem_map.mp hz
  obtain ⟨hg,select⟩ := List.mem_filter.mp member
  obtain ⟨hy,sx,sh⟩ := of_decide_eq_true select
  have pay := (I.separation cn keys old newR g hg sx sh).2.1
  have realPos : 0 < (I.oldPrice g.pivot:ℝ) := by exact_mod_cast (I.guard_prices keys g hg).1
  have slack := mul_lt_mul_of_pos_right cn.slack realPos
  rw [←eq,←hy, le_div_iff₀ cn.positiveH]
  change I.H₀ * (I.oldPrice g.pivot:ℝ) < I.κ*I.M*(I.oldPrice g.pivot:ℝ) at slack
  linarith only [slack,pay]

end Input
end UndirectedSSSP.RealGroupingGuard

namespace UndirectedSSSP.RealGroupingGuard
open scoped NNReal
open SSSP.OrderedGrouping
namespace Input
variable {r : Nat → ℝ≥0} {id : Nat → Nat}

private theorem soft_live (I : Input) (hx : x<I.n) (xp : 0<I.oldPrice x)
    (sx : ¬I.hard Q x) : x∈I.live := by
  classical
  change x ∈ I.order.filter _
  apply List.mem_filter.mpr
  exact ⟨I.enumerates.mem_iff.mpr (List.mem_range.mpr hx), decide_eq_true
    ⟨xp, fun h => sx (I.hard_from_seed (.inr (.inl h)))⟩⟩

private theorem candidate_row (I : Input) (edge : Physical I.edges x w y)
    (cand : Candidate I.oldPrice I.G x w y) (hx : x∈I.live) (hy : y∈I.live) :
    y∈adjacency I.pairs x := by
  classical
  obtain ⟨e,he,ew,dirs⟩ := edge
  apply (adjacency_mem I.pairs x y).mpr
  rcases dirs with ⟨a,b⟩ | ⟨a,b⟩
  · apply Or.inl
    apply List.mem_map.mpr
    refine ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true ?_⟩,by simp [a,b]⟩
    simpa [a,b,ew] using And.intro hx (And.intro hy cand)
  · apply Or.inr
    apply List.mem_map.mpr
    refine ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true ?_⟩,by simp [a,b]⟩
    have rev : Candidate I.oldPrice I.G y w x := ⟨cand.2.1,cand.1,by simpa [max_comm] using cand.2.2⟩
    simpa [a,b,ew] using And.intro hy (And.intro hx rev)

/-- The surviving connected component of one median bag. -/
def bodyEdge (I : Input) (Q : Nat → Prop) (x y : Nat) :=
  x∈I.live ∧ y∈I.live ∧ ¬I.hard Q x ∧ ¬I.hard Q y ∧
    y∈adjacency I.pairs x ∧ I.cover.tag x = I.cover.tag y

def body (I : Input) (Q : Nat → Prop) (x : Nat) : List Nat := by
  classical
  exact (I.cover.members x).filter (fun y => decide (¬I.hard Q y ∧ Relation.ReflTransGen (I.bodyEdge Q) x y))

private theorem body_spec (I : Input) (hz : z∈I.body Q x) :
    z∈I.cover.members x ∧ ¬I.hard Q z := by
  classical
  obtain ⟨mem,test⟩ := List.mem_filter.mp hz
  exact ⟨mem,(of_decide_eq_true test).1⟩

theorem body_size (I : Input) (hx : x∈I.live) : (I.body Q x).length < 2*I.d :=
  lt_of_le_of_lt (List.length_filter_le _ _) (I.cover.members_size hx)

private theorem own_body (I : Input) (hx : x∈I.live) (soft : ¬I.hard Q x) : x∈I.body Q x := by
  classical
  exact List.mem_filter.mpr ⟨(I.cover.class_spec hx).1,decide_eq_true ⟨soft,.refl⟩⟩

private theorem pay (I : Input) (g : Guard) (hg : g∈I.guards) (sx : ¬I.hard Q g.low)
    (sy : ¬I.hard Q g.high) : (I.oldPrice g.pivot:ℝ) ≤ I.budget Q g.high := by
  classical
  apply mem_le_maxWith
  exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨hg,decide_eq_true ⟨rfl,sx,sy⟩⟩,rfl⟩

/-- The complete local-to-physical implication on an original input edge,
including explicit component refinement, price assignment, and the real budget maximum. -/
theorem guarded_physical_edge (I : Input) (cn : Constants I) (keys : I.StableOrder id)
    (old : ∀ v<I.n, Nearest I.edges Q v (I.oldPrice v))
    (newR : ∀ v<I.n, Nearest I.edges (I.hard Q) v (r v))
    (edge : Physical I.edges x w y) (cand : Candidate I.oldPrice I.G x w y)
    (sx : ¬I.hard Q x) (sy : ¬I.hard Q y) (xy : x<y) (crossing : y∉I.body Q x) :
    ∃ p ∈ I.cover.pivots, I.cover.closer x = some p ∧
      (I.oldPrice p:ℝ) ≤ (I.oldPrice y:ℝ) ∧
      (∀ z∈I.body Q x, (I.oldPrice z:ℝ) ≤ (I.oldPrice p:ℝ)) ∧
      I.M*(r x:ℝ) < (I.oldPrice p:ℝ) ∧ I.κ*I.M*(I.oldPrice p:ℝ) < (r y:ℝ) ∧
      (∀ z∈I.body Q x, I.κ*I.M*(r z:ℝ) < (r y:ℝ)) ∧
      64*(r x:ℝ) ≤ I.budget Q y ∧ I.budget Q y ≤ (r y:ℝ)/I.H₀ := by
  classical
  have endpts : x<I.n ∧ y<I.n := by
    obtain ⟨e,he,_,dirs⟩ := edge
    have a := I.valid e he
    rcases dirs with ⟨m,n⟩ | ⟨m,n⟩ <;> omega
  have hx := I.soft_live endpts.1 cand.1 sx
  have hy := I.soft_live endpts.2 cand.2.1 sy
  have row := I.candidate_row edge cand hx hy
  have apart : y∉I.cover.members x := by
    intro same
    have step : I.bodyEdge Q x y := ⟨hx,hy,sx,sy,row,((I.cover.mem_members hy).mp same).symm⟩
    exact crossing (List.mem_filter.mpr ⟨same,decide_eq_true ⟨sy,.single step⟩⟩)
  obtain ⟨p,hg⟩ := I.guard_of_crossing hx hy row xy apart
  let g : Guard := ⟨x,y,p⟩
  have spec := (I.guard_iff g).mp hg
  obtain ⟨a,ha,c,_,_⟩ := I.cover.crossing (fun _ h => (I.live_data h).1) hx hy xy row
    (fun e => apart ((I.cover.mem_members hy).mpr e.symm))
  have chosen : I.cover.closer x = some p := spec.2.2.2.2.2
  have pa : a=p := Option.some.inj (c.symm.trans chosen)
  have prices := I.guard_prices keys g hg
  have sep := I.separation cn keys old newR g hg sx sy
  refine ⟨p,pa ▸ ha,chosen,prices.2.1,fun z hz => prices.2.2 z (I.body_spec hz).1,
     sep.1,sep.2.1,fun z hz => sep.2.2 z (I.body_spec hz).1,?_, (I.budget_bounds cn keys old newR endpts.2 sy).2⟩
  have a64 := mul_le_mul_of_nonneg_right cn.largeM (r x).property
  exact le_trans a64 (le_trans (le_of_lt sep.1) (I.pay g hg sx sy))

/-- The actual surviving body entries consumed by the physical upper envelope. -/
def envelopeSites (I : Input) (Q : Nat → Prop) (r : Nat → ℝ≥0) (x : Nat) : List (ℝ×ℝ) :=
  (I.body Q x).map (fun z => ((r z:ℝ),I.budget Q z))

theorem physical_envelope (I : Input) (cn : Constants I) (unitH : 1≤I.H₀) (keys : I.StableOrder id)
    (old : ∀ v<I.n, Nearest I.edges Q v (I.oldPrice v))
    (newR : ∀ v<I.n, Nearest I.edges (I.hard Q) v (r v))
    (hx : x∈I.live) (sx : ¬I.hard Q x) :
    I.budget Q x ≤ Envelopes.envelope (r x:ℝ) (I.envelopeSites Q r x) ∧
      Envelopes.envelope (r x:ℝ) (I.envelopeSites Q r x) ≤ (r x:ℝ)/I.H₀ := by
  constructor
  · apply Envelopes.own_budget (x:=((r x:ℝ),I.budget Q x))
    exact List.mem_map.mpr ⟨x,I.own_body hx sx,rfl⟩
  · have cap : (1:ℝ)/I.H₀ ≤ 1 := by rw [div_le_iff₀ cn.positiveH]; simpa using unitH
    have hi := Envelopes.linear_bound (I.envelopeSites Q r x) (r x).property
      (div_nonneg (by norm_num : (0:ℝ)≤1) (le_of_lt cn.positiveH)) cap (by
        intro e he
        obtain ⟨z,hz,eq⟩ := List.mem_map.mp he
        have zb := I.body_spec hz
        have liveZ := ((I.cover.class_spec hx).2.2 z zb.1).1
        have b := (I.budget_bounds cn keys old newR (I.live_data liveZ).1 zb.2).2
        rw [←eq]; simpa [div_eq_inv_mul] using b)
    simpa [div_eq_inv_mul] using hi

end Input
end UndirectedSSSP.RealGroupingGuard
