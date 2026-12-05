import NativeCappedRouteOrder
import NativeCappedScalarOrder
import NativeCappedPositions

/-! Compose the actual newest-first sample suffixes of capped services.
Across frames the disjoint tagged time windows supply inclusion; within
one frame the ranked physical subtrees supply it at every ticket site. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedCutSpans
open NativeCappedForest (ClockTree)
open NativeCappedPositions (lift)
open NativeClockPhysical (Path)
open NativeClockMachine (Frame)
open NativeColdTerminal (Route descend)
open NativePhysicalCalendar (Sample)
open NativeSchedule (Reading Positioned lowerCut)
open NativeCuts (Cut)
open OrderedCuts (rank)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T : Type} {full : ClockTree}

def Before (x y : Sample A T full) := ∀u,(x.reading.cut u).Included (y.reading.cut u)

/-- In an earlier/later pair the later cutoff has passed the earlier key
at its own site, and the earlier cutoff excludes the later key at its
site. Open endpoints and equal keys retain these two directions. -/
structure Separated (x y : Sample A T full) : Prop where
  cuts : Before x y
  past : (y.reading.cut x.reading.address).Admits x.reading.event.key
  future : ¬(x.reading.cut y.reading.address).Admits y.reading.event.key

structure Span (P : Sample A T full→Prop) (s t : List (Sample A T full)) : Prop where
  pieces : ∃ds,t=ds++s ∧ (∀x∈ds,P x) ∧ ds.Pairwise (fun x y => Separated y x)

theorem idle (P : Sample A T full→Prop) (s : List (Sample A T full)) : Span P s s := ⟨[],rfl,by simp,by simp⟩
theorem one {P : Sample A T full→Prop} (s : List (Sample A T full)) {x} (only : P x) : Span P s (x::s) :=
  ⟨[x],rfl,by simpa using only,by simp⟩
theorem map {P Q : Sample A T full→Prop} {s t} (piece : Span P s t) (f : ∀x,P x→Q x) : Span Q s t := by
  obtain ⟨ds,eq,each,ord⟩ := piece.pieces
  exact ⟨ds,eq,fun x h => f x (each x h),ord⟩

theorem join {P Q R : Sample A T full→Prop} {a b c} (early : Span P a b) (late : Span Q b c)
    (left : ∀x,P x→R x) (right : ∀x,Q x→R x) (ord : ∀x y,P x→Q y→Separated x y) : Span R a c := by
  obtain ⟨xs,rfl,one,ox⟩ := early.pieces
  obtain ⟨ys,rfl,two,oy⟩ := late.pieces
  refine ⟨ys++xs,(List.append_assoc ..).symm,?_,List.pairwise_append.mpr ⟨oy,ox,fun y hy x hx => ord x y (one x hx) (two y hy)⟩⟩
  intro x h
  exact (List.mem_append.mp h).elim (fun hy => right x (two x hy)) (fun hx => left x (one x hx))

theorem order (P : Sample A T full→Prop) (xs : List (Sample A T full)) (all : Span P [] xs)
    (serial : xs.Pairwise (fun x y => y.reading.event.serial<x.reading.event.serial)) : NativeCappedScalarOrder.Order xs := by
  obtain ⟨ds,eq,each,within⟩ := all.pieces
  simp only [List.append_nil] at eq
  subst xs
  clear all each
  intro x seen y observed prior
  induction ds with
  | nil => contradiction
  | cons a tail ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp within
    obtain ⟨times,clock⟩ := List.pairwise_cons.mp serial
    rcases List.mem_cons.mp observed with rfl|later
    · rcases List.mem_cons.mp seen with rfl|older
      · exact fun _ => Cut.inc_refl _
      · exact (head x older).cuts
    · rcases List.mem_cons.mp seen with rfl|older
      · exact (Nat.not_lt_of_ge prior (times y later)).elim
      · exact ih rest clock older later

def Monotone (path : Path full t) := ∀a b : Site t→Cut ℝ,(∀u,(a u).Included (b u)) → ∀v,(path.lift a v).Included (path.lift b v)

theorem down (f : Frame w) (r : Route w t u) (path : Path full t) (old : Monotone path) : Monotone (descend f r path) := by
  intro a b fits
  rw [NativeCappedRouteCuts.lifted,NativeCappedRouteCuts.lifted]
  apply old
  intro x
  rcases NativeCappedRouteCuts.location f r a x with ⟨z,rfl⟩|⟨lo,left⟩|⟨hi,left⟩
  · rw [NativeCappedRouteCuts.local_,NativeCappedRouteCuts.local_];exact fits z
  · rw [left]
    rcases NativeCappedRouteCuts.location f r b x with ⟨z,rfl⟩|⟨_,right⟩|⟨bad,_⟩
    · rw [NativeCappedPhysicalOrigins.position] at lo;omega
    · rw [right];exact Cut.inc_refl _
    · omega
  · rw [left]
    rcases NativeCappedRouteCuts.location f r b x with ⟨z,rfl⟩|⟨bad,_⟩|⟨_,right⟩
    · rw [NativeCappedPhysicalOrigins.position] at hi
      have h := OrderedCuts.rank_lt z
      omega
    · omega
    · rw [right];exact Cut.inc_refl _

def OrderedPath (path : Path full t) := Monotone path ∧ NativeCappedRouteCuts.Faithful path

theorem root_path : OrderedPath (⟨id,id⟩ : Path full full) := ⟨fun _ _ agree => agree,fun _ _ => rfl⟩

theorem ordered_down (f : Frame w) (r : Route w t u) (path : Path full t) (old : OrderedPath path) :
    OrderedPath (descend f r path) := ⟨down f r path old.1,NativeCappedRouteCuts.descended f r path old.2⟩

def Window (path : Path full t) (lo : ℝ) (hi : Cut ℝ) (x : Sample A T full) :=
  ∃r : Reading t,Positioned lo hi r ∧ x.reading=lift path r

theorem bounds {t : ClockTree} {lo : ℝ} {hi : Cut ℝ} (x : Reading t) (placed : Positioned lo hi x) (u : Site t) :
    (lowerCut lo).Included (x.cut u) ∧ (x.cut u).Included hi := by
  obtain ⟨_,_,_,cur,first,last,eq,_,_⟩ := placed
  rw [eq]
  exact ⟨first.inc_trans (cur.bounds u).1,(cur.bounds u).2.inc_trans last⟩

theorem widen (path : Path full t) {lo a : ℝ} {hi b : Cut ℝ} (lower : lo≤a) (upper : b.Included hi) (x : Sample A T full)
    (within : Window path a b x) : Window path lo hi x := by
  obtain ⟨r,good,same⟩ := within
  exact ⟨r,good.enclose (NativeSchedule.open_le lower) upper,same⟩

theorem time (path : Path full t) (mono : OrderedPath path) {lo a : ℝ} {hi b : Cut ℝ} (apart : hi.Included (lowerCut a))
    {x y : Sample A T full} (early : Window path lo hi x) (late : Window path a b y) : Separated x y := by
  obtain ⟨u,hu,eu⟩ := early
  obtain ⟨v,hv,ev⟩ := late
  constructor
  · intro z
    rw [eu,ev]
    exact mono.1 _ _ (fun i => (bounds _ hu i).2.inc_trans (apart.inc_trans (bounds _ hv i).1)) z
  · rw [eu,ev]
    change (path.lift v.cut (path.embed u.address)).Admits u.event.key
    rw [mono.2]
    exact (bounds _ hv u.address).1 (apart hu.1.2)
  · rw [eu,ev]
    change ¬(path.lift u.cut (path.embed v.address)).Admits v.event.key
    rw [mono.2]
    exact fun hit => apart ((bounds _ hu v.address).2 hit) hv.1.1

theorem spatial (f : Frame w) (p : Route w t u) (q : Route w t v) (path : Path full t) (mono : OrderedPath path)
    (ord : ∀x y,rank (NativeCappedShape.embed p x)<rank (NativeCappedShape.embed q y))
    (fit : (lowerCut f.slice.lower).Included f.slice.rightCut)
    {x y : Sample A T full} (early : Window (descend f p path) f.slice.lower f.slice.rightCut x)
    (late : Window (descend f q path) f.slice.lower f.slice.rightCut y) : Separated x y := by
  obtain ⟨u,hu,eu⟩ := early
  obtain ⟨v,hv,ev⟩ := late
  constructor
  · intro z
    rw [eu,ev]
    change ((descend f p path).lift u.cut z).Included ((descend f q path).lift v.cut z)
    rw [NativeCappedRouteCuts.lifted,NativeCappedRouteCuts.lifted]
    exact mono.1 _ _ (NativeCappedRouteOrder.cut f p q ord u.cut v.cut (fun i => (bounds _ hu i).2) (fun i => (bounds _ hv i).1) fit) z
  · rw [eu,ev]
    change ((descend f q path).lift v.cut ((descend f p path).embed u.address)).Admits u.event.key
    rw [NativeCappedShape.embedded,NativeCappedRouteCuts.earlier f q path mono.2 v.cut (by
      rintro ⟨z,eq⟩;exact (ord u.address z).ne (congrArg rank eq.symm)) v.address (ord u.address v.address)]
    exact hu.1.2
  · rw [eu,ev]
    change ¬((descend f p path).lift u.cut ((descend f q path).embed v.address)).Admits v.event.key
    rw [NativeCappedShape.embedded,NativeCappedRouteCuts.later f p path mono.2 u.cut (by
      rintro ⟨z,eq⟩;exact (ord z v.address).ne (congrArg rank eq)) u.address (ord u.address v.address)]
    exact fun hit => hit hv.1.1

theorem parent (f : Frame w) (r : Route w t u) (path : Path full t) {x : Sample A T full}
    (child : Window (descend f r path) f.slice.lower f.slice.rightCut x) : Window path f.slice.lower f.slice.rightCut x := by
  obtain ⟨x',placed,eq⟩ := child
  rw [Window,eq]
  exact NativeCappedPositions.route (fun z => ∃v,Positioned f.slice.lower f.slice.rightCut v ∧ z=lift path v)
    f r path (fun v h => ⟨v,h,rfl⟩) x' placed

end UndirectedSSSP.NativeCappedCutSpans
