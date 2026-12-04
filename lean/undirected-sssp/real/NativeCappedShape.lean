import NativeCappedCheckpoint
import NativeCappedPause

/-! The structural certificate of a capped program uses its actual
child routes, nonempty physical ranges and lookup directory. A saved
recursive memo retains its own child ordinal, fixed cap and concrete
frontier, with no presupposed statement about its execution. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedShape

open scoped NNReal
open NativeColdProgram (Program Group Saved Terminal)
open NativeColdTerminal (Route)
open NativeClockPhysical (Path)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeCappedSpatial (MemoOK)
open NativeCappedCheckpoint (Stored)
open OriginalOutput (Graph)
open MarkTree (Site)

def embed : Route w t u → Site u → Site t
  | .here _,x => x
  | .left r,x => embed r (.left x)
  | .right r,x => embed r (.right x)

theorem embedded (f : Frame w) (r : Route w t u) (path : Path g t) (x : Site u) :
    (NativeColdTerminal.descend f r path).embed x=path.embed (embed r x) := by
  induction r with
  | here => rfl
  | left _ ih => exact ih path (.left x)
  | right _ ih => exact ih path (.right x)

def Own {t : MarkTree.Tree ℝ} {A : Type} (name : Site t → Option A) (a : A) : Prop := ∃x,name x=some a

variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h))

structure Roster (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) where
  bands : NativeColdBands.Children g.range g.count
  places : NativeCappedBands.Located bands slots leaders g.directory
  nonnegative : 0≤g.reserve
  named : ∀i,Own (name ∘ embed (g.route i)) (places.names i)
  separated : ∀i j,i≠j → ∀a,Own (name ∘ embed (g.route i)) a → ¬Own (name ∘ embed (g.route j)) a
  covered : ∀a,Own name a → ∃i,Own (name ∘ embed (g.route i)) a

def Quiet : (p : Terminal t) → (Site t → Option A) → Prop
  | .quiet _,name => ∀a,¬Own name a
  | .leaf _,_ => True

def Shape : (k : Nat) → {t : MarkTree.Tree ℝ} → Program G pts h k t → (Site t → Option A) → Type
  | 0,_,p,name => PLift (Quiet p name)
  | _+1,_,.inl p,name => PLift (Quiet p name)
  | k+1,_,.inr g,name => Roster slots leaders g name × (∀i, Shape k (g.child i) (name ∘ embed (g.route i)))

def Valid : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → (name : Site t → Option A) →
    Shape slots leaders k p name → ℝ → ℝ → Saved k p → (A → Bool) → Prop
  | 0,_,_,_,_,_,_,_,_ => True
  | _+1,_,.inl _,_,_,_,_,_,_ => True
  | k+1,_,.inr g,name,shape,bound,parent,cache,flags =>
    ∃entry,cache.cursor=some entry ∧ NativeCappedPause.Resident bound parent entry ∧
      Stored shape.1.bands (fun i => Own (name ∘ embed (g.route i)))
        (fun i memo finish => memo.1=i ∧
          Valid k (g.child memo.1) (name ∘ embed (g.route memo.1)) (shape.2 memo.1) bound entry.cap memo.2 finish)
        cache.opened cache.items flags

theorem localValid (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A)
    (shape : Shape slots leaders k p name) (bound parent : ℝ) (cache : Saved k p) {u v : A → Bool}
    (same : ∀a,Own name a → v a=u a) (old : Valid slots leaders k p name shape bound parent cache u) :
    Valid slots leaders k p name shape bound parent cache v := by
  induction k generalizing t bound parent u v with
  | zero => trivial
  | succ k ih =>
    cases p with
    | inl => trivial
    | inr g =>
      obtain ⟨e,stored,pending,children⟩ := old
      refine ⟨e,stored,pending,?_⟩
      apply NativeCappedCheckpoint.localStore _ _ _ _ _ children
      · rintro i ⟨j,mem⟩ x y stable ⟨rfl,valid⟩
        exact ⟨rfl,ih _ _ _ _ _ _ stable valid⟩
      · rintro i a ⟨x,hx⟩;exact same a ⟨embed (g.route i) x,hx⟩

end UndirectedSSSP.NativeCappedShape
