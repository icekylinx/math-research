import NativeClockJobs

/-! Compile the registered physical handle map once. A subtree with no
real callbacks becomes quiet, including a pure virtual microtree. Joins
introduced at their parent's unit reuse its frame. Every remaining join
reads its stored reserve by preorder address. -/

noncomputable section
namespace UndirectedSSSP.NativeClockBlueprint

open NativeClockMachine (Shape)
open MarkTree (Site)

def Licensed {p : Option ℝ} {g : MarkTree.Tree ℝ} (shape : Shape p g) (handle : Site g → Option A) : Prop :=
  match shape with
  | .quiet _ => ∀i,handle i=none
  | .leaf m => ∃a,handle (.vertex m)=some a
  | .clock _ _ _ l r => Licensed l (handle ∘ Site.left) ∧ Licensed r (handle ∘ Site.right)
  | .share _ l r => Licensed l (handle ∘ Site.left) ∧ Licensed r (handle ∘ Site.right)

structure Blueprint (p : Option ℝ) (g : MarkTree.Tree ℝ) (handle : Site g → Option A) where
  next : Nat
  chosen : Option (Shape p g)
  silent : chosen=none ↔ ∀i,handle i=none
  used : ∀s,chosen=some s → Licensed s handle

def Blueprint.shape {p : Option ℝ} {g : MarkTree.Tree ℝ} {handle : Site g → Option A} (b : Blueprint p g handle) :=
  b.chosen.getD (.quiet g)

theorem Blueprint.honest {p : Option ℝ} {g : MarkTree.Tree ℝ} {handle : Site g → Option A}
    (b : Blueprint p g handle) : Licensed b.shape handle := by
  cases h : b.chosen with
  | none => exact (by simpa [Blueprint.shape,h,Licensed] using b.silent.mp h)
  | some s => simpa [Blueprint.shape,h] using b.used s h

private theorem both {l r : MarkTree.Tree ℝ} {w : ℝ} (handle : Site (.join l w r) → Option A) :
    (∀i,handle i=none) ↔ (∀ i,handle (.left i)=none) ∧ (∀ i,handle (.right i)=none) :=
  ⟨fun h => ⟨fun i => h _,fun i => h _⟩,fun h i => by cases i with
    | left x => exact h.1 x
    | right x => exact h.2 x⟩

def build (reserve : Nat → ℝ) (p : Option ℝ) (start : Nat) : (g : MarkTree.Tree ℝ) →
    CompleteNativeGrid.PositiveWidths g → (handle : Site g → Option A) → Blueprint p g handle
  | .vertex m,_,handle =>
    match atLeaf : handle (.vertex m) with
    | none => ⟨start+1,none,⟨fun _ i => by cases i;exact atLeaf,fun _ => rfl⟩,by simp⟩
    | some a => ⟨start+1,some (.leaf m),⟨by simp,fun absent => by
        have h := absent (.vertex m);rw [atLeaf] at h;contradiction⟩,by
        intro s eq;obtain rfl := Option.some.inj eq;exact ⟨a,atLeaf⟩⟩
  | .join l w r,pos,handle => by
    let left := build reserve (some w) (start+1) l pos.2.1 (handle ∘ Site.left)
    let right := build reserve (some w) left.next r pos.2.2 (handle ∘ Site.right)
    by_cases empty : left.chosen=none ∧ right.chosen=none
    · exact ⟨right.next,none,⟨fun _ => (both handle).mpr ⟨left.silent.mp empty.1,right.silent.mp empty.2⟩,
        fun _ => rfl⟩,by simp⟩
    · have live : ¬∀ i,handle i=none := fun h =>
        empty ⟨left.silent.mpr ((both handle).mp h).1,right.silent.mpr ((both handle).mp h).2⟩
      by_cases same : p=some w
      · let choice : Shape p (.join l w r) := same.symm ▸ Shape.share w left.shape right.shape
        exact ⟨right.next,some choice,by simp [live],by
          intro s eq;obtain rfl := Option.some.inj eq;subst p;exact ⟨left.honest,right.honest⟩⟩
      · exact ⟨right.next,some (.clock w pos.1 (reserve start) left.shape right.shape),by simp [live],by
          intro s eq;obtain rfl := Option.some.inj eq;exact ⟨left.honest,right.honest⟩⟩
termination_by g => sizeOf g
decreasing_by all_goals decreasing_tactic

def size : MarkTree.Tree ℝ → Nat
  | .vertex _ => 1
  | .join l _ r => 1+size l+size r

/-- Each physical or virtual location is visited once during compilation.
The actual shape prunes exactly the unoccupied subtrees. -/
theorem compiled (reserve : Nat → ℝ) (p : Option ℝ) (start : Nat) (g : MarkTree.Tree ℝ)
    (positive : CompleteNativeGrid.PositiveWidths g) (handle : Site g → Option A) :
    let b := build reserve p start g positive handle
    b.next=start+size g ∧ (b.chosen=none ↔ ∀i,handle i=none) ∧ Licensed b.shape handle := by
  intro b
  refine ⟨?_,b.silent,b.honest⟩
  dsimp only [b]
  clear b
  induction g generalizing p start with
  | vertex m => rw [build];split <;> rfl
  | join l w r il ir =>
    have a := il (some w) (start+1) positive.2.1 (handle ∘ Site.left)
    have b := ir (some w) (build reserve (some w) (start+1) l positive.2.1 (handle ∘ Site.left)).next
      positive.2.2 (handle ∘ Site.right)
    rw [build]
    split <;> (try split) <;> simp only [size] <;> omega

end UndirectedSSSP.NativeClockBlueprint
