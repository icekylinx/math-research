import NativeSoftBodyGridMemo
import NativeRetimeScaleSafety

/-! The adjacent units actually assigned by scale selection agree or
are separated by a factor of two. Compressing a run of equal units
preserves this relation for each direct child of a compiled packet. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodySpacedTree
open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdTerminal (Route)
open NativeClockGaps (Anchors)
open NativeColdBuild (Packet)
open NativeColdProgram (Program)
open NativeSoftBodyFusedProgram (Matches unit)
open NativeRetimeScaleSafety (size_eq)
open NativePhysicalRetime (T flag)
open NativeScaleRoots (Header compute prepare assign select)
open NativeScaleClocks (clocks)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def Spaced : Option ℝ → Tree → Prop
  | _,.vertex _ => True
  | tag,.join l w r => (∀v,tag=some v → w=v ∨ 2*w≤v) ∧ Spaced (some w) l ∧ Spaced (some w) r

theorem assigned (t : T) (p : Option Header) (safe : NativeScaleMass.Safe 2 p (assign p (prepare 2 (by decide) t))) :
    Spaced (p.map (fun h => h.tape.unit)) ((clocks (assign p (prepare 2 (by decide) t))).erase flag) := by
  induction t generalizing p with
  | leaf => trivial
  | join l e r il ir =>
    let C := compute 2 (by decide) e.height (prepare 2 (by decide) l) (prepare 2 (by decide) r)
    let v := select C p
    obtain ⟨_,_,_,rel,_,ls,rs⟩ := safe
    refine ⟨?_,il (some v.now) ls,ir (some v.now) rs⟩
    intro y seen
    cases p with
    | none => contradiction
    | some up =>
      obtain rfl := Option.some.inj seen
      exact (rel up rfl).spacing.imp_right (fun bound => by simpa only [two_mul] using bound)

theorem self (ok : Spaced tag t) (root : unit t=some w) : Spaced (some w) t := by
  cases t with
  | vertex => contradiction
  | join l u r =>
    obtain rfl := Option.some.inj root
    exact ⟨fun _ eq => .inl (Option.some.inj eq),ok.2⟩

theorem descend (r : Route w t u) (ok : Spaced (some w) t) : Spaced (some w) u := by
  induction r with
  | here => exact ok
  | left _ ih => exact (ih ok).2.1
  | right _ ih => exact (ih ok).2.2

def Normal : (k : Nat) → {t : Tree} → Program G pts h k t → Option ℝ → Prop
  | 0,_,_,_ | _+1,_,.inl _,_ => True
  | k+1,_,.inr g,tag => NativeSoftBodyGridInterval.Rule tag g.width g.reserve ∧ ∀i,Normal k (g.child i) (some g.width)

theorem compiled (table : Array (Option (Packet G pts))) (k : Nat) {t : Tree} (p : Program G pts h k t)
    {v : View A ctx t} {id parent : Nat} (fit : Matches table room k p v id parent)
    (space : Spaced tag t) (normalized : NativeCappedGridResidency.Normal k p tag) : Normal k p tag := by
  induction k generalizing t tag ctx id parent with
  | zero => trivial
  | succ k ih =>
    cases p with
    | inl => trivial
    | inr g =>
      refine ⟨?_,?_⟩
      · intro width same
        refine ⟨?_,normalized.1 width same⟩
        have top := fit.width
        cases t with
        | vertex => contradiction
        | join l w r =>
          exact (Option.some.inj top) ▸ space.1 width same
      · intro i
        obtain ⟨head,_,_,_,child⟩ := fit.children i
        exact ih (g.child i) child (descend (g.route i) (self space fit.width)) (normalized.2 i)

end UndirectedSSSP.NativeSoftBodySpacedTree
