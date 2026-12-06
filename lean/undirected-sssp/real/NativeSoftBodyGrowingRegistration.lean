import NativeSoftBodyFusedOccurrence
import NativeColdLeaves

/-! Register physical callback names in their existing cold-page slots.
Projection into a pruned tree and preparation of its spine wire happen
when the page is built. A selected handle reads a single resident slot. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingRegistration
open MarkTree (Site)
open NativeVirtualTree (View)
open NativeWarmPaths (Spine)
open NativeSoftBodyFusedOccurrence (At Cursor Wire)
open NativeColdOffers (Handles)
open NativePhysicalCalendar (Addressing)

def project : {g : MarkTree.Tree ℝ} → (v : View g) → Site g → Option (Site v.tree)
  | _,.leaf _,x => some x
  | _,.left v,.left x => project v x
  | _,.left _,.right _ => none
  | _,.right _,.left _ => none
  | _,.right v,.right x => project v x
  | _,.fork l _,.left x => (project l x).map Site.left
  | _,.fork _ r,.right x => (project r x).map Site.right

theorem lifted (v : View g) (x : Site v.tree) : project v (v.site x)=some x := by
  induction v with
  | leaf => rfl
  | left v ih => exact ih x
  | right v ih => exact ih x
  | fork l r il ir =>
    cases x with
    | left x => change (project l (l.site x)).map Site.left=some (.left x);rw [il];rfl
    | right x => change (project r (r.site x)).map Site.right=some (.right x);rw [ir];rfl

theorem original (v : View g) (old : Site g) (x : Site v.tree) (seen : project v old=some x) :
    v.site x=old := by
  induction v with
  | leaf => exact (Option.some.inj seen).symm
  | left v ih =>
    cases old with
    | left y => exact congrArg Site.left (ih y x seen)
    | right => contradiction
  | right v ih =>
    cases old with
    | left => contradiction
    | right y => exact congrArg Site.right (ih y x seen)
  | fork l r il ir =>
    cases old with
    | left y =>
      obtain ⟨z,at_,eq⟩ := Option.map_eq_some_iff.mp seen
      subst x
      exact congrArg Site.left (il y z at_)
    | right y =>
      obtain ⟨z,at_,eq⟩ := Option.map_eq_some_iff.mp seen
      subst x
      exact congrArg Site.right (ir y z at_)

variable {A T : Type} {g : MarkTree.Tree ℝ} (v : View g) (p : Spine v.tree) (loc : Addressing A T g)

structure Entry where
  handle : A
  localSite : Site v.tree
  wire : Wire v p localSite
  original : v.site localSite=loc.address handle

def one (a : A) : Option (Entry v p loc) :=
  match seen : project v (loc.address a) with
  | none => none
  | some x => some ⟨a,x,NativeSoftBodyFusedOccurrence.wire v p x,original v (loc.address a) x seen⟩

def build (slots : Handles A h) : Vector (Option (Entry v p loc)) (2^h) :=
  slots.names.map (fun name => name.bind (one v p loc))

def read [DecidableEq A] (slots : Handles A h) (page : Vector (Option (Entry v p loc)) (2^h)) (a : A) :
    Option {e : Entry v p loc // e.handle=a} :=
  match page.get (slots.position a) with
  | none => none
  | some e => if eq : e.handle=a then some ⟨e,eq⟩ else none

theorem registered [DecidableEq A] (slots : Handles A h) (i : Fin (2^h)) (a : A)
    (named : slots.names.get i=some a) (x : Site v.tree) (belongs : v.site x=loc.address a) :
    ∃ e,read v p loc slots (build v p loc slots) a=some e ∧ e.1.localSite=x := by
  have observed : project v (loc.address a)=some x := by rw [←belongs];exact lifted v x
  let witness : Entry v p loc := ⟨a,x,NativeSoftBodyFusedOccurrence.wire v p x,belongs⟩
  have chosen : one v p loc a=some witness := by
    unfold one
    split
    · rename_i miss
      rw [observed] at miss
      contradiction
    · rename_i y hit
      have eq : x=y := Option.some.inj (observed.symm.trans hit)
      subst y
      rfl
  have cell : (build v p loc slots).get (slots.position a)=some witness := by
    rw [slots.inverse i a named]
    change (slots.names.map (fun name => name.bind (one v p loc)))[i.val]=some witness
    rw [Vector.getElem_map]
    change (slots.names.get i).bind (one v p loc)=some witness
    rw [named]
    exact chosen
  refine ⟨⟨witness,rfl⟩,?_,rfl⟩
  simp only [read,cell,dif_pos (show witness.handle=a from rfl)]

variable {physical : NativeColdGeometry.View A none g}

def occurrence (a : A) (e : {e : Entry v p loc // e.handle=a}) (c : Cursor physical)
    (atSite : loc.address a=c.slot.pos.native.embed (.vertex c.bit)) : At v p physical :=
  {toCursor:=c,localSite:=e.1.localSite,address:=e.1.wire,
    belongs:=e.1.original.trans ((congrArg loc.address e.2).trans atSite)}

theorem selected (ports : ClosedPhysicalRoot.Ports A T) (a : A) (z : ℝ) (serial : Nat)
    {tag : Option ℝ} (window : NativeClockMachine.Parent tag) (ask : ℝ)
    (yes : NativeColdObservation.selected window ask=some z) :
    NativeColdObservation.selected window ask=some (ClosedPhysicalRoot.event ports a z serial).key := yes

end UndirectedSSSP.NativeSoftBodyGrowingRegistration
