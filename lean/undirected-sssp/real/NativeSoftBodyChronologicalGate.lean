import NativeSoftBodyMatchedChronology
import NativeSoftBodyExpiryGate
import NativeSoftBodyDueRetirement

/-! The old cap at the first changed edge suffices for every ticket embedded
inside the exited child. Physical raw writes may lower its effective key
between the release and the later observation. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyChronologicalGate
open scoped NNReal
open MarkTree (Site)
open NativeSoftBodyMatchedChronology (Edge stamp Advances)
open NativeCutPatches (Visit Index run)
open NativeCutTable (Face)
open NativeSchedule (Plan)
open NativePhysicalCalendar (Addressing cutsFor)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem pair (p : Plan σ g lo hi) (idx : Index g) (serial : Nat) (state : σ) (old next : Visit g)
    (before between after_ : List (Visit g)) (seen : (run p idx serial state).2=before++old::(between++next::after_)) :
    Advances old.path next.path := by
  have all := NativeSoftBodyMatchedChronology.ordered p idx serial state
  rw [seen] at all
  have suffix := (List.pairwise_append.mp all).2.1
  intro child e f hit
  exact (List.pairwise_cons.mp suffix).1 next (List.mem_append_right _ List.mem_cons_self) e f hit

theorem crossed (p : Plan σ g lo hi) (idx : Index g) (serial : Nat) (state : σ) (old next : Visit g)
    (before between after_ : List (Visit g)) (seen : (run p idx serial state).2=before++old::(between++next::after_))
    (edge : Edge g child) (face : Face) (saved : stamp edge old.path=some face)
    (gone : stamp edge next.path≠some face) (x : Site child) :
    face.earlier.Included (next.path.cuts (edge.embed x)) :=
  ((pair p idx serial state old next before between after_ seen edge face saved).resolve_left gone) x

variable {T A : Type} [DecidableEq T] (addr : IndexedPassiveRetirement.Addressing T n)
variable (loc : Addressing A T g)

theorem priced (old next : Visit g) (order : Advances old.path next.path) (edge : Edge g child)
    (face : Face) (saved : stamp edge old.path=some face) (gone : stamp edge next.path≠some face)
    (t : T) (x : Site child) (position : loc.address (loc.ports.ticket t)=edge.embed x)
    (earlier now : IndexedPassiveRetirement.Storage n ℝ≥0)
    (writes : NativeSoftBodyExpiryWrites.Bounds addr earlier now)
    (mono : ∀j,Monotone (loc.ports.adjust j)) (price : ℝ)
    (source : NativeSoftBodyExpiryKeys.Quoted loc.ports addr earlier (addr.slot t) price)
    (passed : face.earlier.Admits price) (home : loc.ports.ticketRoot t≤loc.ports.root) :
    ∃z,(now.view addr).raw t=some z ∧
      ClosedPhysicalRoot.gate loc.ports (cutsFor loc next.path.cuts) next.event t z=true := by
  classical
  obtain ⟨z,known,lower⟩ := NativeSoftBodyExpiryKeys.carried loc.ports addr mono writes source t rfl
  obtain cut := ((order edge face saved).resolve_left gone) x
  refine ⟨z,known,?_⟩
  unfold ClosedPhysicalRoot.gate
  apply decide_eq_true
  rcases lt_or_eq_of_le home with prior|same
  · exact .inl prior
  · refine .inr ⟨same,?_⟩
    change (next.path.cuts (loc.address (loc.ports.ticket t))).Admits _
    rw [position]
    exact cut (face.earlier.downward lower passed)

end UndirectedSSSP.NativeSoftBodyChronologicalGate
