import NativeSoftBodyLocalPool

/-! Register the compact plans against the physical handle tape once.
Wire registration depends only on the compressed tree and spine. Its
zero-ticket view shares the already built group descriptors, clock bands
and light paths with the population-sized donor plan. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLocalWires
open NativeSoftBodyLocalTemplates (Body)
open NativeSoftBodyGrowingDirectory (Plan Prepared)
open NativeSoftBodyGrowingRegistration (Entry)
open NativeColdOffers (Handles)
open NativePhysicalCalendar (Addressing)
open MarkTree (Site)

def shape (row : Body n g) : Plan 0 g :=
  let t := row.plan
  let dir : NativeSoftBodyFusedRoster.Directory 0 t.spine.width :=
    ⟨#v[],t.directory.rows,t.directory.groups,⟨t.directory.donor.ranges,#v[]⟩⟩
  ⟨⟨t.view,t.spine,#v[],t.base⟩,dir,t.light,t.bands⟩

variable {A T : Type} {g : MarkTree.Tree ℝ} (plans : Vector (Body n g) b)
variable (loc : Addressing A T g) (slots : Handles A h) (body : Site g→Option (Fin b))

def shapes := plans.map shape

def prepare := NativeSoftBodyGrowingDirectory.prepare (shapes plans) loc body slots

def select [DecidableEq A] (reg : Prepared (h:=h) (shapes plans) loc) (j : Fin b) (a : A) :
    Option {e : Entry (plans.get j).plan.view (plans.get j).plan.spine loc // e.handle=a} :=
  let seen := NativeSoftBodyGrowingDirectory.select (shapes plans) loc slots reg.page j a
  have same : (shapes plans).get j=shape (plans.get j) := Vector.getElem_map ..
  seen.map (fun e => Eq.rec (motive:=fun t _ => {v : Entry t.view t.spine loc // v.handle=a}) e same)

end UndirectedSSSP.NativeSoftBodyLocalWires
