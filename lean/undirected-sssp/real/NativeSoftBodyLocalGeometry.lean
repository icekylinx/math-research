import NativeSoftBodyLocalWires

/-! Relate local heap handles to their actual physical passive sites and
charge a light route to callbacks and passive tickets of this compressed
body/root pair, including the single fallback leaf for an empty pair. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLocalGeometry
open MarkTree (Site)
open NativePassiveDeltas (leaves)
open NativeSoftBodyLocalTemplates (Body make physical)
open NativeSoftBodyGrowingSupport (view fallback callback buckets)
open NativeColdOffers (Handles)
open IndexedPassiveRetirement (Addressing)
open NativeSoftBodyLocalNumbers (Index Rows)
variable {T A : Type} {g : MarkTree.Tree ℝ} (addr : Addressing T n)
variable (loc : NativePhysicalCalendar.Addressing A T g) (body : Site g→Option (Fin b))

private theorem rank (g : MarkTree.Tree ℝ) : leaves g=OrderedCuts.rank.lpack g := by
  induction g with
  | vertex => rfl
  | join l w r il ir => simp only [leaves,OrderedCuts.rank.lpack,il,ir]

private theorem blank (g : MarkTree.Tree ℝ) : leaves (fallback g).tree=1 := by
  induction g with
  | vertex => rfl
  | join l w r il ir => exact il

theorem compressed (xs : List (Site g)) : leaves (view xs).tree≤max 1 xs.length := by
  cases chosen : NativeVirtualTree.build g xs with
  | none => simp [view,chosen,blank]
  | some v =>
    have volume := NativeVirtualTree.population_le g xs
    rw [chosen] at volume
    change OrderedCuts.rank.lpack v.tree≤xs.length at volume
    rw [show view xs=v by simp [view,chosen],rank]
    exact volume.trans (Nat.le_max_right _ _)

private theorem monotone {x y : Nat} (less : x≤y) : x.log2≤y.log2 := by
  rcases Nat.eq_zero_or_pos x with rfl|positive
  · exact Nat.zero_le _
  · exact (Nat.le_log2 (positive.trans_le less).ne').mpr ((Nat.log2_self_le positive.ne').trans less)

theorem route (xs : Array (Fin n)) (callbacks : List (Site g)) :
    let t := make addr loc xs callbacks
    let p := NativeSoftBodyGrowingDirectory.compile t
    ∀x : Site t.view.tree,(p.light[NativePassiveDeltas.ordinal x]?.getD []).length≤
      (max 1 (callbacks.length+xs.size)).log2 := by
  intro t p x
  have h := NativeSoftBodyLightAddresses.depth (NativeCutPatches.index t.view.tree) 0 x
  apply h.trans
  apply monotone
  let projected := xs.toVector.map (physical addr loc)
  have volume := compressed (callbacks++projected.toList)
  simpa only [t,make,projected,List.length_append,Vector.length_toList] using volume

def support (slots : Handles A h) (j : Fin b) :=
  ((buckets ((slots.names.toList.filterMap id).filterMap (callback loc body))).get j).map Prod.snd

private def entry (xs : Array (Fin n)) (callbacks : List (Site g)) : Body n g :=
  ⟨xs,NativeSoftBodyGrowingDirectory.compile (make addr loc xs callbacks)⟩

private theorem row (slots : Handles A h) (tab : Rows n b) (j : Fin b) :
    (NativeSoftBodyLocalTemplates.build addr loc body slots tab).get j=
      entry addr loc ((NativeSoftBodyLocalNumbers.pages tab).get j) (support loc body slots j) :=
  Vector.getElem_ofFn j.isLt

theorem roundtrip (slots : Handles A h) (tab : Rows n b) (index : Index n)
    (owner : Fin n→Option (Fin b)) (owned : NativeSoftBodyLocalNumbers.Owned owner tab)
    (j : Fin b) (e : NativeSoftBodyHomeCalendar.Event n) (listed : e∈tab.get j) :
    let t := (NativeSoftBodyLocalTemplates.build addr loc body slots tab).get j
    ∃k,NativeSoftBodyLocalBank.position t.global (NativeSoftBodyLocalNumbers.scatter tab index) e.2=some k ∧
      t.plan.view.site (t.plan.tickets.get k)=physical addr loc e.2 := by
  dsimp only
  rw [row addr loc body slots tab j]
  let xs := (NativeSoftBodyLocalNumbers.pages tab).get j
  let callbacks := support loc body slots j
  obtain ⟨k,read,back⟩ := NativeSoftBodyLocalNumbers.registered tab index owner owned j e listed
  have same : xs[k.val]=e.2 := back
  refine ⟨k,read,?_⟩
  exact (NativeSoftBodyLocalTemplates.located addr loc xs callbacks k).trans (congrArg (physical addr loc) same)

theorem bound (slots : Handles A h) (tab : Rows n b) (j : Fin b) :
    let t := (NativeSoftBodyLocalTemplates.build addr loc body slots tab).get j
    ∀x : Site t.plan.view.tree,(t.plan.light[NativePassiveDeltas.ordinal x]?.getD []).length≤
      (max 1 ((support loc body slots j).length+(tab.get j).length)).log2 := by
  have size := NativeSoftBodyLocalTemplates.size addr loc body slots tab j
  rw [row addr loc body slots tab j] at size ⊢
  change ((NativeSoftBodyLocalNumbers.pages tab).get j).size=(tab.get j).length at size
  rw [←size]
  exact route addr loc _ _

end UndirectedSSSP.NativeSoftBodyLocalGeometry
