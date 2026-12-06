import NativeSoftBodyGrowingPool
import NativeSoftBodyGrowingBoot
import NativeSoftBodyChildItinerary

/-! All soft bodies of a physical root use one scan of its existing handle
names. A named slot holds the one projected wire of its actual body. The
depth of each successful projection is added to that body's cursor roster. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingDirectory
open MarkTree (Site)
open NativeVirtualTree (View)
open NativeWarmPaths (Spine)
open NativeSoftBodyGrowingRegistration (Entry)
open NativeColdOffers (Handles)
open NativePhysicalCalendar (Addressing)
open NativeDonorBank (set read_set)

structure Template (n : Nat) (g : MarkTree.Tree ℝ) where
  view : View g
  spine : Spine view.tree
  tickets : Vector (Site view.tree) n
  base : Nat

structure Plan (n : Nat) (g : MarkTree.Tree ℝ) extends Template n g where
  directory : NativeSoftBodyFusedRoster.Directory n spine.width
  light : Array (List NativeSoftBodyLightDirectory.Edge)
  bands : Array (Option NativeSoftBodyBranchSlots.Band)

def compile (t : Template n g) : Plan n g :=
  ⟨t,NativeSoftBodyFusedRoster.prepare t.view t.spine t.tickets t.base,
    NativeSoftBodyLightAddresses.prepare (NativeCutPatches.index t.view.tree) 0,
    NativeSoftBodyBranchSlots.prepare t.view (NativeCutPatches.index g)⟩

variable {A T : Type} {g : MarkTree.Tree ℝ} (plans : Vector (Plan n g) b) (loc : Addressing A T g)
variable (body : Site g→Option (Fin b)) (slots : Handles A h)

structure Record where
  owner : Fin b
  entry : Entry (plans.get owner).view (plans.get owner).spine loc

def mark (a : A) : Option (Record plans loc) :=
  match body (loc.address a) with
  | none => none
  | some j =>
    let t := plans.get j
    (NativeSoftBodyGrowingRegistration.one t.view t.spine loc a).map (fun e => ⟨j,e⟩)

def names : Vector (Option (Record plans loc)) (2^h) := slots.names.map (fun x => x.bind (mark plans loc body))

def select [DecidableEq A] (page : Vector (Option (Record plans loc)) (2^h)) (j : Fin b) (a : A) :
    Option {e : Entry (plans.get j).view (plans.get j).spine loc // e.handle=a} := do
  let row ← page.get (slots.position a)
  if eq : row.owner=j then
    let e : Entry (plans.get j).view (plans.get j).spine loc := eq ▸ row.entry
    if same : e.handle=a then some ⟨e,same⟩ else none
  else none

theorem registered [DecidableEq A] (i : Fin (2^h)) (a : A) (named : slots.names.get i=some a)
    (j : Fin b) (assigned : body (loc.address a)=some j) (x : Site (plans.get j).view.tree)
    (native : (plans.get j).view.site x=loc.address a) :
    ∃e,select plans loc slots (names plans loc body slots) j a=some e ∧ e.1.localSite=x := by
  let t := plans.get j
  let e : Entry t.view t.spine loc := ⟨a,x,NativeSoftBodyFusedOccurrence.wire t.view t.spine x,native⟩
  have hit : NativeSoftBodyGrowingRegistration.project t.view (loc.address a)=some x := by
    rw [←native];exact NativeSoftBodyGrowingRegistration.lifted t.view x
  have one : NativeSoftBodyGrowingRegistration.one t.view t.spine loc a=some e := by
    unfold NativeSoftBodyGrowingRegistration.one
    split
    · rename_i absent;rw [hit] at absent;contradiction
    · rename_i y seen
      have eq : x=y := Option.some.inj (hit.symm.trans seen)
      subst y
      rfl
  let row : Record plans loc := ⟨j,e⟩
  have entry : mark plans loc body a=some row := by
    unfold mark
    rw [assigned]
    change (NativeSoftBodyGrowingRegistration.one t.view t.spine loc a).map _=some row
    rw [one]
    rfl
  have at_ : (names plans loc body slots).get (slots.position a)=some row := by
    rw [slots.inverse i a named]
    change (slots.names.map (fun z => z.bind (mark plans loc body)))[i.val]=some row
    rw [Vector.getElem_map]
    change (slots.names.get i).bind _=some row
    rw [named]
    exact entry
  refine ⟨⟨e,rfl⟩,?_,rfl⟩
  simp [select,at_,row,e]

def depth (r : Record plans loc) := NativeSoftBodyCursorInstall.readExit (plans.get r.owner).spine.width r.entry.wire.exit

def bucket (bank : Vector (List Nat) b) : Option (Record plans loc) → Vector (List Nat) b
  | none => bank
  | some r => set bank r.owner (depth plans loc r::bank.get r.owner)

def atBody (j : Fin b) : Option (Record plans loc) → Option Nat
  | none => none
  | some r => if r.owner=j then some (depth plans loc r) else none

theorem counted (xs : List (Option (Record plans loc))) (bank : Vector (List Nat) b) (j : Fin b) :
    (xs.foldl (bucket plans loc) bank).get j=(xs.filterMap (atBody plans loc j)).reverse++bank.get j := by
  induction xs generalizing bank with
  | nil => rfl
  | cons head xs ih =>
    cases head with
    | none => simpa only [List.foldl_cons,bucket,List.filterMap_cons,atBody] using ih bank
    | some r =>
      by_cases same : r.owner=j
      · subst j
        simp only [List.foldl_cons,ih,bucket,read_set,ite_true,List.filterMap_cons,atBody,List.reverse_cons,
          List.append_assoc,List.singleton_append]
      · simp [bucket,atBody,same,Ne.symm same,ih,read_set]

structure Prepared where
  page : Vector (Option (Record plans loc)) (2^h)
  rosters : Vector (List Nat) b
  routes : Vector (List NativeSoftBodyLightDirectory.Edge) (2^h)

def routeFor : Option (Record plans loc)→List NativeSoftBodyLightDirectory.Edge
  | none => []
  | some r => (plans.get r.owner).light[NativePassiveDeltas.ordinal r.entry.localSite]?.getD []

def prepare : Prepared (h:=h) plans loc :=
  let page := names plans loc body slots
  ⟨page,page.toList.foldl (bucket plans loc) (Vector.replicate b []),page.map (routeFor plans loc)⟩

theorem route_read (a : A) (r : Record plans loc)
    (stored : (names plans loc body slots).get (slots.position a)=some r) :
    (prepare plans loc body slots).routes.get (slots.position a)=
      (plans.get r.owner).light[NativePassiveDeltas.ordinal r.entry.localSite]?.getD [] := by
  change ((names plans loc body slots).map (routeFor plans loc)).get (slots.position a)=_
  rw [show ((names plans loc body slots).map (routeFor plans loc)).get (slots.position a)=
      routeFor plans loc ((names plans loc body slots).get (slots.position a)) from Vector.getElem_map ..,stored]
  rfl

theorem roster (j : Fin b) :
    ((prepare plans loc body slots).rosters.get j).reverse=
      (names plans loc body slots).toList.filterMap (atBody plans loc j) := by
  unfold prepare
  rw [counted]
  simp [Vector.get]

end UndirectedSSSP.NativeSoftBodyGrowingDirectory
