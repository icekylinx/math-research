import NativeLaneGeometry
import NativeClockQueries

/-! Concrete memory placements for a numbered body/root roster. A real
E and a hard station stay fixed. Each soft sentinel selects the first
group of its own binary-search result. Every receipt or terminal clone
selects its last group. The one real H uses the largest compatible
passive memory of its own old H base. -/

noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeMemoryTargets
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativeMemoryCopies (drop lift visible)
open NativeMarkedFiberJobs (Anchors slots size marks live)
open NativeRoles (Role Address Table)
open NativePhysicalExtremes (Position fixed)
open NativeScopedPlacements (anchor)
open MarkTree (Site)
open NativeVirtualTree (View)
open BarrierOrder (HeightOrdered)
open NativeRegularExtremes (Frame)
open OrderedCuts (Location)
open NativeBodyMemory (choices)
open IndexedAffordablePlacement (prepare)
open SSSP.OrderedGrouping.Costs (sort sort_correct)
open BodyRootVolume (Run)
variable {n b c count : Nat} {trees : Nat → ClockTree}

def oldCopies (data : Table n b) (count : Nat) (A : Anchors n trees) : List (Copy n (slots count A)) :=
  (NativeRoles.tickets data).flatMap fun a => (List.finRange (size count A a)).map fun i =>
    ⟨a,⟨i.val,i.isLt.trans_le (NativeOldFibers.capacity_bound count (marks A) (NativeOldRegistration.base a))⟩⟩

theorem oldCopies_exact (data : Table n b) (count : Nat) (A : Anchors n trees) (a : Copy n (slots count A)) :
    a∈oldCopies data count A ↔ a.role∈NativeRoles.tickets data ∧ live count A a=true := by
  obtain ⟨role,i⟩ := a
  constructor
  · intro member
    obtain ⟨x,found,entry⟩ := List.mem_flatMap.mp member
    obtain ⟨j,_,eq⟩ := List.mem_map.mp entry
    cases eq
    exact ⟨found,decide_eq_true j.isLt⟩
  · rintro ⟨listed,active⟩
    refine List.mem_flatMap.mpr ⟨role,listed,?_⟩
    exact List.mem_map.mpr ⟨⟨i.val,of_decide_eq_true active⟩,List.mem_finRange _,rfl⟩

/-- The roster contains only occupied old slots and at most two physical
lanes per slot. It does not enumerate the largest fiber at every site. -/
def copies (memory : NativeBodyMemory.Table n ℝ) (old : List (Copy n c)) : List (Copy n (2*c)) :=
  old.flatMap fun a => ((List.finRange 2).map (lift a)).filter (visible memory)

theorem copies_exact (memory : NativeBodyMemory.Table n ℝ) (old : List (Copy n c)) (a : Copy n (2*c)) :
    a∈copies memory old ↔ drop a∈old ∧ visible memory a=true := by
  constructor
  · intro member
    obtain ⟨x,listed,entry⟩ := List.mem_flatMap.mp member
    obtain ⟨mapped,on⟩ := List.mem_filter.mp entry
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mapped
    exact ⟨by simpa only [NativeMemoryCopies.drop_lift] using listed,on⟩
  · rintro ⟨listed,on⟩
    refine List.mem_flatMap.mpr ⟨drop a,listed,List.mem_filter.mpr ⟨?_,on⟩⟩
    exact List.mem_map.mpr ⟨NativeMemoryCopies.lane a.slot,List.mem_finRange _,by cases a; simp [drop,lift]⟩

theorem copies_bound (memory : NativeBodyMemory.Table n ℝ) (old : List (Copy n c)) :
    (copies memory old).length≤2*old.length := by
  induction old with
  | nil => simp [copies]
  | cons a xs ih =>
    have two := List.length_filter_le (visible memory) ((List.finRange 2).map (lift a))
    simp only [List.length_map,List.length_finRange] at two
    simp only [copies,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

def byBody (data : Table n b) (xs : List (Copy n c)) : Vector (List (Copy n c)) b :=
  BusinessIndex.bucketed (fun a => (data.get a.site).body) xs

theorem byBody_exact (data : Table n b) (xs : List (Copy n c)) (body : Fin b) (a : Copy n c) :
    a∈(byBody data xs).get body ↔ a∈xs ∧ (data.get a.site).body=some body := by
  simp [byBody,BusinessIndex.bucketed_at]

def byRoot (whereAt : Copy n c → Location trees) (xs : List (Copy n c)) : List (Run (Copy n c)) × Nat :=
  let sorted := sort (fun a b => decide ((whereAt a).tree≤(whereAt b).tree)) xs
  ⟨BodyRootVolume.runs (fun a => (whereAt a).tree) sorted.1,sorted.2⟩

theorem byRoot_exact (whereAt : Copy n c → Location trees) (xs : List (Copy n c)) (a : Copy n c) :
    (∃ g∈(byRoot whereAt xs).1, a∈g.members) ↔ a∈xs := by
  change (∃ g∈BodyRootVolume.runs _ (sort _ xs).1, a∈g.members) ↔ a∈xs
  rw [← List.mem_flatMap,BodyRootVolume.runs_flatten,sort_correct,List.mem_mergeSort]

theorem byRoot_tests (whereAt : Copy n c → Location trees) (xs : List (Copy n c)) :
    ∀ (height : Nat), xs.length≤2^height → (byRoot whereAt xs).2≤xs.length*height :=
  fun height bound => SSSP.OrderedGrouping.Costs.sort_comparisons _ height xs bound

def rows (whereAt : Copy n c → Location trees) (g : Run (Copy n c)) :
    List (Copy n c × Site (trees (whereAt g.first).tree)) :=
  g.members.filterMap fun a => if h : (whereAt a).tree=(whereAt g.first).tree then
    some (a,(congrArg trees h) ▸ (whereAt a).site) else none

theorem rows_member (whereAt : Copy n c → Location trees) (xs : List (Copy n c)) {g : Run (Copy n c)}
    (group : g∈(byRoot whereAt xs).1) {a : Copy n c} (member : a∈g.members) :
    ∃ x, (a,x)∈rows whereAt g ∧ (⟨(whereAt g.first).tree,x⟩ : Location trees)=whereAt a := by
  have root := BodyRootVolume.run_homogeneous (fun a => (whereAt a).tree) _ group a member
  refine ⟨(congrArg trees root) ▸ (whereAt a).site,List.mem_filterMap.mpr ⟨a,member,by simp [root]⟩,?_⟩
  generalize (whereAt a)=u at root ⊢
  generalize (whereAt g.first).tree=i at root ⊢
  cases u with
  | mk j x => change j=i at root; subst i; rfl

/-- Initial data are actual emitted body and root groups. Every occupied
soft coordinate occurs in the addressed tree under its actual old site. -/
theorem located (data : Table n b) (whereAt : Copy n c → Location trees) (xs : List (Copy n c))
    {a : Copy n c} (listed : a∈xs) {body : Fin b} (owned : (data.get a.site).body=some body) :
    ∃ g∈(byRoot whereAt ((byBody data xs).get body)).1, ∃ x, (a,x)∈rows whereAt g ∧
      (⟨(whereAt g.first).tree,x⟩ : Location trees)=whereAt a := by
  obtain ⟨g,group,member⟩ := (byRoot_exact ..).mpr ((byBody_exact ..).mpr ⟨listed,owned⟩)
  exact ⟨g,group,rows_member whereAt _ group member⟩

/-- Highest compatible real H uses the maximum among the at most two
genuinely available memories. -/
def largest (memory : NativeBodyMemory.Table n ℝ) (v : Fin n) : ℝ :=
  ((choices memory v).filterMap id).foldl (fun h j => max h j.bottom) 0

def budget (memory : NativeBodyMemory.Table n ℝ) (ε : ℝ) (a : Copy n (2*c)) : ℝ :=
  ε*(if a.role.role=.late then largest memory a.site else NativeMemoryCopies.bottom memory a)

def direction : Role → Option Bool
  | .hard | .early => none
  | .sentinel => some true
  | .entry | .receipt | .earlyClone | .lateClone | .late => some false

structure Target {t : ClockTree} (x : Site t) where
  position : Position t
  source : anchor position=x
  comparisons : Nat

private def stay {t : ClockTree} (x : Site t) : Target x := ⟨fixed x,NativeScopedPlacements.old_anchor x,0⟩

private theorem lookup_anchor {t : ClockTree} (v : View t) (order : HeightOrdered t) (y : Site v.tree)
    (fee : ℝ) (front : Bool) :
    anchor (NativeBodyExtremes.lookup v order y fee front (prepare y)).1=v.site y :=
  NativeScopedPlacements.moved_anchor ..

def target {t : ClockTree} (v : Option (View t)) (order : HeightOrdered t)
    (x : Site t) (dir : Option Bool) (fee : ℝ) : Target x :=
  match v,dir with
  | some view,some front =>
    match read : view.project x with
    | none => stay x
    | some y =>
      let answer := NativeBodyExtremes.lookup view order y fee front (prepare y)
      ⟨answer.1,(lookup_anchor view order y fee front).trans ((view.project_exact x y).mp read),answer.2⟩
  | _,_ => stay x

private theorem queried {t : ClockTree} (v : View t) (order : HeightOrdered t) {x : Site t} {y : Site v.tree}
    (atSite : v.project x=some y) (front : Bool) (fee : ℝ) :
    (target (some v) order x (some front) fee).position=(NativeBodyExtremes.lookup v order y fee front (prepare y)).1 ∧
    (target (some v) order x (some front) fee).comparisons=(NativeBodyExtremes.lookup v order y fee front (prepare y)).2 := by
  simp only [target]
  split
  · rename_i absent; rw [atSite] at absent; contradiction
  · rename_i z present
    have same := Option.some.inj (present.symm.trans atSite)
    subst z
    exact ⟨rfl,rfl⟩

def compile {t : ClockTree} (order : HeightOrdered t) (memory : NativeBodyMemory.Table n ℝ) (ε : ℝ)
    (members : List (Copy n (2*c) × Site t)) :
    List (Copy n (2*c) × (x : Site t) × Target x) :=
  let v := NativeVirtualTree.build t (members.map Prod.snd)
  members.map fun (a,x) => ⟨a,x,target v order x (direction a.role.role) (budget memory ε a)⟩

theorem found {t : ClockTree} (order : HeightOrdered t) (memory : NativeBodyMemory.Table n ℝ) (ε : ℝ)
    (members : List (Copy n (2*c) × Site t)) {a : Copy n (2*c)} {x : Site t} (listed : (a,x)∈members)
    {front : Bool} (mode : direction a.role.role=some front) :
    ∃ (v : View t) (y : Site v.tree) (out : Target x),
      NativeVirtualTree.build t (members.map Prod.snd)=some v ∧ v.site y=x ∧
      (a,⟨x,out⟩)∈compile order memory ε members ∧
      out.position=(NativeBodyExtremes.lookup v order y (budget memory ε a) front (prepare y)).1 ∧
      out.comparisons≤members.length.log2+1 := by
  let bases := members.map Prod.snd
  have contains := (NativeVirtualTree.build_exact t bases x).mpr (List.mem_map.mpr ⟨(a,x),listed,rfl⟩)
  cases built : NativeVirtualTree.build t bases with
  | none => simp [NativeVirtualTree.Contains,built] at contains
  | some v =>
    obtain ⟨y,source⟩ : ∃ y, v.site y=x := by simpa [NativeVirtualTree.Contains,built] using contains
    let out := target (some v) order x (direction a.role.role) (budget memory ε a)
    have reads := queried v order ((v.project_exact x y).mpr source) front (budget memory ε a)
    refine ⟨v,y,out,rfl,source,?_,?_,?_⟩
    · apply List.mem_map.mpr
      refine ⟨(a,x),listed,?_⟩
      dsimp only
      rw [show NativeVirtualTree.build t (members.map Prod.snd)=some v from built]
    · simpa only [out,mode] using reads.1
    · let r : AffordablePlacement.Role v.tree := ⟨y,budget memory ε a,front,0⟩
      have tests := NativeBodyExtremes.comparisons order bases built r (prepare y)
      have atPrice : out.comparisons=(NativeBodyExtremes.lookup v order y (budget memory ε a) front (prepare y)).2 := by simpa only [out,mode] using reads.2
      rw [atPrice]
      simpa [bases,r] using tests

end UndirectedSSSP.NativeMemoryTargets
