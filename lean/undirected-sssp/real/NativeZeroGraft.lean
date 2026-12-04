import NativeCappedForest
import NativeCutComponents

/-! Collapse maximal zero cuts into addressable pockets before grafting
variable-gate clocks. Pass the nearest containing height downward:
each replacement is capped once, even along a deep outer branch. -/

noncomputable section
namespace UndirectedSSSP.NativeZeroGraft
open MarkTree (Site)
open NativeMergeHierarchy (Tree)
open NativeCappedForest (ClockTree cap capSite)
open OrderedCuts (permits Below Hierarchy)
open CompleteNativeGrid (PositiveWidths)

inductive Shell (A : Type*) where
  | pocket (item : A)
  | branch (left : Shell A) (height : ℝ) (right : Shell A)

variable {A I : Type*} {n : Nat}

def split (level : Nat→ℝ) : Tree n I Nat→Shell (Tree n I Nat)
  | .leaf x => .pocket (.leaf x)
  | .join l e r => if e.height=0 then .pocket (.join l e r) else .branch (split level l) (level e.height) (split level r)

def groups : Shell A→List A
  | .pocket item => [item]
  | .branch l _ r => groups l++groups r

theorem groups_split (level : Nat→ℝ) (t : Tree n I Nat) :
    groups (split level t)=t.cutSubtrees (fun h => decide (h<1)) := by
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    by_cases zero : e.height=0
    · simp [split,Tree.cutSubtrees,groups,zero]
    · have high : ¬e.height<1 := by omega
      simp [split,Tree.cutSubtrees,groups,zero,high,il,ir]

def plain : Shell A→ClockTree
  | .pocket _ => .vertex false
  | .branch l h r => .join (plain l) h (plain r)

def item : (t : Shell A)→Site (plain t)→A
  | .pocket a,.vertex _ => a
  | .branch l _ _,.left x => item l x
  | .branch _ _ r,.right x => item r x

theorem present (t : Shell A) (x : Site (plain t)) : item t x∈groups t := by
  induction t with
  | pocket a => cases x;exact List.mem_singleton_self _
  | branch l h r il ir =>
    cases x with
    | left x => exact List.mem_append_left _ (il x)
    | right x => exact List.mem_append_right _ (ir x)

theorem reached (t : Shell A) (a : A) (here : a∈groups t) : ∃x : Site (plain t),item t x=a := by
  induction t with
  | pocket b =>
    obtain rfl := List.mem_singleton.mp here
    exact ⟨.vertex _,rfl⟩
  | branch l h r il ir =>
    rcases List.mem_append.mp here with left|right
    · obtain ⟨x,found⟩ := il left
      exact ⟨.left x,found⟩
    · obtain ⟨x,found⟩ := ir right
      exact ⟨.right x,found⟩

def roof : Option ℝ→ℝ→ℝ
  | none,h => h
  | some cap_,h => min cap_ h

theorem roof_le (b : Option ℝ) (h : ℝ) : roof b h≤h := by cases b <;> simp [roof]

def clip : Option ℝ→ClockTree→ClockTree
  | none,t => t
  | some h,t => cap h t

def point (b : Option ℝ) {t : ClockTree} (x : Site t) : Site (clip b t) :=
  match b with
  | none => x
  | some h => capSite h x

def put (patch : A→ClockTree) : Shell A→Option ℝ→ClockTree
  | .pocket a,b => clip b (patch a)
  | .branch l h r,b =>
    let outer := roof b h
    .join (put patch l (some outer)) outer (put patch r (some outer))

def port (patch : A→ClockTree) : (t : Shell A)→(b : Option ℝ)→(x : Site (plain t))→
    Site (patch (item t x))→Site (put patch t b)
  | .pocket _,b,.vertex _,u => point b u
  | .branch l h _,b,.left x,u => .left (port patch l (some (roof b h)) x u)
  | .branch _ h r,b,.right x,u => .right (port patch r (some (roof b h)) x u)

theorem below (patch : A→ClockTree) (t : Shell A) (b : ℝ) : Below b (put patch t (some b)) := by
  induction t generalizing b with
  | pocket a => exact NativeCappedForest.cap_below b _
  | branch l h r il ir =>
    exact ⟨min_le_left _ _,OrderedCuts.below_mono (min_le_left _ _) _ (il _),
      OrderedCuts.below_mono (min_le_left _ _) _ (ir _)⟩

theorem hierarchy (patch : A→ClockTree) (ordered : ∀a,Hierarchy (patch a)) (t : Shell A) (b : Option ℝ) :
    Hierarchy (put patch t b) := by
  induction t generalizing b with
  | pocket a => cases b with
    | none => exact ordered a
    | some h => exact NativeCappedForest.cap_ordered h _ (ordered a)
  | branch l h r il ir => exact ⟨below patch l _,below patch r _,il _,ir _⟩

def Positive : Shell A→Prop
  | .pocket _ => True
  | .branch l h r => 0<h ∧ Positive l ∧ Positive r

theorem split_positive (level : Nat→ℝ) (t : Tree n I Nat) (widths : ∀e∈t.links,e.height≠0 → 0<level e.height) :
    Positive (split level t) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    by_cases zero : e.height=0
    · simp only [split,ite_eq_left zero,Positive]
    · simp only [split,ite_eq_right zero,Positive]
      exact ⟨widths e List.mem_cons_self zero,
        il (fun k seen => widths k (List.mem_cons_of_mem _ (List.mem_append_left _ seen))),
        ir (fun k seen => widths k (List.mem_cons_of_mem _ (List.mem_append_right _ seen)))⟩

def Warm : Option ℝ→Prop
  | none => True
  | some h => 0<h

theorem positive (patch : A→ClockTree) (widths : ∀a,PositiveWidths (patch a)) (t : Shell A) (good : Positive t)
    (b : Option ℝ) (bound : Warm b) : PositiveWidths (put patch t b) := by
  induction t generalizing b with
  | pocket a => cases b with
    | none => exact widths a
    | some h => exact NativeCappedForest.cap_positive bound _ (widths a)
  | branch l h r il ir =>
    have pos : 0<roof b h := by
      cases b with
      | none => exact good.1
      | some _ => exact lt_min bound good.1
    exact ⟨pos,il good.2.1 _ pos,ir good.2.2 _ pos⟩

theorem internal (patch : A→ClockTree) (t : Shell A) (b : Option ℝ) (x : Site (plain t))
    {fee : ℝ} (u v : Site (patch (item t x))) (paid : permits fee u v) :
    permits fee (port patch t b x u) (port patch t b x v) := by
  induction t generalizing b with
  | pocket a =>
    cases x
    cases b with
    | none => exact paid
    | some h => exact NativeCappedForest.cap_permits h _ _ paid
  | branch l h r il ir =>
    cases x with
    | left x => exact il _ x u v paid
    | right x => exact ir _ x u v paid

theorem external (patch : A→ClockTree) (t : Shell A) (b : Option ℝ) (x y : Site (plain t))
    {fee : ℝ} (u : Site (patch (item t x))) (v : Site (patch (item t y))) (apart : x≠y) (paid : permits fee x y) :
    permits fee (port patch t b x u) (port patch t b y v) := by
  induction t generalizing b with
  | pocket a => cases x;cases y;exact (apart rfl).elim
  | branch l h r il ir =>
    cases x with
    | left x =>
      cases y with
      | left y => exact il _ x y u v (fun eq => apart (congrArg Site.left eq)) paid
      | right y => trivial
    | right x =>
      cases y with
      | left y => exact (roof_le b h).trans paid
      | right y => exact ir _ x y u v (fun eq => apart (congrArg Site.right eq)) paid

end UndirectedSSSP.NativeZeroGraft
