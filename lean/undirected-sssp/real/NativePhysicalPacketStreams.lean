import NativePacketSpanBounds
import NativePhysicalReserveAnchors

/-! The direct physical children partition the real named stream, even
through shared clock wrappers and silent padding. Their numerical packet
anchors are the first entries of these actual child streams. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativePhysicalPacketStreams
open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child emit children)
open NativeColdRegistration (Valid)
open NativeReserveMetricBounds (names)
open MarkTree (Site)
open OrderedCuts (rank)
variable {A : Type}

def words : {p : Option ℝ}→{t : Tree}→View A p t→List A
  | _,_,.quiet _ => []
  | _,_,.real _ _ _ a => [a]
  | _,_,.clock _ _ _ _ _ l r => words l++words r
  | _,_,.share _ _ _ l r => words l++words r

def headWords {t : Tree} (head : Head A t) : List A := words (head.view (p:=none))

theorem head_words {t : Tree} (head : Head A t) (p : Option ℝ) : words (head.view (p:=p))=headWords head := by
  cases head <;> rfl

theorem emitted {w : ℝ} {full t : Tree} (view : View A (some w) t)
    (route : NativeColdTerminal.Route w full t) (tail : List (Child A w full)) :
    ((emit view route tail).map (fun x => headWords x.head)).flatten=words view++(tail.map (fun x => headWords x.head)).flatten := by
  induction t generalizing tail with
  | vertex b => cases view <;> simp [emit,words,headWords,Head.view]
  | join l u r il ir =>
    cases view with
    | quiet => simp [emit,words]
    | clock => simp [emit,words,headWords,Head.view]
    | share w id band left right =>
      rw [emit,il left (.left route),ir right (.right route)]
      simp only [words,List.append_assoc]

theorem children_words {w : ℝ} {l r : Tree} (left : View A (some w) l) (right : View A (some w) r) :
    ((children left right).map (fun x => headWords x.head)).flatten=words left++words right := by
  rw [children,emitted,emitted]
  simp

private theorem empty (t : Tree) (name : Site t→Option A) (absent : ∀x,name x=none) : names t name=[] := by
  induction t with
  | vertex b => simp [names,NativeColdLeaves.listed,absent]
  | join l w r il ir =>
    simp only [names,NativeColdLeaves.listed,List.filterMap_append] at *
    rw [il (name ∘ Site.left) (fun x => absent (.left x)),ir (name ∘ Site.right) (fun x => absent (.right x))]
    rfl

theorem actual (read : Nat→Option A) (reserve : Nat→ℝ) {p : Option ℝ} {t : Tree}
    (view : View A p t) (id lo : Nat) (valid : Valid read reserve id lo view) :
    names t (fun x => read (lo+rank x))=words view := by
  induction view generalizing id lo with
  | quiet t =>
    apply empty t
    intro x
    exact valid _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (OrderedCuts.rank_lt x) _)
  | real b slot row a =>
    simp only [names,NativeColdLeaves.listed,List.filterMap_cons,List.filterMap_nil,rank,Nat.add_zero,valid.2.2,words]
    rfl
  | @clock p l r w pos rad slot band left right il ir =>
    simp only [names,NativeColdLeaves.listed,List.filterMap_append,words]
    have lhs := il (id+1) lo valid.2.2.2.2.1
    have rhs := ir (id+1+NativeClockBlueprint.size l) (lo+rank.lpack l) valid.2.2.2.2.2
    exact congrArg₂ List.append lhs (by simpa only [names,Function.comp_def,rank,Nat.add_assoc] using rhs)
  | @share l r w slot band left right il ir =>
    simp only [names,NativeColdLeaves.listed,List.filterMap_append,words]
    have lhs := il (id+1) lo valid.2.2.1
    have rhs := ir (id+1+NativeClockBlueprint.size l) (lo+rank.lpack l) valid.2.2.2
    exact congrArg₂ List.append lhs (by simpa only [names,Function.comp_def,rank,Nat.add_assoc] using rhs)

variable {V I : Type} {G : OriginalOutput.Graph V ℝ≥0 I} {pts : NativeClockGaps.Anchors A V}
variable (roads : ∀a b,NativeClockGaps.Leg G pts a b)

include roads in
theorem first (read : Nat→Option A) (reserve : Nat→ℝ) {p : Option ℝ} {t : Tree}
    (head : Head A t) {id lo : Nat} (valid : Valid read reserve id lo (head.view (p:=p))) :
    (headWords head).head?=read head.segment.first := by
  have fits : NativeColdGeometry.Fits read lo (lo+rank.lpack t) (some head.segment) := by
    cases head <;> exact NativeColdRegistration.bounds valid
  rw [←head_words head p,←actual read reserve (head.view (p:=p)) id lo valid]
  exact (NativePhysicalReserveTree.first roads t (fun x => read (lo+rank x))).symm.trans
    (NativePhysicalReserveAnchors.first roads t read lo head.segment fits)

include roads in
theorem anchor (read : Nat→Option A) (reserve : Nat→ℝ) {p : Option ℝ} {t : Tree}
    (head : Head A t) {id lo : Nat} (valid : Valid read reserve id lo (head.view (p:=p))) (fallback : A) :
    (headWords head).head?=some (NativePhysicalPackets.anchor read fallback head) := by
  rw [first roads read reserve head valid]
  have fits : NativeColdGeometry.Fits read lo (lo+rank.lpack t) (some head.segment) := by
    cases head <;> exact NativeColdRegistration.bounds valid
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp fits.2.2.2.1
  simp [NativePhysicalPackets.anchor,ha]

end UndirectedSSSP.NativePhysicalPacketStreams
