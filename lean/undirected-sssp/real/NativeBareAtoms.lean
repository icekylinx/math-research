import NativeBareWindows

/-! The fine bare atom pass keeps exactly those physical rows lighter
than twice the larger endpoint cell width. It computes each actual
local roster, retains its physical small-edge spanning rows, and proves
that every other edge can only deliver into a later cell. -/
noncomputable section
namespace UndirectedSSSP.NativeBareAtoms

open scoped NNReal
open LocalArms (Uses)
open Bottleneck (Path)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "bare" => (F).bare
local notation "E" => NativeBareMetrics.rows out eta positive limit nonzero
local notation "rad" => NativeBarePriceEdges.radius out eta positive limit nonzero
local notation "len" => NativeBarePriceEdges.length out eta positive limit nonzero
local notation "comp" => NativeBareComponents.comparisonAt out eta positive limit nonzero
local notation "win" => (NativeBareWindows.windows out eta positive limit nonzero).get
local notation "kept" => NativeBareCorridors.handles out eta positive limit nonzero

def internal :=
  let data := NativeBareWindows.windows out eta positive limit nonzero
  (E).map (fun e => decide (NativeNearComponents.twice 4 e.weight<max (data.get e.left).low (data.get e.right).low))
local notation "flags" => internal out eta positive limit nonzero

theorem selected {x y : Fin Q} {i} (edge : Uses bare x i y) :
    (flags).get i=true ↔ 16*((bare).get i).weight<max (win x).low (win y).low := by
  obtain ⟨r,read,_,ways⟩ := edge
  obtain rfl := Option.some.inj read
  unfold internal
  rw [NativeBareMetrics.rows_eq,show ((_ : Vector _ _).map _).get i=_ from Vector.getElem_map _ i.isLt,NativeNearComponents.twice_eq,decide_eq_true_eq]
  change 2^4*((bare).get i).weight<max (win ((bare).get i).left).low (win ((bare).get i).right).low ↔ _
  rcases ways with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · norm_num
  · rw [max_comm (win y).low]; norm_num

def partition := NativeBareComponents.partition (E) flags
abbrev Atom := Fin (partition out eta positive limit nonzero).1
abbrev atom (x : Fin Q) := (partition out eta positive limit nonzero).2.owner.get x
local notation "owner" => atom out eta positive limit nonzero
def roster := NativeBareComponents.groups (E) flags
local notation "entries" => roster out eta positive limit nonzero

theorem member (a : Atom out eta positive limit nonzero) (x : Fin Q) : x∈(entries).get a ↔ owner x=a :=
  NativeBareComponents.group_at (E) flags a x

theorem connected (x y : Fin Q) : owner x=owner y ↔ Path (NativeBareComponents.Step bare flags) x y := by
  apply (NativeBareComponents.connected (E) flags x y).trans
  rw [NativeBareMetrics.rows_eq]

theorem plateau {x y : Fin Q} {i} (edge : Uses bare x i y) (registered : (flags).get i=true) :
    rad x=rad y ∧ comp x=comp y ∧ (win x).low=(win y).low ∧ (win x).lowRank=(win y).lowRank ∧
      Path (NativeBareBranches.Edge out eta positive limit nonzero) x y := by
  have low := (selected out eta positive limit nonzero edge).mp registered
  have bill : ((bare).get i).weight<max (rad x) (rad y) :=
    (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0)≤16)).trans_lt (low.trans_le (max_le_max (NativeBareWindows.low_le out eta positive limit nonzero x)
      (NativeBareWindows.low_le out eta positive limit nonzero y)))
  have eq : rad x=rad y := by
    by_contra h
    exact bill.not_ge (NativeBarePriceEdges.change out eta positive limit nonzero edge h)
  have cheap : ((bare).get i).weight<rad x := by simpa only [←eq,max_self] using bill
  have dominates (x : Fin Q) : rad x≤16*len x := (NativeBarePriceEdges.span out eta positive limit nonzero x).1.trans
    (le_mul_of_one_le_left' (by norm_num))
  have cc := (NativeBareComponents.comparison_exact out eta positive limit nonzero x y).mpr
    (.cons ⟨i,edge,eq ▸ dominates y,eq ▸ dominates x⟩ (.nil _))
  have same := NativeBareWindows.equal_units out eta positive limit nonzero cc eq
  exact ⟨eq,cc,same.1,same.2,(NativeBarePriceEdges.cheaper out eta positive limit nonzero edge cheap).2⟩

theorem agrees {x y : Fin Q} (same : owner x=owner y) :
    rad x=rad y ∧ comp x=comp y ∧ (win x).low=(win y).low ∧ (win x).lowRank=(win y).lowRank ∧
      Path (NativeBareBranches.Edge out eta positive limit nonzero) x y := by
  have route := (connected out eta positive limit nonzero x y).mp same
  clear same
  induction route with
  | nil => exact ⟨rfl,rfl,rfl,rfl,.nil _⟩
  | cons edge _ ih =>
    obtain ⟨i,e,yes⟩ := edge
    obtain ⟨a,b,c,d,r⟩ := plateau out eta positive limit nonzero e yes
    exact ⟨a.trans ih.1,b.trans ih.2.1,c.trans ih.2.2.1,d.trans ih.2.2.2.1,r.append ih.2.2.2.2⟩

theorem small (a : Atom out eta positive limit nonzero) : ((entries).get a).length<ReferencePivots.cap n := by
  let x := (partition out eta positive limit nonzero).2.roots.get a
  have hx : owner x=a := (NativeRadialSCC.valid _).root a
  apply NativeBareVolume.bounded out eta positive limit nonzero x _ (NativeBareComponents.unique (E) flags a)
  intro y listed
  have eq : owner x=owner y := hx.trans ((member out eta positive limit nonzero a y).mp listed).symm
  exact (agrees out eta positive limit nonzero eq).2.2.2.2

def treeRows := (kept).filter (flags).get
local notation "tree" => treeRows out eta positive limit nonzero

theorem replacement {x y : Fin Q} {i} (edge : Uses bare x i y) (inside : (flags).get i=true) :
    Path (fun u v => ∃j∈tree,Uses bare u j v) x y := by
  let first := (win x).low
  have eq := (plateau out eta positive limit nonzero edge inside).2.2.1
  have cheap : 16*((bare).get i).weight<first := by
    simpa only [←eq,max_self] using (selected out eta positive limit nonzero edge).mp inside
  let allow : ℝ≥0 → Prop := fun z => 16*z<first
  have route := (NativeBareCorridors.threshold out eta positive limit nonzero allow
    (fun le low => lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ≥0)≤16)) low) x y).mpr (.cons ⟨i,edge,cheap⟩ (.nil _))
  have lift {a b} (path : Path (NativeBareCorridors.Step out eta positive limit nonzero allow) a b) (same : (win a).low=first) :
      Path (fun u v => ∃j∈tree,Uses bare u j v) a b := by
    induction path with
    | nil => exact .nil _
    | @cons a v z part _ ih =>
      obtain ⟨j,keep,e,low⟩ := part
      have tiny : 16*((bare).get j).weight<(win a).low := same ▸ low
      have sel := (selected out eta positive limit nonzero e).mpr (tiny.trans_le (le_max_left _ _))
      have eq := (plateau out eta positive limit nonzero e sel).2.2.1
      exact .cons ⟨j,List.mem_filter.mpr ⟨keep,sel⟩,e⟩ (ih (eq.symm.trans same))
  exact lift route rfl

/-- These are the supplied physical rows for capping the ordered hierarchy
of the induced atom. Each edge has actual cost below twice its width. -/
theorem spanning (x y : Fin Q) : owner x=owner y ↔ Path (fun u v => ∃j∈tree,Uses bare u j v) x y := by
  rw [connected]
  constructor
  · intro p
    induction p with
    | nil => exact .nil _
    | cons e _ ih =>
      obtain ⟨i,inc,good⟩ := e
      exact (replacement out eta positive limit nonzero inc good).append ih
  · exact fun p => p.mono (fun ⟨i,h,inc⟩ => ⟨i,inc,(List.mem_filter.mp h).2⟩)

theorem between {x y : Fin Q} {i} (edge : Uses bare x i y) (different : owner x≠owner y) :
    (win x).low+(win y).low≤32*((bare).get i).weight := by
  have no : ¬(flags).get i=true := fun yes => different ((connected out eta positive limit nonzero x y).mpr (.cons ⟨i,edge,yes⟩ (.nil _)))
  have h := le_of_not_gt (fun low => no ((selected out eta positive limit nonzero edge).mpr low))
  calc _ ≤ 16*((bare).get i).weight+16*((bare).get i).weight := add_le_add ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)
       _ = _ := by ring

end UndirectedSSSP.NativeBareAtoms
