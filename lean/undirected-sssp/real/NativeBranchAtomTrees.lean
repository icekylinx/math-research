import NativeBranchDispatch

/-! Every priced atom of the general rooted dispatcher has an actual
spanning tree of rows cheaper than twice its outer unit. Its nonroot
members lie in one root-deleted MST branch. This supplies the cap tree
and size bound required by the ordinary persistent evaluator. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchAtomTrees
open scoped NNReal
open NativeSmallBranchInput (Input Step)
open NativeBranchDispatch (flags Atom atom internal)
open NativeSmallBranchMetrics (Branch)
open LocalArms (Uses)
open Bottleneck (Path)
set_option quotPrecheck false
variable {n m h : Nat} (P : Input n m h)
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "win" => (NativeBranchWindows.windows G).get
local notation "rad" => NativeSmallBranchMetrics.radius P
local notation "len" => NativeSmallBranchMetrics.length P

private theorem at_source : rad P.source=0 := by
  obtain ⟨loc,_,_,_,trail,_⟩ := NativeSmallBranchMetrics.traced P P.source
  have none {r vs ds} (t : ReferenceFineMetrics.Trail P.edges P.retained (NativeSmallBranchMetrics.mark P) r vs ds)
      (start : r.item.record.site=P.source) : r.radius=0 := by
    cases t with
    | root => rfl
    | @step prev vs ds y i _ _ _ absent =>
      change y=P.source at start
      exact False.elim ((by simpa [NativeSmallBranchMetrics.mark] using absent : y≠P.source) start)
  exact none trail loc

def treeRows := P.retained.filter (flags P).get

private theorem budget {x y : Fin n} {i : Fin m} (edge : Uses P.edges x i y) (yes : (flags P).get i=true) :
    rad x=rad y ∧ (win x).low=(win y).low ∧ x≠P.source ∧ y≠P.source := by
  have low := (internal P edge).mp yes
  have cheap : (P.edges.get i).weight<max (rad x) (rad y) :=
    (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0)≤16)).trans_lt (low.trans_le (max_le_max
      (NativeBranchWindows.low_le G x) (NativeBranchWindows.low_le G y)))
  have eq : rad x=rad y := by
    by_contra diff
    exact cheap.not_ge ((NativeBranchCalendarGeometry.ofInput P).change edge diff)
  have co := (NativeBareComponents.connected P.edges (flags P) x y).mpr (.cons ⟨i,edge,yes⟩ (.nil _))
  have cc := (NativeBranchDispatch.region P co).1
  have pos : 0<rad x := by
    rw [←eq,max_self] at cheap
    exact zero_le.trans_lt cheap
  have away {v : Fin n} (p : 0<rad v) : v≠P.source := fun same => by rw [same,at_source] at p; exact (lt_irrefl _ p)
  exact ⟨eq,(NativeBranchWindows.equal_units G cc eq).1,away pos,away (eq ▸ pos)⟩

theorem replace {x y : Fin n} {i : Fin m} (edge : Uses P.edges x i y) (yes : (flags P).get i=true) :
    Path (fun a b => ∃j∈treeRows P,Uses P.edges a j b ∧ a≠P.source ∧ b≠P.source) x y := by
  let w := (P.edges.get i).weight
  let top := (win x).low
  have bound : 16*w<top := by
    have prev := (internal P edge).mp yes
    rw [←(budget P edge yes).2.1,max_self] at prev
    exact prev
  have route := NativeSmallBranchTree.threshold P (bound:=w) (Path.cons ⟨i,edge,le_rfl⟩ (.nil y))
  have lift {u v : Fin n} (p : Path (Step P.edges P.retained (·≤w)) u v) (same : (win u).low=top) :
      Path (fun a b => ∃j∈treeRows P,Uses P.edges a j b ∧ a≠P.source ∧ b≠P.source) u v := by
    induction p with
    | nil => exact .nil _
    | @cons a b c first _ ih =>
      obtain ⟨j,kept,inc,le⟩ := first
      have low : 16*(P.edges.get j).weight<(win a).low := by
        rw [same]; exact (mul_le_mul_of_nonneg_left le (by norm_num)).trans_lt bound
      have take_ := (internal P inc).mpr (low.trans_le (le_max_left _ _))
      obtain ⟨_,width,away,away'⟩ := budget P inc take_
      exact .cons ⟨j,List.mem_filter.mpr ⟨kept,take_⟩,inc,away,away'⟩ (ih (width.symm.trans same))
  exact lift route rfl

theorem spanning {x y : Fin n} : atom P x=atom P y ↔
    Path (fun a b => ∃j∈treeRows P,Uses P.edges a j b ∧ a≠P.source ∧ b≠P.source) x y := by
  rw [atom,NativeBareComponents.connected]
  constructor
  · intro path
    induction path with
    | nil => exact .nil _
    | cons e _ ih => obtain ⟨i,use_,yes⟩ := e; exact (replace P use_ yes).append ih
  · exact fun path => path.mono (fun ⟨i,stored,inc,_⟩ => ⟨i,inc,(List.mem_filter.mp stored).2⟩)

theorem volume (a : Atom P) : ((NativeBareComponents.groups P.edges (flags P)).get a).length<max 2 h := by
  let base := NativeBranchDispatch.representative P a
  let group := (NativeBareComponents.groups P.edges (flags P)).get a
  have head : atom P base=a := (NativeRadialSCC.valid _).root a
  have path {x} (present : x∈group) : Path (Branch P) base x := by
    have eq := (NativeBareComponents.group_at P.edges (flags P) a x).mp present
    exact ((spanning P).mp (head.trans eq.symm)).mono (fun ⟨j,held,inc,u,v⟩ => ⟨⟨j,(List.mem_filter.mp held).1,inc,trivial⟩,u,v⟩)
  have nd : group.Nodup := NativeBareComponents.unique P.edges _ a
  by_cases root : base=P.source
  · have single : group⊆[base] := by
      intro x hit
      have route := path hit
      cases route with
      | nil => simp
      | cons e _ => exact False.elim (e.2.1 root)
    exact (nd.length_le_of_subset single).trans_lt (by simp)
  · obtain ⟨xs,small,all⟩ := P.branch base root
    exact (nd.length_le_of_subset (l₂:=xs) (fun _ hit => all _ (path hit))).trans_lt (small.trans_le (le_max_right _ _))

end UndirectedSSSP.NativeBranchAtomTrees
