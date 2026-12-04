import NativeSubatomScaleSource

/-! Cap ordinary source heights before normalizing them for an exterior
width. The original physical bridge length and identity survive.
When each input bridge is below twice the exterior width, both the
local metric-charge inequality and the linear clock ledger survive
clipping, and every subsequently selected unit is at most that width. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomExteriorCap
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric)
open NativeScaleMass (Ordered Below)
variable {n : Nat} {I : Type*} (q : ℝ≥0) (positive : 0<q)

def clip (h : Metric) : Metric :=
  ⟨min h.height (q:ℝ),lt_min h.positive (by exact_mod_cast positive),h.length⟩

def tree : Tree n I Metric→Tree n I Metric
  | .leaf x => .leaf x
  | .join l e r => .join (tree l) ⟨e.tail,e.head,e.id,clip q positive e.height⟩ (tree r)

theorem links (t : Tree n I Metric) : (tree q positive t).links=t.links.map (fun e => ⟨e.tail,e.head,e.id,clip q positive e.height⟩) := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp [tree,Tree.links,il,ir,List.map_append]

theorem leaves (t : Tree n I Metric) : (tree q positive t).leaves=t.leaves := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp only [tree,Tree.leaves,il,ir]

theorem below (t : Tree n I Metric) (h : Metric) (ok : Below t h.height) : Below (tree q positive t) (clip q positive h).height := by
  intro v saved
  cases t with
  | leaf => contradiction
  | join l e r =>
    obtain rfl := Option.some.inj saved
    exact min_le_min (ok _ rfl) le_rfl

theorem ordered (t : Tree n I Metric) (old : Ordered t) : Ordered (tree q positive t) := by
  induction t with
  | leaf => trivial
  | join l e r il ir => exact ⟨below q positive l e.height old.1,below q positive r e.height old.2.1,il old.2.2.1,ir old.2.2.2⟩

theorem payment (t : Tree n I Metric) (local_ : ∀e∈t.links,(e.height.length:ℝ)≤2*e.height.height)
    (physical : ∀e∈t.links,e.height.length≤2*q) (e : Link n I Metric) (mem : e∈(tree q positive t).links) :
    (e.height.length:ℝ)≤2*e.height.height := by
  rw [links] at mem
  obtain ⟨a,inside,rfl⟩ := List.mem_map.mp mem
  change (a.height.length:ℝ)≤2*min a.height.height (q:ℝ)
  rcases le_total a.height.height (q:ℝ) with lo|hi
  · rw [min_eq_left lo];exact local_ a inside
  · rw [min_eq_right hi];exact_mod_cast physical a inside

theorem bounded (t : Tree n I Metric) (old : Ordered t) (C : Nat) (reserve : 0<C) (e : Link n I ℝ)
    (used : e∈(NativeScaleClocks.clocks (NativeScaleMass.native C reserve (tree q positive t))).links) : e.height≤(q:ℝ) := by
  obtain ⟨a,member,_,_,_,lo,_⟩ := NativeSubatomScaleSource.original (NativeScaleDivergence.raw C reserve _ (ordered q positive t old)) e used
  rw [links] at member
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp member
  exact lo.trans (min_le_right _ _)

theorem charged (t : Tree n I Metric) (old : Ordered t) (local_ : ∀e∈t.links,(e.height.length:ℝ)≤2*e.height.height)
    (physical : ∀e∈t.links,e.height.length≤2*q) (C : Nat) (reserve : 0<C) :
    let installed := NativeScaleMass.native C reserve (tree q positive t)
    NativeScaleClocks.allowance none installed≤(3+12*(C:ℝ))*t.links.length ∧
      ((NativeScaleSetup.growWork installed+NativeScaleSetup.downWork installed:Nat):ℝ)≤(3+96*(C:ℝ))*t.links.length := by
  have ord := ordered q positive t old
  have paid := payment q positive t local_ physical
  have span := NativeScaleClocks.reserve C reserve 2 (by norm_num) _ ord paid
  have setup := NativeScaleSetup.comparisons C reserve 2 (by norm_num) _ ord paid
  rw [links,List.length_map] at span setup
  exact ⟨by linarith,by linarith⟩

open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "F" => NativeSubatomPositiveCertificate.forest es conn s j
local notation "fee" => NativeSubatomScaleSource.fee es conn s j

theorem actual_fee (small : ∀i,(es.get i).weight≤2*q) (t) (mem : t∈F) (a : Link _ _ Metric) (used : a∈t.links) :
    a.height.length≤2*q := by
  rw [(NativeSubatomScaleSource.price es conn s j t mem a used).1]
  unfold NativeSubatomScaleSource.fee NativeSubatomPhysicalEdges.length
  cases NativeSubatomPhysicalEdges.handle es conn s j _ with
  | none => exact zero_le
  | some i => exact small i

theorem atom (small : ∀i,(es.get i).weight≤2*q) (C : Nat) (reserve : 0<C) (t) (mem : t∈F) :
    let normalized := NativeScaleMass.native C reserve (tree q positive t)
    (∀a∈(NativeScaleClocks.clocks normalized).links,a.height≤(q:ℝ)) ∧
      NativeScaleClocks.allowance none normalized≤(3+12*(C:ℝ))*t.links.length ∧
      ((NativeScaleSetup.growWork normalized+NativeScaleSetup.downWork normalized:Nat):ℝ)≤(3+96*(C:ℝ))*t.links.length := by
  have ord := NativeSubatomPositiveCertificate.ordered es conn s j t mem
  exact ⟨bounded q positive t ord C reserve,charged q positive t ord
    (fun e h => (NativeSubatomScaleSource.price es conn s j t mem e h).2) (actual_fee q es conn s j small t mem) C reserve⟩

end UndirectedSSSP.NativeSubatomExteriorCap
