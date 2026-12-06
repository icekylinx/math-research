import NativeSubatomExteriorBridges
import NativeSubatomClockPhysical

/-! Rebuild one certificate for an exterior-q atom. Keep precisely
the normalized links strictly below q, then append a final bucket
of physical light-input edges and zero attachment links. Union-find
accepts only edges that join previously distinct components. Thus
an arbitrarily expensive old link at a clipped height cannot enter
the new certificate or its preorder walking bill. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryHeaderSource
open scoped NNReal
open NativeMergeHierarchy (Tree Link Arc Class)
open NativeClockGaps (Route Anchors)
open OriginalOutput (Graph)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {k b : Nat} {I J V D : Type}
variable (unit : Fin b→ℝ≥0) (q : ℝ≥0)

def lower (e : Link k I (Fin b)) : Option (Link k (I⊕J) (Fin (b+1))) :=
  if unit e.height<q then some ⟨e.tail,e.head,.inl e.id,e.height.castSucc⟩ else none

def upper (e : Link k J Unit) : Link k (I⊕J) (Fin (b+1)) := ⟨e.tail,e.head,.inr e.id,Fin.last b⟩
def rows (low : List (Link k I (Fin b))) (high : List (Link k J Unit)) := low.filterMap (lower unit q)++high.map upper

def width : Fin (b+1)→ℝ≥0 := Fin.lastCases q unit

theorem volume (low : List (Link k I (Fin b))) (high : List (Link k J Unit)) :
    (rows unit q low high).length≤low.length+high.length := by
  simp only [rows,List.length_append,List.length_map]
  exact Nat.add_le_add_right (List.length_filterMap_le ..) _

variable (low : List (Link k I (Fin b))) (high : List (Link k J Unit))
variable (G : Graph V ℝ≥0 D) (pts : Anchors (Fin k) V)
variable (loFee : I→ℝ≥0) (hiFee : J→ℝ≥0)
abbrev grade := Sum.elim loFee hiFee

theorem priced (qpos : 0<q)
    (small : ∀e∈low,Nonempty (Route G (pts.site e.tail) (pts.site e.head) (loFee e.id)) ∧ 0<unit e.height ∧ loFee e.id<4*unit e.height)
    (light : ∀e∈high,Nonempty (Route G (pts.site e.tail) (pts.site e.head) (hiFee e.id)) ∧ hiFee e.id<2*q)
    (e : Link k (I⊕J) (Fin (b+1))) (mem : e∈rows unit q low high) :
    Nonempty (Route G (pts.site e.tail) (pts.site e.head) (grade loFee hiFee e.id)) ∧
      0<width unit q e.height ∧ width unit q e.height≤q ∧ grade loFee hiFee e.id<4*width unit q e.height := by
  rcases List.mem_append.mp mem with fromLo|fromHi
  · obtain ⟨l,inL,push⟩ := List.mem_filterMap.mp fromLo
    unfold lower at push
    split at push
    next use =>
      obtain rfl := Option.some.inj push
      obtain ⟨route,positive,paid⟩ := small l inL
      simp only [grade,width,Fin.lastCases_castSucc,Sum.elim_inl]
      exact ⟨route,positive,use.le,paid⟩
    next => contradiction
  · obtain ⟨h,inH,rfl⟩ := List.mem_map.mp fromHi
    obtain ⟨route,paid⟩ := light h inH
    simp only [upper,width,Fin.lastCases_last,grade,Sum.elim_inr]
    exact ⟨route,qpos,le_rfl,paid.trans_le (mul_le_mul_of_nonneg_right (by norm_num) zero_le)⟩

theorem connected (reach : ∀x y, Bottleneck.Path (Arc high (fun _ => True)) x y) (x y : Fin k) :
    Class (NativeIntegerRouting.state (rows unit q low high)) (fun _ => True) x y := by
  rw [NativeIntegerRouting.state,NativeIntegerMerge.exact _ _ NativeIntegerRouting.ascending _ (fun _ h => h)]
  apply Bottleneck.Path.mono ?_ (reach x y)
  rintro u v ⟨e,mem,_,link⟩
  exact ⟨upper e,List.mem_append_right _ (List.mem_map_of_mem mem),trivial,link.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)⟩

variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "F" => NativeSubatomExteriorBridges.bridges es conn s j ()
local notation "site" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "fee" => NativeSubatomScaleSource.fee es conn s j
local notation "topfee" => NativeSubatomExteriorBridges.fee es conn s j
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "G0" => OriginalSSSP.Graph es
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "ids" => (Fin B⊕(Fin m⊕Fin K))

def source (q : ℝ≥0) := rows U q E F
local notation "src" => source es conn s j C pos
theorem actual (q : ℝ≥0) (qpos : 0<q) (light : ∀i,(es.get i).weight<2*q) (e : Link K ids (Fin (B+1))) (mem : e∈src q) :
    Nonempty (Route G0 ((site).site e.tail) ((site).site e.head) (grade fee topfee e.id)) ∧
      0<width U q e.height ∧ width U q e.height≤q ∧ grade fee topfee e.id<4*width U q e.height := by
  apply priced U q E F G0 site fee topfee qpos _ _ e mem
  · intro l inL
    obtain ⟨walk,positive,paid⟩ := NativeSubatomClockPhysical.source es conn s j C pos l inL
    exact ⟨walk,positive,by exact_mod_cast paid⟩
  · intro h inH
    exact ⟨NativeSubatomExteriorBridges.leg es conn s j () h inH,NativeSubatomExteriorBridges.bound es conn s j () q qpos light h inH⟩

theorem joined (q : ℝ≥0) (x y : Fin K) : Class (NativeIntegerRouting.state (src q)) (fun _ => True) x y :=
  connected U q E F (NativeSubatomExteriorBridges.connected es conn s j ()) x y

end UndirectedSSSP.NativeOrdinaryHeaderSource
