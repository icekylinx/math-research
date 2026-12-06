import NativeShortCodes
import NativeShortForest
import NativePaddedGrids

/-! Materialize the sparse comparison forest as a numbered short-exponent
mesh. Integer flags exclude unused fields of the bounded direct-address
table. Every positive component contains a listed paid origin, including
components consisting of one root and no predecessor rows. -/
noncomputable section
namespace UndirectedSSSP.NativeShortMesh
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShortCodes (address)
open NativeShortProgram (Node price origins)
open NativeShortForest (rows Step Reaches)
open NativeNearComponents (Input block)
open Bottleneck (Path)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => NativeShortCodes.size q
local notation "M" => (rows q).length
local notation "id" => address q

def occupied : List (Fin V) :=
  (origins q).map (id)++(rows q).flatMap (fun e => [id e.1,id e.2])

def weights :=
  let seen := MSTTreeBuilder.flagIds V (occupied q)
  Vector.ofFn (fun i => if seen.get i then price q ((address q).symm i) else 0)

theorem weight (x : Node q) (used : id x∈occupied q) : (weights q).get (id x)=price q x := by
  have test : (MSTTreeBuilder.flagIds V (occupied q)).get (id x)=true := (MSTTreeBuilder.flagged _ _).mpr used
  change (Vector.ofFn _).get (id x)=_
  rw [show (Vector.ofFn _).get (id x)=_ from Vector.getElem_ofFn (id x).isLt]
  change (if (MSTTreeBuilder.flagIds V (occupied q)).get (id x)=true then price q ((address q).symm (id x)) else 0)=_
  rw [ite_eq_left test,Equiv.symm_apply_apply]

theorem live {i : Fin V} (pos : 0<(weights q).get i) : i∈occupied q := by
  by_contra absent
  have unset : ¬(MSTTreeBuilder.flagIds V (occupied q)).get i=true := fun b => absent ((MSTTreeBuilder.flagged _ _).mp b)
  change 0<(Vector.ofFn _).get i at pos
  rw [show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt] at pos
  change 0<(if (MSTTreeBuilder.flagIds V (occupied q)).get i=true then price q ((address q).symm i) else 0) at pos
  rw [ite_eq_right unset] at pos; exact pos.false

private theorem root_slot {a : Node q} (h : a∈origins q) : id a∈occupied q := List.mem_append_left _ (List.mem_map.mpr ⟨a,h,rfl⟩)
private theorem edge_slots {a b : Node q} (h : Step q a b) : id a∈occupied q ∧ id b∈occupied q :=
  ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a,b),h,List.mem_cons_self⟩),
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a,b),h,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩

def edges : OriginalSSSP.Edges V M :=
  let rows := (rows q).toArray.toVector
  rows.map (fun e => ⟨id e.1,id e.2,0⟩)

def exponent (n : Nat) := 22+Accounting.L n
def mesh : Input V M := ⟨edges q,weights q,Vector.replicate _ false,exponent N⟩
local notation "I" => mesh q

theorem positive_exponent : 0<(I).exponent := Nat.add_pos_left (by decide) _

theorem factor (n : Nat) : NativeShortProgram.factor n≤(2:ℝ≥0)^exponent n := by
  apply max_le
  · exact (by norm_num : (4194304:ℝ≥0)=2^22).le.trans (pow_le_pow_right₀ (by norm_num) (by unfold exponent; omega))
  · have value : ((2*(NativeRadialCompiler.parameters n).block:Nat):ℝ≥0)=(2:ℝ≥0)^(Accounting.L n+1) := by
      change ((2*(2^(Accounting.L n)):Nat):ℝ≥0)=_
      push_cast; rw [pow_succ,mul_comm]
    exact value.le.trans (pow_le_pow_right₀ (by norm_num) (by unfold exponent; omega))

theorem adjacent {a b : Node q} (used : Step q a b) (positive : 0<price q a) :
    block (I) (id a)=block (I) (id b) := by
  obtain ⟨i,record⟩ := List.mem_iff_get.mp used
  have entry : (edges q).get i=⟨id a,id b,0⟩ := by
    have read : (edges q).get i=⟨id ((rows q).get i).1,id ((rows q).get i).2,0⟩ := by
      unfold edges
      rw [show (Vector.map _ _).get i=_ from Vector.getElem_map _ i.isLt]
      rfl
    rw [read,record]
  obtain ⟨lo,hi⟩ := NativeShortForest.short q used
  have pb : 0<price q b := by
    by_contra! z
    rw [z.antisymm zero_le,mul_zero] at lo; exact positive.not_ge lo
  have within : NativeShortProgram.factor N≤(NativeNearComponents.k (I))^2 := by
    exact (factor N).trans (by
      change (2:ℝ≥0)^exponent N≤((2:ℝ≥0)^exponent N)^2
      simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ≥0)≤2)) (by decide : 1≤2))
  apply NativeNearComponents.adjacent (I)
  apply (NativeNearComponents.directed (I) _ _).mpr
  have marked : ((I).macros).get i=false := Vector.getElem_replicate _
  refine ⟨i,⟨(edges q).get i,rfl,rfl,Or.inl ⟨congrArg OriginalOutput.Edge.left entry,congrArg OriginalOutput.Edge.right entry⟩⟩,marked,?_⟩
  obtain ⟨addressA,addressB⟩ := edge_slots q used
  change 0<(weights q).get (id a) ∧ 0<(weights q).get (id b) ∧ (weights q).get (id a)≤(NativeNearComponents.k (I))^2*(weights q).get (id b) ∧ (weights q).get (id b)≤(NativeNearComponents.k (I))^2*(weights q).get (id a)
  rw [weight q a addressA,weight q b addressB]
  exact ⟨positive,pb,lo.trans (mul_le_mul_of_nonneg_right within zero_le),hi.trans (mul_le_mul_of_nonneg_right within zero_le)⟩

theorem exits {a : Node q} (accessible : Reaches q a) (pos : 0<price q a) :
    ∃b∈origins q,block (I) (id a)=block (I) (id b) := by
  obtain ⟨b,funded,path⟩ := accessible
  refine ⟨b,funded,?_⟩
  clear funded
  induction path with
  | nil => rfl
  | @cons a c b e _ ih =>
    have p : 0<price q c := by
      by_contra! z
      have cap := (NativeShortForest.short q e).1
      rw [z.antisymm zero_le,mul_zero] at cap; exact pos.not_ge cap
    exact (adjacent q e pos).trans (ih p)

theorem active_origin (i : Fin V) (pos : 0<(weights q).get i) :
    ∃a∈origins q,block (I) i=block (I) (id a) := by
  rcases List.mem_append.mp (live q pos) with root|edge
  · obtain ⟨a,found,rfl⟩ := List.mem_map.mp root
    exact ⟨a,found,rfl⟩
  · obtain ⟨⟨a,b⟩,used,within⟩ := List.mem_flatMap.mp edge
    obtain ⟨atA,atB⟩ := edge_slots q used
    rcases List.mem_cons.mp within with rfl|last
    · rw [weight q a atA] at pos
      exact exits q (NativeShortForest.source_connected q used pos) pos
    · obtain rfl := List.mem_singleton.mp last
      rw [weight q b atB] at pos
      have pa : 0<price q a := by
        by_contra! z
        have cap := (NativeShortForest.short q used).2
        rw [z.antisymm zero_le,mul_zero] at cap; exact pos.not_ge cap
      obtain ⟨x,paid,here⟩ := exits q (NativeShortForest.source_connected q used pa) pa
      exact ⟨x,paid,(adjacent q used pa).symm.trans here⟩

theorem positive_count : (NativePaddedGrids.positives (I)).card≤(origins q).length := by
  let label (a : Node q) := block (I) (id a)
  have cover : NativePaddedGrids.positives (I)⊆((origins q).map label).toFinset := by
    intro c counted
    have positive := (Finset.mem_filter.mp counted).2
    obtain ⟨a,funded,here⟩ := active_origin q (NativeNearComponents.minimum (I) c) positive
    have same := (NativeNearComponents.minimum_spec (I) c).1
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,funded,here.symm.trans same⟩)
  exact (Finset.card_le_card cover).trans ((List.toFinset_card_le _).trans_eq (List.length_map _))

theorem envelope_at (x : Fin N) (pos : 0<NativeShellLinks.envelope q x) :
    (weights q).get (id (.wide x))=NativeShellLinks.envelope q x := by
  obtain ⟨_,paid,path⟩ := NativeShortForest.envelope_connected q x pos
  apply weight
  cases path with
  | nil => exact root_slot q paid
  | cons e _ => exact (edge_slots q e).1

end UndirectedSSSP.NativeShortMesh
