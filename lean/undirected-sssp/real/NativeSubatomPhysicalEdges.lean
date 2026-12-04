import NativeSubatomMergeCuts
import NativeClockGaps

/-! Decode every local merge record to its original physical edge, or
to the zero move between two copies of the same original site.
Inherited arm receipts keep the physical child's own edge even when
the price came from a different event. The endpoint and length are
both suitable for the subtree's certificate forest and reserve. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomPhysicalEdges
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomMergeEdges (Point Origin Event events site)
open NativeSubatomGateRows (E originals)
open NativeWideBlocks (decode price)
open LocalArms (Uses)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false

def handle : Origin n m (E es conn s j)→Option (Fin m) :=
  let raw := originals es conn s j
  fun id => match id with
  | .inside i => (raw.get i).id
  | .state _ => none
  | .corridor i | .arm i _ => some i

def length (id : Origin n m (E es conn s j)) :=
  (handle es conn s j id).elim 0 (fun i => (es.get i).weight)

def Certified (r : Event es conn s j) :=
  match handle es conn s j r.id with
  | none => site r.tail=site r.head
  | some i => Uses es (site r.tail) i (site r.head)

theorem physical (r : Event es conn s j) (mem : r∈events es conn s j) :
    Certified es conn s j r ∧ length es conn s j r.id≤r.height := by
  rw [NativeSubatomMergeEdges.sources] at mem
  simp only [List.mem_append,List.mem_map] at mem
  rcases mem with (((⟨i,_,rfl⟩|⟨g,ing,rfl⟩)|⟨c,inc,rfl⟩)|⟨t,int_,rfl⟩)
  · let a := (originals es conn s j).get i
    have ordinary : a∈NativeSubatomGateRows.ordinary es conn s j := List.get_mem _ i
    have geom := NativeSubatomGateGeometry.physical es conn s j a (List.mem_filter.mp ordinary).1
    simp only [Certified,NativeSubatomMergeEdges.inner,handle,length,NativeSubatomGateRows.get,site,
      NativeSubatomMergeEdges.real,Fin.addCases_left,NativeWideBlocks.decode_index]
    change (match a.id with | none => a.tail.site=a.head.site | some k => Uses es a.tail.site k a.head.site) ∧ price es a≤price es a
    refine ⟨?_,le_rfl⟩
    rcases geom with ⟨id,same⟩|⟨k,id,inc⟩
    · rw [id];exact same
    · rw [id];exact inc
  · obtain ⟨same,_⟩ := (ReferenceShadows.gate_link_iff _ _ g).mp ing
    exact ⟨by simpa only [Certified,NativeSubatomMergeEdges.gate,handle,site,NativeSubatomMergeEdges.real,
      NativeSubatomMergeEdges.shadow,Fin.addCases_left,Fin.addCases_right,id_eq] using same.symm,zero_le⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp inc
    simp only [Certified,NativeSubatomMergeEdges.corridor,handle,length,Option.elim_some,site,NativeSubatomMergeEdges.shadow,Fin.addCases_right,id_eq,le_refl,and_true]
    exact ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨inc,pay,_⟩ := NativeSubatomShadowLinks.physical es conn s j int_
    simpa only [Certified,NativeSubatomMergeEdges.arm,handle,length,Option.elim_some,site,NativeSubatomMergeEdges.shadow,Fin.addCases_right,id_eq] using And.intro inc pay

theorem lipschitz {D : Fin n→ℝ} (edge : ∀{i x y},Uses es x i y → |D x-D y|≤((es.get i).weight:ℝ))
    (r : Event es conn s j) (mem : r∈events es conn s j) :
    |D (site r.tail)-D (site r.head)|≤(length es conn s j r.id:ℝ) := by
  have geom := (physical es conn s j r mem).1
  unfold Certified at geom
  unfold length
  cases val_ : handle es conn s j r.id with
  | none => rw [val_] at geom; simp [geom]
  | some i => rw [val_] at geom;exact edge geom

def anchors : NativeClockGaps.Anchors (Point n) (Fin n) := ⟨site,fun _ => 0⟩

def route (r : Event es conn s j) (mem : r∈events es conn s j) :
    NativeClockGaps.Route (OriginalSSSP.Graph es) (site r.tail) (site r.head) (length es conn s j r.id) := by
  have geom := (physical es conn s j r mem).1
  unfold Certified at geom
  unfold length
  cases val_ : handle es conn s j r.id with
  | none =>
    rw [val_] at geom
    rw [geom]
    exact .point _
  | some i =>
    rw [val_] at geom
    exact .edge i _ geom

def leg (r : Event es conn s j) (mem : r∈events es conn s j) :
    NativeClockGaps.Leg (OriginalSSSP.Graph es) anchors r.tail r.head :=
  ⟨length es conn s j r.id,route es conn s j r mem,0,by simp [anchors]⟩

theorem cost (r : Event es conn s j) (mem : r∈events es conn s j) :
    (leg es conn s j r mem).cost=(length es conn s j r.id:ℝ) := by simp [leg,NativeClockGaps.Leg.cost]

end UndirectedSSSP.NativeSubatomPhysicalEdges
