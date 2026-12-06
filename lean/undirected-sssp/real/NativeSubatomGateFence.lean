import NativeSubatomEventStream

/-! Local repairs of the global order are confined to their block.
Before its first shared attachment, a private block has finished all
edges through H. In an aligned block only the exact sub-cutoff pieces
are preassembled. Each actual shared gate pays this entire local bound
at its true endpoint. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomGateFence
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBlockRadii (Block owner base)
open NativeSubatomBlockWindows (Mode maxima)
open NativeSubatomMergeEdges (Point)
open NativeSubatomMeshCut (cuts)
open NativeLocalGatePass (Price)
open ReferenceGateWindows (Windows GlobalPred)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "B" => Block es conn s j
local notation "cls" => NativeSubatomBlockWindows.modes es conn s j
local notation "g" => NativeSubatomBandGrid.grid es conn s j
local notation "cut" => cuts es conn s j
local notation "H" => maxima es conn s j

def limit (c : B) : ℝ≥0 :=
  match (cls).get c with
  | .zero => 0
  | .isolated => (H).get c
  | .aligned _ => (cut).get c

def ceiling : Point n→ℝ≥0 := Fin.addCases (fun x => limit es conn s j (owner es conn s j x)) (fun _ => 0)

def Awake (c : B) (h : ℝ≥0) : Prop :=
  match (cls).get c with
  | .zero => True
  | .isolated => (H).get c<h
  | .aligned _ => (cut).get c≤h

def Active (h : ℝ≥0) : Point n→Prop :=
  Fin.addCases (fun x => Awake es conn s j (owner es conn s j x) h) (fun _ => True)

theorem active_mono {h t : ℝ≥0} (le : h≤t) (x : Point n) : Active es conn s j h x → Active es conn s j t x := by
  refine Fin.addCases (fun a => ?_) (fun _ => by simp only [Active,Fin.addCases_right,imp_self]) x
  simp only [Active,Fin.addCases_left,Awake]
  cases (cls).get (owner es conn s j a) with
  | zero => exact id
  | isolated => exact fun k => k.trans_le le
  | aligned i => exact fun k => k.trans le

theorem mono {k : Nat} (w : Windows k) {a b : ℝ≥0} (ord : a≤b) {i j : Nat} (first : GlobalPred w i a)
    (last : GlobalPred w j b) : i≤j ∧ w.value i≤w.value j := by
  have left : i<w.values.size := by have h := first.1;omega
  have right : j<w.values.size := by have h := last.1;omega
  have le : i≤j := last.2.2.2 ⟨i,left⟩ (first.2.1.trans ord)
  refine ⟨le,?_⟩
  rw [w.value_at ⟨i,left⟩,w.value_at ⟨j,right⟩]
  exact w.ascending ⟨i,left⟩ ⟨j,right⟩ le

theorem gate (x : Fin (4*n)) (p : ℝ≥0) (finite : (NativeSubatomGateThreshold.theta es conn s j).get x=(p:Price))
    (h : ℝ≥0) (seen : (p=0 ∧ h=0) ∨ ∃i,GlobalPred g i p ∧ p<2*h ∧ (g).value i=h) :
    Awake es conn s j (owner es conn s j x) h := by
  let c := owner es conn s j x
  have paid := NativeSubatomGateGeometry.pays es conn s j x
  rw [finite] at paid
  have floor_ := (NativeSubatomBlockRadii.span es conn s j x).1.trans (WithTop.coe_le_coe.mp paid)
  cases tag : (cls).get c with
  | zero => simp only [Awake,show owner es conn s j x=c from rfl,tag]
  | isolated =>
    have before := NativeSubatomBlockWindows.isolated es conn s j c tag x rfl
    rw [finite] at before
    have small := WithTop.coe_lt_coe.mp before
    change (H).get c+(H).get c<p at small
    change Awake es conn s j c h
    simp only [Awake,tag]
    rcases seen with ⟨rfl,rfl⟩|⟨_,_,hmax,_⟩
    · exact False.elim (zero_le.not_gt small)
    · rw [two_mul] at hmax
      exact lt_of_not_ge (fun back => (small.trans hmax).not_ge (add_le_add back back))
  | aligned i =>
    obtain ⟨z,_,eq,pred,_⟩ := NativeSubatomMeshCut.aligned es conn s j c i tag
    change Awake es conn s j c h
    simp only [Awake,tag,eq]
    rcases seen with ⟨rfl,rfl⟩|⟨k,last,_,val_⟩
    · exact pred.2.1.trans floor_
    · exact (mono g floor_ pred last).2.trans_eq val_

theorem outside (r : NativeSubatomMergeEdges.Event es conn s j) (t : Nat)
    (inList : (r,t)∈NativeSubatomOutsideBuckets.inventory es conn s j) :
    let h := if t=0 then 0 else (g).value (t-1)
    Active es conn s j h r.tail ∧ Active es conn s j h r.head := by
  obtain ⟨member,checked⟩ := NativeSubatomOutsideBuckets.exact es conn s j r t inList
  have seen : (r.height=0 ∧ (if t=0 then 0 else (g).value (t-1))=0) ∨
      ∃i,GlobalPred g i r.height ∧ r.height<2*(if t=0 then 0 else (g).value (t-1)) ∧ (g).value i=(if t=0 then 0 else (g).value (t-1)) := by
    rcases checked with ⟨z,rfl⟩|⟨k,rfl,pred,half⟩
    · exact .inl ⟨z,rfl⟩
    · exact .inr ⟨k,pred,half,rfl⟩
  simp only [NativeSubatomOutsideBuckets.rows,List.mem_append,List.mem_map] at member
  rcases member with ((⟨q,ok,rfl⟩|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)
  · have price := ((ReferenceShadows.gate_link_iff _ _ q).mp ok).2
    simpa only [NativeSubatomMergeEdges.gate,Active,NativeSubatomMergeEdges.real,NativeSubatomMergeEdges.shadow,
      Fin.addCases_left,Fin.addCases_right,and_true] using gate es conn s j q.state q.price price _ seen
  · simp only [NativeSubatomMergeEdges.corridor,NativeSubatomMergeEdges.shadow,Active,Fin.addCases_right,and_self]
  · simp only [NativeSubatomMergeEdges.arm,NativeSubatomMergeEdges.shadow,Active,Fin.addCases_right,and_self]

end UndirectedSSSP.NativeSubatomGateFence
