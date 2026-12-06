import NativeSubatomZeroNames
import NativeSubatomPricedForest
import NativeScaleClocks
import NativeScaleSetup

/-! Turn the actual ordinary atom forest into a positive source metric.
A zero join becomes a single zero-component leaf. Every positive join
keeps its original row ID and original physical length, with endpoints
retargeted to those zero-component leaves. The cached numerical level
comes from the actual staged mesh. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomPositiveProjection
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomPhysicalForest (Row Branch Slot source)
open NativeSubatomZeroNames (Cell cell)
variable {n m : Nat} {I : Type*}

def metric {k : Nat} (group : Fin n→Fin k) (level len : Link n I Nat→ℝ≥0) : Tree n I Nat→Tree k I Metric
  | .leaf x => .leaf (group x)
  | .join l e r =>
    let h := level e
    if pos : 0<h then
      .join (metric group level len l) ⟨group e.tail,group e.head,e.id,⟨h,by exact_mod_cast pos,len e⟩⟩
        (metric group level len r)
    else .leaf (group e.tail)

def Matches {k : Nat} (group : Fin n→Fin k) (level len : Link n I Nat→ℝ≥0) (e : Link n I Nat) (r : Link k I Metric) :=
  r.tail=group e.tail ∧ r.head=group e.head ∧ r.id=e.id ∧ r.height.height=(level e:ℝ) ∧ r.height.length=len e

theorem original {k : Nat} (group : Fin n→Fin k) (level len : Link n I Nat→ℝ≥0) (t : Tree n I Nat)
    (r : Link k I Metric) (present : r∈(metric group level len t).links) : ∃e∈t.links,Matches group level len e r := by
  induction t with
  | leaf => contradiction
  | join l e v il iv =>
    rw [metric] at present
    split at present
    · rcases List.mem_cons.mp present with rfl|sub
      · exact ⟨e,List.mem_cons_self,rfl,rfl,rfl,rfl,rfl⟩
      · rcases List.mem_append.mp sub with left|right
        · obtain ⟨a,inside,match_⟩ := il left
          exact ⟨a,List.mem_cons_of_mem _ (List.mem_append_left _ inside),match_⟩
        · obtain ⟨a,inside,match_⟩ := iv right
          exact ⟨a,List.mem_cons_of_mem _ (List.mem_append_right _ inside),match_⟩
    · contradiction

theorem below {k : Nat} (group : Fin n→Fin k) (level len : Link n I Nat→ℝ≥0) {h : ℝ≥0} (t : Tree n I Nat)
    (fits : ∀e∈t.links,level e≤h) : NativeScaleMass.Below (metric group level len t) h := by
  intro r at_
  cases out : metric group level len t with
  | leaf => simp [out,NativeScaleRoots.root] at at_
  | join l e v =>
    have eq : e.height=r := Option.some.inj (by simpa only [out,NativeScaleRoots.root] using at_)
    obtain ⟨a,inside,info⟩ := original group level len t e (by rw [out];exact List.mem_cons_self)
    rw [←eq,info.2.2.2.1]
    exact_mod_cast fits a inside

theorem ordered {k : Nat} (group : Fin n→Fin k) (level len : Link n I Nat→ℝ≥0) (t : Tree n I Nat)
    (source : (NativeSubatomIsolatedReplay.priced level t).Ordered) : NativeScaleMass.Ordered (metric group level len t) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    rw [metric]
    split
    · refine ⟨below group level len l ?_,below group level len r ?_,il source.1,ir source.2.1⟩
      · intro a mem
        apply source.2.2 ⟨a.tail,a.head,a.id,level a⟩
        apply List.mem_append_left
        rw [NativeSubatomIsolatedReplay.links]
        exact List.mem_map.mpr ⟨a,mem,rfl⟩
      · intro a mem
        apply source.2.2 ⟨a.tail,a.head,a.id,level a⟩
        apply List.mem_append_right
        rw [NativeSubatomIsolatedReplay.links]
        exact List.mem_map.mpr ⟨a,mem,rfl⟩
    · trivial

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "src" => source es conn s j
local notation "F" => NativeSubatomPhysicalForest.forest es conn s j
local notation "height" => NativeSubatomPricedForest.fee es conn s j

def length (e : Row es conn s j) := NativeSubatomPhysicalEdges.length es conn s j ((src).get e.id).1.id

def build :=
  let packet := src
  let cells := (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).2.owner
  let ids := NativeSubatomPhysicalEdges.handle es conn s j
  let costs := es
  metric cells.get (fun (e : Row es conn s j) => (packet.get e.id).2)
    (fun e => (ids (packet.get e.id).1.id).elim 0 (fun i => (costs.get i).weight))

theorem actual (t : Branch es conn s j) : build es conn s j t=metric (cell es conn s j) height (length es conn s j) t := rfl

theorem order (t : Branch es conn s j) (mem : t∈F) : NativeScaleMass.Ordered (build es conn s j t) := by
  rw [actual]
  exact ordered _ _ _ _ (NativeSubatomPricedForest.ordered es conn s j t mem)

theorem payment (t : Branch es conn s j) (e : Link _ _ Metric) (used : e∈(build es conn s j t).links) :
    (e.height.length:ℝ)≤2*e.height.height := by
  rw [actual] at used
  obtain ⟨r,_,match_⟩ := original _ _ _ _ _ used
  rw [match_.2.2.2.1,match_.2.2.2.2]
  have inList := NativeSubatomEventStream.source es conn s j ((src).get r.id) (List.get_mem _ r.id)
  have bill := (NativeSubatomPhysicalEdges.physical es conn s j _ inList.1).2
  change (NativeSubatomPhysicalEdges.length es conn s j ((src).get r.id).1.id:ℝ)≤2*(((src).get r.id).2:ℝ)
  suffices h : NativeSubatomPhysicalEdges.length es conn s j ((src).get r.id).1.id≤2*((src).get r.id).2 by exact_mod_cast h
  rcases inList.2 with ⟨z,h⟩|⟨_,hi⟩
  · rw [h,mul_zero];exact bill.trans_eq z
  · exact bill.trans hi.le

theorem reserve (C : Nat) (positive : 0<C) (t : Branch es conn s j) (inside : t∈F) :
    NativeScaleClocks.allowance none (NativeScaleMass.native C positive (build es conn s j t))≤
      (3+12*(C:ℝ))*(build es conn s j t).links.length := by
  have h := NativeScaleClocks.reserve C positive 2 (by norm_num) (build es conn s j t) (order es conn s j t inside) (payment es conn s j t)
  linarith

theorem setup (C : Nat) (positive : 0<C) (t : Branch es conn s j) (inside : t∈F) :
    let T := NativeScaleMass.native C positive (build es conn s j t)
    ((NativeScaleSetup.growWork T+NativeScaleSetup.downWork T:Nat):ℝ)≤
      (3+96*(C:ℝ))*(build es conn s j t).links.length := by
  have h := NativeScaleSetup.comparisons C positive 2 (by norm_num) (build es conn s j t) (order es conn s j t inside) (payment es conn s j t)
  dsimp only at h ⊢
  linarith

end UndirectedSSSP.NativeSubatomPositiveProjection
