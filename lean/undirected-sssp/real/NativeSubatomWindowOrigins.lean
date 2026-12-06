import NativeSubatomMacroSpread
import NativeSubatomCorridorNames

/-! Each finite θ query receives an actual sparse corridor slot. The
slot is read from a minimizing macro in the larger of the two unweighted
directions. Its original weight bounds θ on both sides without any
assumed cost bound on the filtered ordinary bank. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomWindowOrigins
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open LocalCopies (Arc)
open NativeLocalGatePass (Price)
open NativeWideBlocks (price reset decode)
open NativeSubatomGateThreshold (theta Step Reached)
open NativeSubatomMacroOrigins (origin reached)
open NativeSubatomMacroSpread (factor)
open NativeSubatomGateGeometry (radius)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "mac" => (NativeSubatomProgram.q es conn s j).macros.get
local notation "rows" => NativeSubatomProgram.rows es conn s j
local notation "cutnames" => NativeSubatomCorridorNames.rows es conn s

theorem guard : NativeSubatomMacroSpread.Guard es conn s j := by
  intro a inList
  obtain ⟨listed,normal⟩ := List.mem_filter.mp inList
  have tagged : reset mac a=false := by simpa using normal
  rcases NativeSubatomGateGeometry.physical es conn s j a listed with ⟨id,_⟩|⟨i,id,inc⟩
  · simp [price,id]
  · have h := (List.mem_filter.mp listed).2
    change a.id.elim true (NativeSubatomProgram.keep es conn s j).get=true at h
    rw [id,Option.elim_some] at h
    have tested := (NativeSubatomProgram.kept es conn s j i).mp h
    have result := (NativeSubatomRadialGuard.test _ i).mp tested.2
    have notMacro : mac i=false := by simpa only [reset,id,Option.elim_some] using tagged
    have survive := result.resolve_left (by rw [notMacro];decide)
    have at_ : (NativeSubatomProgram.q es conn s j).radius.get=radius es conn s := NativeLocalFastStage.radius es conn s
    change (es.get i).weight≤factor es conn s j*max ((NativeSubatomProgram.q es conn s j).radius.get (es.get i).left)
      ((NativeSubatomProgram.q es conn s j).radius.get (es.get i).right) at survive
    rw [at_] at survive
    rw [price,id,Option.elim_some]
    obtain ⟨e,lookup,_,ends⟩ := inc
    obtain rfl := Option.some.inj lookup
    rcases ends with ⟨l,r⟩|⟨l,r⟩
    · rwa [l,r] at survive
    · rw [l,r,max_comm] at survive;exact survive

def ticket (a b : Arc n m) := if price es a≤price es b then b else a

def feeNames : Vector (Option (NativeSubatomCorridorNames.Slot es conn s)) (4*n) :=
  let front := origin es conn s j false
  let back := origin es conn s j true
  let table := NativeSubatomCorridorNames.names es conn s
  front.zipWith (fun a b => do
    let x ← a
    let y ← b
    let id ← (ticket es x y).id
    table id) back

private theorem unweighted (allow : Price→Prop) (rev : Bool) {x} (walk : Reached es conn s j rev allow x) :
    ∃a,reached es conn s j rev x a ∧ allow (price es a) := by
  obtain ⟨a,listed,macro_,cheap,p⟩ := walk
  exact ⟨a,(NativeSubatomMacroPaths.witness es conn s j rev x a).mpr ⟨listed,macro_,p.mono (fun ⟨i,l,r,_⟩ => ⟨i,l,r,trivial⟩)⟩,cheap⟩

theorem cheapest (rev : Bool) (x : Fin (4*n)) {a} (seen : (origin es conn s j rev).get x=some a) :
    (price es a:Price)≤(theta es conn s j).get x := by
  cases val_ : (theta es conn s j).get x with
  | none => exact le_top
  | some p =>
    have admitted := (NativeSubatomGateThreshold.exact es conn s j (·≤(p:Price)) (fun h f => h.trans f) (by simp) x).mp val_.le
    have leg : Reached es conn s j rev (·≤(p:Price)) x := by cases rev;exact admitted.1;exact admitted.2
    obtain ⟨b,valid,fee⟩ := unweighted es conn s j _ rev leg
    obtain ⟨c,hit,low⟩ := (NativeSubatomMacroOrigins.exact es conn s j rev x).2 b valid
    obtain rfl := Option.some.inj (seen.symm.trans hit)
    exact (WithTop.coe_le_coe.mpr low).trans fee

theorem complete (x : Fin (4*n)) {p : ℝ≥0} (val_ : (theta es conn s j).get x=(p:Price)) :
    ∃c,(feeNames es conn s j).get x=some c ∧
      ((cutnames).get c).height≤(p:ℝ) ∧ (p:ℝ)≤(factor es conn s j:ℝ)^4*(n:ℝ)^3*((cutnames).get c).height := by
  have admitted := (NativeSubatomGateThreshold.exact es conn s j (·≤(p:Price)) (fun h f => h.trans f) (by simp) x).mp val_.le
  have extract (rev : Bool) (walk : Reached es conn s j rev (·≤(p:Price)) x) :
      ∃a,(origin es conn s j rev).get x=some a ∧ reached es conn s j rev x a := by
    obtain ⟨b,ok,_⟩ := unweighted es conn s j _ rev walk
    have spec := NativeSubatomMacroOrigins.exact es conn s j rev x
    obtain ⟨a,hit,_⟩ := spec.2 b ok
    exact ⟨a,hit,spec.1 a hit⟩
  obtain ⟨a,front,af⟩ := extract false admitted.1
  obtain ⟨b,back,bf⟩ := extract true admitted.2
  let t := ticket es a b
  have bill : price es t=max (price es a) (price es b) := by
    by_cases h : price es a≤price es b
    · simp [t,ticket,h]
    · simp [t,ticket,h,max_eq_left (le_of_not_ge h)]
  have on_ : reset mac t=true := by
    by_cases h : price es a≤price es b
    · simpa [t,ticket,h] using bf.2.1
    · simpa [t,ticket,h] using af.2.1
  have source : ∃i,t.id=some i ∧ mac i=true := by
    cases tag : t.id with
    | none => simp [reset,tag] at on_
    | some i => exact ⟨i,rfl,by simpa [reset,tag] using on_⟩
  obtain ⟨i,tag,kind⟩ := source
  obtain ⟨c,id,lower,upper⟩ := NativeSubatomCorridorNames.named es conn s i kind
  have raw : (es.get i).weight=max (price es a) (price es b) := by simpa [price,tag] using bill
  have cap := NativeSubatomMacroSpread.upper es conn s j (guard es conn s j) x af bf
  rw [val_,←raw] at cap
  have physical : p≤(factor es conn s j)^4*(es.get i).weight := WithTop.coe_le_coe.mp cap
  have ap := cheapest es conn s j false x front
  have bp := cheapest es conn s j true x back
  rw [val_] at ap bp
  refine ⟨c,?_,?_,?_⟩
  · rw [show (feeNames es conn s j).get x=_ from Vector.getElem_zipWith x.isLt]
    change (((origin es conn s j false).get x).bind fun u => ((origin es conn s j true).get x).bind fun v => (ticket es u v).id.bind (NativeSubatomCorridorNames.names es conn s))=some c
    rw [front,back]
    change t.id.bind (NativeSubatomCorridorNames.names es conn s)=some c
    rw [tag];exact id
  · exact lower.trans (by exact_mod_cast (raw.le.trans (max_le (WithTop.coe_le_coe.mp ap) (WithTop.coe_le_coe.mp bp))))
  · have co : (p:ℝ)≤(factor es conn s j:ℝ)^4*(es.get i).weight := by exact_mod_cast physical
    rw [mul_assoc]
    exact co.trans (mul_le_mul_of_nonneg_left upper (by positivity))

end UndirectedSSSP.NativeSubatomWindowOrigins
