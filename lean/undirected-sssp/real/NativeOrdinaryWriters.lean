import NativeSubatomBusinessRows
import IndexedNativeCalendar

/-! Install the all-hard ordinary atom writers in the actual indexed
capped callback. A retained directed occurrence writes a physical
candidate and sends its scalar to the same destination. The common
graph admits the original certificate legs and the compact wire
incidences. Each extra incidence expands to a genuine original route. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWriters
open scoped NNReal BigOperators
open NativeSubatomBusinessRows (Wire)
open OriginalOutput (Graph Incident)
open NativeClockGaps (Route Leg Anchors)
open PhysicalBusiness (GraphRows Batch)
open ProxyCalendar (Fire)
open ClosedPhysicalRoot (Ports)
open OriginalSSSP (Edges)
variable {k m w : Nat} {V I : Type} (G : Graph V ℝ≥0 I) (sites : Fin k→V) (rows : Vector (Wire (Fin k) m) w)

def graph : Graph V ℝ≥0 (I⊕Fin w) := Sum.elim G (fun i =>
  let a := rows.get i
  some ⟨sites a.tail,sites a.head,a.weight⟩)

theorem incidence (i : Fin w) : Incident (graph G sites rows) (.inr i) (sites (rows.get i).tail) (rows.get i).weight (sites (rows.get i).head) :=
  ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩

def lift {x y z} (r : Route G x y z) : Route (graph G sites rows) x y z := by
  induction r with
  | point v => exact .point v
  | @edge i a b z e => exact .edge (Sum.inl i : I⊕Fin w) z (show Incident (graph G sites rows) (Sum.inl i) a z b from e)
  | join _ _ left right => exact left.join right
  | back _ rev => exact rev.back

variable (physical : ∀i,Route G (sites (rows.get i).tail) (sites (rows.get i).head) (rows.get i).weight)
include physical in
theorem lower {x y z} (r : Route (graph G sites rows) x y z) : Nonempty (Route G x y z) := by
  induction r with
  | point v => exact ⟨.point v⟩
  | edge d z inc =>
    cases d with
    | inl i => exact ⟨.edge i z inc⟩
    | inr i =>
      obtain ⟨edge,found,price,dir⟩ := inc
      obtain rfl := Option.some.inj found
      cases price
      rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨physical i⟩
      · exact ⟨(physical i).back⟩
  | join _ _ left right => exact ⟨(Classical.choice left).join (Classical.choice right)⟩
  | back _ rev => exact ⟨(Classical.choice rev).back⟩

def event (root : Fin k→Nat) (x : Fin k) : Fire := ⟨0,x.val,root x,0,0,.hard,0⟩
def ports (root : Fin k→Nat) (active : Nat) (fallback : Fin k) : Ports (Fin k) (Fin k) :=
  ⟨active,root,id,fun f => if good : f.address<k then ⟨f.address,good⟩ else fallback,event root,fun _ z => (z:ℝ)⟩

theorem destination (root : Fin k→Nat) (active : Nat) (fallback x : Fin k) :
    (ports root active fallback).destination (event root x)=x := by
  change (if good : x.val<k then (⟨x.val,good⟩:Fin k) else fallback)=x
  rw [dite_eq_left x.isLt]

def batch (root : Fin k→Nat) (i : Fin w) : Batch (graph G sites rows) sites :=
  let wire := rows.get i
  let arc := incidence G sites rows i
  ⟨wire.tail,.direct wire.tail.val,[.physical wire.head (.inr i) wire.weight arc .direct,
    .scalar wire.head (.inr i) wire.weight arc (event root wire.head) .hard]⟩

def writers (root : Fin k→Nat) : GraphRows (graph G sites rows) sites where
  tickets := []
  internal := fun _ => []
  actual := fun _ _ _ h => by cases h
  batches := (List.finRange w).map (batch G sites rows root)

def empty : BusinessIndex.ReadyNumbering 0 := ⟨fun _ => none,by simp⟩

def dispatch (root : Fin k→Nat) (active : Nat) (fallback : Fin k) :
    IndexedNativeCalendar.Dispatch (ports root active fallback) (writers G sites rows root) k 0 := by
  let bank := writers G sites rows root
  have covered : BusinessIndex.ReadyCoverage empty bank.batches := by
    intro q used label hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    contradiction
  exact ⟨empty,covered,BusinessIndex.build k empty bank.batches,rfl,id,fun _ => none,fun _ => rfl,fun _ => rfl⟩

theorem passive (root : Fin k→Nat) (admit : Fire→Fin k→ℝ≥0→Bool) (e : Fire) (s : PhysicalBusiness.Body (Fin k)) :
    (writers G sites rows root).passive admit e s=s := rfl

theorem budget (root : Fin k→Nat) :
    ((writers G sites rows root).batches.map (fun b => b.rows.length)).sum=2*w := by
  simp [writers,batch,List.map_map,Function.comp_def,Nat.mul_comm]

end UndirectedSSSP.NativeOrdinaryWriters
