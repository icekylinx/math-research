import NativeGateBlockSweep
import GateSweep

/-! One topological gate pass closes each ordinary block at its currently
received seeds and sends every numbered outgoing boundary offer once.
Reversing the physical endpoints and component ranks gives the exit pass. -/
noncomputable section
namespace UndirectedSSSP.NativeGateBlockFlow
open scoped NNReal
open NativeGateBlockSweep (Block owner members count site loc close Inside)
open NativeLocalGatePass (Price)
open OriginalSSSP (Edges)
open Bottleneck (Path)
variable {n m b : Nat} (es : Edges n m) (rank : Vector (Fin b) n)
set_option quotPrecheck false
local notation "flags" => NativeGateBlockSweep.flags es rank
local notation "Ab" => Block es rank

def tail (rev : Bool) (i : Fin m) := if rev then (es.get i).right else (es.get i).left
def head (rev : Bool) (i : Fin m) := if rev then (es.get i).left else (es.get i).right

def crossing (rev : Bool) :=
  let id := (NativeBareComponents.partition es flags).2.owner
  BusinessIndex.bucketed (fun i => let a := id.get (tail es rev i)
                                   if a=id.get (head es rev i) then none else some a) (List.finRange m)

theorem boundary (rev : Bool) (a : Ab) (i : Fin m) :
    i∈(crossing es rank rev).get a ↔ owner es rank (tail es rev i)=a ∧ owner es rank (head es rev i)≠a := by
  rw [crossing,BusinessIndex.bucketed_at,List.mem_filter]
  simp only [List.mem_finRange,true_and]
  change decide ((if owner es rank (tail es rev i)=owner es rank (head es rev i) then none else some (owner es rank (tail es rev i)))=some a)=true ↔ _
  rw [decide_eq_true_eq]
  by_cases eq : owner es rank (tail es rev i)=owner es rank (head es rev i) <;> simp [eq]
  intro same
  exact fun that => eq (same.trans that.symm)

def priority (rev : Bool) : Ab → Fin b :=
  let roots := (NativeBareComponents.partition es flags).2.roots
  fun a => let x := roots.get a
           if rev then (rank.get x).rev else rank.get x

def order (rev : Bool) := NativeIntegerBuckets.order (priority es rank rev)
  (List.finRange (NativeBareComponents.partition es flags).1)

theorem ranked {x y} (eq : owner es rank x=owner es rank y) : rank.get x=rank.get y := by
  have path := (NativeBareComponents.connected es flags x y).mp eq
  clear eq
  induction path with
  | nil => rfl
  | @cons x y z e _ ih =>
    obtain ⟨i,⟨r,read,_,ends⟩,yes⟩ := e
    obtain rfl := Option.some.inj read
    have get : (flags).get i=decide (rank.get (es.get i).left=rank.get (es.get i).right) := Vector.getElem_map _ i.isLt
    have near := of_decide_eq_true (get ▸ yes)
    apply Eq.trans _ ih
    rcases ends with ⟨l,r⟩|⟨r,l⟩
    · simpa only [l,r] using near
    · simpa only [l,r] using near.symm

def offers : (rev : Bool) → (a : Ab) → Vector Price n → List (Fin n × Price) :=
  let localGate := close es rank
  let ranks := NativeInducedParts.vSlots es flags
  let vertices := members es rank
  fun rev =>
    let sends := crossing es rank rev
    fun a old =>
      let y := localGate a old
      let globals := vertices.get a
      let mapId := NativeGroupedSlots.index ranks (count es rank a) (NativeInducedParts.positiveV es flags a)
      (globals.zip y.toList)++(sends.get a).map (fun i =>
        (head es rev i,max (y.get (mapId (tail es rev i))) ((es.get i).weight:Price)))

theorem offered (rev : Bool) (a : Ab) (old : Vector Price n) (x : Fin n) (p : Price) :
    (x,p)∈offers es rank rev a old ↔
    (∃i,site es rank a i=x ∧ (close es rank a old).get i=p) ∨
    ∃i∈(crossing es rank rev).get a,head es rev i=x ∧
      max ((close es rank a old).get (loc es rank a (tail es rev i))) ((es.get i).weight:Price)=p := by
  let y := close es rank a old
  rw [offers,List.mem_append,List.mem_map]
  constructor
  · rintro (inside|outside)
    · left
      obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp inside
      obtain ⟨l,r⟩ := List.getElem?_zip_eq_some.mp read
      obtain ⟨hl,el⟩ := List.getElem?_eq_some_iff.mp l
      obtain ⟨hr,er⟩ := List.getElem?_eq_some_iff.mp r
      exact ⟨⟨i,hl⟩,el,er⟩
    · obtain ⟨i,hi,eq⟩ := outside
      exact .inr ⟨i,hi,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · rintro (⟨i,ex,ep⟩|⟨i,hi,ex,ep⟩)
    · exact .inl (List.mem_iff_getElem?.mpr ⟨i.val,List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_some_iff.mpr ⟨i.isLt,ex⟩,
        List.getElem?_eq_some_iff.mpr ⟨by simp,ep⟩⟩⟩)
    · exact .inr ⟨i,hi,Prod.ext ex ep⟩

def install (a : Vector Price n) (qs : List (Fin n × Price)) :=
  qs.foldl (fun acc q => GateSweep.write acc q.1 q.2) a

theorem arrived (a : Vector Price n) (qs : List (Fin n × Price)) (x : Fin n) (allow : Price → Prop)
    (down : ∀{u v},u≤v → allow v → allow u) :
    allow ((install a qs).get x) ↔ allow (a.get x) ∨ ∃p,(x,p)∈qs ∧ allow p := by
  induction qs generalizing a with
  | nil => simp [install]
  | cons q qs ih =>
    rw [show install a (q::qs)=install (GateSweep.write a q.1 q.2) qs from rfl,ih,GateSweep.read_write]
    rcases q with ⟨v,d⟩
    by_cases same : v=x
    · subst v
      have minimum : allow (min d (a.get x)) ↔ allow d ∨ allow (a.get x) := by
        by_cases order : d≤a.get x
        · rw [min_eq_left order];exact ⟨Or.inl,fun h => h.elim id (down order)⟩
        · rw [min_eq_right (le_of_not_ge order)];exact ⟨Or.inr,fun h => h.elim (down (le_of_not_ge order)) id⟩
      simp only [ite_true,minimum,List.mem_cons,Prod.mk.injEq,true_and]
      constructor
      · rintro ((hd|ha)|⟨p,mem,hp⟩)
        · exact .inr ⟨d,.inl rfl,hd⟩
        · exact .inl ha
        · exact .inr ⟨p,.inr mem,hp⟩
      · rintro (ha|⟨p,hp,ok⟩)
        · exact .inl (.inr ha)
        · rcases hp with rfl|prev
          · exact .inl (.inl ok)
          · exact .inr ⟨p,prev,ok⟩
    · simp [same,Ne.symm same]

def sweep (rev : Bool) (seed : Vector Price n) :=
  let emit := offers es rank rev
  (order es rank rev).foldl (fun vals a => install vals (emit a vals)) seed

end UndirectedSSSP.NativeGateBlockFlow
