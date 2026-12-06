import NativeWideOrder
import HandledSpanningForest

/-! The block minimum spanning forest of the wide planner. One ordinary
SCC pass supplies integer component IDs. A single handled Prim computation
then represents the ordinary SCC at every strict and inclusive cutoff. -/
noncomputable section
namespace UndirectedSSSP.NativeWideForest
open scoped NNReal
open LocalCopies (Copy Mesh Arc)
open NativeWideBlocks (index decode position)
open OriginalSSSP (Edges)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool)

private abbrev allRows := NativeWideBlocks.ordinary es g mac (fun _ => true)

def inner :=
  let owner := (NativeRadialSCC.components (NativeWideBlocks.net es g mac (fun _ => true))).2.owner
  (allRows es g mac).filter (fun a => owner.get (index a.tail)==owner.get (index a.head))

theorem listed (a : Arc n m) : a∈inner es g mac ↔ a∈allRows es g mac ∧
    position es g mac (fun _ => true) a.tail=position es g mac (fun _ => true) a.head := by
  simp [inner,allRows,position]

abbrev Id := Fin (inner es g mac).length
def entries := (inner es g mac).toArray.toVector
def graph : Edges (4*n) (inner es g mac).length :=
  (entries es g mac).map (fun a => ⟨index a.tail,index a.head,NativeWideBlocks.price es a⟩)

theorem edge (i : Id es g mac) : (graph es g mac).get i =
    let a := (entries es g mac).get i
    ⟨index a.tail,index a.head,NativeWideBlocks.price es a⟩ := Vector.getElem_map _ i.isLt

private theorem kept {a : Arc n m} {admit : ℝ≥0 → Bool} :
    a∈NativeWideOrder.filtered g es mac admit ↔ a∈allRows es g mac ∧ admit (NativeWideBlocks.price es a)=true := by
  simp only [NativeWideOrder.filtered,allRows,NativeWideBlocks.ordinary,List.mem_filter,
    Bool.and_eq_true,Bool.and_true,Bool.not_eq_true']
  tauto

private theorem reverse_twice (a : Arc n m) : NativeWideOrder.reverse (NativeWideOrder.reverse a)=a := rfl

private theorem both_iff (names : LocalPlacement.NamesNear es g mac) (one : 1<g.factor)
    (admit : ℝ≥0 → Bool) (x y : Fin (4*n)) :
    NativeWideOrder.Both g es mac admit (decode x) (decode y) ↔
      ∃ i, LocalArms.Uses (graph es g mac) x i y ∧ admit (((graph es g mac).get i).weight)=true := by
  constructor
  · rintro ⟨a,mem,t,h,r⟩
    obtain ⟨built,cheap⟩ := (kept es g mac).1 mem
    have rev := ((kept es g mac).1 r).1
    have inside := (listed es g mac a).mpr ⟨built,(NativeWideOrder.inside_iff g names one built).mpr rev⟩
    obtain ⟨k,valid,read⟩ := List.mem_iff_getElem.mp inside
    let i : Id es g mac := ⟨k,valid⟩
    have actual : (entries es g mac).get i=a := read
    have endpoints : (graph es g mac).get i=⟨index a.tail,index a.head,NativeWideBlocks.price es a⟩ := by
      rw [edge,actual]
    exact ⟨i,⟨_,rfl,rfl,.inl ⟨by simp [endpoints,t],by simp [endpoints,h]⟩⟩,by simpa [endpoints] using cheap⟩
  · rintro ⟨i,⟨e,look,_,orient⟩,cheap⟩
    have same : (graph es g mac).get i=e := Option.some.inj look
    subst e
    let a := (entries es g mac).get i
    have inside : a∈inner es g mac := List.getElem_mem i.isLt
    obtain ⟨built,eq⟩ := (listed es g mac a).1 inside
    have r := (NativeWideOrder.inside_iff g names one built).mp eq
    rw [edge] at cheap orient
    change admit (NativeWideBlocks.price es a)=true at cheap
    have fwd := (kept es g mac).2 ⟨built,cheap⟩
    have bwd := (kept es g mac (a:=NativeWideOrder.reverse a) (admit:=admit)).2 ⟨r,cheap⟩
    change (index a.tail=x ∧ index a.head=y) ∨ (index a.tail=y ∧ index a.head=x) at orient
    rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨a,fwd,by simp,by simp,bwd⟩
    · exact ⟨NativeWideOrder.reverse a,bwd,by simp [NativeWideOrder.reverse],
        by simp [NativeWideOrder.reverse],by rwa [reverse_twice]⟩

private theorem mapPath {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (step : ∀ {x y},r x y → s (f x) (f y)) {x y} (p : Path r x y) :
    Path s (f x) (f y) := by
  induction p with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (step a) ih

theorem classes (names : LocalPlacement.NamesNear es g mac) (one : 1<g.factor)
    (admit : ℝ≥0 → Bool) (down : ∀ {a b},a≤b → admit b=true → admit a=true) (x y : Copy n) :
    position es g mac (fun a => admit (NativeWideBlocks.price es a)) x =
      position es g mac (fun a => admit (NativeWideBlocks.price es a)) y ↔
    Path (HandledSpanningForest.Step (graph es g mac) (fun w => admit w=true)) (index x) (index y) := by
  rw [NativeWideOrder.block_iff g names one,HandledSpanningForest.threshold _ _ down]
  constructor
  · intro path
    exact mapPath index (fun h => (both_iff es g mac names one admit _ _).mp (by simpa using h)) path
  · intro path
    simpa using mapPath decode (fun h => (both_iff es g mac names one admit _ _).mpr h) path

theorem event_count : (HandledSpanningForest.selected (graph es g mac)).length≤4*n :=
  HandledSpanningForest.size _

theorem graph_size : (inner es g mac).length ≤ 8*m+4*n := by
  have i := List.length_filter_le (l:=allRows es g mac)
    (fun a => (NativeRadialSCC.components (NativeWideBlocks.net es g mac (fun _ => true))).2.owner.get (index a.tail)==
      (NativeRadialSCC.components (NativeWideBlocks.net es g mac (fun _ => true))).2.owner.get (index a.head))
  have o := List.length_filter_le (l:=NativeWideBlocks.bank es g mac) (fun a => !NativeWideBlocks.reset mac a && true)
  have mass : (NativeWideBlocks.bank es g mac).length≤8*m+4*n := by
    rw [NativeWideBlocks.bank,List.length_append]
    exact Nat.add_le_add (LocalCopies.rows_size es g mac) (NativeWideBlocks.switches_size g)
  exact i.trans (o.trans mass)

theorem prim_work : HandledSpanningForest.work (graph es g mac) ≤
    1000*(8*m+8*n+(4*n+1)*Accounting.L (4*n+1)) := by
  apply (HandledSpanningForest.prim_work _).trans
  have small := graph_size es g mac
  omega

section Original
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideRows (edges mesh macroRow)

variable {v e : Nat} {E : InputEdges v e ℝ≥0} {s : Fin v} {mask : SourceMask E s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size

/-- On the original hardening output, each passed threshold uses the same
forest on the eight roles and the four phase/memory copies of each role. -/
theorem original_classes (admit : ℝ≥0 → Bool) (down : ∀ {a b},a≤b → admit b=true → admit a=true)
    (x y : Copy (8*N)) :
    let E := edges q 4
    let G := mesh q 4
    let mac := macroRow q
    position E G mac (fun a => admit (NativeWideBlocks.price E a)) x =
      position E G mac (fun a => admit (NativeWideBlocks.price E a)) y ↔
    Path (HandledSpanningForest.Step (graph E G mac) (fun w => admit w=true)) (index x) (index y) := by
  apply classes
  · exact NativeWideRows.mesh_names q 4
  · change 1<(2:ℝ)^NativeWideRows.exponent N
    exact one_lt_pow₀ (by norm_num) (by unfold NativeWideRows.exponent; omega)
  · exact down

theorem original_events :
    (HandledSpanningForest.selected (graph (edges q 4) (mesh q 4) (macroRow q))).length ≤ 32*N := by
  have bound := event_count (edges q 4) (mesh q 4) (macroRow q)
  omega

end Original
end UndirectedSSSP.NativeWideForest
