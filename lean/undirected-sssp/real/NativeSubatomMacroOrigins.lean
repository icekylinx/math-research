import NativeSubatomGateGeometry

/-! The unweighted macro suffix and prefix sweeps return actual attaining
macro rows. Their original IDs remain available for the sparse corridor
lookup that names a finite B₀ window. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomMacroOrigins
open scoped NNReal
open OriginalSSSP (Edges)
open LocalCopies (Arc)
open TruncatedPrim (Connected)
open NativeLocalGatePass (Price)
open NativeWideBlocks (index reset price)
open NativeRadialEnvelope (Directed Link)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "mac" => (NativeSubatomProgram.q es conn s j).macros.get
local notation "rows" => NativeSubatomProgram.rows es conn s j

def endpoint (rev : Bool) (a : Arc n m) := index (if rev then a.tail else a.head)
def bundle (rev : Bool) (a : Arc n m) := if reset mac a then some (endpoint rev a) else none
def groups (rev : Bool) := BusinessIndex.bucketed (bundle es conn s j rev) rows

theorem posted (rev : Bool) (x : Fin (4*n)) (a : Arc n m) :
    a∈(groups es conn s j rev).get x ↔ a∈rows ∧ reset mac a=true ∧ endpoint rev a=x := by
  rw [groups,BusinessIndex.bucketed_at,List.mem_filter,decide_eq_true_eq]
  cases kind : reset mac a <;> simp [bundle,kind]

def localBest (rev : Bool) := (groups es conn s j rev).map (Geometry.cheapest (fun _ => true) (price es))
def fee (a : Option (Arc n m)) : Price := a.map (price es)

def backwards (rev : Bool) : List (Link (4*n) m) :=
  (NativeSubatomGateRows.ordinary es conn s j).map (fun a => let edge := NativeWideBlocks.link es a
    if rev then edge else {edge with tail := edge.head,head := edge.tail})

def reached (rev : Bool) (x : Fin (4*n)) (a : Arc n m) :=
    a∈rows ∧ reset mac a=true ∧ Path (Directed (backwards es conn s j rev)) x (endpoint rev a)

def origin (rev : Bool) :=
  let starts := localBest es conn s j rev
  let costs := starts.map (fun a => OrderDual.toDual (fee es a))
  (NativeRadialSCC.winners (backwards es conn s j rev) costs).map starts.get

theorem exact (rev : Bool) (x : Fin (4*n)) :
    (∀a,(origin es conn s j rev).get x=some a → reached es conn s j rev x a) ∧
    (∀a,reached es conn s j rev x a →
      ∃b,(origin es conn s j rev).get x=some b ∧ price es b≤price es a) := by
  let starts := localBest es conn s j rev
  let costs := starts.map (fun a => OrderDual.toDual (fee es a))
  let bank := backwards es conn s j rev
  let w := (NativeRadialSCC.winners bank costs).get x
  have observed : (origin es conn s j rev).get x=starts.get w := Vector.getElem_map _ x.isLt
  have actual (u : Fin (4*n)) : starts.get u=Geometry.cheapest (fun _ => true) (price es) ((groups es conn s j rev).get u) := Vector.getElem_map _ u.isLt
  have read (u : Fin (4*n)) : costs.get u=OrderDual.toDual (fee es (starts.get u)) := Vector.getElem_map _ u.isLt
  obtain ⟨route,min_⟩ := NativeRadialSCC.winners_exact bank costs x
  change Path (Directed bank) x w at route
  change ∀u,Path (Directed bank) x u → costs.get u≤costs.get w at min_
  rw [observed]
  constructor
  · intro a found
    rw [actual] at found
    obtain ⟨stored,kind,place⟩ := (posted es conn s j rev w a).mp ((Geometry.cheapest_spec _ _ _).1 _ found).1
    exact ⟨stored,kind,place.symm ▸ route⟩
  · rintro a ⟨listed,macro_,path⟩
    let u := endpoint rev a
    have here := (posted es conn s j rev u a).mpr ⟨listed,macro_,rfl⟩
    obtain ⟨v,found,cheap⟩ := (Geometry.cheapest_spec (fun _ => true) (price es) _).2 a here rfl
    have chosen : starts.get u=some v := (actual u).trans found
    have low := min_ u path
    rw [read,read] at low
    change fee es (starts.get w)≤fee es (starts.get u) at low
    rw [chosen] at low
    cases v_ : starts.get w with
    | none => rw [v_] at low;exact False.elim ((show ¬(⊤:Price)≤(price es v:Price) by simp) low)
    | some b =>
      rw [v_] at low
      exact ⟨b,rfl,(WithTop.coe_le_coe.mp (show (price es b:Price)≤(price es v:Price) from low)).trans cheap⟩

theorem work (rev : Bool) : NativeRadialSCC.traversalWork (backwards es conn s j rev)+
    NativeRadialSCC.sweepComparisons (backwards es conn s j rev)+(∑ x,((groups es conn s j rev).get x).length)≤
      32*m+44*n := by
  have ns := NativeRadialSCC.countedWork_le (backwards es conn s j rev)
  have mass := NativeGroupedSlots.bucket_mass (bundle es conn s j rev) rows
  have rb := NativeSubatomProgram.row_count es conn s j
  have oh : (NativeSubatomGateRows.ordinary es conn s j).length≤(rows).length := List.length_filter_le ..
  rw [show (backwards es conn s j rev).length=(NativeSubatomGateRows.ordinary es conn s j).length from List.length_map _] at ns
  change _+(∑x,((BusinessIndex.bucketed (bundle es conn s j rev) rows).get x).length)≤_
  omega

end UndirectedSSSP.NativeSubatomMacroOrigins
