import NativeSubatomPlanningLegs

/-! The ordinary business graph has one handle per true physical
zero component. Each retained numbered occurrence is scattered once
to its compact source. A copy may enter or leave through this handle
because its original physical site joins the representative at zero
length. Parallel business rows keep their distinct occurrence IDs. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomBusinessRows
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open LocalCopies (Copy Arc)
open NativeWideBlocks (index price)
open NativeClockGaps (Route)
open NativeSubatomZeroNames (Cell)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "C" => Cell es conn s j
local notation "raw" => NativeSubatomProgram.rows es conn s j
local notation "place" => NativeSubatomSparseInput.place es conn s j
local notation "G" => OriginalSSSP.Graph es
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j

structure Wire (A : Type) (m : Nat) where
  tail : A
  head : A
  id : Option (Fin m)
  weight : ℝ≥0

def handle (x : Copy n) : C := place (index x)

def view (a : Arc n m) : Wire C m :=
  ⟨handle es conn s j a.tail,handle es conn s j a.head,a.id,price es a⟩

def wires : Vector (Wire C m) (raw).length :=
  let hosts := Vector.ofFn place
  let fees := es.map (·.weight)
  (raw).toArray.toVector.map (fun a =>
    ⟨hosts.get (index a.tail),hosts.get (index a.head),a.id,a.id.elim 0 fees.get⟩)

theorem read (i : Fin (raw).length) : (wires es conn s j).get i=view es conn s j ((raw).get i) := by
  let a := (raw).get i
  have get (x : Fin (4*n)) : (Vector.ofFn place).get x=place x := Vector.getElem_ofFn x.isLt
  change (Vector.map _ _).get i=_
  rw [show (Vector.map _ _).get i=_ from Vector.getElem_map _ i.isLt]
  change Wire.mk ((Vector.ofFn place).get (index a.tail)) ((Vector.ofFn place).get (index a.head)) a.id
    (a.id.elim 0 (es.map (·.weight)).get)=view es conn s j a
  rw [get,get]
  congr 1
  unfold price
  cases found : a.id with
  | none => rfl
  | some k => exact Vector.getElem_map _ k.isLt

def outgoing :=
  let rows := wires es conn s j
  BusinessIndex.bucketed (fun i => some (rows.get i).tail) (List.finRange rows.size)

theorem stored (x : C) (i : Fin (raw).length) :
    i∈(outgoing es conn s j).get x ↔ (view es conn s j ((raw).get i)).tail=x := by
  rw [outgoing,BusinessIndex.bucketed_at,List.mem_filter,and_iff_right (List.mem_finRange i),decide_eq_true_eq,Option.some.injEq,read]

def issued (i : Fin (raw).length) :
    Route G ((pts).site ((wires es conn s j).get i).tail) ((pts).site ((wires es conn s j).get i).head) ((wires es conn s j).get i).weight := by
  rw [read]
  exact (NativeSubatomPlanningLegs.cover es conn s j _ (List.get_mem _ i)).path

def approach (x : Copy n) : Route G ((pts).site (handle es conn s j x)) x.site 0 := by
  let y := NativeSubatomMergeEdges.real (index x)
  have step := NativeSubatomPositiveRoutes.approach es conn s j y
  simpa only [handle,NativeSubatomSparseInput.place,y,NativeSubatomMergeEdges.site,NativeSubatomMergeEdges.real,Fin.addCases_left,NativeWideBlocks.decode_index] using step

inductive Travel {A : Type} {m k : Nat} (rows : Vector (Wire A m) k) (start : A) : A → List (Fin m) → ℝ≥0 → Prop where
  | nil : Travel rows start start [] 0
  | snoc {ids t} (i : Fin k) : Travel rows start (rows.get i).tail ids t →
      Travel rows start (rows.get i).head (ids++(rows.get i).id.toList) (t+(rows.get i).weight)

theorem physical {x y : C} {ids t} (path : Travel (wires es conn s j) x y ids t) :
    Nonempty (Route G ((pts).site x) ((pts).site y) t) := by
  induction path with
  | nil => exact ⟨.point _⟩
  | snoc i _ ih => exact ⟨(Classical.choice ih).join (issued es conn s j i)⟩

def weight (ids : List (Fin m)) : ℝ≥0 := (ids.map (fun i => (es.get i).weight)).sum

theorem admitted {x y : Copy n} {ids : List (Fin m)} (path : NativeLargeShellBank.Route raw x y ids) :
    Travel (wires es conn s j) (handle es conn s j x) (handle es conn s j y) ids (weight es ids) := by
  induction path with
  | nil => exact .nil
  | @snoc a ids _ used previous =>
    obtain ⟨i,atI⟩ := List.mem_iff_get.mp used
    have same := (read es conn s j i).trans (congrArg (view es conn s j) atI)
    have now : Travel (wires es conn s j) (handle es conn s j x) ((wires es conn s j).get i).tail ids (weight es ids) := same ▸ previous
    have next := Travel.snoc i now
    rw [same] at next
    have fee : weight es (ids++a.id.toList)=weight es ids+price es a := by
      simp only [weight,List.map_append,List.sum_append,price]
      cases a.id <;> simp
    exact fee ▸ next

theorem numbered (C_ : ℝ≥0) (covers : (C_:ℝ)≤2^j) (rec : NativeLocalModes.mode n j=.recursive)
    (v : Nat→Fin n) (id : Nat→Fin m) (N : Nat) (steps : ∀i<N,LocalArms.Uses es (v i) (id i) (v (i+1)))
    (path : LocalWords.Protected es v id N C_) :
    ∃x : Copy n,x.site=v N ∧ LocalCopies.legal (NativeSubatomProgram.grid es conn s j) x ∧
      Travel (wires es conn s j) (handle es conn s j (LocalCopies.native (v 0) .inward))
        (handle es conn s j x) (LocalWords.slice id 0 N) (weight es (LocalWords.slice id 0 N)) := by
  obtain ⟨x,end_,legal,run⟩ := NativeSubatomProgram.numbered es conn s j C_ covers rec v id N steps path
  exact ⟨x,end_,legal,admitted es conn s j run⟩

end UndirectedSSSP.NativeSubatomBusinessRows
