import NativeBroadTables

/-! The retained wide links store their original row IDs in a direct
adjacency table. Traversing one such incidence gives one translation of
short-grid origins using its two physical sites and their exact ranks. -/
noncomputable section
namespace UndirectedSSSP.NativeBroadQueries
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeBroadSites (Class codes packed ranks base span)
open NativeBroadRows (Row Cross crossings)
open NativeBroadTables (input block bottom first last Used ideal)
variable {n m h : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
variable (bank : Vector (Row q.addresses.size) h)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "J" => 2*NativeRoundedWide.exponent N
local notation "G" => input q bank
abbrev Label (h : Nat) := Fin h × Bool
abbrev Ticket (k h : Nat) := Fin k × (Fin k × Label h)

def darts (e : Cross (packed q).size h) : List (Ticket (packed q).size h) :=
  [(e.tail,e.head,(e.row,false)),(e.head,e.tail,(e.row,true))]
def tickets := (crossings q bank).flatMap (darts q)

def rows := (BusinessIndex.bucketed (fun t : Ticket (packed q).size h => some t.1) (tickets q bank)).map (List.map Prod.snd)

theorem row (a b : Class q) (t : Label h) : (b,t)∈(rows q bank).get a ↔ Used q bank a b t := by
  let xs := tickets q bank
  have read : (rows q bank).get a=(((BusinessIndex.bucketed (fun z : Ticket (packed q).size h => some z.1) xs).get a).map Prod.snd) := Vector.getElem_map _ a.isLt
  rw [read,BusinessIndex.bucketed_at]
  have elem : (b,t)∈List.map Prod.snd (xs.filter (fun z => decide (some z.1=some a))) ↔ (a,b,t)∈xs := by
    constructor
    · intro hmem
      obtain ⟨⟨u,v,id⟩,inSet,eq⟩ := List.mem_map.mp hmem
      obtain ⟨inside,ok⟩ := List.mem_filter.mp inSet
      obtain rfl := Option.some.inj (of_decide_eq_true ok)
      exact eq ▸ inside
    · intro hit; exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hit,by simp⟩,rfl⟩
  rw [elem]
  constructor
  · intro inside
    obtain ⟨e,kept,way⟩ := List.mem_flatMap.mp inside
    rcases List.mem_cons.mp way with eq|rest
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨e,kept,rfl,rfl,rfl⟩
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp rest)
      exact ⟨e,kept,rfl,rfl,rfl⟩
  · rintro ⟨e,kept,src,way⟩
    obtain ⟨i,rev⟩ := t
    dsimp only at src
    subst i
    cases rev with
    | false => obtain ⟨rfl,rfl⟩ := way; exact List.mem_flatMap.mpr ⟨e,kept,List.mem_cons_self⟩
    | true => obtain ⟨rfl,rfl⟩ := way; exact List.mem_flatMap.mpr ⟨e,kept,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem row_mass : (∑a : Class q,((rows q bank).get a).length)=2*(crossings q bank).length := by
  let xs := tickets q bank
  have lengths (a : Class q) : ((rows q bank).get a).length=(xs.filter (fun v => decide (v.1=a))).length := by
    have read : (rows q bank).get a=(((BusinessIndex.bucketed (fun z : Ticket (packed q).size h => some z.1) xs).get a).map Prod.snd) := Vector.getElem_map _ a.isLt
    rw [read,List.length_map,BusinessIndex.bucketed_at]
    simp only [Option.some.injEq]
  have mass (as : List (Ticket (packed q).size h)) : (∑a : Class q,(as.filter (fun v => decide (v.1=a))).length)=as.length := by
    induction as with
    | nil => simp
    | cons e ls ih =>
      have f (a : Class q) : ((e::ls).filter (fun v => decide (v.1=a))).length=(if e.1=a then 1 else 0)+(ls.filter (fun v => decide (v.1=a))).length := by
        by_cases eq : e.1=a <;> simp [eq,Nat.add_comm]
      simp only [f,Finset.sum_add_distrib,ih,List.length_cons]; simp [Nat.add_comm]
  rw [Finset.sum_congr rfl (fun a _ => lengths a),mass]
  dsimp only [xs,tickets]
  generalize crossings q bank=cs
  induction cs with
  | nil => rfl
  | cons e cs ih => simp only [List.flatMap_cons,List.length_append,darts,List.length_cons,List.length_nil] at *; omega

def ask :=
  let grid := NativeClassSpans.tables (G)
  let owners := (NativeClassSpans.parts (G)).2.owner
  let cap := NativeClassSpans.height (G)
  let records := NativeRoundedWide.data q
  let level := ranks q
  fun (child : Class q) (t : Label h) (hint : Nat) =>
    let name := owners.get child
    let x := first q bank t
    let y := last q bank t
    NativeOctaveOffsets.transfer (grid.get name) (cap.get name) (J) hint (level.get x) (level.get y) (records.get y).1

theorem comparisons (v : Class q) (t : Label h) (hint : Nat) : (ask q bank v t hint).2≤2*(J) := NativeOctaveOffsets.work ..

theorem exact (a b : Class q) (t : Label h) (edge : (b,t)∈(rows q bank).get a) : (ask q bank b t (ideal q bank a)).1=ideal q bank b := by
  let x := first q bank t
  let y := last q bank t
  have used := (row q bank a b t).mp edge
  obtain ⟨src,dst,px,py,left,right⟩ := NativeBroadTables.witness q bank used
  obtain ⟨_,sx⟩ := NativeBroadSites.rooted q px src
  obtain ⟨fits,sy⟩ := NativeBroadSites.rooted q py dst
  have common := (NativeBroadRows.same q bank a b).mpr (.cons ((NativeBroadTables.directed q bank a b).mpr ⟨t,used⟩) (.nil _))
  have ground : bottom q bank a=bottom q bank b := congrArg (NativeClassSpans.bottom (G)) common
  have fitA := NativeBroadTables.fits q bank a
  rw [ground] at fitA
  rw [sx,sy] at left right
  have search := NativeOctaveOffsets.correct ((NativeClassSpans.tables (G)).get (block q bank b)) fitA (NativeBroadTables.fits q bank b) left right
    ((Nat.add_le_add_left fits _).trans (NativeBroadTables.horizon q bank b)) (NativeClassSpans.table_at (G) _)
  change (NativeOctaveOffsets.transfer _ _ _ _ _ _ (NativeRoundedWide.W q y)).1=_
  rw [sy]; exact search

end UndirectedSSSP.NativeBroadQueries
