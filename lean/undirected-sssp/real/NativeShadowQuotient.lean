import NativeShadowPaths
import NativeVariableAtoms

/-! The materialized atom, gate, inherited and corridor links realize
the strict shadow quotient on the actual four-copy planner. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowQuotient
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowGeometry (Price)
open NativeShadowForest (Point shadow gates inherited corridors)
open NativeShadowSeeds (seed back)
open NativeRadialCompiler (referenceGraph)
open Bottleneck (Path)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "out" => referenceGraph q
abbrev Node := Sum (Point q) (Vertex q)
variable (limit : Nat) (cut : Price)
local notation "p" => NativeShadowSeeds.input q limit
local notation "retained" => NativeVariableAtoms.retained q (seed q limit) (back q limit)
local notation "atomStep" => NativeVariableAtoms.Step q (seed q limit) (back q limit)
local notation "cuts" => ShadowCompiler.cuts p cut

def atomEdges : List (Node q × Node q) :=
  (retained).map (fun e => (.inr e.tail,.inr e.head))

def gateEdges : List (Node q × Node q) :=
  ((gates q limit).filter (fun e => decide ((e.price:Price)<cut))).map (fun e => (.inr e.state,.inl e.shadow))

def parentEdges : List (Node q × Node q) :=
  ((inherited q limit).filter (fun e => decide ((↑(ofLex e.stamp).1:Price)<cut))).map (fun e => (.inl e.child,.inl e.parent))

def corridorEdges : List (Node q × Node q) :=
  ((corridors q).filter (fun e => decide ((e.price:Price)<cut))).map (fun e => (.inl e.tail,.inl e.head))

def events : List (Node q × Node q) := atomEdges q limit ++
  (gateEdges q limit cut ++ (parentEdges q limit cut ++ corridorEdges q cut))

def Arc := ThresholdComponents.arc (events q limit cut)

def view : Node q → Sum (ReferenceDetours.Host out) (Vertex q)
  | .inl x => .inl (NativeShadowPaths.core q limit cut x)
  | .inr x => ShadowCompiler.identify p cut x

theorem identify_open {x : Vertex q} (opened : ShadowCompiler.price p x<cut) :
    ShadowCompiler.identify p cut x = .inl (ThresholdComponents.names cuts ((p).owner x)) := by
  change (if ShadowCompiler.price p x<cut then _ else _)=_
  exact ite_eq_left opened

theorem identify_closed {x : Vertex q} (closed : ¬ShadowCompiler.price p x<cut) :
    ShadowCompiler.identify p cut x = .inr (ThresholdComponents.names (ShadowCompiler.atoms p) x) := by
  change (if ShadowCompiler.price p x<cut then _ else _)=_
  exact ite_eq_right closed

theorem retained_paths (x y : Vertex q) :
    Path (NativeMergeHierarchy.Arc (retained) (fun _ => True)) x y ↔ Path atomStep x y := by
  have sorted := (NativeWideMerge.ordered (NativeWideRows.edges q 4) (NativeWideRows.mesh q 4) (NativeWideRows.macroRow q)).filter
    (fun e => decide ((e.height:Price)<ShadowCompiler.price p e.tail))
  have exactCut := NativeMergeHierarchy.build_exact (retained) sorted (fun _ => True) (fun _ _ => trivial) x y
  constructor
  · intro path
    obtain ⟨r,t,read,inside⟩ := exactCut.mpr path
    exact (NativeVariableAtoms.materialized q (seed q limit) (back q limit) x y).mpr
      ⟨r,t,read,t.cut_inside _ inside⟩
  · intro path
    obtain ⟨r,t,read,first,last⟩ := (NativeVariableAtoms.materialized q (seed q limit) (back q limit) x y).mp path
    exact exactCut.mp ⟨r,t,read,t.cut_whole _ (fun _ _ => trivial) first last⟩

theorem atom_view {x y : Vertex q} (path : Path atomStep x y) : view q limit cut (.inr x)=view q limit cut (.inr y) := by
  have names := (ThresholdComponents.components_iff (ShadowCompiler.atoms p) x y).mpr path
  have data := ShadowCompiler.atom_data p (NativeShadowGeometry.geometry q (seed q limit) (back q limit)) cut names
  change ShadowCompiler.identify p cut x=ShadowCompiler.identify p cut y
  by_cases opened : ShadowCompiler.price p x<cut
  · rw [identify_open q limit cut opened,identify_open q limit cut (data.val.symm.trans_lt opened)]
    exact congrArg Sum.inl (data.core opened)
  · have closed : ¬ShadowCompiler.price p y<cut := fun h => opened (data.val.trans_lt h)
    rw [identify_closed q limit cut opened,identify_closed q limit cut closed]
    exact congrArg Sum.inr names

theorem shadow_core (x : Vertex q) : NativeShadowPaths.core q limit cut (shadow q x) =
    ThresholdComponents.names cuts ((p).owner x) := by
  rw [NativeShadowPaths.core,NativeShadowPaths.owner_shadow]
  rfl

theorem event_count : (events q limit cut).length≤98*N := by
  have atoms := NativeVariableAtoms.retained_count q (seed q limit) (back q limit)
  have shadows := NativeShadowForest.links_count q limit
  have g := List.length_filter_le (fun e : ReferenceShadows.GateLink _ _ => decide ((e.price:Price)<cut)) (gates q limit)
  have i := List.length_filter_le (fun e : ReferenceShadows.TreeLink _ _ => decide ((↑(ofLex e.stamp).1:Price)<cut)) (inherited q limit)
  have c := List.length_filter_le (fun e : ReferenceShadows.CorridorLink _ _ => decide ((e.price:Price)<cut)) (corridors q)
  simp only [events,atomEdges,gateEdges,parentEdges,corridorEdges,List.length_append,List.length_map]
  omega

theorem row_view {a b : Node q} (edge : (a,b)∈events q limit cut) : view q limit cut a=view q limit cut b := by
  rcases List.mem_append.mp edge with atom | rest
  · obtain ⟨e,mem,ends⟩ := List.mem_map.mp atom
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ends
    apply atom_view q limit cut
    apply (retained_paths q limit _ _).mp
    exact .cons ⟨e,mem,trivial,.inl ⟨rfl,rfl⟩⟩ (.nil _)
  rcases List.mem_append.mp rest with gate | rest
  · obtain ⟨e,present,ends⟩ := List.mem_map.mp gate
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ends
    obtain ⟨mem,paid⟩ := List.mem_filter.mp present
    obtain ⟨atShadow,atPrice⟩ := (ReferenceShadows.gate_link_iff _ _ _).mp mem
    have value := NativeShadowForest.finite_iff.mp atPrice
    rw [NativeShadowSeeds.computed_at] at value
    have opened : ShadowCompiler.price p e.state<cut := value ▸ of_decide_eq_true paid
    change ShadowCompiler.identify p cut e.state = .inl (NativeShadowPaths.core q limit cut e.shadow)
    rw [identify_open q limit cut opened,atShadow,shadow_core]
  rcases List.mem_append.mp rest with parent | corridor
  · obtain ⟨e,present,ends⟩ := List.mem_map.mp parent
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ends
    obtain ⟨mem,paid⟩ := List.mem_filter.mp present
    exact congrArg Sum.inl (NativeShadowPaths.Arc.core q (.inl ⟨e,mem,of_decide_eq_true paid,.inl ⟨rfl,rfl⟩⟩))
  · obtain ⟨e,present,ends⟩ := List.mem_map.mp corridor
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ends
    obtain ⟨mem,paid⟩ := List.mem_filter.mp present
    exact congrArg Sum.inl (NativeShadowPaths.Arc.core q (.inr ⟨e,mem,of_decide_eq_true paid,.inl ⟨rfl,rfl⟩⟩))

theorem Arc.view {a b : Node q} (edge : Arc q limit cut a b) : view q limit cut a=view q limit cut b :=
  edge.elim (row_view q limit cut) (fun h => (row_view q limit cut h).symm)

theorem Arc.reverse {a b : Node q} (edge : Arc q limit cut a b) : Arc q limit cut b a := edge.symm

theorem path_view {a b : Node q} (path : Path (Arc q limit cut) a b) : view q limit cut a=view q limit cut b := by
  induction path with
  | nil => rfl
  | cons edge _ ih => exact (edge.view q limit cut).trans ih

theorem shadow_arc {a b : Point q} (edge : NativeShadowPaths.Arc q limit cut a b) :
    Arc q limit cut (.inl a) (.inl b) := by
  rcases edge with ⟨e,mem,cheap,ends⟩ | ⟨e,mem,cheap,ends⟩
  · have listed : (Sum.inl e.child,Sum.inl e.parent)∈events q limit cut :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨mem,decide_eq_true cheap⟩,rfl⟩)))
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl listed
    · exact .inr listed
  · have listed : (Sum.inl e.tail,Sum.inl e.head)∈events q limit cut :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨mem,decide_eq_true cheap⟩,rfl⟩)))
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl listed
    · exact .inr listed

theorem shadow_path {a b : Point q} (path : Path (NativeShadowPaths.Arc q limit cut) a b) :
    Path (Arc q limit cut) (.inl a) (.inl b) := by
  induction path with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (shadow_arc q limit cut edge) ih

theorem gate_arc {x : Vertex q} (opened : ShadowCompiler.price p x<cut) :
    Arc q limit cut (.inr x) (.inl (shadow q x)) := by
  obtain ⟨price,gateAt,cheap⟩ := NativeShadowPaths.finite_gate q limit opened
  let e : ReferenceShadows.GateLink _ _ := ⟨x,shadow q x,price⟩
  have listed : e∈gates q limit := (ReferenceShadows.gate_link_iff _ _ _).mpr ⟨rfl,gateAt⟩
  exact .inl (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨listed,decide_eq_true cheap⟩,rfl⟩)))

theorem atom_path {x y : Vertex q} (path : Path atomStep x y) :
    Path (Arc q limit cut) (.inr x) (.inr y) := by
  have walk := (retained_paths q limit x y).mpr path
  have one {a b : Vertex q} (step : NativeMergeHierarchy.Arc (retained) (fun _ => True) a b) :
      Arc q limit cut (.inr a) (.inr b) := by
    obtain ⟨e,mem,_,ends⟩ := step
    have listed : (Sum.inr e.tail,Sum.inr e.head)∈events q limit cut :=
      List.mem_append_left _ (List.mem_map.mpr ⟨e,mem,rfl⟩)
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl listed
    · exact .inr listed
  clear path
  induction walk with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (one edge) ih

theorem connected_iff (x y : Vertex q) :
    Path (Arc q limit cut) (.inr x) (.inr y) ↔ ShadowCompiler.identify p cut x=ShadowCompiler.identify p cut y := by
  constructor
  · exact path_view q limit cut
  · intro same
    by_cases first : ShadowCompiler.price p x<cut
    · by_cases last : ShadowCompiler.price p y<cut
      · rw [identify_open q limit cut first,identify_open q limit cut last] at same
        have middle := shadow_path q limit cut (NativeShadowPaths.open_connected q limit first last (Sum.inl.inj same))
        exact (Path.cons (gate_arc q limit cut first) middle).append
          (.cons ((gate_arc q limit cut last).reverse q limit cut) (.nil _))
      · rw [identify_open q limit cut first,identify_closed q limit cut last] at same
        cases same
    · by_cases last : ShadowCompiler.price p y<cut
      · rw [identify_closed q limit cut first,identify_open q limit cut last] at same
        cases same
      · rw [identify_closed q limit cut first,identify_closed q limit cut last] at same
        exact atom_path q limit cut ((ThresholdComponents.components_iff _ _ _).mp (Sum.inr.inj same))

def component (x : Node q) : Node q := ThresholdComponents.names (events q limit cut) x

theorem named_iff (x y : Vertex q) : component q limit cut (.inr x)=component q limit cut (.inr y) ↔
    ShadowCompiler.identify p cut x=ShadowCompiler.identify p cut y :=
  (ThresholdComponents.components_iff _ _ _).trans (connected_iff q limit cut x y)

private theorem names_preserve {A B : Type*} [DecidableEq A] (f : A → B) (es : List (A×A))
    (same : ∀ edge∈es,f edge.1=f edge.2) (x : A) : f (ThresholdComponents.names es x)=f x := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    have kept := ih (fun edge h => same edge (List.mem_cons_of_mem _ h))
    change f (if ThresholdComponents.names es x=ThresholdComponents.names es e.2
      then ThresholdComponents.names es e.1 else ThresholdComponents.names es x)=f x
    split
    · rename_i equal
      exact (kept e.1).trans ((same e List.mem_cons_self).trans
        ((kept e.2).symm.trans ((congrArg f equal.symm).trans (kept x))))
    · exact kept x

theorem view_component (x : Node q) : view q limit cut (component q limit cut x)=view q limit cut x :=
  names_preserve (view q limit cut) (events q limit cut) (fun _ h => row_view q limit cut h) x

def quotientArc (a b : Node q) : Prop :=
  ∃ e∈(p).rows,e.cost<cut ∧ component q limit cut (.inr e.tail)=a ∧ component q limit cut (.inr e.head)=b

theorem projected_arc {a b : Node q} (edge : quotientArc q limit cut a b) :
    ShadowCompiler.quotientArc p cut (view q limit cut a) (view q limit cut b) := by
  obtain ⟨e,mem,cheap,first,last⟩ := edge
  refine ⟨e,mem,cheap,?_,?_⟩
  · rw [←first,view_component]
    rfl
  · rw [←last,view_component]
    rfl

theorem projected_path {a b : Node q} (path : Path (quotientArc q limit cut) a b) :
    Path (ShadowCompiler.quotientArc p cut) (view q limit cut a) (view q limit cut b) := by
  induction path with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (projected_arc q limit cut edge) ih

/-- Every actual planning row on a cycle of the materialized shadow
quotient is a loop. All component events come from the saved edge tables. -/
theorem acyclic {a b : Node q} (edge : quotientArc q limit cut a b) (back : Path (quotientArc q limit cut) b a) : a=b := by
  have same := NativeShadowSeeds.acyclic q limit cut (projected_arc q limit cut edge) (projected_path q limit cut back)
  obtain ⟨e,_,_,first,last⟩ := edge
  rw [←first,←last,view_component,view_component] at same
  exact first.symm.trans (((named_iff q limit cut e.tail e.head).mpr same).trans last)

end UndirectedSSSP.NativeShadowQuotient
