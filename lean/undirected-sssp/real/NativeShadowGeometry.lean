import NativeGateRoutes
import NativeWideDefining
import ShadowCompiler

/-! The actual four-copy planner supplies every premise of the shadow
cycle theorem. Gate seeds may be any source-independent block arrays. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowGeometry
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters referenceGraph)
open NativeWideRows (edges entries mesh macroRow outerPrice)
open NativeWideBlocks (index decode position)
open NativeWideDefining (role Row Vertex)
open NativeRoles (Address)
open NativeGatePrices (host star)
open ReferenceGateRadii (owner)
open LocalCopies (Arc)
open OriginalOutput (OriginalWalk)
open Bottleneck (Path)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "E" => edges q 4
local notation "M" => mesh q 4
local notation "mac" => macroRow q
local notation "bank" => NativeWideBlocks.bank E M mac
local notation "out" => referenceGraph q
abbrev Price := WithTop ℝ≥0
def blocks := (NativeRadialSCC.components (NativeWideBlocks.net E M mac (fun _ => true))).1
abbrev Block := Fin (blocks q)

def projected (a : Row q) : ShadowCompiler.Row (Vertex q) Price :=
  ⟨index a.tail,index a.head,NativeWideBlocks.price E a,NativeWideBlocks.reset mac a⟩

def corridor (c : NativeGateCuts.Cut q) : ShadowCompiler.Row (ReferenceDetours.Host out) Price :=
  ⟨c.upper,c.lower,ReferenceCorridors.price out c.edge,false⟩

def input (front back : Vector Price (blocks q)) : ShadowCompiler.Input (4*(8*N)) (blocks q)
    (ReferenceDetours.Host out) Price :=
  let ranks := (NativeRadialSCC.components (NativeWideBlocks.net E M mac (fun _ => true))).2.owner
  let coords := (NativeRadialCompiler.budgets q).sites
  let pivot := ReferenceGateRadii.owner out
  let hosts := host q
  { owner x := pivot (hosts (role q x).site)
    position x := (ranks.get (index (decode x))).rev
    radius x := (coords.get (role q x).site).rStar
    rows := (bank).map (projected q)
    corridors := (ReferenceCorridors.compile out).map (corridor q)
    front := front
    back := back }

private theorem generated (i : NativeWideRows.Id q) : ((entries q).get i).Generated (P).guard (NativeRoles.table (geometry q P)) :=
  (NativeBaseForest.demands_exact (geometry q P) (P).guard _).mp (List.get_mem _ i)

theorem physical (a : Row q) (mem : a∈bank) :
    (a.id=none ∧ role q (index a.tail)=role q (index a.head)) ∨
    ∃ i : NativeWideRows.Id q, a.id=some i ∧
      ((role q (index a.tail)=((entries q).get i).tail ∧ role q (index a.head)=((entries q).get i).head) ∨
        (role q (index a.tail)=((entries q).get i).head ∧ role q (index a.head)=((entries q).get i).tail)) := by
  have inc := ExecutionBridge.actual_arc mem
  cases id : a.id with
  | none =>
    left
    have cut := ExecutionBridge.turn_incidence (by simpa only [ExecutionBridge.augmentedId,id,ExecutionBridge.arcWeight] using inc)
    exact ⟨rfl,by simp only [role,NativeWideBlocks.decode_index]; rw [cut.2]⟩
  | some i =>
    right
    have one := ExecutionBridge.numbered_incidence_iff.1
      (by simpa only [ExecutionBridge.augmentedId,id] using inc)
    obtain ⟨t,look,_,ends⟩ := one
    have eq : (E).get i=t := Option.some.inj look
    subst t
    have entry : (E).get i=⟨((entries q).get i).tail.index,((entries q).get i).head.index,outerPrice q 4 ((entries q).get i)⟩ :=
      Vector.getElem_map _ i.isLt
    rw [entry] at ends
    refine ⟨i,rfl,?_⟩
    rcases ends with ⟨l,r⟩ | ⟨l,r⟩
    · left
      simp only [role,NativeWideBlocks.decode_index,←l,←r,Address.decode_index]
      exact ⟨trivial,trivial⟩
    · right
      simp only [role,NativeWideBlocks.decode_index,←l,←r,Address.decode_index]
      exact ⟨trivial,trivial⟩

theorem endpoint_radius (a : Row q) (mem : a∈bank)
    (diff : star q (role q (index a.tail)).site≠star q (role q (index a.head)).site ∨ NativeWideBlocks.reset mac a=true) :
    max (star q (role q (index a.tail)).site) (star q (role q (index a.head)).site) ≤ NativeWideBlocks.price E a := by
  rcases physical q a mem with ⟨zero,same⟩ | ⟨i,id,ends⟩
  · rcases diff with ne | reset
    · exact False.elim (ne (congrArg (fun r : Address N => star q r.site) same))
    · simp [NativeWideBlocks.reset,zero] at reset
  · have entry : ((E).get i).weight=outerPrice q 4 ((entries q).get i) := by
      exact congrArg OriginalOutput.Edge.weight (Vector.getElem_map _ i.isLt)
    change _≤a.id.elim 0 (fun j => ((E).get j).weight)
    rw [id,Option.elim_some,entry]
    have apply (unequal : star q ((entries q).get i).tail.site≠star q ((entries q).get i).head.site) :=
      NativeGatePrices.endpoints q ((entries q).get i) (generated q i) (.inr unequal)
    have macroPay (reset : NativeWideBlocks.reset mac a=true) :=
      NativeGatePrices.endpoints q ((entries q).get i) (generated q i)
        (.inl (of_decide_eq_true (by simpa only [NativeWideBlocks.reset,id,Option.elim_some,NativeWideRows.macroRow] using reset)))
    rcases ends with ⟨l,r⟩ | ⟨r,l⟩
    · rw [l,r]
      exact diff.elim (fun h => apply (by simpa [l,r] using h)) macroPay
    · rw [l,r,max_comm]
      exact diff.elim (fun h => apply (by simpa [l,r] using Ne.symm h)) macroPay

theorem route (a : Row q) (mem : a∈bank) :
    Path (ReferenceGateCorridors.Arc out (NativeWideBlocks.price E a))
      (owner out (host q (role q (index a.tail)).site)) (owner out (host q (role q (index a.head)).site)) := by
  rcases physical q a mem with ⟨_,same⟩ | ⟨i,id,ends⟩
  · rw [same]
    exact .nil _
  · have entry : ((E).get i).weight=outerPrice q 4 ((entries q).get i) :=
      congrArg OriginalOutput.Edge.weight (Vector.getElem_map _ i.isLt)
    have cost : NativeWideBlocks.price E a=outerPrice q 4 ((entries q).get i) := by simp [NativeWideBlocks.price,id,entry]
    have actual := NativeGateRoutes.generated q ((entries q).get i) (generated q i)
    rw [cost]
    rcases ends with ⟨l,r⟩ | ⟨l,r⟩
    · rwa [l,r]
    · rw [l,r]
      exact Kruskal.reverse_path (fun h => h.reverse) actual

theorem geometry (front back : Vector Price (blocks q)) : ShadowCompiler.Geometry (input q front back) := by
  constructor
  · intro e mem rad
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp mem
    change position E M mac (fun _ => true) (decode (index a.tail))≤position E M mac (fun _ => true) (decode (index a.head))
    rw [NativeWideBlocks.decode_index,NativeWideBlocks.decode_index]
    exact NativeWideBlocks.ordered E M mac _ found rad rfl
  · intro e mem ne
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp mem
    have diff : star q (role q (index a.tail)).site≠star q (role q (index a.head)).site :=
      fun eq => ne (congrArg (fun v : ℝ≥0 => (v:Price)) eq)
    change max (star q (role q (index a.tail)).site:Price) (star q (role q (index a.head)).site:Price) ≤ (NativeWideBlocks.price E a:Price)
    exact_mod_cast endpoint_radius q a found (.inl diff)
  · intro e mem reset
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp mem
    change (star q (role q (index a.tail)).site:Price) ≤ (NativeWideBlocks.price E a:Price)
    exact_mod_cast (le_max_left _ _).trans (endpoint_radius q a found (.inr reset))
  · intro e mem
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp mem
    apply (route q a found).mono
    rintro x y ⟨c,listed,small,ends⟩
    refine ⟨corridor q c,List.mem_map.mpr ⟨c,listed,rfl⟩,?_,?_⟩
    · change (ReferenceCorridors.price out c.edge:Price)≤(NativeWideBlocks.price E a:Price)
      exact_mod_cast small
    · rcases ends with a | b
      · exact .inl a
      · exact .inr b.symm

theorem acyclic (front back : Vector Price (blocks q)) (limit : Price) {x y}
    (edge : ShadowCompiler.quotientArc (input q front back) limit x y)
    (returnPath : Path (ShadowCompiler.quotientArc (input q front back) limit) y x) : x=y :=
  ShadowCompiler.acyclic _ (geometry q front back) _ edge returnPath

end UndirectedSSSP.NativeShadowGeometry
