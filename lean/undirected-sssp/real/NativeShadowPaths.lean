import NativeShadowForest
import ReferenceShadowPaths

/-! A finite gate reaches its real pivot through the emitted private
and owner-parent shadows. Available corridor cuts connect those pivots
through their retained physical endpoint shadows. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowPaths
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeRadialCompiler (referenceGraph)
open NativeShadowForest (Point Edge anchor table shadow old inherited corridors gates demands)
open NativeShadowGeometry (Price)
open ReferenceShadows (Descends GateLink CorridorLink Demand)
open ReferenceDetours (Host)
open Bottleneck (Path)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "out" => referenceGraph q
local notation "H" => (out).reference.index.size
local notation "E" => (HostReferencePairs.representatives (out).reference.edges).length

def owner : Point q → Host out := Fin.addCases (ReferenceGateRadii.owner out)
  (fun x => ReferenceGateRadii.owner out (anchor q x))

theorem owner_old (x : Host out) : owner q (old q x)=ReferenceGateRadii.owner out x :=
  Fin.addCases_left x

theorem owner_shadow (x : Vertex q) : owner q (shadow q x)=ReferenceGateRadii.owner out (anchor q x) :=
  Fin.addCases_right x

theorem old_descends {x y : Host out} (path : Descends (ReferenceShadows.ownerIndex out) x y) :
    Descends (table q) (old q x) (old q y) := by
  induction path with
  | nil => exact .nil _
  | @cons x y z step rest ih =>
    obtain ⟨id,edge⟩ := ((ReferenceShadows.ownerIndex out).up_iff x y).mp step
    have saved := ExtendedShadowIndex.old_at (ReferenceShadows.ownerIndex out) (anchor q) x
    rw [edge] at saved
    exact .cons (((table q).up_iff _ _).mpr ⟨Fin.castAdd V id,saved⟩) ih

theorem point_descends (x : Point q) : Descends (table q) x (old q (owner q x)) := by
  induction x using Fin.addCases with
  | left x =>
    simpa only [old,owner,Fin.addCases_left] using old_descends q (ReferenceShadowPaths.owner_route out x)
  | right x =>
    have parent := ExtendedShadowIndex.private_at (ReferenceShadows.ownerIndex out) (anchor q) x
    have first := ((table q).up_iff _ _).mpr ⟨Fin.natAdd E x,parent⟩
    have up := old_descends q (ReferenceShadowPaths.owner_route out (anchor q x))
    simp only [old] at up
    simpa only [Descends,GateSweep.reaches,old,owner,Fin.addCases_right] using Path.cons first up

def Arc (limit : Nat) (cut : Price) (x y : Point q) : Prop :=
  (∃ edge∈inherited q limit,(↑(ofLex edge.stamp).1:Price)<cut ∧
    ((edge.child=x ∧ edge.parent=y) ∨ (edge.parent=x ∧ edge.child=y))) ∨
  (∃ edge∈corridors q,(edge.price:Price)<cut ∧
    ((edge.tail=x ∧ edge.head=y) ∨ (edge.head=x ∧ edge.tail=y)))

theorem Arc.reverse {limit : Nat} {cut : Price} {x y : Point q} (h : Arc q limit cut x y) : Arc q limit cut y x := by
  rcases h with ⟨e,mem,paid,ends⟩ | ⟨e,mem,paid,ends⟩
  · exact .inl ⟨e,mem,paid,ends.elim (fun h => .inr h.symm) (fun h => .inl h.symm)⟩
  · exact .inr ⟨e,mem,paid,ends.elim (fun h => .inr h.symm) (fun h => .inl h.symm)⟩

theorem demand_to_root (limit : Nat) {cut : Price} {d : Demand (H+V)}
    (present : d∈demands q limit) (cheap : (d.price:Price)<cut) :
    Path (Arc q limit cut) d.anchor (old q (owner q d.anchor)) := by
  have paid := ReferenceShadowPaths.demand_route (table q) (demands q limit)
    (fun cost => (cost:Price)<cut) (fun h a => (WithTop.coe_le_coe.mpr h).trans_lt a)
    present cheap (point_descends q d.anchor)
  exact paid.mono (fun ⟨edge,mem,afford,left,right⟩ => .inl ⟨edge,mem,afford,.inl ⟨left,right⟩⟩)

theorem finite_gate (limit : Nat) {cut : Price} {x : Vertex q}
    (opened : ShadowCompiler.price (NativeShadowSeeds.input q limit) x<cut) :
    ∃ p,NativeShadowForest.gate q limit x=some p ∧ (p:Price)<cut := by
  rw [←NativeShadowSeeds.computed_at] at opened
  generalize eq : (NativeShadowSeeds.computed q limit).get x=value at opened
  induction value using WithTop.recTopCoe with
  | top => exact False.elim ((not_lt_of_ge le_top) opened)
  | coe p => exact ⟨p,NativeShadowForest.finite_iff.mpr eq,opened⟩

theorem gate_demand (limit : Nat) {x : Vertex q} {p : ℝ≥0}
    (present : NativeShadowForest.gate q limit x=some p) :
    (⟨shadow q x,p,x.val⟩ : Demand (H+V))∈demands q limit := by
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨⟨x,shadow q x,p⟩,?_,rfl⟩
  exact (ReferenceShadows.gate_link_iff _ _ _).mpr ⟨rfl,present⟩

theorem gate_to_root (limit : Nat) {cut : Price} {x : Vertex q}
    (opened : ShadowCompiler.price (NativeShadowSeeds.input q limit) x<cut) :
    Path (Arc q limit cut) (shadow q x)
      (old q ((NativeShadowSeeds.input q limit).owner x)) := by
  obtain ⟨p,gateAt,cheap⟩ := finite_gate q limit opened
  have up := demand_to_root q limit (gate_demand q limit gateAt) cheap
  change Path (Arc q limit cut) (shadow q x) (old q (owner q (shadow q x))) at up
  rw [owner_shadow] at up
  have same : (NativeShadowSeeds.input q limit).owner x=ReferenceGateRadii.owner out (anchor q x) := rfl
  rwa [same]

private theorem corridor_demands (limit : Nat) {c : CorridorLink (H+V) (E+V)} (mem : c∈corridors q) :
    ∀ d∈c.demands V,d∈demands q limit := by
  intro d member
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,mem,member⟩)

theorem corridor_roots (limit : Nat) {cut : Price} {c : NativeGateCuts.Cut q}
    (emitted : c∈ReferenceCorridors.compile out) (cheap : (ReferenceCorridors.price out c.edge:Price)<cut) :
    Path (Arc q limit cut) (old q c.upper) (old q c.lower) := by
  let edge := NativeShadowForest.corridor q (ReferenceShadows.corridorRow out c)
  have present : edge∈corridors q := List.mem_map.mpr ⟨ReferenceShadows.corridorRow out c,
    List.mem_map.mpr ⟨c,emitted,rfl⟩,rfl⟩
  have first := demand_to_root q limit (corridor_demands q limit present _ (List.mem_cons_self)) cheap
  have last := demand_to_root q limit (corridor_demands q limit present _ (List.mem_cons_of_mem _ List.mem_cons_self)) cheap
  have ends := ReferenceGateCorridors.cut_owner out emitted
  change Path (Arc q limit cut) edge.tail (old q (owner q edge.tail)) at first
  change Path (Arc q limit cut) edge.head (old q (owner q edge.head)) at last
  have left : owner q edge.tail=c.upper := (owner_old q _).trans ends.1
  have right : owner q edge.head=c.lower := (owner_old q _).trans ends.2
  rw [left] at first
  rw [right] at last
  exact (Kruskal.reverse_path (fun step => step.reverse q) first).append
    (.cons (.inr ⟨edge,present,cheap,.inl ⟨rfl,rfl⟩⟩) last)

theorem parent_owner {x y : Point q} {i : Edge q} (edge : (table q).parents.get x=some (y,i)) :
    owner q x=owner q y := by
  change (ExtendedShadowIndex.parents _ (anchor q)).get x=some (y,i) at edge
  induction x using Fin.addCases with
  | left x =>
    rw [ExtendedShadowIndex.old_at] at edge
    obtain ⟨⟨z,j⟩,hit,eq⟩ := Option.map_eq_some_iff.mp edge
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨kept,⟨row,read,_,ends⟩⟩ := ReferenceShadows.owner_index_edge out hit
    have equal := Option.some.inj read
    subst row
    have walk : TruncatedPrim.Walk (ReferenceMarkedForest.graph (HostReferencePairs.reduce (out).reference.edges))
        (ReferenceOwners.uncut out) z x := by
      rcases ends with ⟨src,dst⟩ | ⟨dst,src⟩
      · exact .cons ⟨(j,false),kept,src,dst⟩ (.nil _)
      · exact .cons ⟨(j,true),kept,src,dst⟩ (.nil _)
    simpa only [owner,Fin.addCases_left] using (ReferenceGateCorridors.uncut_owner out walk).symm
  | right x =>
    rw [ExtendedShadowIndex.private_at] at edge
    obtain ⟨rfl,rfl⟩ := Option.some.inj edge
    simp only [owner,Fin.addCases_right,Fin.addCases_left]

def core (limit : Nat) (cut : Price) (x : Point q) : Host out :=
  ThresholdComponents.names (ShadowCompiler.cuts (NativeShadowSeeds.input q limit) cut) (owner q x)

theorem cut_named (limit : Nat) {cut : Price} {c : NativeGateCuts.Cut q}
    (emitted : c∈ReferenceCorridors.compile out) (cheap : (ReferenceCorridors.price out c.edge:Price)<cut) :
    ThresholdComponents.names (ShadowCompiler.cuts (NativeShadowSeeds.input q limit) cut) c.upper =
      ThresholdComponents.names (ShadowCompiler.cuts (NativeShadowSeeds.input q limit) cut) c.lower := by
  apply ThresholdComponents.edge_names
  apply Or.inl
  apply List.mem_map.mpr
  refine ⟨NativeShadowGeometry.corridor q c,List.mem_filter.mpr ⟨?_,decide_eq_true cheap⟩,rfl⟩
  exact List.mem_map.mpr ⟨c,emitted,rfl⟩

theorem corridor_core (limit : Nat) {cut : Price} {c : CorridorLink (H+V) (E+V)}
    (mem : c∈corridors q) (cheap : (c.price:Price)<cut) : core q limit cut c.tail=core q limit cut c.head := by
  obtain ⟨raw,present,rfl⟩ := List.mem_map.mp mem
  obtain ⟨c,emitted,rfl⟩ := List.mem_map.mp present
  have ends := ReferenceGateCorridors.cut_owner out emitted
  have result := cut_named q limit emitted cheap
  simpa only [core,NativeShadowForest.corridor,ReferenceShadows.corridorRow,
    owner_old,ends.1,ends.2] using result

theorem Arc.core {limit : Nat} {cut : Price} {x y : Point q} (edge : Arc q limit cut x y) :
    core q limit cut x=core q limit cut y := by
  rcases edge with ⟨e,mem,_,ends⟩ | ⟨e,mem,paid,ends⟩
  · have equal := congrArg (ThresholdComponents.names (ShadowCompiler.cuts (NativeShadowSeeds.input q limit) cut))
      (parent_owner q ((ReferenceShadows.tree_link_iff _ _ _).mp mem).1)
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact equal
    · exact equal.symm
  · have equal := corridor_core q limit mem paid
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact equal
    · exact equal.symm

theorem path_core {limit : Nat} {cut : Price} {x y : Point q} (path : Path (Arc q limit cut) x y) :
    core q limit cut x=core q limit cut y := by
  induction path with
  | nil => rfl
  | cons step _ ih => exact (step.core q).trans ih

theorem core_route (limit : Nat) {cut : Price} {x y : Host out}
    (same : ThresholdComponents.names (ShadowCompiler.cuts (NativeShadowSeeds.input q limit) cut) x =
      ThresholdComponents.names (ShadowCompiler.cuts (NativeShadowSeeds.input q limit) cut) y) :
    Path (Arc q limit cut) (old q x) (old q y) := by
  have one {a b : Host out} (mem : (a,b)∈ShadowCompiler.cuts (NativeShadowSeeds.input q limit) cut) :
      Path (Arc q limit cut) (old q a) (old q b) := by
    obtain ⟨r,present,ends⟩ := List.mem_map.mp mem
    obtain ⟨stored,cheap⟩ := List.mem_filter.mp present
    obtain ⟨c,emitted,rfl⟩ := List.mem_map.mp stored
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ends
    exact corridor_roots q limit emitted (of_decide_eq_true cheap)
  have path := (ThresholdComponents.components_iff _ _ _).mp same
  clear same
  induction path with
  | nil => exact .nil _
  | cons step _ ih =>
    rcases step with forward | backward
    · exact (one forward).append ih
    · exact (Kruskal.reverse_path (fun edge => edge.reverse q) (one backward)).append ih

theorem open_connected (limit : Nat) {cut : Price} {x y : Vertex q}
    (first : ShadowCompiler.price (NativeShadowSeeds.input q limit) x<cut)
    (last : ShadowCompiler.price (NativeShadowSeeds.input q limit) y<cut)
    (same : ThresholdComponents.names (ShadowCompiler.cuts (NativeShadowSeeds.input q limit) cut)
        ((NativeShadowSeeds.input q limit).owner x) =
      ThresholdComponents.names (ShadowCompiler.cuts (NativeShadowSeeds.input q limit) cut)
        ((NativeShadowSeeds.input q limit).owner y)) :
    Path (Arc q limit cut) (shadow q x) (shadow q y) :=
  ((gate_to_root q limit first).append (core_route q limit same)).append
    (Kruskal.reverse_path (fun edge => edge.reverse q) (gate_to_root q limit last))

end UndirectedSSSP.NativeShadowPaths
