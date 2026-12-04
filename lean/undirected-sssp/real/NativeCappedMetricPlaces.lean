import NativePhysicalReserveRoutes
import NativeCappedTemporalLayout

/-! Metric licenses at the actual tree container of every compiled
instruction. Routing a packed child preserves the preorder reserve
slot, leaf base and all physically named sites. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedMetricPlaces

open scoped NNReal
open NativeColdGeometry (Tree)
open NativeClockGaps (Anchors Leg)
open NativePhysicalReserveTable (subtree number)
open NativePhysicalReserveAnchors (offset)
open NativeColdTerminal (Route)
open NativeCappedShape (Own)
open NativeColdFrontier (Head)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {full : Tree} (real : Site full → Option A)

inductive Place : (t : Tree) → (Site t → Option A) → Nat → Nat → Prop
  | physical (c : AffordablePlacement.Container full) :
    Place (subtree c) (real ∘ NativePhysicalReserveTable.embed c) (number c) (offset c)

theorem root : Place real full real 0 0 := Place.physical .here

theorem rename {t u : Tree} {name : Site t → Option A} {name' : Site u → Option A}
    (same : t=u) (links : HEq name name') (old : Place real t name i lo) : Place real u name' i lo := by
  cases same;rw [←eq_of_heq links];exact old

private theorem post {X Y Z Q : Type} (eq : X=Y) (f : X→Z) (g : Y→Z) (links : HEq f g) (q : Z→Q) :
    HEq (q ∘ f) (q ∘ g) := by cases eq;rw [eq_of_heq links]

theorem child {t u : Tree} {name : Site t → Option A} (old : Place real t name i lo) (r : Route w t u) :
    Place real u (name ∘ NativeCappedShape.embed r) (i+NativePhysicalReserveRoutes.nodes r) (lo+NativeCappedPhysicalOrigins.offset r) := by
  cases old with
  | physical c =>
    let d := NativePhysicalReserveRoutes.original c r
    have tree := NativePhysicalReserveRoutes.original_tree c r
    have names := post (congrArg Site tree) _ _ (NativePhysicalReserveRoutes.original_embed c r) real
    rw [←NativePhysicalReserveRoutes.original_number c r,←NativePhysicalReserveRoutes.original_offset c r]
    exact rename real tree names (.physical d)

variable (roads : ∀a b,Leg G pts a b)
local notation "reserve" => NativePhysicalReserveTable.reserve roads full real
local notation "spare" => NativePhysicalReserveTable.spare roads full real

theorem pairs {t : Tree} {name : Site t → Option A} (old : Place real t name i lo) {a b : A}
    (one : Own name a) (two : Own name b) : ∃leg : Leg G pts a b,leg.cost≤reserve i := by
  cases old with
  | physical c =>
    obtain ⟨x,atX⟩ := one;obtain ⟨y,atY⟩ := two
    exact NativePhysicalReserveTable.pairs roads full real c x y a b atX atY

theorem radius {t : Tree} {name : Site t → Option A} (old : Place real t name i lo) (read : Nat → Option A)
    (numbered : ∀x,read (OrderedCuts.rank x)=real x) (head : Head A t) (fallback : A)
    (valid : NativeColdRegistration.Valid read reserve i lo (head.view (p:=par))) {a : A} (owned : Own name a) :
    ∃road : Leg G pts a (NativePhysicalPackets.anchor read fallback head),road.cost≤(spare head.id:ℝ) := by
  cases old with
  | physical c =>
    obtain ⟨x,found⟩ := owned
    exact NativePhysicalReserveAnchors.radius roads full real read numbered c head fallback valid x a found

end UndirectedSSSP.NativeCappedMetricPlaces
