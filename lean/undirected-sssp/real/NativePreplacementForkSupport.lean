import NativePreplacementPortOwners
import NativeBufferedForkCatalogue

/-! A calibrated fork pays for one set of sources. Exterior forks carry every
original vertex of every held zone to the same issued combined-certificate
host, including binary suffixes in a multiway catalogue weld. Interior forks
retain their exact zone and the held local port for the atom lookup. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativePreplacementForkSupport
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Zone)
open NativeZeroGraft (Shell item plain)
open NativeCappedForest (ClockTree)
open NativeBufferedHostOwners (Tagged erase)
open NativeGraftPlateauOrigins (Fork Contains width)
open NativeCertificateRestrictions (Node)
open NativeMergeHierarchy (Tree Link)
open NativePreplacementGraft (shell patch)
open AffordablePlacement (Container)
open MarkTree (Site)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prep : NativeVariableCenters.Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit prep idx ε) (C : Nat) (cp : 0<C)
local notation "N" => NativeGraftSourceProgram.oldCount q
local notation "field" => NativeBufferedScaleSlots.slots b C cp
local notation "unitAt" => NativeBufferedScaleSlots.unit field (NativeBufferedWidths.width idx ε)
local notation "zoneTree" => patch b (NativeInnerScaleSlots.directory b C cp)
local notation "stage" => shell b field
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
local notation "source" => NativeGraftCombinedForest.tree b
local notation "issued" => NativePreplacementClocks.hosts C cp

inductive Owner where
  | atom (z : Zone b) (c : Container (zoneTree z))
  | exterior (t : NativeRecordLegs.Outer q) (kept : t∈roots)
      (h : NativePreplacementClocks.Host (source t)) (stock : h∈issued (source t))

variable {b C cp} in
def Owner.unit : Owner b C cp → ℝ
  | .atom _ c => c.height
  | .exterior _ _ h _ => h.level.now.tape.unit

variable {b C cp} in
def Owner.covers : Owner b C cp → (z : Zone b) → Site (zoneTree z) → Prop
  | .atom a c, z, y => ∃ same : z=a, c.Holds (congrArg zoneTree same ▸ y)
  | .exterior _ _ h _, z, _ => ∀ k∈z.raw.leaves, NativeGraftInnerSources.old q k∈h.source.tree.leaves

private def Supports {s : Shell (Zone b)} (f : Fork zoneTree s) : Prop :=
  ∃ o : Owner b C cp, o.unit = width f ∧
    ∀ x y, Contains f x y → o.covers (item s x) y

private theorem scopes (t : Tagged N) (x : Site (plain (stage t))) :
    (item (stage t) x).raw.leaves ⊆ t.leaves := by
  induction t with
  | leaf a => cases x; exact fun _ h => h
  | join l e r il ir =>
    by_cases zero : e.height.1=0
    · revert x
      rw [show stage (.join l e r)=.pocket (NativeGraftedClocks.zone b (erase (.join l e r))) by simp only [shell,zero,ite_true]]
      intro x
      cases x
      simp only [item, NativeGraftedClocks.zone, erase, NativeGraftSourceMap.leaves, List.map_id_fun]
      exact fun _ h => h
    · revert x
      rw [show stage (.join l e r)=.branch (stage l) (unitAt e.height.1 e.height.2) (stage r) by simp only [shell,ite_eq_right zero]]
      intro x
      cases x with
      | left x => exact fun _ h => List.mem_append_left _ (il x h)
      | right x => exact fun _ h => List.mem_append_right _ (ir x h)

private theorem pocket (z : Zone b) (f : Fork zoneTree (.pocket z)) : Supports b C cp f := by
  cases f with
  | inner c =>
    refine ⟨.atom z c,rfl,?_⟩
    intro x y h
    cases x
    exact ⟨rfl,h⟩

private theorem branch (L R : Shell (Zone b)) (w : ℝ) (f : Fork zoneTree (.branch L w R))
    (a : ∀ f : Fork zoneTree L, Supports b C cp f)
    (d : ∀ f : Fork zoneTree R, Supports b C cp f)
    (o : Owner b C cp) (fee : o.unit=w)
    (covers : ∀x y, o.covers (item (.branch L w R) x) y) : Supports b C cp f := by
  cases f with
  | top => exact ⟨o,fee,fun x y _ => covers x y⟩
  | left f =>
    obtain ⟨g,unit,safe⟩ := a f
    refine ⟨g,unit,?_⟩
    intro x y h
    cases x with
    | left x => exact safe x y h
    | right => exact False.elim h
  | right f =>
    obtain ⟨g,unit,safe⟩ := d f
    refine ⟨g,unit,?_⟩
    intro x y h
    cases x with
    | left => exact False.elim h
    | right x => exact safe x y h

private theorem tree (t : Tagged N) (f : Fork zoneTree (stage t))
    (catalogue : ∀ v : Node t, ∀ l e r, v.tree=.join l e r → 0<e.height.1 →
      ∃ root∈roots, ∃ h∈issued (source root), h.level.now.tape.unit=unitAt e.height.1 e.height.2 ∧
        ∀k∈v.tree.leaves, NativeGraftInnerSources.old q k∈h.source.tree.leaves) :
    Supports b C cp f := by
  induction t with
  | leaf x => exact pocket b C cp _ f
  | join l e r il ir =>
    by_cases zero : e.height.1=0
    · revert f
      rw [show stage (.join l e r)=.pocket (NativeGraftedClocks.zone b (erase (.join l e r))) by simp only [shell,zero,ite_true]]
      intro f
      exact pocket b C cp _ f
    · have eq : stage (.join l e r)=.branch (stage l) (unitAt e.height.1 e.height.2) (stage r) := by
        simp only [shell,ite_eq_right zero]
      obtain ⟨rt,kept,h,stock,fee,covered⟩ := catalogue .root l e r rfl (Nat.pos_of_ne_zero zero)
      have all (x : Site (plain (.branch (stage l) (unitAt e.height.1 e.height.2) (stage r)))) :
          (item (.branch (stage l) (unitAt e.height.1 e.height.2) (stage r)) x).raw.leaves ⊆
            (Tree.join l e r).leaves := by
        cases x with
        | left x => exact fun _ h => List.mem_append_left _ (scopes b C cp l x h)
        | right x => exact fun _ h => List.mem_append_right _ (scopes b C cp r x h)
      revert f
      rw [eq]
      intro f
      exact branch b C cp _ _ _ f
        (fun v => il v (fun node l e r same live => catalogue (.left node) l e r same live))
        (fun v => ir v (fun node l e r same live => catalogue (.right node) l e r same live))
        (.exterior rt kept h stock) fee (fun x _ k inside => covered k (all x inside))

theorem actual (eps : 0<ε) (t : Tagged N) (member : t∈NativeBufferedHostOwners.run q limit)
    (f : Fork zoneTree (stage t)) :
    ∃ o : Owner b C cp, o.unit=width f ∧
      ∀ x y, Contains f x y → o.covers (item (stage t) x) y := by
  exact tree b C cp t f (fun v _ _ _ same pos => NativeBufferedForkCatalogue.calibrated b eps C cp t member v same pos)

variable {b C cp} in
def Owner.original (eps : 0<ε) : Owner b C cp → NativeWideDefining.Vertex q → Prop
  | .atom z c, v => z.raw ∈ NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1 ∧
      NativeShadowGroups.embed q v ∈ z.raw.leaves ∧
      c.Holds (NativeRetimePayment.forward (NativePreplacementGraft.patch_fit b C cp eps z) (z.site v))
  | .exterior _ _ h _, v => NativeGraftInnerSources.old q (NativeShadowGroups.embed q v) ∈ h.source.tree.leaves

private theorem original_at (eps : 0<ε) (o : Owner b C cp) {a z : Zone b} (same : a=z)
    (v : NativeWideDefining.Vertex q) (zone : z.raw ∈ NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1)
    (inside : NativeShadowGroups.embed q v ∈ z.raw.leaves)
    (y : Site (zoneTree a)) (ord : OrderedCuts.rank y = OrderedCuts.rank (z.site v))
    (holds : o.covers a y) : o.original eps v := by
  subst a
  cases o with
  | exterior t member h stock => exact holds _ inside
  | atom w c =>
    obtain ⟨eq, kept⟩ := holds
    subst w
    have leaf : y = NativeRetimePayment.forward (NativePreplacementGraft.patch_fit b C cp eps z) (z.site v) :=
      NativeGraftRanks.injective _ (ord.trans (NativeRetimePayment.ordinal _ _).symm)
    exact ⟨zone, inside, leaf ▸ kept⟩

open NativeMemoryGraft (Fees install row)
open NativeGraftedNames (Book)
open NativePreplacementGraft (clock inner_fit)
open OrderedCuts (rank)
variable (eps : 0<ε) (fees : Fees q ε) (one : Book b) (t : Tagged (NativeGraftSourceProgram.oldCount q))
  (raw : erase t = one.root.raw) (member : t ∈ NativeBufferedHostOwners.run q limit)
  (listed : one.root.raw ∈ NativeBufferedForest.run q limit)
local notation "inner" => inner_fit b C cp (install fees one) eps t raw listed
local notation "holds" => NativePreplacementPortOwners.Held b eps C cp fees one t raw listed
local notation "base" => NativeZeroGraft.put zoneTree (stage t) none

include member in
/-- One receipt for the whole physical container. Every originally registered
vertex under an exterior receipt belongs to the very same certificate host.
An atom receipt identifies its actual transported port in the retained zone. -/
theorem registered (c : Container (clock b (install fees one) field (NativeInnerScaleSlots.directory b C cp) t))
    (live : 0<c.height) :
    (∃ u : Site base, c.height = ((row fees one) (rank u)).price ∧
      ∀ x v, holds c x v → NativeRetimePayment.forward inner (one.root.site x v) = u) ∨
    (∃ o : Owner b C cp, o.unit=c.height ∧
      ∀ x v, NativeShadowGroups.embed q v ∈ (item one.root.shell x).raw.leaves →
        holds c x v → o.original eps v) := by
  rcases NativePreplacementPortOwners.support b eps C cp fees one t raw listed c live with oneLeaf | many
  · exact .inl oneLeaf
  · obtain ⟨f, fee, support⟩ := many
    obtain ⟨o, price, cover⟩ := actual b C cp eps t member f
    refine .inr ⟨o, price.trans fee, ?_⟩
    intro x v ins held
    obtain ⟨y, ord, atFork⟩ := support x v held
    have eq := NativePreplacementPortPaths.label (NativePreplacementGraft.root_matches b C cp eps one.root t raw listed) x
    exact original_at b C cp eps o eq v (one.root.kept listed x) ins y ord (cover _ y atFork)

end UndirectedSSSP.NativePreplacementForkSupport
