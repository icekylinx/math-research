import NativePreplacementPortOwners
import NativeInnerScaleOwners

/-! Recover every original atom vertex behind a retimed physical leaf. A
collapsed zero component may have several original vertices at that leaf.
They are all retained in the same uncontracted combined-source subtree. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativePreplacementInnerPortSupport
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeRetimePayment (Fits forward)
open NativeCertificateRestrictions (Node)
open NativeInnerScaleOwners (Slice)
open NativeGraftPositiveScale (Input Edge)
open NativeMergeHierarchy (Tree)
open AffordablePlacement (Container)
open MarkTree (Site)

open NativeGraftContainerOrigins (address path)

theorem traced {t u : ClockTree} (fit : Fits t u) (c : Container u) :
    ∃ d : Container t, address d=address c ∧ ∀ x, c.Holds (forward fit x) ↔ d.Holds x := by
  induction fit with
  | leaf x => cases c; exact ⟨.here, rfl, fun _ => Iff.rfl⟩
  | join lo hi hl hr il ir =>
    cases c with
    | here => exact ⟨.here, rfl, fun _ => Iff.rfl⟩
    | left c =>
      obtain ⟨d,eq,hold⟩ := il c
      refine ⟨.left d,congrArg (false :: ·) eq,?_⟩
      intro x
      cases x with
      | left x => exact hold x
      | right x => rfl
    | right c =>
      obtain ⟨d,eq,hold⟩ := ir c
      refine ⟨.right d,congrArg (true :: ·) eq,?_⟩
      intro x
      cases x with
      | left x => rfl
      | right x => exact hold x

theorem pulled {t u : ClockTree} (fit : Fits t u) (c : Container u) :
    ∃ d : Container t, ∀ x, c.Holds (forward fit x) ↔ d.Holds x := by
  obtain ⟨d,_,law⟩ := traced fit c
  exact ⟨d,law⟩

private theorem fork {k : Nat} (raw : Input k) (clock : Tree k (Edge k) ℝ)
    (aligned : NativeScaleDivergence.Aligned (NativeGraftPositiveScale.view raw) clock)
    (c : Container (clock.erase (fun _ => false))) (pos : 0<c.height)
    (u : Node raw) (same : path u=address c) :
    ∃(l r : Input k) (e : Edge k) (L R : Tree k (Edge k) ℝ) (f : NativeMergeHierarchy.Link k (Edge k) ℝ),
      Slice raw clock (.join l e r) (.join L f R) ∧ f.height=c.height ∧ u.tree=.join l e r := by
  induction raw generalizing clock with
  | leaf x => cases aligned; cases c; exact False.elim (lt_irrefl _ pos)
  | join l e r il ir =>
    rw [NativeGraftPositiveScale.view] at aligned
    split at aligned
    · cases aligned with
      | @join _ _ L R edge val low hi left right =>
        cases c with
        | here =>
          cases u with
          | root => exact ⟨l,r,e,L,R,_,.here,rfl,rfl⟩
          | left | right => contradiction
        | left c =>
          cases u with
          | root => contradiction
          | right u => cases same
          | left u =>
            obtain ⟨l',r',e',L',R',f',part,fee,tree⟩ := il L left c pos u (List.cons.inj same).2
            exact ⟨l',r',e',L',R',f',.left part,fee,tree⟩
        | right c =>
          cases u with
          | root => contradiction
          | left u => cases same
          | right u =>
            obtain ⟨l',r',e',L',R',f',part,fee,tree⟩ := ir R right c pos u (List.cons.inj same).2
            exact ⟨l',r',e',L',R',f',.right part,fee,tree⟩
    · cases aligned; cases c; exact False.elim (lt_irrefl _ pos)

theorem embed {k : Nat} {t u : Input k} {T U : Tree k (Edge k) ℝ}
    (under : Slice t T u U) (v : Node u) : ∃ w : Node t, w.tree=v.tree := by
  induction under with
  | here => exact ⟨v,rfl⟩
  | left _ ih => obtain ⟨w,eq⟩ := ih v; exact ⟨.left w,eq⟩
  | right _ ih => obtain ⟨w,eq⟩ := ih v; exact ⟨.right w,eq⟩

open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Zone)
open NativeWideDefining (Vertex)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prep : NativeVariableCenters.Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit prep idx ε) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "dir" => NativeInnerScaleSlots.directory b C cp
local notation "newTree" => NativePreplacementGraft.patch b dir
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
local notation "source" => NativeGraftCombinedForest.tree b
local notation "old" => NativeGraftInnerSources.old q
local notation "address" => NativeShadowGroups.embed q
local notation "cuts" => NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1

theorem atom (z : Zone b) (real : z.raw∈cuts) (c : Container (newTree z)) (pos : 0<c.height) :
    ∃ t∈roots, ∃ u : Node (source t), ∀ v : NativeWideDefining.Vertex q, address v∈z.raw.leaves →
      c.Holds (forward (NativePreplacementGraft.patch_fit b C cp eps z) (z.site v)) →
      old (address v)∈u.tree.leaves := by
  obtain ⟨d,held⟩ := pulled (NativePreplacementGraft.patch_fit b C cp eps z) c
  rcases z with ⟨z,cell,read⟩
  cases cell with
  | none =>
    have impossible (p : Container (.vertex false : ClockTree)) : p.height=0 := by cases p; rfl
    exact False.elim ((lt_irrefl 0) ((impossible c) ▸ pos))
  | some e =>
    obtain ⟨clock,got,_⟩ := NativeInnerScaleSlots.occupied b C cp eps z real e read.symm
    obtain ⟨t,listed,inherited⟩ := NativeInnerScaleOwners.inherited b C cp e clock got
    obtain ⟨v,law⟩ := NativeGraftInnerSources.support e d
    obtain ⟨w,eq⟩ := embed inherited v
    refine ⟨t,listed,w,?_⟩
    intro a inside paid
    rw [eq]
    exact (law a (NativeAtomPockets.contains b z real read.symm a inside)).mp ((held _).mp paid)

private theorem cast_container {t T : ClockTree} (eq : t=T) (c : Container t) :
    NativeGraftContainerOrigins.address (eq ▸ c : Container T)=NativeGraftContainerOrigins.address c ∧ (eq ▸ c : Container T).height=c.height := by
  cases eq
  exact ⟨rfl,rfl⟩

/-- A positive atom port and every named alias below it lie in the same
issued native host, including after both contractions and clock replacement. -/
theorem issued (z : Zone b) (real : z.raw∈cuts) (c : Container (newTree z)) (pos : 0<c.height) :
    ∃ t∈roots, ∃ h∈NativePreplacementClocks.hosts C cp (source t), h.level.now.tape.unit=c.height ∧
      ∀ v : NativeWideDefining.Vertex q, address v∈z.raw.leaves →
        c.Holds (forward (NativePreplacementGraft.patch_fit b C cp eps z) (z.site v)) →
        old (address v)∈h.source.tree.leaves := by
  obtain ⟨d,mapped,held⟩ := traced (NativePreplacementGraft.patch_fit b C cp eps z) c
  rcases z with ⟨z,cell,read⟩
  cases cell with
  | none =>
    have impossible (p : Container (.vertex false : ClockTree)) : p.height=0 := by cases p; rfl
    exact False.elim ((lt_irrefl 0) ((impossible c) ▸ pos))
  | some e =>
    obtain ⟨clock,got,aligned⟩ := NativeInnerScaleSlots.occupied b C cp eps z real e read.symm
    obtain ⟨u,atPath,all⟩ := NativeGraftInnerSources.traced e d
    let zone : Zone b := ⟨z,some e,read⟩
    have actual : newTree zone = clock.erase (fun _ => false) := by
      change NativeInnerScaleSlots.lookup dir e=some clock at got
      simp only [zone,NativePreplacementGraft.patch,got]
    let calibrated : Container (clock.erase (fun _ => false)) := actual ▸ c
    obtain ⟨position,fee⟩ := cast_container actual c
    obtain ⟨l,r,edge,L,R,f,inside,priced,equal⟩ := fork (NativeGraftInnerSources.shape e) clock aligned calibrated
      (fee ▸ pos) u (atPath.trans (mapped.trans position.symm))
    obtain ⟨t,on,h,stock,unit,covers⟩ := NativeInnerScaleOwners.owner b C cp e clock got inside
    refine ⟨t,on,h,stock,unit.trans (priced.trans fee),?_⟩
    intro a present paid
    apply covers
    rw [←equal]
    exact (all a (NativeAtomPockets.contains b z real read.symm a present)).mp ((held _).mp paid)

end UndirectedSSSP.NativePreplacementInnerPortSupport
