import NativePreplacementForkOwners
import NativeBufferedForkCatalogue

/-! Link every positive fork of the installed calibrated shell to an
actual source-budget host. Exterior suffix links use their original
buffered catalogue owner. An interior link uses the inherited source
clock stored for that very zone. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativePreplacementShellOwners
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Zone)
open NativeBufferedHostOwners (Tagged erase)
open NativeZeroGraft (Shell groups)
open NativeGraftPlateauOrigins (Fork width)
open NativePreplacementGraft (patch shell)
open NativeCertificateRestrictions (Node)
open NativeMergeHierarchy (Tree Link)
open AffordablePlacement (Container)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prep : Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit prep idx ε) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "N" => NativeGraftSourceProgram.oldCount q
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
local notation "source" => NativeGraftCombinedForest.tree b
local notation "outer" => NativeBufferedScaleSlots.slots b C cp
local notation "units" => NativeInnerScaleSlots.directory b C cp
local notation "unitAt" => NativeBufferedScaleSlots.unit outer (NativeBufferedWidths.width idx ε)
local notation "fresh" => patch b units
local notation "shape" => shell b outer

def Paid (w : ℝ) : Prop :=
  ∃t∈roots,∃h∈NativePreplacementClocks.hosts C cp (source t),h.level.now.tape.unit=w

include eps in
private theorem pocket (z : Zone b) (kept : z.raw∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1)
    (c : Container (fresh z)) (live : 0<c.height) : Paid b C cp c.height := by
  cases read : z.cell with
  | none =>
    have tree : fresh z=.vertex false := by simp only [patch,read]
    have impossible (t : NativeCappedForest.ClockTree) (eq : t=.vertex false) (c : Container t) : c.height=0 := by
      subst t;cases c;rfl
    exact False.elim ((lt_irrefl 0) ((impossible _ tree c) ▸ live))
  | some e =>
    obtain ⟨clock,stored,_⟩ := NativeInnerScaleSlots.occupied b C cp eps z.raw kept e (z.stored.symm.trans read)
    have eq : fresh z=clock.erase (fun _ => false) := by
      change NativeInnerScaleSlots.lookup units e=some clock at stored
      simp only [patch,read,stored]
    have transfer {a t : NativeCappedForest.ClockTree} (eq : a=t) (v : Container a) :
        (eq ▸ v : Container t).height=v.height := by cases eq;rfl
    let v : Container (clock.erase (fun _ => false)) := eq ▸ c
    have price : v.height=c.height := transfer eq c
    obtain ⟨t,on,h,issued,same,_⟩ := NativeInnerScaleOwners.physical b C cp eps e clock stored v (price ▸ live)
    exact ⟨t,on,h,issued,same.trans price⟩

include eps in
private theorem forks (t : Tagged N)
    (cuts : (erase t).cutSubtrees (fun h => decide (h<1))⊆NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1)
    (owner : ∀v : Node t,∀l e r,v.tree=.join l e r → 0<e.height.1 → Paid b C cp (unitAt e.height.1 e.height.2))
    (f : Fork fresh (shape t)) (live : 0<width f) : Paid b C cp (width f) := by
  induction t with
  | leaf x =>
    cases f with
    | inner c => exact pocket b eps C cp _ (cuts List.mem_cons_self) c live
  | join l e r il ir =>
    by_cases zero : e.height.1=0
    · have eq : shape (.join l e r)=.pocket (NativeGraftedClocks.zone b (erase (.join l e r))) := by simp only [shell,zero,ite_true]
      have use {s z} (eq : s=Shell.pocket z) (f : Fork fresh s) (pos : 0<width f)
          (covered : z.raw∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1) : Paid b C cp (width f) := by
        subst s;cases f with | inner c => exact pocket b eps C cp z covered c pos
      apply use eq f live
      apply cuts
      simp only [NativeGraftedClocks.zone,erase,NativeGraftSourceMap.map,Tree.cutSubtrees,NativeGraftSourceMap.edge,zero]
      simp
    · have eq : shape (.join l e r)=.branch (shape l) (unitAt e.height.1 e.height.2) (shape r) := by simp only [shell,ite_eq_right zero]
      have descend : (erase (.join l e r)).cutSubtrees (fun h => decide (h<1))=
          (erase l).cutSubtrees (fun h => decide (h<1))++(erase r).cutSubtrees (fun h => decide (h<1)) := by
        simp only [erase,NativeGraftSourceMap.map,Tree.cutSubtrees,NativeGraftSourceMap.edge,decide_eq_true_eq,ite_eq_right (by omega : ¬e.height.1<1)]
      have branch {s L R w} (eq : s=Shell.branch L w R) (f : Fork fresh s) (pos : 0<width f)
          (top : Paid b C cp w) (a : ∀f : Fork fresh L,0<width f→Paid b C cp (width f))
          (c : ∀f : Fork fresh R,0<width f→Paid b C cp (width f)) : Paid b C cp (width f) := by
        subst s;cases f with | top => exact top | left f => exact a f pos | right f => exact c f pos
      apply branch eq f live (owner .root _ _ _ rfl (Nat.pos_of_ne_zero zero))
      · exact fun x h => il (fun v hv => cuts (descend ▸ List.mem_append_left _ hv))
          (fun v L z R at_ pos => owner (.left v) L z R at_ pos) x h
      · exact fun x h => ir (fun v hv => cuts (descend ▸ List.mem_append_right _ hv))
          (fun v L z R at_ pos => owner (.right v) L z R at_ pos) x h

include eps in
theorem actual (t : Tagged N) (member : t∈NativeBufferedHostOwners.run q limit)
    (f : Fork fresh (shape t)) (live : 0<width f) : Paid b C cp (width f) := by
  have registered : erase t∈NativeBufferedForest.run q limit :=
    NativeBufferedHostOwners.actual q limit ▸ List.mem_map_of_mem member
  apply forks b eps C cp t (fun z hz => List.mem_flatMap.mpr ⟨erase t,registered,hz⟩) _ f live
  intro v l e r same pos
  obtain ⟨root,found,h,issued,fee,_⟩ := NativeBufferedForkCatalogue.calibrated b eps C cp t member v same pos
  exact ⟨root,found,h,issued,fee⟩

end UndirectedSSSP.NativePreplacementShellOwners
