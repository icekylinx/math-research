import NativeMountedBinaryCharges
import NativeGraftSourceHierarchy
import NativeGraftExterior

/-! The widths at positive exterior forks survive the actual graft ceilings.
Evaluate the exterior part of the adjacent-edge bill on the installed
mounted shell; zero pockets retain their own separate interior bill. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1250000
namespace UndirectedSSSP.NativeMountedShellCharges
open NativeMergeHierarchy (Tree Link)
open NativeCappedForest (ClockTree)
open NativeZeroGraft (Shell put roof)
open NativeReserveMetricBounds (names)
open NativeAdjacentBoundaries (boundary edges)
open NativeMountedBinaryCharges (source)
open MarkTree (Site)
variable {n : Nat} {A V : Type*} (patch : A→ClockTree) (fee : ℝ→V×V→ℝ)

def outside : (s : Shell A)→(b : Option ℝ)→(Site (put patch s b)→Option V)→ℝ
  | .pocket _,_,_ => 0
  | .branch l w r,b,obs =>
    let u := roof b w
    let L := obs ∘ Site.left
    let R := obs ∘ Site.right
    outside l (some u) L+((boundary (names _ L) (names _ R)).map (fee u)).sum+outside r (some u) R

def inside : (s : Shell A)→(b : Option ℝ)→(Site (put patch s b)→Option V)→ℝ
  | .pocket a,b,obs => ((edges (NativeZeroGraft.clip b (patch a)) obs).map (fun x => fee x.1 x.2)).sum
  | .branch l w r,b,obs => inside l (some (roof b w)) (obs ∘ Site.left)+inside r (some (roof b w)) (obs ∘ Site.right)

theorem account (s : Shell A) (b : Option ℝ) (obs : Site (put patch s b)→Option V) :
    ((edges (put patch s b) obs).map (fun x => fee x.1 x.2)).sum=outside patch fee s b obs+inside patch fee s b obs := by
  induction s generalizing b with
  | pocket => simp [outside,inside,put]
  | branch l w r il ir =>
    let u := roof b w
    let L := obs ∘ Site.left
    let R := obs ∘ Site.right
    change ((edges (put patch l (some u)) L++(boundary (names _ L) (names _ R)).map (fun xy => (u,xy))++
      edges (put patch r (some u)) R).map (fun x => fee x.1 x.2)).sum=_
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,il,ir,outside,inside]
    dsimp only [L,R,u]
    ring

variable (key : V→Fin n) (raw : A→Tree n Unit Nat) (width : Nat→ℝ)

inductive Matches : Tree n Unit Nat→Shell A→Prop
  | atom (i : Fin n) (a : A) (same : raw a=.leaf i) : Matches (.leaf i) (.pocket a)
  | zero {l r : Tree n Unit Nat} (e : Link n Unit Nat) (zero : e.height=0) (a : A)
      (same : raw a=l.join e r) : Matches (l.join e r) (.pocket a)
  | fork {l r : Tree n Unit Nat} (e : Link n Unit Nat) (live : e.height≠0) {L R : Shell A}
      (left : Matches l L) (right : Matches r R) : Matches (l.join e r) (.branch L (width e.height) R)

def Tracks (s : Shell A) (b : Option ℝ) (obs : Site (put patch s b)→Option V) := ∀x v,obs x=some v→
  ∃z : Site (NativeZeroGraft.plain s),key v∈(raw (NativeZeroGraft.item s z)).leaves ∧
    ∃u,NativeZeroGraft.port patch s b z u=x

private theorem left {l r : Shell A} {w : ℝ} {b : Option ℝ} (obs : Site (put patch (.branch l w r) b)→Option V)
    (held : Tracks patch key raw (.branch l w r) b obs) :
    Tracks patch key raw l (some (roof b w)) (obs ∘ Site.left) := by
  intro x v h
  obtain ⟨z,mem,u,eq⟩ := held (.left x) v h
  cases z with
  | left y => exact ⟨y,mem,u,Site.left.inj eq⟩
  | right => contradiction

private theorem right {l r : Shell A} {w : ℝ} {b : Option ℝ} (obs : Site (put patch (.branch l w r) b)→Option V)
    (held : Tracks patch key raw (.branch l w r) b obs) :
    Tracks patch key raw r (some (roof b w)) (obs ∘ Site.right) := by
  intro x v h
  obtain ⟨z,mem,u,eq⟩ := held (.right x) v h
  cases z with
  | left => contradiction
  | right y => exact ⟨y,mem,u,Site.right.inj eq⟩

private theorem atPocket (a : A) (b : Option ℝ) (obs : Site (put patch (.pocket a) b)→Option V)
    (held : Tracks patch key raw (.pocket a) b obs) (v : V) (present : v∈names _ obs) : key v∈(raw a).leaves := by
  obtain ⟨off,inside,h⟩ := List.mem_filterMap.mp present
  change off=some v at h
  obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp inside
  let j : Fin (OrderedCuts.rank.lpack (put patch (.pocket a) b)) := ⟨i,by rwa [NativeColdLeaves.size] at hi⟩
  let x := NativeColdLeaves.decode _ j
  have num : OrderedCuts.rank x=i := NativeColdLeaves.numbered _ j
  have atX := NativeColdLeaves.reads _ obs x
  simp only [num] at atX
  obtain ⟨z,kept,_⟩ := held x v (atX.symm.trans (read.trans h))
  cases z;exact kept

def Ordered (t : Tree n Unit Nat) := ∀e∈t.links,∀z∈t.links,e.height≠0→z.height≠0→e.height≤z.height→width e.height≤width z.height
def Ceiling (b : Option ℝ) (t : Tree n Unit Nat) := ∀e∈t.links,e.height≠0 → roof b (width e.height)=width e.height

theorem coincide {t : Tree n Unit Nat} {sh : Shell A} (shape : Matches raw width t sh)
    (sorted : t.Ordered) (unique : t.leaves.Nodup) (prices : Ordered width t)
    (b : Option ℝ) (cap : Ceiling width b t) (obs : Site (put patch sh b)→Option V) (placed : Tracks patch key raw sh b obs) :
    (∀v∈names _ obs,key v∈t.leaves) ∧
      outside patch fee sh b obs=source key (fun h => fee (width h)) t (names _ obs) := by
  induction shape generalizing b with
  | atom i a same => exact ⟨same ▸ atPocket patch key raw a b obs placed,rfl⟩
  | zero e nil a same =>
    refine ⟨same ▸ atPocket patch key raw a b obs placed,?_⟩
    simp [outside,source,nil]
  | @fork l r e hp L R hl hr il ir =>
    have pL : l.links⊆(l.join e r).links := fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have pR : r.links⊆(l.join e r).links := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    have top := cap e List.mem_cons_self hp
    have boundL : Ceiling width (some (roof b (width e.height))) l := by
      intro z hz live
      rw [top];exact min_eq_right (prices z (pL hz) e List.mem_cons_self live hp (sorted.2.2 z (List.mem_append_left _ hz)))
    have boundR : Ceiling width (some (roof b (width e.height))) r := by
      intro z hz live
      rw [top];exact min_eq_right (prices z (pR hz) e List.mem_cons_self live hp (sorted.2.2 z (List.mem_append_right _ hz)))
    have ⟨wL,eqL⟩ := il sorted.1 (List.nodup_append.mp unique).1
      (fun z hz k hk => prices z (pL hz) k (pL hk)) _ boundL (obs ∘ Site.left) (left patch key raw obs placed)
    have ⟨wR,eqR⟩ := ir sorted.2.1 (List.nodup_append.mp unique).2.1
      (fun z hz k hk => prices z (pR hz) k (pR hk)) _ boundR (obs ∘ Site.right) (right patch key raw obs placed)
    have word : names (put patch (.branch L (width e.height) R) b) obs=
        names _ (obs ∘ Site.left)++names _ (obs ∘ Site.right) := List.filterMap_append
    refine ⟨fun v hv => ?_,?_⟩
    · rw [word] at hv
      rcases List.mem_append.mp hv with h|h
      · exact List.mem_append_left _ (wL v h)
      · exact List.mem_append_right _ (wR v h)
    · rw [word,NativeMountedBinaryCharges.separated key (fun k => fee (width k)) l r e hp _ _ unique wL wR]
      dsimp only [outside]
      rw [eqL,eqR]
      change _+((boundary _ _).map (fee (roof b (width e.height)))).sum+_=_+((boundary _ _).map (fee (width e.height))).sum+_
      rw [congrArg fee top]

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Forest Root Zone stage)
open NativeWideDefining (Vertex)
open NativeOrdinaryGraftedService (field mounted)
open NativeMountedExteriorPayments (money)
open OrderedCuts (rank)
variable {N M : Nat} {es : InputEdges N M ℝ≥0} {s : Fin N} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : NativeAtomBank.Bank q limit p idx ε}
local notation "wd" => NativeBufferedWidths.width idx ε
local notation "block" => fun z : Zone bank => (field z).tree
local notation "key_" => NativeShadowGroups.embed q

theorem staged (t : NativeAtomPockets.Pocket q) : Matches (Zone.raw (b:=bank)) (wd) t (stage bank t) := by
  induction t with
  | leaf v => exact .atom v _ rfl
  | join l e r il ir =>
    by_cases zero : e.height=0
    · simp only [stage,NativeZeroGraft.split,ite_eq_left zero,NativeGraftedClocks.map]
      exact .zero e zero _ rfl
    · simp only [stage,NativeZeroGraft.split,ite_eq_right zero,NativeGraftedClocks.map]
      exact .fork e zero il ir

def primary (r : Root bank) (x : Site (mounted r)) : Option (Vertex q) :=
  ((NativeOrdinaryGraftedMetric.table r).get ⟨rank x,OrderedCuts.rank_lt x⟩).head?.map Prod.fst

theorem sites (r : Root bank) : names (mounted r) (primary r)=NativeMountedBinaryCharges.heads r := by
  unfold names NativeMountedBinaryCharges.heads
  apply congrArg (List.filterMap id)
  apply List.ext_getElem
  · rw [NativeColdLeaves.size,NativeMountedTapeCoordinates.size]
  · intro i hi hj
    let j : Fin (rank.lpack (mounted r)) := ⟨i,by rwa [NativeColdLeaves.size] at hi⟩
    let x := NativeColdLeaves.decode (mounted r) j
    have h := NativeColdLeaves.reads _ (primary r) x
    have index : rank x=i := NativeColdLeaves.numbered _ j
    simp only [index] at h
    rw [h]
    simp only [primary,index,NativeMountedTapeCoordinates.tags,List.getElem_map,Vector.getElem_toList]
    rfl

theorem tracked (r : Root bank) : Tracks (block) (key_) (Zone.raw (b:=bank)) r.shell none (primary r) := by
  intro x v yes
  obtain ⟨pair,head,eq⟩ := Option.map_eq_some_iff.mp yes
  have member := List.mem_of_mem_head? (show pair∈((NativeOrdinaryGraftedMetric.table r).get ⟨rank x,OrderedCuts.rank_lt x⟩).head? from head)
  obtain ⟨z,atZ,active,loc⟩ := NativeMountedPortStream.origin r x pair.1 pair.2 member
  exact ⟨z,eq ▸ (NativeGraftedNames.label _ _).mp atZ,(field (NativeZeroGraft.item r.shell z)).enter pair.1 pair.2,loc⟩

variable (f : Forest bank) (eps : 0<ε)
def fare (u : ℝ) (xy : Vertex q×Vertex q) := money f eps xy/(u/2)

theorem root (r : Root bank) (kept : r.raw∈NativeBufferedForest.run q limit) :
    outside (block) (fare f eps) r.shell none (primary r)=NativeMountedBinaryCharges.outer f eps r := by
  have shape : Matches (Zone.raw (b:=bank)) (wd) r.raw r.shell := r.shell_eq ▸ staged r.raw
  have distinct := (List.nodup_flatMap.mp (NativeGraftExterior.clean q limit)).1 r.raw kept
  have ordered := NativeGraftExterior.ordered q limit r.raw kept
  have monotone : Ordered (wd) r.raw := by
    intro z hz e he za ea le
    have small := NativeBufferedWidths.bounded q limit r.raw kept
    exact NativeGraftSourceHierarchy.width_mono _ _ (Nat.lt_succ_of_le (small _ hz)) (Nat.lt_succ_of_le (small _ he)) za ea le
  have same := (coincide (block) (fare f eps) (key_) (Zone.raw (b:=bank)) (wd) shape ordered distinct monotone
    none (fun _ _ _ => rfl) (primary r) (tracked r)).2
  change outside (block) (fare f eps) r.shell none (primary r)=source (key_) _ r.raw (names (mounted r) (primary r)) at same
  rw [sites] at same
  exact same

theorem actual : (ε:ℝ)*(f.roots.toList.map (fun r : Root bank => outside (block) (fare f eps) r.shell none (primary r))).sum≤
    4352*(NativeMemoryGraft.sourceCount q:ℝ) := by
  rw [List.map_congr_left (fun r h => root f eps r (by rw [←f.sources];exact List.mem_map_of_mem h))]
  exact NativeMountedBinaryCharges.actual f eps

end UndirectedSSSP.NativeMountedShellCharges
