import NativeBufferedScaleSlots

/-! Every real positive exterior catalogue node hits the unit table.
The proof follows its original preorder coordinate across the whole
forest and through the physical source at that coordinate. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1700000
namespace UndirectedSSSP.NativeBufferedScaleRead
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
open NativeGroupRosters (Entry Parent walk owner shared)
open NativeLevelGroups (size)
open NativeBufferedScaleSlots (Row emit sourceClock slots)
variable {n : Nat} {I : Type*}

def coordinate : {t : Tree n I Nat}→Node t→Nat
  | _,.root => 0
  | _,.left x => 1+coordinate x
  | .join l _ _,.right x => 1+size l+coordinate x

theorem located (a : Entry n I) (t : Tree n I Nat) (p : Option Parent) (base : Nat) (prior : List (Entry n I))
    (seen : a∈(walk t p base prior).entries) :
    a∈prior ∨ ∃u : Node t,a.tree=u.tree ∧ a.node=base+coordinate u := by
  induction t generalizing base p prior with
  | leaf x =>
    rcases List.mem_cons.mp seen with rfl|past
    · exact .inr ⟨.root,rfl,(Nat.add_zero _).symm⟩
    · exact .inl past
  | join l e r il ir =>
    let par := some (owner p base e.height)
    let saved := if shared p e.height then prior else (⟨base,p,l.join e r⟩ : Entry n I)::prior
    let left := walk l par (base+1) saved
    change a∈(walk r par left.next left.entries).entries at seen
    rcases ir par left.next left.entries seen with prev|⟨u,atTree,atId⟩
    · rcases il par (base+1) saved prev with kept|⟨u,atTree,atId⟩
      · unfold saved at kept
        split at kept
        · exact .inl kept
        · rcases List.mem_cons.mp kept with rfl|mem
          · exact .inr ⟨.root,rfl,(Nat.add_zero _).symm⟩
          · exact .inl mem
      · exact .inr ⟨.left u,atTree,by simpa only [coordinate,Nat.add_assoc] using atId⟩
    · refine .inr ⟨.right u,atTree,?_⟩
      rw [atId,show left.next=base+1+size l from NativeGroupRosters.next ..]
      simp only [coordinate,Nat.add_assoc]

open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeRecordLegs (Outer)
open NativeScaleDivergence (Aligned)
open NativeGraftPositiveScale (view)
variable {m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p idx ε)
local notation "source" => NativeGraftCombinedForest.tree b
local notation "width" => NativeBufferedWidths.width idx ε
local notation "K" => NativeGraftCombinedNames.Count q
local notation "rows" => NativeShadowMerge.records q limit
local notation "roots" => NativeCatalogBoundaries.trees rows

private theorem append (t : Outer q) (clock : Tree K (NativeGraftPositiveScale.Edge K) ℝ) (tail : List Row) :
    emit t clock tail=emit t clock []++tail := by
  induction t generalizing clock tail with
  | leaf x => cases clock <;> simp only [emit,List.append_nil]
  | join l e r il ir =>
    cases clock with
    | leaf x => simp only [emit,List.append_nil]
    | join L a R =>
      by_cases z : e.height=0
      · simp only [emit,ite_eq_left z,List.append_nil]
      · simp only [emit,ite_eq_right z,List.cons_append]
        rw [il L (emit r R tail),ir R tail,il L (emit r R []),List.append_assoc]

private theorem head_mem {t : Outer q} (u : Node t) {l r : Outer q} {e}
    (raw : u.tree=l.join e r) : e∈t.links :=
  NativeLocalShoulders.links u (raw ▸ List.mem_cons_self)

theorem readNode (t : Outer q) (u : Node t) (clock : Tree K (NativeGraftPositiveScale.Edge K) ℝ)
    (ordered : t.Ordered) (prices : ∀e∈t.links,e.height≠0 → 0<width e.height)
    (aligned : Aligned (view (source t)) clock) {l r : Outer q} {e} (raw : u.tree=l.join e r)
    (positive : 0<e.height) (tail : List Row) :
    ∃v,(emit t clock tail)[coordinate u]?=some (some (e.height,v)) ∧ v≤width e.height ∧ width e.height<2*v := by
  induction u generalizing clock tail with
  | @root tree =>
    change tree=l.join e r at raw
    subst tree
    have nz := Nat.ne_of_gt positive
    have good := prices _ List.mem_cons_self nz
    rw [NativeGraftCombinedForest.tree,ite_eq_right nz,view,
      dite_eq_left (show 0<(NativeGraftCombinedForest.outer (index:=idx) (ε:=ε) e).height from good)] at aligned
    cases aligned with
    | join _ v lo hi left right => exact ⟨v,by simp [emit,nz,coordinate],lo,hi⟩
  | @left l₀ r₀ edge u ih =>
    have small := ordered.2.2 e (List.mem_append_left _ (head_mem u raw))
    have nz : edge.height≠0 := by omega
    have good := prices _ List.mem_cons_self nz
    rw [NativeGraftCombinedForest.tree,ite_eq_right nz,view,
      dite_eq_left (show 0<(NativeGraftCombinedForest.outer (index:=idx) (ε:=ε) edge).height from good)] at aligned
    cases aligned with
    | @join _ _ L R _ v _ _ left right =>
      obtain ⟨y,hit,lo,hi⟩ := ih L ordered.1 (fun a h => prices a (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
        left raw (emit r₀ R tail)
      exact ⟨y,by simpa only [emit,ite_eq_right nz,coordinate,Nat.add_comm 1,List.getElem?_cons_succ] using hit,lo,hi⟩
  | @right l₀ r₀ edge u ih =>
    have small := ordered.2.2 e (List.mem_append_right _ (head_mem u raw))
    have nz : edge.height≠0 := by omega
    have good := prices _ List.mem_cons_self nz
    rw [NativeGraftCombinedForest.tree,ite_eq_right nz,view,
      dite_eq_left (show 0<(NativeGraftCombinedForest.outer (index:=idx) (ε:=ε) edge).height from good)] at aligned
    cases aligned with
    | @join _ _ L R _ v _ _ left right =>
      obtain ⟨y,hit,lo,hi⟩ := ih R ordered.2.1 (fun a h => prices a (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
        right raw tail
      refine ⟨y,?_,lo,hi⟩
      simp only [emit,ite_eq_right nz,coordinate]
      rw [show 1+size l₀+coordinate u=(size l₀+coordinate u)+1 by omega,List.getElem?_cons_succ,
        append l₀ L (emit r₀ R tail),List.getElem?_append_right (by rw [NativeBufferedScaleSlots.volume];simp)]
      simpa only [NativeBufferedScaleSlots.volume,List.length_nil,Nat.add_zero,Nat.add_sub_cancel_left] using hit

variable (eps : 0<ε) (C : Nat) (cp : 0<C)
include eps

private theorem localRead (t : Outer q) (present : t∈roots) (u : Node t) {l r : Outer q} {e}
    (raw : u.tree=l.join e r) (positive : 0<e.height) (tail : List Row) :
    ∃v,(emit t (sourceClock b C cp t) tail)[coordinate u]?=some (some (e.height,v)) ∧ v≤width e.height ∧ width e.height<2*v := by
  obtain ⟨i,stored⟩ := (NativeMergeHierarchy.mem_forest _ _).mp present
  have seen : source t∈NativeGraftCombinedRoster.complete (NativeGraftCombinedForest.forest b) :=
    List.mem_append_left _ (List.mem_map_of_mem present)
  have read := (NativeGraftCombinedRoster.stored b eps _ _).mpr ⟨seen,rfl⟩
  apply readNode b t u _ (NativeIntegerRouting.ordered _ t present) _ (NativeScaleDivergence.raw C cp _
    (NativeGraftPositiveScale.ordered _ (NativeGraftSourceHierarchy.actual b eps read))) raw positive
  intro edge inT nz
  have pos := (NativeOuterMetric.physical q limit i t stored edge inT (Nat.pos_of_ne_zero nz)).1
  have real : (0:ℝ)<(NativeShadowFinish.price q limit edge.height:ℝ) := by exact_mod_cast pos
  rw [NativeBufferedWidths.width_eq idx ε _ nz]
  have live : (0:ℝ)<(ε:ℝ) := by exact_mod_cast eps
  positivity

private theorem forestRead (ts : List (Outer q)) (subset : ts⊆roots) (base : Nat) (past : List (Entry _ _))
    (a : Entry _ _) (seen : a∈(NativeForestCatalog.run ts base past).entries) {l r : Outer q} {e}
    (raw : a.tree=l.join e r) (positive : 0<e.height) :
    a∈past ∨ base≤a.node ∧ ∃v,((ts.foldr (fun t tail => emit t (sourceClock b C cp t) tail) [])[a.node-base]?)=
      some (some (e.height,v)) ∧ v≤width e.height ∧ width e.height<2*v := by
  induction ts generalizing base past with
  | nil => exact .inl seen
  | cons t ts ih =>
    let first := walk t none base past
    change a∈(NativeForestCatalog.run ts first.next first.entries).entries at seen
    have next : first.next=base+size t := NativeGroupRosters.next ..
    rcases ih (fun x h => subset (List.mem_cons_of_mem _ h)) first.next first.entries seen with before|⟨lower,v,hit,lo,hi⟩
    · rcases located a t none base past before with was|⟨u,atU,atId⟩
      · exact .inl was
      · obtain ⟨v,hit,lo,hi⟩ := localRead b eps C cp t (subset List.mem_cons_self) u (atU.symm.trans raw) positive
          (ts.foldr (fun t tail => emit t (sourceClock b C cp t) tail) [])
        exact .inr ⟨by omega,v,by simpa only [List.foldr_cons,atId,Nat.add_sub_cancel_left] using hit,lo,hi⟩
    · refine .inr ⟨by omega,v,?_,lo,hi⟩
      rw [List.foldr_cons,append, List.getElem?_append_right (by rw [NativeBufferedScaleSlots.volume];simp;omega)]
      simpa only [NativeBufferedScaleSlots.volume,List.length_nil,Nat.add_zero,next,Nat.sub_sub] using hit

theorem actual (a : NativeGroupKeys.Member rows) {l r : Outer q} {e}
    (raw : a.val.tree=l.join e r) (positive : 0<e.height) :
    ∃v,(slots b C cp)[a.val.node]?.join=some (e.height,v) ∧
      NativeBufferedScaleSlots.unit (slots b C cp) width e.height a.val.node=v ∧ v≤width e.height ∧ width e.height<2*v := by
  obtain old|⟨_,v,hit,lo,hi⟩ := forestRead b eps C cp roots (fun _ h => h) 0 [] a.val a.property raw positive
  · cases old
  · have row : (slots b C cp)[a.val.node]?=some (some (e.height,v)) := by
      simpa only [slots,List.getElem?_toArray,Nat.sub_zero] using hit
    exact ⟨v,by rw [row];rfl,by simp [NativeBufferedScaleSlots.unit,row],lo,hi⟩

end UndirectedSSSP.NativeBufferedScaleRead
