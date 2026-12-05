import NativeInnerScaleOwners

/-! Exact calibrated owner of a rebuilt exterior group. The retained
catalogue ordinal addresses the true full-source fork, even when the
buffered DFS rearranged its children and encoded them as a binary comb. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeOuterScaleOwners
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
open NativeGraftPositiveScale (Input Edge view)
open NativePreplacementClocks (Host hosts)
open NativeScaleRoots (Level)
open NativeScaleClocks (clocks)
open NativeInnerScaleOwners (Slice amount)
open NativeRecordLegs (Outer)
open NativeBufferedScaleRead (coordinate)
open NativeBufferedScaleSlots (emit Row slots sourceClock)
open NativeLevelGroups (size)
open NativeGroupRosters (Entry walk)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {p : Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} (b : Bank q limit p index ε)
local notation "source" => NativeGraftCombinedForest.tree b
local notation "width" => NativeBufferedWidths.width index ε
local notation "K" => NativeGraftCombinedNames.Count q
local notation "rows" => NativeShadowMerge.records q limit
local notation "roots" => NativeCatalogBoundaries.trees rows
local notation "CT" => Tree K (Edge K) ℝ

private theorem emitted (t : Outer q) (clock : CT) (tail : List Row) :
    emit t clock tail=emit t clock []++tail := by
  induction t generalizing clock tail with
  | leaf => cases clock <;> simp [emit]
  | join l e r il ir =>
    cases clock with
    | leaf => simp [emit]
    | join L f R =>
      by_cases zero : e.height=0
      · simp [emit,zero]
      · simp only [emit,ite_eq_right zero,List.cons_append]
        rw [il L (emit r R tail),ir R tail,il L (emit r R []),List.append_assoc]

private theorem below (t : Outer q) (u : Node t) : coordinate u<size t := by
  induction u with
  | @root t => cases t <;> simp [coordinate,size]
  | left v ih | right v ih => simp only [coordinate,size];omega

private theorem pad (t : Outer q) (u : Node t) (tail : List Row) (h : Nat) (w : ℝ) :
    (List.replicate (size t) none++tail)[coordinate u]?≠some (some (h,w)) := by
  rw [List.getElem?_append_left (by simpa using below t u),List.getElem?_replicate]
  simp [below t u]

private theorem localRead (t : Outer q) (u : Node t) (clock : CT) (tail : List Row) (h : Nat) (w : ℝ)
    (hit : (emit t clock tail)[coordinate u]?=some (some (h,w))) :
    ∃i : Node (source t),i.tree=source u.tree ∧ amount i clock=some w := by
  induction u generalizing clock tail with
  | @root t =>
    cases t with
    | leaf => cases clock <;> exact False.elim (pad _ .root tail h w hit)
    | join l e r =>
      cases clock with
      | leaf => exact False.elim (pad _ .root tail h w hit)
      | join L f R =>
        by_cases zero : e.height=0
        · rw [emit,ite_eq_left zero] at hit
          exact False.elim (pad _ .root tail h w hit)
        · have eq : (e.height,f.height)=(h,w) := Option.some.inj (Option.some.inj (by simpa only [emit,ite_eq_right zero,coordinate,List.getElem?_cons_zero] using hit))
          refine ⟨.root,rfl,?_⟩
          rw [NativeGraftCombinedForest.tree,ite_eq_right zero]
          exact congrArg some (congrArg Prod.snd eq)
  | @left l r e u ih =>
    cases clock with
    | leaf => exact False.elim (pad _ (.left u) tail h w hit)
    | join L f R =>
      by_cases zero : e.height=0
      · rw [emit,ite_eq_left zero] at hit
        exact False.elim (pad _ (.left u) tail h w hit)
      · have past : (emit l L (emit r R tail))[coordinate u]?=some (some (h,w)) := by
          simpa only [emit,ite_eq_right zero,coordinate,Nat.add_comm 1,List.getElem?_cons_succ] using hit
        obtain ⟨i,pos,fee⟩ := ih L _ past
        rw [NativeGraftCombinedForest.tree,ite_eq_right zero]
        exact ⟨.left i,pos,fee⟩
  | @right l r e u ih =>
    cases clock with
    | leaf => exact False.elim (pad _ (.right u) tail h w hit)
    | join L f R =>
      by_cases zero : e.height=0
      · rw [emit,ite_eq_left zero] at hit
        exact False.elim (pad _ (.right u) tail h w hit)
      · simp only [emit,ite_eq_right zero,coordinate] at hit
        rw [show 1+size l+coordinate u=(size l+coordinate u)+1 by omega,List.getElem?_cons_succ,
          emitted l L (emit r R tail),List.getElem?_append_right (by rw [NativeBufferedScaleSlots.volume];simp)] at hit
        obtain ⟨i,pos,fee⟩ := ih R tail (by simpa only [NativeBufferedScaleSlots.volume,List.length_nil,Nat.add_zero,Nat.add_sub_cancel_left] using hit)
        rw [NativeGraftCombinedForest.tree,ite_eq_right zero]
        exact ⟨.right i,pos,fee⟩

variable (C : Nat) (cp : 0<C)
local notation "calibrate" => sourceClock b C cp
local notation "collect" => fun t tail => emit t (calibrate t) tail

private theorem forest (ts : List (Outer q)) (base : Nat) (past : List (Entry _ _)) (a : Entry _ _)
    (listed : a∈(NativeForestCatalog.run ts base past).entries) (h : Nat) (w : ℝ)
    (hit : (ts.foldr collect [])[a.node-base]?=some (some (h,w))) :
    a∈past ∨ ∃t∈ts,∃i : Node (source t),i.tree=source a.tree ∧ amount i (calibrate t)=some w := by
  induction ts generalizing base past with
  | nil => exact Or.inl listed
  | cons t ts ih =>
    let first := walk t none base past
    change a∈(NativeForestCatalog.run ts first.next first.entries).entries at listed
    have next : first.next=base+size t := NativeGroupRosters.next ..
    by_cases earlier : a∈first.entries
    · rcases NativeBufferedScaleRead.located a t none base past earlier with old|⟨u,tree,atU⟩
      · exact Or.inl old
      · have seen := localRead b t u (calibrate t) (ts.foldr collect []) h w (by
          simpa only [List.foldr_cons,atU,Nat.add_sub_cancel_left] using hit)
        obtain ⟨i,support,fee⟩ := seen
        exact Or.inr ⟨t,List.mem_cons_self,i,tree ▸ support,fee⟩
    · have later : first.next≤a.node := by
        have newRow (ls : List (Outer q)) (off : Nat) (old : List (Entry _ _))
            (mem : a∈(NativeForestCatalog.run ls off old).entries) : a∈old ∨ off≤a.node := by
          induction ls generalizing off old with
          | nil => exact Or.inl mem
          | cons g gs ind =>
            rcases ind _ _ mem with fromOld|after
            · rcases NativeBufferedScaleRead.located a g none off old fromOld with prev|⟨u,_,eq⟩
              · exact Or.inl prev
              · exact Or.inr (by omega)
            · exact Or.inr ((by rw [NativeGroupRosters.next];omega : off≤(walk g none off old).next).trans after)
        exact (newRow ts _ _ listed).resolve_left earlier
      rw [List.foldr_cons,emitted,List.getElem?_append_right (by rw [NativeBufferedScaleSlots.volume];simp;omega)] at hit
      have found := ih first.next first.entries listed (by simpa only [NativeBufferedScaleSlots.volume,List.length_nil,Nat.add_zero,next,Nat.sub_sub] using hit)
      obtain ⟨z,mem,i,atZ,fee⟩ := found.resolve_left earlier
      exact Or.inr ⟨z,List.mem_cons_of_mem _ mem,i,atZ,fee⟩

theorem actual (eps : 0<ε) (a : NativeGroupKeys.Member rows) {l r : Outer q} {e}
    (raw : a.val.tree=l.join e r) (positive : 0<e.height) :
    ∃t∈roots,∃host∈hosts C cp (source t),
      host.level.now.tape.unit=NativeBufferedScaleSlots.unit (slots b C cp) width e.height a.val.node ∧
      (source a.val.tree).leaves⊆host.source.tree.leaves := by
  obtain ⟨w,read,unit,_,_⟩ := NativeBufferedScaleRead.actual b eps C cp a raw positive
  obtain ⟨slot,stored,found⟩ := Option.bind_eq_some_iff.mp (show ((slots b C cp)[a.val.node]?).bind id=some (e.height,w) from read)
  have eq : slot=some (e.height,w) := found
  have atRow : ((roots).foldr collect [])[a.val.node]?=some (some (e.height,w)) := by
    simpa only [slots,List.getElem?_toArray,eq] using stored
  obtain old|⟨t,kept,i,tree,fee⟩ := forest b C cp roots 0 [] a.val a.property e.height w (by simpa only [Nat.sub_zero] using atRow)
  · cases old
  · change amount i (clocks (NativeScaleMass.native C cp (view (source t))))=some w at fee
    rw [NativeInnerScaleOwners.scaled] at fee
    obtain ⟨z,hit,fits⟩ := Option.map_eq_some_iff.mp fee
    obtain ⟨host,on,same,support⟩ := NativeScaleHostCover.actual C cp i z hit
    exact ⟨t,kept,host,on,same.trans (fits.trans unit.symm),tree ▸ support⟩

end UndirectedSSSP.NativeOuterScaleOwners
