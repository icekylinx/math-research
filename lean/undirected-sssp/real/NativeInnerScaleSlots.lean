import NativeInnerScaleAlignment

/-! Materialize the calibrated local atom subtrees at the original
maximal zero cuts. Traversal follows the complete source's existing
calibrated children, hence a pocket receives its inherited unit even
when its parent held that unit across a plateau. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeInnerScaleSlots
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeGraftPositiveScale (view)
open NativeScaleDivergence (Aligned)
open NativeRecordLegs (Outer)
open NativeCertificateOrder (start)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {p : Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} (b : Bank q limit p index ε)
local notation "source" => NativeGraftCombinedForest.tree b
local notation "width" => NativeBufferedWidths.width index ε
local notation "K" => NativeGraftCombinedNames.Count q
local notation "E" => Entry q limit p index ε
local notation "CT" => Tree K (NativeGraftPositiveScale.Edge K) ℝ
local notation "row" => E×CT
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
local notation "cuts" => Tree.cutSubtrees (fun h : Nat => decide (h<1))

noncomputable def save (t : Outer q) (clock : CT) (tail : List row) : List row :=
  match NativeGraftCutLookup.lookup b (start t).val with
  | some e => (e,clock)::tail
  | none => tail

private def splitClock : CT→Option (CT×CT)
  | .leaf _ => none
  | .join l _ r => some (l,r)

noncomputable def scan : Outer q→CT→List row→List row
  | .leaf x,clock,tail => save b (.leaf x) clock tail
  | .join l e r,clock,tail => if e.height=0 then save b (.join l e r) clock tail else
    match splitClock clock with
    | none => tail
    | some (L,R) => scan l L (scan r R tail)

private theorem saved (t : Outer q) (clock : CT) (tail : List row)
    (aligned : Aligned (view (NativeGraftCombinedPockets.build b t)) clock) :
    ∀z∈save b t clock tail,z∈tail ∨ Aligned (view (NativeGraftInnerSources.shape z.1)) z.2 := by
  intro z held
  unfold save at held
  split at held
  next e hit =>
    rcases List.mem_cons.mp held with rfl|past
    · exact Or.inr (by simpa [NativeGraftCombinedPockets.build,hit] using aligned)
    · exact Or.inl past
  next => exact Or.inl held

theorem scanned (t : Outer q) (clock : CT) (tail : List row)
    (aligned : Aligned (view (source t)) clock) :
    ∀z∈scan b t clock tail,z∈tail ∨ Aligned (view (NativeGraftInnerSources.shape z.1)) z.2 := by
  induction t generalizing clock tail with
  | leaf x => exact saved b _ clock tail aligned
  | join l e r il ir =>
    rw [scan]
    by_cases zero : e.height=0
    · rw [ite_eq_left zero]
      exact saved b _ clock tail (by simpa only [NativeGraftCombinedForest.tree,ite_eq_left zero] using aligned)
    · rw [ite_eq_right zero]
      rw [NativeGraftCombinedForest.tree,ite_eq_right zero,view] at aligned
      split at aligned
      · cases aligned with
        | join _ _ _ _ left right =>
          intro z held
          rcases il _ _ left z held with past|done_
          · exact ir _ _ right z past
          · exact Or.inr done_
      · cases aligned
        exact fun z held => Or.inl held

private theorem keep (t : Outer q) (clock : CT) (tail : List row) (x : row) (mem : x∈tail) :
    x∈scan b t clock tail := by
  have tuck (u : Outer q) (clock : CT) (tail : List row) (old : x∈tail) : x∈save b u clock tail := by
    unfold save;split <;> first | exact List.mem_cons_of_mem _ old | exact old
  induction t generalizing clock tail with
  | leaf => exact tuck _ _ _ mem
  | join l e r il ir =>
    rw [scan];split
    · exact tuck _ _ _ mem
    · cases clock with
      | leaf => exact mem
      | join => exact il _ _ (ir _ _ mem)

theorem reaches (t z : Outer q) (clock : CT) (tail : List row)
    (aligned : Aligned (view (source t)) clock) (prices : ∀e∈t.links,e.height≠0 → 0<width e.height)
    (held : z∈cuts t) (e : E) (hit : NativeGraftCutLookup.lookup b (start z).val=some e) :
    ∃localClock,(e,localClock)∈scan b t clock tail := by
  induction t generalizing clock tail with
  | leaf x =>
    obtain rfl := List.mem_singleton.mp held
    exact ⟨clock,by simp [scan,save,hit]⟩
  | join l a r il ir =>
    by_cases zero : a.height=0
    · have eq : z=.join l a r := by simpa [Tree.cutSubtrees,zero] using held
      subst z
      exact ⟨clock,by simp [scan,zero,save,hit]⟩
    · have past : ¬a.height<1 := by omega
      have pos := prices a List.mem_cons_self zero
      rw [NativeGraftCombinedForest.tree,ite_eq_right zero,view,
        dite_eq_left (show 0<(NativeGraftCombinedForest.outer (index:=index) (ε:=ε) a).height from pos)] at aligned
      cases aligned with
      | join _ _ _ _ left right =>
        rw [scan,ite_eq_right zero]
        have mem : z∈cuts l++cuts r := by simpa [Tree.cutSubtrees,past] using held
        rcases List.mem_append.mp mem with lo|hi
        · exact il _ _ left (fun u h => prices _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))) lo
        · obtain ⟨v,stored⟩ := ir _ tail right (fun u h => prices _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))) hi
          exact ⟨v,keep b _ _ _ _ stored⟩

variable (C : Nat) (cp : 0<C) (eps : 0<ε)
local notation "calibrate" => NativeBufferedScaleSlots.sourceClock b C cp

noncomputable def pool : List row := (roots).flatMap fun t => scan b t (calibrate t) []

include eps in
private theorem calibrated (t : Outer q) (present : t∈roots) : Aligned (view (source t)) (calibrate t) := by
  have seen : source t∈NativeGraftCombinedRoster.complete (NativeGraftCombinedForest.forest b) :=
    List.mem_append_left _ (List.mem_map_of_mem present)
  have read := (NativeGraftCombinedRoster.stored b eps _ _).mpr ⟨seen,rfl⟩
  exact NativeScaleDivergence.raw C cp _ (NativeGraftPositiveScale.ordered _ (NativeGraftSourceHierarchy.actual b eps read))

include eps in
theorem valid (z : row) (stored : z∈pool b C cp) : Aligned (view (NativeGraftInnerSources.shape z.1)) z.2 := by
  obtain ⟨t,member,held⟩ := List.mem_flatMap.mp stored
  exact (scanned b t _ [] (calibrated b C cp eps t member) z held).resolve_left (by simp)

include eps in
theorem found (z : Outer q) (actual : z∈NativeCutComponents.cuts (roots) 1) (e : E)
    (hit : NativeGraftCutLookup.lookup b (start z).val=some e) : ∃clock,(e,clock)∈pool b C cp := by
  obtain ⟨t,atT,cut⟩ := List.mem_flatMap.mp actual
  obtain ⟨i,stored⟩ := (NativeMergeHierarchy.mem_forest _ _).mp atT
  have pos (edge) (inT : edge∈t.links) (nz : edge.height≠0) : 0<width edge.height := by
    have pos := (NativeOuterMetric.physical q limit i t stored edge inT (Nat.pos_of_ne_zero nz)).1
    have real : (0:ℝ)<(NativeShadowFinish.price q limit edge.height:ℝ) := by exact_mod_cast pos
    rw [NativeBufferedWidths.width_eq index ε _ nz]
    have live : (0:ℝ)<(ε:ℝ) := by exact_mod_cast eps
    positivity
  obtain ⟨clock,inside⟩ := reaches b t z _ [] (calibrated b C cp eps t atT) pos cut e hit
  exact ⟨clock,List.mem_flatMap.mpr ⟨t,atT,inside⟩⟩

private theorem entries (e f : E) (same : e.root=f.root) : e=f := by
  obtain ⟨r,t,read,o,eq⟩ := e
  obtain ⟨u,v,stored,z,built⟩ := f
  change r=u at same
  subst u
  obtain rfl := Option.some.inj (read.symm.trans stored)
  subst o;subst z;rfl

noncomputable def directory := BusinessIndex.bucketed (fun z : row => some z.1.root) (pool b C cp)
abbrev Field := Vector (List row) (4*(8*q.addresses.size))
noncomputable def lookup (book : Field (q:=q) (p:=p) (index:=index) (ε:=ε)) (e : E) : Option CT :=
  (book.get e.root).head?.map Prod.snd
noncomputable def read (e : E) : Option CT := lookup (directory b C cp) e

private theorem bucket (e : E) (z : row) : z∈(directory b C cp).get e.root ↔ z∈pool b C cp ∧ z.1=e := by
  rw [directory,BusinessIndex.bucketed_at,List.mem_filter]
  simp only [decide_eq_true_eq,Option.some.injEq]
  exact and_congr_right fun _ => ⟨entries _ _,fun eq => congrArg NativeAtomBank.Entry.root eq⟩

theorem selected (e : E) (clock : CT) (hit : read b C cp e=some clock) : (e,clock)∈pool b C cp := by
  unfold read lookup at hit
  cases rows : (directory b C cp).get e.root with
  | nil => simp [rows] at hit
  | cons z zs =>
    have eq : z.2=clock := by simpa [rows] using hit
    obtain ⟨fromPool,same⟩ := (bucket b C cp e z).mp (rows ▸ List.mem_cons_self)
    simpa only [←same,←eq,Prod.mk.eta] using fromPool

include eps in
theorem aligned (e : E) (clock : CT) (hit : read b C cp e=some clock) :
    Aligned (view (NativeGraftInnerSources.shape e)) clock :=
  valid b C cp eps (e,clock) (selected b C cp e clock hit)

private theorem hasHead {A : Type*} (xs : List A) (x : A) (present : x∈xs) : ∃a,xs.head?=some a := by
  cases xs with
  | nil => exact False.elim (List.not_mem_nil present)
  | cons a tail => exact ⟨a,rfl⟩

include eps in
theorem occupied (z : NativeAtomPockets.Pocket q) (kept : z∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1)
    (e : E) (chosen : NativeAtomPockets.chosen b z=some e) :
    ∃clock,read b C cp e=some clock ∧ Aligned (view (NativeGraftInnerSources.shape e)) clock := by
  let x := (start z).val
  have atX := (start z).property
  have all := NativeForestVolume.all_names (NativeIntegerRouting.state (NativeShadowMerge.records q limit))
    (NativeIntegerRouting.good (NativeShadowMerge.records q limit))
  have inCuts : x∈(NativeCutComponents.cuts (roots) 1).flatMap Tree.leaves := by
    rw [NativeCutComponents.names]
    exact all.mem_iff.mpr (List.mem_finRange _)
  obtain ⟨u,inU,contains⟩ := List.mem_flatMap.mp inCuts
  obtain ⟨v,inV,shared,id_⟩ := NativeGraftCutLookup.actual b u inU
  have fresh := (NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _)
  let freshCuts := NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1
  have unique : (freshCuts.flatMap Tree.leaves).Nodup := by
    change ((NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1).flatMap Tree.leaves).Nodup
    rw [NativeCutComponents.names]
    exact fresh
  have same : v=z := NativeCutComponents.unique freshCuts unique v z inV kept x ((shared x).mpr contains) atX
  subst v
  obtain ⟨clock0,present⟩ := found b C cp eps u inU e (id_.trans chosen)
  have mem := (bucket b C cp e (e,clock0)).mpr ⟨present,rfl⟩
  obtain ⟨next,head⟩ := hasHead _ _ mem
  have hit : read b C cp e=some next.2 := congrArg (Option.map Prod.snd) head
  exact ⟨_,hit,aligned b C cp eps e _ hit⟩

end UndirectedSSSP.NativeInnerScaleSlots
