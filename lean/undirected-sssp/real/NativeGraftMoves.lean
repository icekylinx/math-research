import NativeGraftExterior
import NativeSwitchBlocks
import NativeMemoryGraft
import NativeWideWordLifts

/-! Paid original requests and free administrative turns at the actual
grafted physical roots, including rows between distinct root jobs. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftMoves
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex Row role)
open NativeWideBlocks (index)
open NativeWideRows (edges mesh macroRow)
open NativeShadowGroups (embed)
open NativeGraftedClocks (Zone Root Forest)
open NativeZeroGraft (plain item)
open MarkTree (Site)
open NativeOldRegistration (test localTest_exact)
open OrderedCuts (permits Location)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {b : NativeAtomBank.Bank q limit p idx ε}
local notation "old" => NativeShadowMerge.records q limit
local notation "shapes" => NativeBufferedForest.run q limit
local notation "E" => edges q 4
local notation "M" => mesh q 4
local notation "bank" => NativeWideBlocks.bank E M (macroRow q)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
variable (f : Forest b)

structure Port (v : Vertex q) where
  root : Fin f.roots.size
  pocket : Site (plain f.roots[root].shell)
  inside : embed q v∈(item f.roots[root].shell pocket).raw.leaves

def place (v : Vertex q) : Port f v :=
  let hit := f.find v
  ⟨hit.choose,hit.choose_spec.choose,hit.choose_spec.choose_spec⟩

theorem Port.member {v : Vertex q} (a : Port f v) : embed q v∈f.roots[a.root].raw.leaves := by
  let r := f.roots[a.root]
  have corr : NativeGraftObstructions.Corresponds Zone.raw (NativeBufferedWidths.width idx ε) r.shell r.raw := by
    rw [r.shell_eq]
    exact NativeGraftObstructions.staged _ _ (NativeGraftedClocks.zone b) (fun _ => rfl) r.raw
  exact NativeGraftObstructions.contains corr a.pocket a.inside

private theorem cross (i j : Fin f.roots.size) (before : i<j) {x y}
    (first : x∈f.roots[i].raw.leaves) (last : y∈f.roots[j].raw.leaves) :
    [x,y].Sublist ((shapes).flatMap NativeMergeHierarchy.Tree.leaves) := by
  rw [←f.sources,List.flatMap_map]
  exact NativeShadowLeafOrder.cross (fun r : Root b => r.raw.leaves) f.roots.toList
    ⟨i.val,by simp⟩ ⟨j.val,by simp⟩ before x y first last

private theorem separate {i j : Fin f.roots.size} (different : i≠j) {x}
    (first : x∈f.roots[i].raw.leaves) (last : x∈f.roots[j].raw.leaves) : False := by
  rcases lt_or_gt_of_ne different with before|after
  · have dup := (NativeGraftExterior.clean q limit).sublist (cross f _ _ before first last)
    simp at dup
  · have dup := (NativeGraftExterior.clean q limit).sublist (cross f _ _ after last first)
    simp at dup

theorem root_forward (a : Row q) (held : a∈bank) (x : Port f (index a.tail)) (y : Port f (index a.head))
    (different : x.root≠y.root) : x.root<y.root := by
  have first := x.member f
  have last := y.member f
  have distinct : embed q (index a.tail)≠embed q (index a.head) := fun eq => separate f different (eq ▸ first) last
  have missing : NativeIntegerRouting.locate old (embed q (index a.tail)) (embed q (index a.head))=none := by
    cases eq : NativeIntegerRouting.locate old (embed q (index a.tail)) (embed q (index a.head)) with
    | none => rfl
    | some h =>
      have together := (NativeIntegerRouting.found old (fun _ => True) (fun _ yes => yes) _ _ distinct h eq).mpr trivial
      obtain ⟨z,seen,cut⟩ := (NativeBufferedCuts.actual q limit (fun _ => True) (fun _ yes => yes) _ _).mpr together
      have at_ := z.cut_inside _ cut
      have same := NativeCutComponents.unique shapes (NativeGraftExterior.clean q limit) _ z (f.member x.root) seen _ first at_.1
      exact (separate f different (same ▸ at_.2) last).elim
  have present : NativeShadowGeometry.projected q a∈(NativeShadowSeeds.input q limit).rows := List.mem_map_of_mem held
  obtain ⟨i,atI⟩ := List.mem_iff_get.mp present
  have named : (NativeShadowRouting.planning q limit).get i=NativeShadowGeometry.projected q a := atI
  have cut : NativeShadowGroups.height q limit (NativeWideSchedule.boundary q limit i)=⊤ := by
    simp [NativeWideSchedule.boundary,NativeSparseComplete.boundary,named,NativeShadowGeometry.projected,missing,NativeShadowGroups.height]
  have forward := NativeBufferedForest.legal q limit i (by rw [named];exact fun eq => distinct (congrArg (embed q) eq))
    (by rw [cut,named];exact WithTop.coe_lt_top _)
  rw [named] at forward
  exact lt_of_not_ge (fun rev => NativeGraftExterior.no_reverse (NativeGraftExterior.clean q limit) forward
    (cross f _ _ (lt_of_le_of_ne rev (Ne.symm different)) last first))

theorem numbered (r : Root b) (seen : r.raw∈shapes) (u v : Site (plain r.shell))
    (i : NativeWideRows.Id q) (x y : LocalCopies.Copy (8*q.addresses.size)) (e : NativeDemandWords.Request q.numerical)
    (listed : (⟨x,some i,y⟩ : Row q)∈LocalCopies.rows E M (macroRow q)) (label : NativeWideWordLifts.label q i x.site y.site e)
    (first : embed q (index x)∈(item r.shell u).raw.leaves) (last : embed q (index y)∈(item r.shell v).raw.leaves) :
    permits (e.fee ε (P).guard T) (r.site u (index x)) (r.site v (index y)) := by
  let a : Row q := ⟨x,some i,y⟩
  have saved : a∈bank := List.mem_append_left _ listed
  obtain ⟨o,found,left,right,eq⟩ := NativeWideDefining.numbered q x y i label.1 label.2.1 label.2.2
  have real : o∈NativeVariableCenters.occurrences q := List.mem_filterMap.mpr ⟨a,saved,found⟩
  by_cases same : u=v
  · subst v
    simpa only [left,right,eq] using r.within seen u o real ⟨left ▸ first,right ▸ last⟩
  · apply r.across u v _ _ _ same
    apply NativeGraftExterior.exterior r seen u v a saved first last
    have weight : ((E).get i).weight=NativeWideRows.outerPrice q 4 e := by
      rw [←label.1]
      exact congrArg OriginalOutput.Edge.weight (Vector.getElem_map _ i.isLt)
    simpa only [a,NativeWideBlocks.price,Option.elim_some,weight] using
      NativePlanningMetric.permitted q (ε:ℝ) ε.coe_nonneg e

theorem switch (r : Root b) (seen : r.raw∈shapes) (u v : Site (plain r.shell))
    (x y : LocalCopies.Copy (8*q.addresses.size)) (listed : (⟨x,none,y⟩ : Row q)∈LocalCopies.switches M)
    (first : embed q (index x)∈(item r.shell u).raw.leaves) (last : embed q (index y)∈(item r.shell v).raw.leaves) :
    permits 0 (r.site u (index x)) (r.site v (index y)) := by
  let a : Row q := ⟨x,none,y⟩
  by_cases same : u=v
  · subst v
    have atU := r.kept seen u
    have empty : (item r.shell u).cell=none := by
      rw [(item r.shell u).stored]
      cases eq : NativeAtomPockets.chosen b (item r.shell u).raw with
      | none => rfl
      | some ent =>
        exact (NativeSwitchBlocks.outside q limit (NativeVariableCenters.actual_read q p ent.stored) listed
          ⟨NativeAtomPockets.contains b _ atU eq _ first,NativeAtomPockets.contains b _ atU eq _ last⟩).elim
    have identical : (item r.shell u).site (index x)=(item r.shell u).site (index y) := by
      have recover (cell : Option (NativeAtomBank.Entry q limit p idx ε)) (off : cell=none) :
          NativeAtomPockets.atRole cell (index x)=NativeAtomPockets.atRole cell (index y) := by subst cell;rfl
      exact recover _ empty
    have sameSite : r.site u (index x)=r.site u (index y) :=
      congrArg (fun z => r.built.symm ▸ NativeZeroGraft.port Zone.tree r.shell none u z) identical
    rw [sameSite]
    have reflSite {t : NativeCappedForest.ClockTree} (z : Site t) : permits 0 z z := by
      induction z with
      | vertex => trivial
      | left _ ih => exact ih
      | right _ ih => exact ih
    exact reflSite _
  · apply r.across u v _ _ _ same
    exact NativeGraftExterior.exterior r seen u v a (List.mem_append_right _ listed) first last 0 (by simp [a,NativeWideBlocks.price])

end UndirectedSSSP.NativeGraftMoves
