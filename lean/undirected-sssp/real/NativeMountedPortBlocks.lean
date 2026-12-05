import NativeMountedPortStream
import NativeMountedTapeCoordinates
import NativeColdLeaves

/-! The shared, globally numbered port stream is a concatenation of
the actual raw forest's child blocks at each positive exterior join.
Within an integer-zero pocket the installed ordinary service may
reorder or repeat original vertices. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMountedPortBlocks
open NativeMergeHierarchy (Tree)
open NativeZeroGraft (Shell plain put item port)
open NativeCappedForest (ClockTree)
open NativeColdLeaves (listed)
open MarkTree (Site)
open OrderedCuts (rank)
variable {A B X : Type*} {n : Nat} {I : Type*} (key : X→Fin n)

def Blocks : Tree n I Nat→List X→Prop
  | .leaf a,xs => ∀x∈xs,key x=a
  | .join l e r,xs =>
    if e.height=0 then ∀x∈xs,key x∈(l.join e r).leaves
    else ∃L R,xs=L++R ∧ Blocks l L ∧ Blocks r R

theorem inside (t : Tree n I Nat) (xs : List X) (valid : Blocks key t xs) :
    ∀x∈xs,key x∈t.leaves := by
  induction t generalizing xs with
  | leaf a => intro x hx;exact List.mem_singleton.mpr (valid x hx)
  | join l e r il ir =>
    unfold Blocks at valid
    split at valid
    · exact valid
    · obtain ⟨L,R,rfl,left,right⟩ := valid
      intro x atX
      rcases List.mem_append.mp atX with a|b
      · exact List.mem_append_left _ (il _ left x a)
      · exact List.mem_append_right _ (ir _ right x b)

private def Split (owns : A→X→Prop) : Shell A→List X→Prop
  | .pocket a,xs => ∀x∈xs,owns a x
  | .branch l _ r,xs => ∃L R,xs=L++R ∧ Split owns l L ∧ Split owns r R

private theorem found (t : ClockTree) (obs : Site t→Option X) (a : X) (hit : a∈(listed t obs).filterMap id) :
    ∃x : Site t,obs x=some a := by
  obtain ⟨off,within,eq⟩ := List.mem_filterMap.mp hit
  change off=some a at eq
  obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp within
  let j : Fin (rank.lpack t) := ⟨i,by rwa [←NativeColdLeaves.size t obs]⟩
  let x := NativeColdLeaves.decode t j
  have idx : rank x=i := NativeColdLeaves.numbered t j
  have readX := NativeColdLeaves.reads t obs x
  simp only [idx] at readX
  exact ⟨x,readX.symm.trans (read.trans eq)⟩

private theorem segmented (patch : A→ClockTree) (owns : A→X→Prop) (s : Shell A) (roof : Option ℝ)
    (obs : Site (put patch s roof)→Option X)
    (represented : ∀y a,obs y=some a→∃z : Site (plain s),owns (item s z) a ∧
      ∃u : Site (patch (item s z)),port patch s roof z u=y) :
    Split owns s ((listed (put patch s roof) obs).filterMap id) := by
  induction s generalizing roof with
  | pocket v =>
    intro a hit
    obtain ⟨y,there⟩ := found _ obs a hit
    obtain ⟨z,mem,_⟩ := represented _ _ there
    cases z;exact mem
  | branch l w r il ir =>
    let cap := some (NativeZeroGraft.roof roof w)
    refine ⟨_,_,List.filterMap_append,il cap (obs ∘ .left) ?_,ir cap (obs ∘ .right) ?_⟩
    · intro y a hit
      obtain ⟨z,yes,u,loc⟩ := represented (.left y) a hit
      cases z with
      | left q => exact ⟨q,yes,u,MarkTree.Site.left.inj loc⟩
      | right q => contradiction
    · intro y a hit
      obtain ⟨z,yes,u,loc⟩ := represented (.right y) a hit
      cases z with
      | left q => contradiction
      | right q => exact ⟨q,yes,u,MarkTree.Site.right.inj loc⟩

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeWideDefining (Vertex)
open NativeGraftedClocks (Root Forest Zone stage)
open NativeOrdinaryGraftedService (field mounted address)
open NativeExteriorPortExtrema (Entry)
variable {N M : Nat} {es : InputEdges N M ℝ≥0} {source : Fin N} {mask : SourceMask es source} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : NativeAtomBank.Bank q limit p idx ε}
local notation "outer" => NativeShadowGroups.embed q
local notation "Port" => Entry (Vertex q)

private theorem staged (t : NativeAtomPockets.Pocket q) (xs : List X)
    (itemKey : X→Fin (NativeMemoryGraft.sourceCount q))
    (held : Split (fun (z : Zone bank) x => itemKey x∈z.raw.leaves) (stage bank t) xs) :
    Blocks itemKey t xs := by
  induction t generalizing xs with
  | leaf v => intro x hx;exact List.mem_singleton.mp (held x hx)
  | join l e r il ir =>
    by_cases hz : e.height=0
    · unfold stage NativeZeroGraft.split at held
      simp only [hz,ite_true,NativeGraftedClocks.map,Split] at held
      simpa only [Blocks,hz,ite_true,NativeGraftedClocks.zone] using held
    · unfold stage NativeZeroGraft.split at held
      simp only [hz,ite_false,NativeGraftedClocks.map,Split] at held
      obtain ⟨L,R,rfl,hL,hR⟩ := held
      rw [Blocks,ite_eq_right hz]
      exact ⟨L,R,rfl,il _ hL,ir _ hR⟩

def number (lo : Nat) (xs : List (Option X)) : List (Nat×X) :=
  (xs.zipIdx lo).filterMap (fun x => x.1.map (fun a => (x.2,a)))

private def atRank (r : Root bank) (lo : Nat) (x : Site (mounted r)) : Option Port :=
  ((NativeOrdinaryGraftedMetric.table r).get ⟨rank x,OrderedCuts.rank_lt x⟩).head?.map (fun pair => (lo+rank x,pair.1))

private theorem reads (r : Root bank) (lo : Nat) :
    (listed (mounted r) (atRank r lo)).filterMap id=number lo (NativeMountedTapeCoordinates.tags r) := by
  let tags := NativeMountedTapeCoordinates.tags r
  let marks := (tags.zipIdx lo).map (fun pair => pair.1.map (fun a => (pair.2,a)))
  have volumes : (listed (mounted r) (atRank r lo)).length=marks.length := by
    simp [marks,tags,NativeColdLeaves.size,NativeMountedTapeCoordinates.size]
  have same : listed (mounted r) (atRank r lo)=marks := by
    apply List.ext_getElem volumes
    intro i hi hj
    let j : Fin (rank.lpack (mounted r)) := ⟨i,by rwa [NativeColdLeaves.size] at hi⟩
    let x := NativeColdLeaves.decode (mounted r) j
    have num : rank x=i := NativeColdLeaves.numbered _ j
    have read := NativeColdLeaves.reads (mounted r) (atRank r lo) x
    simp only [num] at read
    rw [read]
    simp [atRank,marks,tags,NativeMountedTapeCoordinates.tags,List.getElem_zipIdx,num,Option.map_map,Function.comp_def]
    rfl
  rw [same]
  simp [marks,tags,number,List.filterMap_map]

theorem actual (r : Root bank) (lo : Nat) :
    Blocks (fun a : Port => outer a.2) r.raw (number lo (NativeMountedTapeCoordinates.tags r)) := by
  let owns := fun (z : Zone bank) (p : Port) => outer p.2∈z.raw.leaves
  have blocks := segmented (fun z : Zone bank => (field z).tree) owns r.shell none (atRank r lo) (by
    intro y a hit
    unfold atRank at hit
    obtain ⟨pair,head,eq⟩ := Option.map_eq_some_iff.mp hit
    have mem := List.head?_eq_some_iff.mp head
    have saved : pair∈(NativeOrdinaryGraftedMetric.table r).get ⟨rank y,OrderedCuts.rank_lt y⟩ := by
      obtain ⟨tail,read⟩ := mem
      exact (congrArg (fun list => pair∈list) read).mpr List.mem_cons_self
    obtain ⟨z,seen,legal,where_⟩ := NativeMountedPortStream.origin r y pair.1 pair.2 saved
    refine ⟨z,?_,(field (item r.shell z)).enter pair.1 pair.2,where_⟩
    have old := (NativeGraftedNames.label _ _).mp seen
    change outer a.2∈(item r.shell z).raw.leaves
    rw [←eq];exact old)
  change Split owns r.shell ((listed (mounted r) (atRank r lo)).filterMap id) at blocks
  rw [reads,r.shell_eq] at blocks
  exact staged r.raw _ _ blocks

theorem number_append (lo : Nat) (xs ys : List (Option X)) :
    number lo (xs++ys)=number lo xs++number (lo+xs.length) ys := by
  simp [number,List.zipIdx_append]

theorem sorted (f : Forest bank) :
    (NativeMountedExteriorInstall.names f).Pairwise (fun a b => a.1<b.1) := by
  let tags := f.roots.toList.flatMap (NativeMountedTapeCoordinates.tags (bank:=bank))
  change List.Pairwise _ (number 0 tags)
  apply List.pairwise_filterMap.mpr
  have ord : (tags.zipIdx 0).Pairwise (fun a b => a.2<b.2) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simpa only [List.getElem_zipIdx,Nat.zero_add] using lt
  apply ord.imp
  intro a b small u x v y
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  cases a <;> cases b <;> simp_all
  subst u;subst v;exact small

theorem forest (f : Forest bank) :
    ∃parts : List (List Port),List.Forall₂ (Blocks (fun a : Port => outer a.2)) (NativeBufferedForest.run q limit) parts ∧
      NativeMountedExteriorInstall.names f=parts.flatten := by
  let tags := NativeMountedTapeCoordinates.tags (bank:=bank)
  have combined (rs : List (Root bank)) (lo : Nat) :
      ∃P : List (List Port),List.Forall₂ (Blocks (fun a : Port => outer a.2)) (rs.map Root.raw) P ∧
        number lo (rs.flatMap tags)=P.flatten := by
    induction rs generalizing lo with
    | nil => exact ⟨[],.nil,rfl⟩
    | cons r rs ih =>
      obtain ⟨tail,valid,flat⟩ := ih (lo+(tags r).length)
      refine ⟨number lo (tags r)::tail,.cons (actual r lo) valid,?_⟩
      rw [List.flatMap_cons,number_append,flat,List.flatten_cons]
  obtain ⟨parts,ok,exact_⟩ := combined f.roots.toList 0
  rw [f.sources] at ok
  exact ⟨parts,ok,exact_⟩

end UndirectedSSSP.NativeMountedPortBlocks
