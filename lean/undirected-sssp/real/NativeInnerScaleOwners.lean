import NativeInnerScaleSlots
import NativeScaleHostCover

/-! An installed positive inner join goes back to a specific fork of a
whole physical source. Promotion across its inherited equal-unit chain
selects an issued source host with precisely that real denomination. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeInnerScaleOwners
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
open NativeGraftPositiveScale (Input Edge view)
open NativePreplacementClocks (Host hosts)
open NativeScaleRoots (Level)
open NativeScaleClocks (clocks)
variable {k : Nat}
local notation "Clock" => Tree k (Edge k) ℝ

inductive Slice : Input k→Clock→Input k→Clock→Prop where
  | here {t : Input k} {clock : Clock} : Slice t clock t clock
  | left {l r e L R f t clock} : Slice l L t clock → Slice (.join l e r) (.join L f R) t clock
  | right {l r e L R f t clock} : Slice r R t clock → Slice (.join l e r) (.join L f R) t clock

theorem Slice.trans {u v w : Input k} {U V W : Clock} (outer : Slice u U v V) (inner : Slice v V w W) :
    Slice u U w W := by
  induction outer with
  | here => exact inner
  | left s ih => exact .left (ih inner)
  | right s ih => exact .right (ih inner)

def amount : {t : Input k}→Node t→Clock→Option ℝ
  | _,_,.leaf _ => none
  | .leaf _,.root,.join _ _ _ => none
  | .join _ _ _,.root,.join _ e _ => some e.height
  | _,.left u,.join l _ _ => amount u l
  | _,.right u,.join _ _ r => amount u r

theorem scaled {t : Input k} (u : Node t) (tree : Tree k (Edge k) Level) :
    amount u (clocks tree)=(NativeScaleHostCover.level u tree).map fun z => z.now.tape.unit := by
  induction u generalizing tree with
  | @root t => cases t <;> cases tree <;> rfl
  | left u ih | right u ih => cases tree <;> first | rfl | exact ih _

theorem Slice.fork {u v : Input k} {U V : Clock} (atSource : Slice u U v V) {l r e L R f}
    (old : v=.join l e r) (posted : V=.join L f R) :
    ∃i : Node u,i.tree=v ∧ amount i U=some f.height := by
  induction atSource with
  | here => cases old;cases posted;exact ⟨.root,rfl,rfl⟩
  | left s ih =>
    obtain ⟨i,tree,level⟩ := ih old posted
    exact ⟨.left i,tree,level⟩
  | right s ih =>
    obtain ⟨i,tree,level⟩ := ih old posted
    exact ⟨.right i,tree,level⟩

private theorem rawSites (t : Input k) (good : t.Joined) : (view t).leaves⊆t.leaves := by
  induction t with
  | leaf => exact fun _ h => h
  | join l e r il ir =>
    rw [view]
    split
    · intro x member
      rcases List.mem_append.mp member with first|last
      · exact List.mem_append_left _ (il good.2.2.1 first)
      · exact List.mem_append_right _ (ir good.2.2.2 last)
    · intro x atX
      obtain rfl := List.mem_singleton.mp atX
      exact List.mem_append_left _ good.1

private theorem position (raw : Input k) (clock : Clock)
    (rel : NativeScaleDivergence.Aligned (view raw) clock) (good : raw.Joined)
    (c : AffordablePlacement.Container (clock.erase fun _ => false)) (positive : 0<c.height) :
    ∃(l r : Input k) (e : Edge k) (L R : Clock) (f : Link k (Edge k) ℝ),
      Slice raw clock (.join l e r) (.join L f R) ∧ f.height=c.height ∧
      ∀x,c.Holds x → clock.name (fun _ => false) x∈(Tree.join l e r).leaves := by
  induction raw generalizing clock with
  | leaf x => cases rel;cases c;exact False.elim (lt_irrefl _ positive)
  | join l e r il ir =>
    rw [view] at rel
    split at rel
    · cases rel with
      | @join _ _ L R edge val low hi left right =>
        cases c with
        | here =>
          refine ⟨l,r,e,L,R,_,.here,rfl,?_⟩
          intro x _
          cases x with
          | left x =>
            have mem := L.name_mem (fun _ => false) x
            rw [left.leaves] at mem
            exact List.mem_append_left _ (rawSites l good.2.2.1 mem)
          | right x =>
            have mem := R.name_mem (fun _ => false) x
            rw [right.leaves] at mem
            exact List.mem_append_right _ (rawSites r good.2.2.2 mem)
        | left c =>
          obtain ⟨l',r',e',L',R',f',within,same,names⟩ := il L left good.2.2.1 c positive
          refine ⟨l',r',e',L',R',f',.left within,same,?_⟩
          intro x atX
          cases x with
          | left x => exact names x atX
          | right => contradiction
        | right c =>
          obtain ⟨l',r',e',L',R',f',within,same,names⟩ := ir R right good.2.2.2 c positive
          refine ⟨l',r',e',L',R',f',.right within,same,?_⟩
          intro x atX
          cases x with
          | right x => exact names x atX
          | left => contradiction
    · cases rel;cases c;exact False.elim (lt_irrefl _ positive)

open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeRecordLegs (Outer)
open NativeCertificateOrder (start)
open NativeInnerScaleSlots (scan save)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {p : Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} (b : Bank q limit p index ε)
local notation "source" => NativeGraftCombinedForest.tree b
local notation "K" => NativeGraftCombinedNames.Count q
local notation "E" => Entry q limit p index ε
local notation "CT" => Tree K (Edge K) ℝ
local notation "row" => E×CT
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)

private theorem pocket (t : Outer q) (clock : CT) (tail : List row) (z : row)
    (held : z∈save b t clock tail) :
    z∈tail ∨ Slice (NativeGraftCombinedPockets.build b t) clock (NativeGraftInnerSources.shape z.1) z.2 := by
  unfold save at held
  split at held
  next e hit =>
    rcases List.mem_cons.mp held with rfl|past
    · right
      simp only [NativeGraftCombinedPockets.build,hit]
      exact .here
    · exact Or.inl past
  next => exact Or.inl held

private theorem located (t : Outer q) (clock : CT) (tail : List row) (z : row) (held : z∈scan b t clock tail) :
    z∈tail ∨ Slice (source t) clock (NativeGraftInnerSources.shape z.1) z.2 := by
  induction t generalizing clock tail with
  | leaf => exact pocket b _ clock tail z held
  | join l e r il ir =>
    by_cases zero : e.height=0
    · simpa only [NativeGraftCombinedForest.tree,ite_eq_left zero] using pocket b _ clock tail z (by simpa only [scan,ite_eq_left zero] using held)
    · rw [scan,ite_eq_right zero] at held
      cases clock with
      | leaf => exact Or.inl held
      | join L f R =>
        rw [NativeGraftCombinedForest.tree,ite_eq_right zero]
        rcases il L _ held with past|found
        · rcases ir R tail past with old|found
          · exact Or.inl old
          · exact Or.inr (.right found)
        · exact Or.inr (.left found)

variable (C : Nat) (cp : 0<C)
local notation "calibrate" => NativeBufferedScaleSlots.sourceClock b C cp

theorem inherited (e : E) (clock : CT) (hit : NativeInnerScaleSlots.read b C cp e=some clock) :
    ∃t∈roots,Slice (source t) (calibrate t) (NativeGraftInnerSources.shape e) clock := by
  obtain ⟨t,member,found⟩ := List.mem_flatMap.mp (NativeInnerScaleSlots.selected b C cp e clock hit)
  exact ⟨t,member,(located b t (calibrate t) [] (e,clock) found).resolve_left (by simp)⟩

theorem owner (e : E) (clock : CT) (hit : NativeInnerScaleSlots.read b C cp e=some clock)
    {l r : Input K} {edge} {L R : CT} {f}
    (inside : Slice (NativeGraftInnerSources.shape e) clock (.join l edge r) (.join L f R)) :
    ∃t∈roots,∃h∈hosts C cp (source t),h.level.now.tape.unit=f.height ∧
      (Tree.join l edge r).leaves⊆h.source.tree.leaves := by
  obtain ⟨t,real,starts⟩ := inherited b C cp e clock hit
  obtain ⟨u,same,price⟩ := (starts.trans inside).fork rfl rfl
  change amount u (clocks (NativeScaleMass.native C cp (view (source t))))=some f.height at price
  rw [scaled] at price
  obtain ⟨z,found,eq⟩ := Option.map_eq_some_iff.mp price
  obtain ⟨h,issued,unit,support⟩ := NativeScaleHostCover.actual C cp u z found
  exact ⟨t,real,h,issued,unit.trans eq,same ▸ support⟩

theorem physical (eps : 0<ε) (e : E) (clock : CT) (hit : NativeInnerScaleSlots.read b C cp e=some clock)
    (c : AffordablePlacement.Container (clock.erase fun _ => false)) (positive : 0<c.height) :
    ∃t∈roots,∃h∈hosts C cp (source t),h.level.now.tape.unit=c.height ∧
      ∀x,c.Holds x → clock.name (fun _ => false) x∈h.source.tree.leaves := by
  have rel := NativeInnerScaleSlots.aligned b C cp eps e clock hit
  obtain ⟨l,r,edge,L,R,f,inside,price,names⟩ := position _ _ rel (NativeGraftInnerSources.joined e) c positive
  obtain ⟨t,real,h,issued,unit,support⟩ := owner b C cp e clock hit inside
  exact ⟨t,real,h,issued,unit.trans price,fun x atX => support (names x atX)⟩

end UndirectedSSSP.NativeInnerScaleOwners
