import NativeInnerScaleSlots
import NativeForestRetime
import NativeMemoryGraft

/-! Install the calibrated exterior catalogue units before regular and
memory placement. Local atoms receive the same inherited source calibration, and their
callback packets are grafted under the new ceilings. Source-copy and registration transport
uses the actual old-to-new fit, including every alias in an old fibre. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativePreplacementGraft
open scoped NNReal
open NativeCappedForest (ClockTree cap)
open NativeZeroGraft (Shell groups put roof clip)
open NativeRetimePayment (Fits)
open CompleteNativeGrid (PositiveWidths)
open NativeMergeHierarchy (Tree Link)
open NativeBufferedHostOwners (Tagged erase)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Zone Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Piece Fees)
open NativeCallbackLeaves (Slot number)
open MarkTree (Site)
variable {A : Type*}

inductive Matches : Shell A→Shell A→Prop where
  | pocket (a : A) : Matches (.pocket a) (.pocket a)
  | branch {l r L R : Shell A} {w u : ℝ} : u≤w → w<2*u → Matches l L → Matches r R →
      Matches (.branch l w r) (.branch L u R)

private theorem bounds {a b x y : ℝ} (ba : b≤a) (upper : a<2*b) (yx : y≤x) (local_ : x<2*y) :
    min b y≤min a x ∧ min a x<2*min b y := by
  refine ⟨min_le_min ba yx,?_⟩
  rcases le_total b y with h|h
  · rw [min_eq_left h];exact (min_le_left ..).trans_lt upper
  · rw [min_eq_right h];exact (min_le_right ..).trans_lt local_

private theorem same (t : ClockTree) (pos : PositiveWidths t) : Fits t t := by
  induction t with
  | vertex b => exact .leaf b
  | join l h r il ir => exact .join le_rfl (by linarith only [pos.1]) (il pos.2.1) (ir pos.2.2)

private theorem capped {t u : ClockTree} (fits : Fits t u) (a b : ℝ) (ba : b≤a) (upper : a<2*b) :
    Fits (cap a t) (cap b u) := by
  induction fits with
  | leaf m => exact .leaf m
  | join smaller local_ _ _ il ir =>
    obtain ⟨lo,hi⟩ := bounds ba upper smaller local_
    exact .join lo hi il ir

private inductive Ceil : Option ℝ→Option ℝ→Prop where
  | root : Ceil none none
  | at_ {a b : ℝ} : b≤a → a<2*b → Ceil (some a) (some b)

private theorem filled (patch freshPatch : A→ClockTree) {old fresh : Shell A} (moved : Matches old fresh)
    (localFit : ∀x∈groups old,Fits (patch x) (freshPatch x)) {a b : Option ℝ} (upper : Ceil a b) :
    Fits (put patch old a) (put freshPatch fresh b) := by
  induction moved generalizing a b with
  | pocket x =>
    have pf := localFit x List.mem_cons_self
    cases upper with
    | root => exact pf
    | at_ lo hi => exact capped pf _ _ lo hi
  | @branch l r L R w u le lt _ _ il ir =>
    have rel : roof b u≤roof a w ∧ roof a w<2*roof b u := by
      cases upper with
      | root => exact ⟨le,lt⟩
      | at_ lo hi => exact bounds lo hi le lt
    exact .join rel.1 rel.2
      (il (fun x hx => localFit x (List.mem_append_left _ hx)) (.at_ rel.1 rel.2))
      (ir (fun x hx => localFit x (List.mem_append_right _ hx)) (.at_ rel.1 rel.2))

theorem numbered {N : Nat} (row : Nat→Slot N) {t u : ClockTree} (paid : Fits t u) (base : Nat) :
    Matches (number row t base).2 (number row u base).2 := by
  induction paid generalizing base with
  | leaf => exact .pocket _
  | join smaller high left right il ir =>
    simp only [number,NativeCallbackLeaves.extent,NativeRetimePayment.size left]
    exact .branch smaller high (il _) (ir _)

theorem positive {t u : ClockTree} (paid : Fits t u) (old : PositiveWidths t) : PositiveWidths u := by
  induction paid with
  | leaf => trivial
  | join lo hi _ _ il ir => exact ⟨by linarith only [old.1,hi],il old.2.1,ir old.2.2⟩

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p idx ε) (C : Nat) (cp : 0<C)
local notation "N" => NativeGraftSourceProgram.oldCount q
local notation "width" => NativeBufferedWidths.width idx ε
local notation "cache" => NativeBufferedScaleSlots.slots b C cp

def shell (field : Array NativeBufferedScaleSlots.Row) : Tagged N→Shell (Zone b)
  | .leaf x => .pocket (NativeGraftedClocks.zone b (.leaf x))
  | .join l e r => if e.height.1=0 then .pocket (NativeGraftedClocks.zone b (erase (.join l e r))) else
      .branch (shell field l) (NativeBufferedScaleSlots.unit field width e.height.1 e.height.2) (shell field r)

theorem stage (eps : 0<ε) (t : Tagged N)
    (pos : ∀e∈t.links,e.height.1≠0 → 0<width e.height.1) :
    Matches (NativeGraftedClocks.stage b (erase t)) (shell b cache t) := by
  induction t with
  | leaf x => exact .pocket _
  | join l e r il ir =>
    by_cases zero : e.height.1=0
    · simp only [NativeGraftedClocks.stage,erase,NativeGraftSourceMap.map,NativeGraftSourceMap.edge,
        NativeZeroGraft.split,zero,ite_true,NativeGraftedClocks.map,shell]
      exact .pocket _
    · have fits := NativeBufferedScaleSlots.lookup b eps C cp e.height.1 e.height.2 (pos e List.mem_cons_self zero)
      change Matches (NativeGraftedClocks.map _ (if e.height.1=0 then _ else .branch
        (NativeZeroGraft.split width (erase l)) (width e.height.1) (NativeZeroGraft.split width (erase r))))
        (shell b cache (.join l e r))
      rw [ite_eq_right zero,shell,ite_eq_right zero]
      exact .branch fits.1 fits.2
        (il (fun a h => pos a (List.mem_cons_of_mem _ (List.mem_append_left _ h))))
        (ir (fun a h => pos a (List.mem_cons_of_mem _ (List.mem_append_right _ h))))

local notation "Field" => NativeInnerScaleSlots.Field (q:=q) (p:=p) (index:=idx) (ε:=ε)
local notation "atoms" => NativeInnerScaleSlots.directory b C cp

noncomputable def patch (book : Field) (z : Zone b) : ClockTree :=
  match z.cell with
  | none => .vertex false
  | some e => match NativeInnerScaleSlots.lookup book e with
    | some clock => clock.erase (fun _ => false)
    | none => e.out.clock.tree

theorem patch_fit (eps : 0<ε) (z : Zone b) : Fits z.tree (patch b atoms z) := by
  unfold patch NativeGraftedClocks.Zone.tree
  cases cell : z.cell with
  | none => exact .leaf false
  | some e =>
    dsimp only [NativeAtomPockets.clock]
    cases got : NativeInnerScaleSlots.lookup atoms e with
    | none => exact same _ e.out.clock.positive
    | some clock => exact NativeInnerScaleAlignment.installed e (NativeInnerScaleSlots.aligned b C cp eps e clock got)

theorem patch_actual (eps : 0<ε) (z : Zone b)
    (kept : z.raw∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1)
    (e : NativeAtomBank.Entry q limit p idx ε) (cell : z.cell=some e) :
    ∃clock,NativeScaleDivergence.Aligned (NativeGraftPositiveScale.view (NativeGraftInnerSources.shape e)) clock ∧
      patch b atoms z=clock.erase (fun _ => false) := by
  obtain ⟨clock,read,aligned⟩ := NativeInnerScaleSlots.occupied b C cp eps z.raw kept e (z.stored.symm.trans cell)
  refine ⟨clock,aligned,?_⟩
  change NativeInnerScaleSlots.lookup atoms e=some clock at read
  simp only [patch,cell,read]


variable {fees : Fees q ε} (z : Piece fees b)

def clock (field : Array NativeBufferedScaleSlots.Row) (inner : Field) (t : Tagged N) :=
  let tree := put (patch b inner) (shell b field t) none
  NativeCallbackLeaves.output (number (NativeMemoryGraft.row fees z.book) tree 0).2

theorem root_matches (eps : 0<ε) (r : NativeGraftedClocks.Root b)
    (t : Tagged N) (raw : erase t=r.raw) (listed : r.raw∈NativeBufferedForest.run q limit) :
    Matches r.shell (shell b cache t) := by
  have pos (e : Link N Unit (Nat×Nat)) (seen : e∈t.links) (nz : e.height.1≠0) : 0<width e.height.1 := by
    have old := NativeBufferedWidths.positive idx ε eps r.raw listed
    rw [←raw] at old
    apply old (NativeGraftSourceMap.edge id (fun _ => ()) (fun h : Link N Unit (Nat×Nat) => h.height.1) e) _ nz
    rw [erase,NativeGraftSourceMap.links]
    exact List.mem_map_of_mem seen
  rw [r.shell_eq,←raw]
  exact stage b C cp eps t pos

theorem inner_fit (eps : 0<ε) (t : Tagged N) (raw : erase t=z.book.root.raw)
    (listed : z.book.root.raw∈NativeBufferedForest.run q limit) :
    Fits z.book.root.tree (put (patch b atoms) (shell b cache t) none) := by
  rw [z.book.root.built]
  exact filled Zone.tree (patch b atoms) (root_matches b C cp eps _ t raw listed)
    (fun x _ => patch_fit b C cp eps x) .root

theorem piece (eps : 0<ε) (t : Tagged N) (raw : erase t=z.book.root.raw)
    (listed : z.book.root.raw∈NativeBufferedForest.run q limit) :
    Fits z.tree (clock b z cache atoms t) := by
  have atRoot := inner_fit b C cp z eps t raw listed
  rw [z.built,z.placed]
  apply filled Slot.tree Slot.tree (numbered _ atRoot 0) _ .root
  intro x inside
  obtain ⟨i,rfl⟩ := NativeCallbackLeaves.numbers _ _ 0 x inside
  apply same
  apply NativeFiberRefinement.positive
  exact fees.positive eps _

theorem ordered (field : Array NativeBufferedScaleSlots.Row) (inner : Field) (t : Tagged N) :
    OrderedCuts.Hierarchy (clock b z field inner t) :=
  NativeZeroGraft.hierarchy Slot.tree (fun s => NativeFiberRefinement.ordered s.price _) _ none

variable {b} {f : Forest b} {d : Directory b f} (out : NativeMemoryGraft.Output f d fees)
local notation "tagged" => NativeBufferedHostOwners.run q limit

private theorem tags : (tagged).map erase=f.roots.toList.map NativeGraftedClocks.Root.raw :=
  (NativeBufferedHostOwners.actual q limit).trans f.sources.symm

private theorem size_tags : (tagged).length=f.roots.size := by
  simpa only [List.length_map,Array.length_toList] using congrArg List.length (tags (f:=f))

private theorem enough {X Y : Type*} (ts : List X) (rs : Array Y) (size : ts.length=rs.size) (i : Fin rs.size) :
    i.val<ts.toArray.size := by simpa only [List.size_toArray,size] using i.isLt

private theorem mapped_entry {X Y Z : Type*} (ts : List X) (rs : Array Y) (get : X→Z) (read : Y→Z)
    (eq : ts.map get=rs.toList.map read) (i : Fin rs.size) (h : i.val<ts.toArray.size) :
    get (ts.toArray[i.val]'h)=read (rs[i.val]'i.isLt) := by
  have atI := congrArg (fun xs : List Z => xs[i.val]?) eq
  simpa only [List.getElem?_map,Array.getElem?_toList,List.getElem?_eq_getElem (by simpa using h : i.val<ts.length),
    Array.getElem?_eq_getElem i.isLt,Option.map_some,Option.some.injEq,List.getElem_toArray] using atI

private theorem tag (i : Fin f.roots.size) :
    erase ((tagged).toArray[i.val]'(enough _ _ (size_tags (f:=f)) i))=(f.roots[i.val]'i.isLt).raw :=
  by simpa only [Fin.getElem_fin] using
    mapped_entry (ts:=tagged) (rs:=f.roots) (get:=erase) (read:=NativeGraftedClocks.Root.raw)
      (eq:=tags (f:=f)) (i:=i) (h:=enough _ _ (size_tags (f:=f)) i)

def trees (C : Nat) (cp : 0<C) : Nat→ClockTree :=
  let posted := NativeBufferedScaleSlots.slots b C cp
  let inner := NativeInnerScaleSlots.directory b C cp
  let ownerRows := (tagged).toArray
  let fresh := out.roots.zipWith (fun z t => clock b z posted inner t) ownerRows
  fun i => fresh[i]?.getD (.vertex false)

private theorem stored (i : Fin f.roots.size) :
    trees out C cp i.val=clock b (NativeMemoryGraft.install fees (NativeGraftedNames.book f.roots[i])) cache atoms
      ((tagged).toArray[i.val]'(enough _ _ (size_tags (f:=f)) i)) := by
  have rootsSize : out.roots.size=f.roots.size := by rw [out.stored,d.exact];simp
  have bound : i.val<(out.roots.zipWith (fun z t => clock b z cache atoms t) (tagged).toArray).size := by
    simp only [Array.size_zipWith,rootsSize,List.size_toArray,size_tags (f:=f),min_self];exact i.isLt
  have read := out.get i
  rw [Array.getElem?_eq_getElem (by exact rootsSize.symm ▸ i.isLt)] at read
  simp only [trees,Array.getElem?_eq_getElem bound,Option.getD_some,Array.getElem_zipWith,Option.some.inj read]

theorem root_clock (i : Fin f.roots.size) :
    ∃t∈tagged,erase t=(f.roots[i]).raw ∧
      trees out C cp i.val=clock b (NativeMemoryGraft.install fees (NativeGraftedNames.book f.roots[i])) cache atoms t :=
  ⟨_,by rw [List.getElem_toArray];exact List.getElem_mem _,
    by simpa only [Fin.getElem_fin] using tag (f:=f) i,stored C cp out i⟩

theorem fits (eps : 0<ε) (i : Nat) :
    Fits ((out.forest eps).trees i) (trees out C cp i) := by
  by_cases used : i<f.roots.size
  · let r : Fin f.roots.size := ⟨i,used⟩
    change Fits (NativeMemoryGraft.optTree out.roots[r.val]?) (trees out C cp r.val)
    rw [out.get r,stored C cp out r]
    exact piece b C cp _ eps _ (by simpa only [NativeMemoryGraft.install,NativeGraftedNames.book,Fin.getElem_fin] using tag (f:=f) (i:=r)) (f.member r)
  · have rootsSize : out.roots.size=f.roots.size := by rw [out.stored,d.exact];simp
    have absent : out.roots[i]?=none := Array.getElem?_eq_none (by omega)
    change Fits (NativeMemoryGraft.optTree out.roots[i]?) ((out.roots.zipWith
      (fun z t => clock b z cache atoms t) (tagged).toArray)[i]?.getD (.vertex false))
    rw [absent,Array.getElem?_eq_none (by rw [Array.size_zipWith];omega)]
    exact .leaf false

private theorem ordered_zip {X Y : Type*} (xs : Array X) (ys : Array Y) (make : X→Y→ClockTree)
    (ok : ∀x y,OrderedCuts.Hierarchy (make x y)) (i : Nat) :
    OrderedCuts.Hierarchy ((xs.zipWith make ys)[i]?.getD (.vertex false)) := by
  by_cases seen : i<(xs.zipWith make ys).size
  · rw [Array.getElem?_eq_getElem seen,Option.getD_some,Array.getElem_zipWith]
    exact ok _ _
  · rw [Array.getElem?_eq_none (by omega)]
    trivial

private theorem ordered_at (i : Fin f.roots.size) : OrderedCuts.Hierarchy (trees out C cp i.val) :=
  ordered_zip out.roots (tagged).toArray (fun z t => clock b z cache atoms t)
    (fun z t => ordered b z cache atoms t) i.val

private theorem positive_at (eps : 0<ε) (i : Fin f.roots.size) : PositiveWidths (trees out C cp i.val) :=
  positive (fits C cp out eps i.val) ((out.forest eps).positive i)

def build (eps : 0<ε) : NativeMemoryJobs.Forest q.addresses.size :=
  NativeForestRetime.build (out.forest eps) (trees out C cp) (fits C cp out eps)
    (ordered_at C cp out) (positive_at C cp out eps)

theorem capacity_kept (eps : 0<ε) :
    NativeMemoryJobs.capacity q (build C cp out eps)=NativeMemoryJobs.capacity q (out.forest eps) :=
  NativeForestRetime.slots_kept (out.forest eps) (trees out C cp) (fits C cp out eps)
    (ordered_at C cp out) (positive_at C cp out eps)

end UndirectedSSSP.NativePreplacementGraft
