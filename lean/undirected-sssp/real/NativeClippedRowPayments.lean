import NativeClippedLegality
import NativeGraftExterior
import NativeOrdinaryAddresses

/-! Actual backwards incidences in the new placement pay their exact
clipped meeting unit. A failed payment would put a strict cheap row in
both orders of the same duplicate-free fresh DFS list. -/
noncomputable section
namespace UndirectedSSSP.NativeClippedRowPayments
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open OrderedCuts (permits)
open NativeOrdinaryAddresses (mark)
open NativeOrdinaryCappedTree (clipped width)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
section Obstruction
variable {k : Nat} (q : ℝ) (unit : Nat→ℝ)
local notation "cutTree" => clipped q unit

def Blocked (t : Tree k Unit Nat) (x y : Fin k) (fee : ℝ) :=
  ∃h,fee<width q unit h ∧ t.Cut (·≤h) x y ∧ ¬t.Cut (·<h) x y ∧ [y,x].Sublist t.leaves ∧
    ∃f∈t.links,f.height=h

private theorem left {l r : Tree k Unit Nat} {e : Link k Unit Nat} (ord : (l.join e r).Ordered)
    (fresh : (l.join e r).leaves.Nodup) {x y fee} (atX : x∈l.leaves) (bad : Blocked q unit l x y fee) :
    Blocked q unit (l.join e r) x y fee := by
  obtain ⟨h,lo,yes,no,rev,f,held,rfl⟩ := bad
  refine ⟨_,lo,.inl yes,?_,rev.trans (List.sublist_append_left ..),f,List.mem_cons_of_mem _ (List.mem_append_left _ held),rfl⟩
  rintro (inside|other|far)
  · exact no inside
  · exact (List.nodup_append.mp fresh).2.2 _ atX _ (r.cut_inside _ other).1 rfl
  · exact (not_lt_of_ge (ord.2.2 f (List.mem_append_left _ held))) far.1

private theorem right {l r : Tree k Unit Nat} {e : Link k Unit Nat} (ord : (l.join e r).Ordered)
    (fresh : (l.join e r).leaves.Nodup) {x y fee} (atX : x∈r.leaves) (bad : Blocked q unit r x y fee) :
    Blocked q unit (l.join e r) x y fee := by
  obtain ⟨h,lo,yes,no,rev,f,held,rfl⟩ := bad
  refine ⟨_,lo,.inr (.inl yes),?_,rev.trans (List.sublist_append_right ..),f,List.mem_cons_of_mem _ (List.mem_append_right _ held),rfl⟩
  rintro (other|inside|far)
  · exact (List.nodup_append.mp fresh).2.2 _ (l.cut_inside _ other).1 _ atX rfl
  · exact no inside
  · exact (not_lt_of_ge (ord.2.2 f (List.mem_append_right _ held))) far.1

theorem blocked (t : Tree k Unit Nat) (ord : t.Ordered) (fresh : t.leaves.Nodup)
    (u v : Site ((cutTree t).erase mark)) {fee : ℝ} (miss : ¬permits fee u v) :
    Blocked q unit t ((cutTree t).name mark u) ((cutTree t).name mark v) fee := by
  induction t with
  | leaf _ => cases u;cases v;exact (miss trivial).elim
  | join l e r il ir =>
    obtain ⟨ul,ur,apart⟩ := List.nodup_append.mp fresh
    have name (t : Tree k Unit Nat) (i : Site ((cutTree t).erase mark)) : (cutTree t).name mark i∈t.leaves :=
      (NativeOrdinaryCappedTree.leaves q unit t) ▸ (cutTree t).name_mem mark i
    cases u with
    | left u =>
      cases v with
      | left v => exact left q unit ord fresh (name l u) (il ord.1 ul u v miss)
      | right _ => exact (miss trivial).elim
    | right u =>
      cases v with
      | right v => exact right q unit ord fresh (name r u) (ir ord.2.1 ur u v miss)
      | left v =>
        have hx := name r u
        have hy := name l v
        refine ⟨e.height,lt_of_not_ge miss,.inr (.inr ⟨le_rfl,List.mem_append_right _ hx,List.mem_append_left _ hy⟩),?_,
          (List.singleton_sublist.mpr hy).append (List.singleton_sublist.mpr hx),e,List.mem_cons_self,rfl⟩
        rintro (within|other|high)
        · exact apart _ (l.cut_inside _ within).1 _ hx rfl
        · exact apart _ hy _ (r.cut_inside _ other).2 rfl
        · exact (Nat.lt_irrefl _) high.1

theorem named (t : Tree k Unit ℝ) (full : t.leaves.Perm (List.finRange k)) (x : Fin k) :
    t.name mark (NativeOrdinaryAddresses.address t full x)=x := by
  obtain ⟨u,rfl⟩ := t.name_surj mark (full.mem_iff.mpr (List.mem_finRange x))
  rw [NativeOrdinaryAddresses.inverse]

end Obstruction

section Directory
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeDiscoveryDirectory (Cache)
variable {n v w b : Nat} {I D : Type} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (plan : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (c : Cache rs embed height plan price fee)
variable (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n))
local notation "ix" => NativeClippedDiscovery.index rs embed height plan price fee c full
local notation "ts" => NativeClippedDiscovery.forest rs embed height plan price fee c full
local notation "roots" => (c.ready.idx.kids (NativeRosterChildren.root rs)).toList

theorem cuts (P : Nat→Prop) (down : ∀{i j},i≤j→P j→P i) (x y : Fin n) :
    (∃t∈ts,t.Cut P x y) ↔ NativeMergeHierarchy.Class (NativeIntegerRouting.state rs) P x y := by
  rw [NativeMergeHierarchy.class_in_forest]
  have roll := NativeRosterChildren.Compiled.roots c.ready.idx
  constructor
  · rintro ⟨_,seen,cut⟩
    obtain ⟨a,here,rfl⟩ := List.mem_map.mp seen
    exact ⟨_,roll.mem_iff.mp (List.mem_map_of_mem here),(NativeIndexedGroups.cuts ix a P down x y).mp cut⟩
  · rintro ⟨t,seen,cut⟩
    obtain ⟨a,here,rfl⟩ := List.mem_map.mp (roll.mem_iff.mpr seen)
    exact ⟨_,List.mem_map_of_mem here,(NativeIndexedGroups.cuts ix a P down x y).mpr cut⟩

theorem order (t : Tree n Unit Nat) (saved : t∈ts) : t.Ordered := by
  obtain ⟨a,here,rfl⟩ := List.mem_map.mp saved
  exact NativeIndexedGroups.ordered ix a (NativeIntegerRouting.ordered rs _
    ((NativeRosterChildren.Compiled.roots c.ready.idx).mem_iff.mp (List.mem_map_of_mem here)))

theorem single (x : Fin n) (joined : ∀u v,NativeMergeHierarchy.Class (NativeIntegerRouting.state rs) (fun _ => True) u v) :
    ∃t,ts=[t] := by
  have low := NativeClippedLegality.oneRoot rs x joined
  have len := (NativeRosterChildren.Compiled.roots c.ready.idx).length_eq
  have haveOne := (NativeClippedDiscovery.partition rs embed height plan price fee c full).mem_iff.mpr (List.mem_finRange x)
  change ((roots).map _).length=_ at len
  rw [List.length_map] at len
  have small : (ts).length≤1 := by simpa only [NativeClippedDiscovery.forest,List.length_map,len] using low
  cases eq : ts with
  | nil => rw [eq] at haveOne;contradiction
  | cons t more =>
    cases more with
    | nil => exact ⟨t,rfl⟩
    | cons z rest => simp [eq] at small

theorem witnessed {x y : Fin n} {h : Nat}
    (yes : NativeMergeHierarchy.Class (NativeIntegerRouting.state rs) (·≤h) x y)
    (no : ¬NativeMergeHierarchy.Class (NativeIntegerRouting.state rs) (·<h) x y) :
    ∃e∈rs,e.height.val=h := by
  by_contra! absent
  apply no
  rw [NativeIntegerRouting.state,NativeIntegerMerge.exact _ _ NativeIntegerRouting.ascending _ (fun a p => a.trans_lt p)]
  rw [NativeIntegerRouting.state,NativeIntegerMerge.exact _ _ NativeIntegerRouting.ascending _ (fun a p => a.trans p)] at yes
  apply yes.mono
  rintro a b ⟨e,mem,low,dir⟩
  refine ⟨e,mem,?_,dir⟩
  rw [NativeBucketQueries.levels_read] at low ⊢
  exact lt_of_le_of_ne low (absent e mem)

end Directory
variable {n m : Nat} (es : OriginalSSSP.Edges n m) (q : ℝ≥0) (conn : TruncatedPrim.Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (qp : 0<q) (span : NativeOrdinarySpanningHeader.Spans es q)
local notation "src" => NativeOrdinarySpanningHeader.source es q conn s j C pos
local notation "base" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "place" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "price" => NativeSubatomClockDispatch.weight es conn s j
local notation "unit" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "W" => NativeOrdinaryHeaderSource.width unit q
local notation "lev" => (fun h => (NativeDiscoveryPacketCatalog.level W h:ℝ))
local notation "H" => NativeClippedDiscovery.height es q conn s j C pos
local notation "feeAt" => fun e => NativeOrdinaryHeaderSource.grade (NativeSubatomScaleSource.fee es conn s j) (NativeSubatomExteriorBridges.fee es conn s j) e.id
local notation "cache" => NativeClippedDiscovery.cache src place H plan price feeAt
local notation "full" => NativeClippedDiscovery.preorder es q conn s j C pos qp
local notation "ts" => NativeClippedDiscovery.ordered es q conn s j C pos qp
local notation "tree" => NativeClippedDiscovery.tree es q conn s j C pos qp
local notation "all" => NativeClippedDiscovery.complete es q conn s j C pos qp
local notation "x₀" => NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native s .inward)
local notation "loc" => NativeOrdinaryAddresses.address tree all

include span qp in
theorem joinable : ∀x y,NativeMergeHierarchy.Class (NativeIntegerRouting.state src) (fun _ => True) x y := NativeOrdinaryHeaderSource.connected unit q base (NativeOrdinarySpanningHeader.top es q conn s j)
  (NativeOrdinarySpanningHeader.connected es q conn s j qp span)

include span in
theorem paid (i : Fin (plan).size) :
    permits (price i:ℝ) (loc (place ((plan).get i).tail)) (loc (place ((plan).get i).head)) := by
  let x := place ((plan).get i).tail
  let y := place ((plan).get i).head
  have together := joinable es q conn s j C pos qp span
  obtain ⟨t,one⟩ := single src place H plan price feeAt cache full x₀ together
  change ts=[t] at one
  have stored : t∈ts := one ▸ List.mem_cons_self
  have legal := order src place H plan price feeAt cache full t stored
  have shape : tree=clipped (q:ℝ) lev t := by
    change NativeOrdinaryCappedTree.packed _ _ _ ts=_
    rw [one]
    rfl
  let perm := NativeClippedDiscovery.all es q conn s j C pos qp
  have whole : t.leaves.Perm (List.finRange _) := by simpa [one] using perm
  have uniq := whole.nodup_iff.mpr (List.nodup_finRange _)
  have checked (u v : Site ((clipped (q:ℝ) lev t).erase mark))
      (hx : (clipped (q:ℝ) lev t).name mark u=x) (hy : (clipped (q:ℝ) lev t).name mark v=y) :
      permits (price i:ℝ) u v := by
    by_contra missed
    obtain ⟨h,short,yes,no,rev,_⟩ := blocked (q:ℝ) lev t legal uniq u v missed
    rw [hx,hy] at yes no rev
    have diff : x≠y := by intro eq;rw [eq] at rev;simpa using uniq.sublist rev
    have closed := (cuts src place H plan price feeAt cache full (·≤h) (fun a p => a.trans p) x y).mp ⟨t,stored,yes⟩
    have open_ : ¬NativeMergeHierarchy.Class (NativeIntegerRouting.state src) (·<h) x y := by
      intro c
      obtain ⟨other,mem,cut⟩ := (cuts src place H plan price feeAt cache full (·<h) (fun a p => a.trans_lt p) x y).mpr c
      change other∈ts at mem
      rw [one] at mem
      exact no ((List.mem_singleton.mp mem) ▸ cut)
    obtain ⟨δ,read,le⟩ := (NativeIntegerRouting.spec src (·≤h) (fun a p => a.trans p) x y diff).mp closed
    have eq : δ=h := le_antisymm le (le_of_not_gt fun lt => open_ ((NativeIntegerRouting.found src _ (fun a p => a.trans_lt p) x y diff _ read).mpr lt))
    subst δ
    obtain ⟨e,held,rank⟩ := witnessed src closed open_
    obtain ⟨_,positive,atCap,_⟩ := NativeOrdinarySpanningHeader.physical es q conn s j C pos qp e held
    have un : NativeDiscoveryPacketCatalog.level W h=W e.height := by
      subst h
      simp only [NativeDiscoveryPacketCatalog.level,dite_eq_left e.height.isLt]
    have raw : width (q:ℝ) lev h=(W e.height:ℝ) := by
      have num : 0<(W e.height:ℝ) := by exact_mod_cast positive
      have low : (W e.height:ℝ)≤q := by exact_mod_cast atCap
      simp only [width,un,ite_eq_left num,min_eq_right low]
    have cut : NativeSparseComplete.boundary src x y=e.height.castSucc := by
      apply Fin.ext
      simp only [NativeSparseComplete.boundary,read,Option.map_some,Option.getD_some,NativeIntegerRouting.boundary,Fin.val_castSucc,←rank,Nat.min_eq_left e.height.isLt.le]
    have cheap : ((plan).get i).cost<H (NativeSparseComplete.boundary src x y) := by
      rw [cut,NativeSubatomClockPackets.weights]
      change (price i:NativeLocalGatePass.Price)<Fin.lastCases ⊤ (fun a => (W a:NativeLocalGatePass.Price)) e.height.castSucc
      rw [Fin.lastCases_castSucc]
      apply WithTop.coe_lt_coe.mpr
      rw [raw] at short
      exact_mod_cast short
    have forward := NativeClippedLegality.ordered es q conn s j C pos qp span i diff cheap
    rw [one] at forward
    apply NativeGraftExterior.no_reverse uniq _ rev
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using forward
  have payment (z : Tree _ Unit ℝ) (eq : z=clipped (q:ℝ) lev t) (perm : z.leaves.Perm (List.finRange _)) :
      permits (price i:ℝ) (NativeOrdinaryAddresses.address z perm x) (NativeOrdinaryAddresses.address z perm y) := by
    subst z
    exact checked _ _ (named _ perm x) (named _ perm y)
  exact payment tree shape all

local notation "wires" => NativeSubatomBusinessRows.wires es conn s j

include span in
theorem wire (i : Fin (NativeSubatomProgram.rows es conn s j).length) :
    permits (((wires).get i).weight:ℝ) (loc ((wires).get i).tail) (loc ((wires).get i).head) := by
  have ok := paid es q conn s j C pos qp span i
  rw [NativeSubatomPlanningLegs.read] at ok
  rw [NativeSubatomBusinessRows.read]
  exact ok

theorem bounded {k : Nat} (q : ℝ) (t : Tree k Unit ℝ) (safe : NativeOrdinaryCappedTree.Valid q t) :
    OrderedCuts.Below q (t.erase mark) := by
  induction t with
  | leaf _ => trivial
  | join l e r il ir => exact ⟨safe.2.1,il safe.2.2.1,ir safe.2.2.2⟩

theorem reset (x y) (fee : ℝ) (paid : (q:ℝ)≤fee) : permits fee (loc x) (loc y) :=
  OrderedCuts.permits_below (OrderedCuts.below_mono paid _ (bounded _ _
    (NativeOrdinaryCappedTree.positive (q:ℝ) _ (by exact_mod_cast qp) x₀ ts))) _ _

end UndirectedSSSP.NativeClippedRowPayments
