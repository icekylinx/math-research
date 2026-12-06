import NativeAtomCopyRuns
import NativeAdjacentPhysicalPlan

/-! Recover the order of the physical widths from the strict numerical
threshold classes of the actual rebuilt catalog. Integers on unrelated
branches may name units in either order. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryGraftNormalize
open scoped NNReal
open NativeMergeHierarchy (Tree Link Class)
open NativeScaleDivergence (Diverges)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {n m : Nat} (es : OriginalSSSP.Edges n m) (q : ℝ≥0)
  (conn : TruncatedPrim.Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "low" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "ts" => NativeSubatomClockRouting.forest es conn s j C pos
local notation "b" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "src" => NativeOrdinarySpanningHeader.source es q conn s j C pos
local notation "W" => NativeOrdinaryHeaderSource.width U q
local notation "fee" => NativeOrdinaryCappedTree.width (q:ℝ) (fun h => (NativeDiscoveryPacketCatalog.level W h:ℝ))

def reaches (x y) := Class (NativeIntegerRouting.state src) (·<b) x y

theorem trans {x y z} (xy : reaches es q conn s j C pos x y) (yz : reaches es q conn s j C pos y z) :
    reaches es q conn s j C pos x z := by
  unfold reaches at *
  rw [NativeIntegerRouting.state,NativeIntegerMerge.exact _ _ NativeIntegerRouting.ascending _ (fun a p => a.trans_lt p)] at *
  exact xy.append yz

theorem threshold (qp : 0<q) {x y} (apart : x≠y) {h : Nat} (seen : NativeIntegerRouting.locate src x y=some h)
    (t : ℝ≥0) (lower : t≤q) : reaches es t conn s j C pos x y ↔ fee h<(t:ℝ) := by
  have source := NativeIntegerRouting.found src (·≤h) (fun a p => a.trans p) x y apart h seen
  have open_ := NativeIntegerRouting.found src (·<h) (fun a p => a.trans_lt p) x y apart h seen
  obtain ⟨e,stored,rank⟩ := NativeClippedRowPayments.witnessed src (source.mpr le_rfl) (fun no => Nat.lt_irrefl h (open_.mp no))
  obtain ⟨_,positive,cap,_⟩ := NativeOrdinarySpanningHeader.physical es q conn s j C pos qp e stored
  have read : fee h=(W e.height:ℝ) := by
    rw [←rank]
    have hi : 0<(W e.height:ℝ) := by exact_mod_cast positive
    have le : (W e.height:ℝ)≤q := by exact_mod_cast cap
    simp only [NativeOrdinaryCappedTree.width,NativeDiscoveryPacketCatalog.level,dite_eq_left e.height.isLt,ite_eq_left hi,min_eq_right le]
  rw [read]
  by_cases finite : h<b
  · have reached := (NativeIntegerRouting.found src (·<h+1) (fun a p => a.trans_lt p) x y apart h seen).mpr (Nat.lt_succ_self _)
    obtain ⟨u,held,cut⟩ := (NativeClippedPartitions.classes es q conn s j C pos (h+1) finite x y).mp reached
    obtain ⟨a,d⟩ := NativeScaleDivergence.exists_divergence u (Tree.cut_inside _ _ cut).1 (Tree.cut_inside _ _ cut).2 apart
    have old := (NativeClippedPartitions.atDivergence es q conn s j C pos (h+1) finite held d).mp reached
    have nobody : ¬a.height.val<h := by
      intro small
      exact Nat.lt_irrefl h (open_.mp ((NativeClippedPartitions.atDivergence es q conn s j C pos h finite.le held d).mpr ⟨small,old.2⟩))
    have same : e.height=a.height.castSucc := Fin.ext (rank.trans (Nat.le_antisymm (Nat.le_of_not_gt nobody) (Nat.le_of_lt_succ old.1)))
    rw [same,NativeOrdinaryHeaderSource.width,Fin.lastCases_castSucc]
    change Class _ _ x y↔_
    rw [NativeClippedPartitions.atDivergence es t conn s j C pos b le_rfl held d]
    simp only [a.height.isLt,true_and,NNReal.coe_lt_coe]
  · have last : e.height=Fin.last b := Fin.ext (show e.height.val=b by have := e.height.isLt;omega)
    rw [last,NativeOrdinaryHeaderSource.width,Fin.lastCases_last]
    have no : ¬(q:ℝ)<t := by exact_mod_cast not_lt_of_ge lower
    refine ⟨fun yes => ?_,fun bad => (no bad).elim⟩
    obtain ⟨u,held,cut⟩ := (NativeClippedPartitions.classes es t conn s j C pos b le_rfl x y).mp yes
    obtain ⟨a,d⟩ := NativeScaleDivergence.exists_divergence u (Tree.cut_inside _ _ cut).1 (Tree.cut_inside _ _ cut).2 apart
    have old := (NativeClippedPartitions.atDivergence es t conn s j C pos b le_rfl held d).mp yes
    have impossible := (NativeClippedPartitions.atDivergence es q conn s j C pos b le_rfl held d).mpr ⟨old.1,old.2.trans_le lower⟩
    exact (finite ((NativeIntegerRouting.found src (·<b) (fun a p => a.trans_lt p) x y apart h seen).mp impossible)).elim

private theorem pair {k : Nat} {t : Tree k Unit Nat} {e : Link k Unit Nat} (used : e∈t.links) :
    ∃x y,Diverges x y t e := by
  induction t with
  | leaf => contradiction
  | join l root r il ir =>
    rcases List.mem_cons.mp used with rfl|inside
    · exact ⟨_,_,.across (NativeCertificateOrder.start l).property (NativeCertificateOrder.start r).property⟩
    · rcases List.mem_append.mp inside with L|R
      · obtain ⟨x,y,d⟩ := il L;exact ⟨x,y,.left d⟩
      · obtain ⟨x,y,d⟩ := ir R;exact ⟨x,y,.right d⟩

private theorem separate {k : Nat} {t : Tree k Unit Nat} {x y : Fin k} {e} (d : Diverges x y t e)
    (clean : t.leaves.Nodup) : x≠y := by
  induction d with
  | left _ ih => exact ih (List.nodup_append.mp clean).1
  | right _ ih => exact ih (List.nodup_append.mp clean).2.1
  | across L R => exact (List.nodup_append.mp clean).2.2 _ L _ R
  | back R L => exact Ne.symm ((List.nodup_append.mp clean).2.2 _ L _ R)

private theorem below {k : Nat} (cap : ℝ) (scale : Nat→ℝ) (top : ℝ) (t : Tree k Unit Nat)
    (all : ∀e∈t.links,NativeOrdinaryCappedTree.width cap scale e.height≤top) :
    OrderedCuts.Below top ((NativeOrdinaryCappedTree.clipped cap scale t).erase mark) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    exact ⟨all _ List.mem_cons_self,il (fun f h => all f (List.mem_cons_of_mem _ (List.mem_append_left _ h))),
      ir (fun f h => all f (List.mem_cons_of_mem _ (List.mem_append_right _ h)))⟩

private theorem ordered {k : Nat} (cap : ℝ≥0) (positive : 0<cap) (scale : Nat→ℝ)
    (R : ℝ≥0→Fin k→Fin k→Prop) (chain : ∀t {x y z},R t x y→R t y z→R t x z)
    (t : Tree k Unit Nat)
    (price : ∀{x y e},Diverges x y t e →∀p : ℝ≥0,p≤cap → (R p x y ↔ NativeOrdinaryCappedTree.width (cap:ℝ) scale e.height<(p:ℝ))) :
    OrderedCuts.Hierarchy ((NativeOrdinaryCappedTree.clipped (cap:ℝ) scale t).erase mark) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    let g (e : Link k Unit Nat) := NativeOrdinaryCappedTree.width (cap:ℝ) scale e.height
    have comparison {z x y a} (inside : Diverges x y (l.join e r) a)
        (xz : Diverges x z (l.join e r) e) (zy : Diverges z y (l.join e r) e) : g a≤g e := by
      by_contra! wrong
      have lim := NativeOrdinaryCappedTree.limits (cap:ℝ) scale (show 0<(cap:ℝ) from positive) a.height
      let p : ℝ≥0 := ⟨g a,lim.1.le⟩
      have bound : p≤cap := lim.2
      have came := chain p ((price xz p bound).mpr wrong) ((price zy p bound).mpr wrong)
      exact (lt_irrefl (g a)) ((price inside p bound).mp came)
    refine ⟨below _ _ _ _ ?_,below _ _ _ _ ?_,il (fun d => price (.left d)),ir (fun d => price (.right d))⟩
    · intro a mem
      obtain ⟨x,y,d⟩ := pair mem
      obtain ⟨hx,hy⟩ := NativeSubatomMeetingCuts.ends d
      exact comparison (.left d) (.across hx (NativeCertificateOrder.start r).property) (.back (NativeCertificateOrder.start r).property hy)
    · intro a mem
      obtain ⟨x,y,d⟩ := pair mem
      obtain ⟨hx,hy⟩ := NativeSubatomMeetingCuts.ends d
      exact comparison (.right d) (.back hx (NativeCertificateOrder.start l).property) (.across (NativeCertificateOrder.start l).property hy)

variable (qp : 0<q) (span : NativeOrdinarySpanningHeader.Spans es q)
local notation "place" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "price" => NativeSubatomClockDispatch.weight es conn s j
local notation "lev" => (fun h => (NativeDiscoveryPacketCatalog.level W h:ℝ))
local notation "H" => NativeClippedDiscovery.height es q conn s j C pos
local notation "cost" => fun e => NativeOrdinaryHeaderSource.grade (NativeSubatomScaleSource.fee es conn s j) (NativeSubatomExteriorBridges.fee es conn s j) e.id
local notation "data" => NativeClippedDiscovery.cache src place H plan price cost
local notation "full" => NativeClippedDiscovery.preorder es q conn s j C pos qp
local notation "trees" => NativeClippedDiscovery.ordered es q conn s j C pos qp
local notation "tree" => NativeClippedDiscovery.tree es q conn s j C pos qp
local notation "origin" => NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native s .inward)

include span qp in
theorem hierarchy : OrderedCuts.Hierarchy ((tree).erase mark) := by
  obtain ⟨t,one⟩ := NativeClippedRowPayments.single src place H plan price cost data full origin
    (NativeClippedRowPayments.joinable es q conn s j C pos qp span)
  change trees=[t] at one
  have mem : t∈trees := by rw [one];exact List.mem_singleton_self _
  have perm := NativeClippedDiscovery.all es q conn s j C pos qp
  have cover : t.leaves.Perm (List.finRange _) := by simpa only [one,List.flatMap_cons,List.flatMap_nil,List.append_nil] using perm
  have clean := cover.nodup_iff.mpr (List.nodup_finRange _)
  have native := NativeClippedRowPayments.order src place H plan price cost data full t mem
  have clock : tree=NativeOrdinaryCappedTree.clipped (q:ℝ) lev t := by
    change NativeOrdinaryCappedTree.packed _ _ _ trees=_
    rw [one]
    rfl
  rw [clock]
  apply ordered q qp lev (fun p => reaches es p conn s j C pos) (fun p => trans es p conn s j C pos) t
  intro x y a d p bound
  have apart := separate d clean
  have cal (h : Nat) : (NativeIntegerRouting.locate src x y).any (·<h) ↔ a.height<h := by
    rw [←NativeSubatomMeetingCuts.divergence d native clean (·<h) (fun i bound_ => i.trans_lt bound_)]
    have run := NativeClippedRowPayments.cuts src place H plan price cost data full (·<h) (fun i bound_ => i.trans_lt bound_) x y
    change (∃z∈trees,z.Cut (·<h) x y)↔_ at run
    simp only [one,List.mem_singleton,exists_eq_left] at run
    rw [run,NativeIntegerRouting.spec src _ (fun i bound_ => i.trans_lt bound_) x y apart]
    cases got : NativeIntegerRouting.locate src x y <;> simp
  have read : NativeIntegerRouting.locate src x y=some a.height := by
    have up := (cal (a.height+1)).mpr (Nat.lt_succ_self a.height)
    have lowerBound : ¬(NativeIntegerRouting.locate src x y).any (·<a.height) := fun yes => Nat.lt_irrefl _ ((cal _).mp yes)
    cases found : NativeIntegerRouting.locate src x y with
    | none => simp [found] at up
    | some h =>
      simp only [found,Option.any_some,decide_eq_true_eq] at up lowerBound
      exact congrArg some (Nat.le_antisymm (Nat.le_of_lt_succ up) (Nat.le_of_not_gt lowerBound))
  exact threshold es q conn s j C pos qp apart read p bound

end UndirectedSSSP.NativeOrdinaryGraftNormalize
