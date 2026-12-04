import NativeSubatomScaleSource
import NativeSubatomSparseDivergence

/-! Scatter the selected width of every positive bridge into its
immutable input ordinal. A directed pair of physical tree endpoints
determines at most one bridge in a joined forest with unique leaves,
even in a flat equal-height region. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockPalette
open scoped NNReal
open NativeScaleDivergence (Diverges Aligned)
open NativeScaleRoots (Metric)
open NativeMergeHierarchy (Tree Link)
open NativeSubatomPhysicalForest (Slot)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {n m : Nat} {I W : Type*}

theorem crossing (t : Tree n I W) (good : t.Joined) (e : Link n I W) (mem : e∈t.links) : Diverges e.tail e.head t e := by
  induction t with
  | leaf => contradiction
  | join l f r il ir =>
    rcases List.mem_cons.mp mem with rfl|sub
    · exact .across good.1 good.2.1
    · exact (List.mem_append.mp sub).elim (fun h => .left (il good.2.2.1 h)) (fun h => .right (ir good.2.2.2 h))

theorem unique {t : Tree n I W} {e f} {x y : Fin n} (a : Diverges x y t e) (b : Diverges x y t f) (good : t.leaves.Nodup) : e=f := by
  induction a generalizing f with
  | left d ih =>
    obtain ⟨ul,_,apart⟩ := List.nodup_append.mp good
    have both := NativeSubatomMeetingCuts.ends d
    cases b with
    | left q => exact ih q ul
    | right q => exact (apart _ both.1 _ (NativeSubatomMeetingCuts.ends q).1 rfl).elim
    | across _ other => exact (apart _ both.2 _ other rfl).elim
    | back other _ => exact (apart _ both.1 _ other rfl).elim
  | right d ih =>
    obtain ⟨_,ur,apart⟩ := List.nodup_append.mp good
    have both := NativeSubatomMeetingCuts.ends d
    cases b with
    | left q => exact (apart _ (NativeSubatomMeetingCuts.ends q).1 _ both.1 rfl).elim
    | right q => exact ih q ur
    | across left _ => exact (apart _ left _ both.1 rfl).elim
    | back _ left => exact (apart _ left _ both.2 rfl).elim
  | across l r =>
    have apart := (List.nodup_append.mp good).2.2
    cases b with
    | left q => exact (apart _ (NativeSubatomMeetingCuts.ends q).2 _ r rfl).elim
    | right q => exact (apart _ l _ (NativeSubatomMeetingCuts.ends q).1 rfl).elim
    | across => rfl
    | back other _ => exact (apart _ l _ other rfl).elim
  | back r l =>
    have apart := (List.nodup_append.mp good).2.2
    cases b with
    | left q => exact (apart _ (NativeSubatomMeetingCuts.ends q).1 _ r rfl).elim
    | right q => exact (apart _ l _ (NativeSubatomMeetingCuts.ends q).2 rfl).elim
    | across other _ => exact (apart _ other _ r rfl).elim
    | back => rfl

theorem joined {t : Tree n I Metric} {u : Tree n I ℝ} (rel : Aligned t u) (j : t.Joined) : u.Joined := by
  induction rel with
  | leaf => trivial
  | join _ _ _ _ l r il ir => exact ⟨l.leaves.symm ▸ j.1,r.leaves.symm ▸ j.2.1,il j.2.2.1,ir j.2.2.2⟩

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat) (C : Nat) (positive : 0<C)
set_option quotPrecheck false
local notation "F" => NativeSubatomPositiveCertificate.forest es conn s j
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "k" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "src" => NativeSubatomPhysicalForest.source es conn s j
local notation "K" => NativeSubatomZeroNames.cell es conn s j
local notation "lv" => NativeSubatomScaleSource.level es conn s j C positive
local notation "S" => Slot es conn s j

def forest := (F).map lv
local notation "ts" => forest es conn s j C positive

theorem partition : ((ts).flatMap Tree.leaves).Perm (List.finRange k) := by
  have actual : (ts).flatMap Tree.leaves=(F).flatMap Tree.leaves := by
    rw [forest,List.flatMap_map]
    exact List.flatMap_congr (fun t mem => (NativeSubatomScaleSource.aligned es conn s j C positive t mem).leaves)
  rw [actual]
  exact NativeSubatomPositiveCertificate.partition es conn s j

theorem addresses (t : Tree k S ℝ) (mem : t∈ts) (e : Link _ _ ℝ) (inside : e∈t.links) :
    e.tail=K ((src).get e.id).1.tail ∧ e.head=K ((src).get e.id).1.head ∧ 0<e.height := by
  obtain ⟨u,source,rfl⟩ := List.mem_map.mp mem
  obtain ⟨a,inA,l,r,id,_,hi⟩ := NativeSubatomScaleSource.original (NativeSubatomScaleSource.aligned es conn s j C positive u source) e inside
  have positive_ : 0<e.height := by linarith [a.height.positive]
  obtain ⟨v,inV,rfl⟩ := List.mem_map.mp source
  rw [NativeSubatomPositiveProjection.actual] at inA
  obtain ⟨z,found,match_⟩ := NativeSubatomPositiveProjection.original _ _ _ _ _ inA
  obtain ⟨left,right,_⟩ := NativeSubatomPhysicalForest.known es conn s j inV found
  rw [l,r,id,match_.1,match_.2.1,match_.2.2.1,left,right]
  exact ⟨rfl,rfl,positive_⟩

def entries := ((ts).flatMap Tree.links).map (fun e => (e.id,e.height.toNNReal))

def palette := NativeMergePointers.scatter (entries es conn s j C positive)

theorem determined {e f : Link k S ℝ} (a : e∈(ts).flatMap Tree.links) (b : f∈(ts).flatMap Tree.links) (eq : e.id=f.id) : e=f := by
  obtain ⟨t,mem,h⟩ := List.mem_flatMap.mp a
  obtain ⟨u,see,fnd⟩ := List.mem_flatMap.mp b
  obtain ⟨l,r,_⟩ := addresses es conn s j C positive t mem e h
  obtain ⟨lf,rf,_⟩ := addresses es conn s j C positive u see f fnd
  rw [eq,←lf] at l
  rw [eq,←rf] at r
  have good (v : Tree k S ℝ) (m : v∈ts) : v.Joined := by
    obtain ⟨p,inP,rfl⟩ := List.mem_map.mp m
    exact joined (NativeSubatomScaleSource.aligned es conn s j C positive p inP) (NativeSubatomPositiveCertificate.joined es conn s j p inP)
  have de := crossing t (good t mem) e h
  have df := crossing u (good u see) f fnd
  have clean := (partition es conn s j C positive).nodup_iff.mpr (List.nodup_finRange _)
  have ou := NativeSubatomSparseDivergence.only ts Tree.leaves clean mem see (NativeSubatomMeetingCuts.ends de).1 (l ▸ (NativeSubatomMeetingCuts.ends df).1)
  subst u
  exact unique de (l ▸ r ▸ df) ((List.nodup_flatMap.mp clean).1 t mem)

theorem read (t : Tree k S ℝ) (mem : t∈ts) (e : Link _ _ ℝ) (used : e∈t.links) :
    (palette es conn s j C positive).get e.id=some e.height.toNNReal := by
  have present : e∈(ts).flatMap Tree.links := List.mem_flatMap.mpr ⟨t,mem,used⟩
  apply NativeMergePointers.scatter_read (entries es conn s j C positive) e.id e.height.toNNReal (List.mem_map.mpr ⟨e,present,rfl⟩)
  rintro z appears
  obtain ⟨f,stored,eq⟩ := List.mem_map.mp appears
  have one := Prod.ext_iff.mp eq
  have same := determined es conn s j C positive stored present one.1
  exact one.2.symm.trans (congrArg (fun r : Link k S ℝ => r.height.toNNReal) same)

end UndirectedSSSP.NativeSubatomClockPalette
