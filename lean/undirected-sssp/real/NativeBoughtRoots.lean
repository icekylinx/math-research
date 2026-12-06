import NativeRadialCompiler
import ScaleStarts

/-! Positive old hard-site prices reach actual paid starts. A large
near component contributes one named member; a small component reaches
a purchased closure price either directly or along its recorded guard.
All connecting rows are genuine near incidences or bounded-ratio guard
links from the hardening pass. -/
noncomputable section
namespace UndirectedSSSP.NativeBoughtRoots
open scoped NNReal
open Bottleneck (Path)
open NativeHardening (Edges nearPairs nearLabels)
open HardMarks (Guard)
variable {n m : Nat}
variable (es : Edges n m) (u : Fin n → ℝ≥0) (k d : Nat) (G A mult : ℝ≥0) (old : Vector Bool n)
set_option quotPrecheck false
local notation "native" => NativeHardening.prepareReal es u k d G A
local notation "labels" => nearLabels es u G A
local notation "bought" => (native).answer.purchases
local notation "marks" => HardMarks.prepareReal es u k d G A mult old
local notation "nearby" => nearPairs es u G A
local notation "paidGuard" => (marks).guards

def linksFor (r : Guard n) := ([r.low,r.high].filter (HardMarks.compatible (fun a => mult*a) u r.pivot)).map (fun x => (x,r.pivot))

def links := nearby ++ (paidGuard).flatMap (linksFor u mult)

def representatives (names : Vector (Fin n) n) (k : Nat) :=
  let roster := BusinessIndex.bucketed (fun x => some (names.get x)) (List.finRange n)
  let size := NativeHardening.sizeTable names
  ((List.finRange n).filter (fun i => decide (k≤size.get i))).map (fun i => (roster.get i).headD i)

def starts := ((representatives labels k) ++ bought).filter (fun x => decide (0<u x))
local notation "graph" => links es u k d G A mult old
local notation "roots" => starts es u k d G A

theorem price_ratio {x y : Fin n} (e : ThresholdComponents.arc (graph) x y) :
    u x≤max A mult*u y ∧ u y≤max A mult*u x := by
  have bounded {a b : Fin n} (listed : (a,b)∈graph) : u a≤max A mult*u b ∧ u b≤max A mult*u a := by
    rcases List.mem_append.mp listed with close|guard
    · change (a,b)∈NativeHardening.pairs es (NativeHardening.near 0 (fun r => 4*G*r) (fun r => A*r)) u at close
      obtain ⟨_,_,_,accepted⟩ := (NativeHardening.pairs_mem _ _ _ _ _).mp close
      simp only [NativeHardening.near,Bool.and_eq_true,decide_eq_true_eq] at accepted
      have ratios := accepted.2
      exact ⟨ratios.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le),
        ratios.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)⟩
    · obtain ⟨row,_,inside⟩ := List.mem_flatMap.mp guard
      obtain ⟨v,h,eq⟩ := List.mem_map.mp inside
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have limits := (List.mem_filter.mp h).2
      simp only [HardMarks.compatible,Bool.and_eq_true,decide_eq_true_eq] at limits
      exact ⟨limits.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le),
        limits.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)⟩
  exact e.elim bounded (fun h => (bounded h).symm)

private theorem nearby_path {x y : Fin n} (eq : (labels).get x=(labels).get y) :
    Path (ThresholdComponents.arc (graph)) x y := by
  have h := (ExecutableFrontend.componentLabels_iff (nearby) x y).mp eq
  exact h.mono (fun e => e.elim (fun a => .inl (List.mem_append_left _ a)) (fun a => .inr (List.mem_append_left _ a)))

private theorem positive_path {x y : Fin n} (path : Path (ThresholdComponents.arc (graph)) x y) (pos : 0<u x) : 0<u y := by
  induction path with
  | nil => exact pos
  | @cons a b y edge _ ih =>
    apply ih
    by_contra! z
    have pay := (price_ratio es u k d G A mult old edge).1
    rw [le_antisymm z zero_le,mul_zero] at pay
    exact pos.not_ge pay

private theorem large_root (x : Fin n) (large : k≤(NativeHardening.sizeTable (labels)).get ((labels).get x)) :
    ∃ v∈representatives (labels) k,(labels).get v=(labels).get x := by
  let cs := labels
  let roster := BusinessIndex.bucketed (fun v => some (cs.get v)) (List.finRange n)
  let c := cs.get x
  have atC (v : Fin n) : v∈roster.get c ↔ cs.get v=c := by
    simp only [roster,BusinessIndex.bucketed_at,List.mem_filter,FiniteMetric.member_range,Option.some.injEq,decide_eq_true_eq,true_and]
  obtain ⟨v,vs,list⟩ := List.exists_cons_of_ne_nil (show roster.get c≠[] from fun empty => by have h := (atC x).mpr rfl; rw [empty] at h; contradiction)
  have connect := (atC v).mp (list ▸ List.mem_cons_self)
  refine ⟨v,List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨FiniteMetric.member_range _,decide_eq_true large⟩,?_⟩,connect⟩
  change (roster.get c).headD c=v
  rw [list]; rfl

theorem guard_bought (hd : 0<d) (r : Guard n) (registered : r∈paidGuard) : r.pivot∈bought := by
  let I := NativeGrouping.hardeningInput es u k d hd G A (0:ℝ) 0
  have actual := (HardMarks.guard_ranked es u k d hd G A 0 0 (HardMarks.native_model es u k d hd G A 0 0) r).mp registered
  obtain ⟨hl,hh,edge,lt,apart,found⟩ := (I.guard_iff _).mp actual
  have liveBound : ∀ v∈I.live,v<n := by
    intro v mem
    exact List.mem_range.mp (I.enumerates.mem_iff.mp (List.mem_filter.mp mem).1)
  obtain ⟨v,paid,atV,_,_⟩ := I.cover.crossing liveBound hl hh lt edge
    (fun same => apart ((I.cover.mem_members hh).mpr same.symm))
  obtain rfl := Option.some.inj (atV.symm.trans found)
  have ids := (NativeHardening.grouping_certificate es u k d hd G A 0 0).1
  change (bought).map (NativeGrouping.number u)=I.cover.pivots at ids
  rw [←ids] at paid
  obtain ⟨v,inside,eq⟩ := List.mem_map.mp paid
  exact NativeGrouping.number_injective u eq ▸ inside

/-- Every positive site made hard by the native marking pass has an
actual path of short-ratio edges to one of the counted paid roots. -/
theorem covered (hd : 0<d) (zero : ∀v,old.get v=true → u v=0) (x : Fin n) (hard : (marks).hard.get x=true) (pos : 0<u x) :
    ∃ a∈roots,Path (ThresholdComponents.arc (graph)) x a := by
  let guards := paidGuard
  let cs := labels
  let paid := bought
  let chosen := HardMarks.seeds (fun v => mult*v) u cs k old paid guards
  change (HardMarks.close cs chosen).get x=true at hard
  obtain ⟨z,same,seed⟩ := (HardMarks.close_get _ _ _).mp hard
  have before := nearby_path es u k d G A mult old same
  have positiveZ := positive_path es u k d G A mult old before pos
  have started (a) (h : a∈representatives cs k++paid) (walk : Path (ThresholdComponents.arc (graph)) z a) :
      ∃ a∈roots,Path (ThresholdComponents.arc (graph)) x a := by
    exact ⟨a,List.mem_filter.mpr ⟨h,decide_eq_true (positive_path es u k d G A mult old walk positiveZ)⟩,before.append walk⟩
  rcases (HardMarks.seeds_get _ _ _ _ _ _ _ _).mp seed with was|large|purchase|⟨r,atR,side,ratios⟩
  · exact False.elim (positiveZ.ne' (zero z was))
  · obtain ⟨v,atV,eq⟩ := large_root es u k G A z large
    exact started v (List.mem_append_left _ atV) (nearby_path es u k d G A mult old eq.symm)
  · exact started z (List.mem_append_right _ purchase) (.nil _)
  · have member : z∈[r.low,r.high] := by simpa using side
    have authorized : HardMarks.compatible (fun a => mult*a) u r.pivot z=true :=
      by simpa only [HardMarks.compatible,Bool.and_eq_true,decide_eq_true_eq] using ratios
    have link : (z,r.pivot)∈graph := List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨r,atR,List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨member,authorized⟩,rfl⟩⟩)
    exact started r.pivot (List.mem_append_right _ (guard_bought es u k d G A mult old hd r atR)) (.cons (.inl link) (.nil _))

theorem root_count (hd : 0<d) (paired : k=2*d) : (roots).length≤1+2*(n/(2*d)) := by
  rw [paired]
  let paid := (NativeHardening.prepareReal es u (2*d) d G A).answer.purchases
  have bound := ScaleStarts.native_starts_le es u d hd G A 0 0
  have length : (representatives (labels) (2*d)).length=ScaleStarts.largeCount (labels) (2*d) := List.length_map _
  change 1+ScaleStarts.largeCount (labels) (2*d)+paid.length≤_ at bound
  have low := List.length_filter_le (fun x => decide (0<u x)) (representatives (labels) (2*d)++paid)
  rw [List.length_append,length] at low
  exact low.trans (by omega)

theorem link_count : (graph).length≤5*m := by
  have nearCap : (nearby).length≤m := NativeHardening.pairs_size _ _ _
  have cap (xs : List (Guard n)) : (xs.flatMap (linksFor u mult)).length≤2*xs.length := by
    induction xs with
    | nil => simp
    | cons r rest ih =>
      have lim := List.length_filter_le (HardMarks.compatible (fun x => mult*x) u r.pivot) [r.low,r.high]
      simp only [linksFor,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,List.length_nil] at *
      omega
  have guardCap : (paidGuard).length≤2*m := (List.length_filterMap_le _ _).trans_eq (by
    simp [OriginalRows.darts,List.length_flatMap,Nat.mul_comm])
  have all := cap (paidGuard)
  rw [links,List.length_append]
  omega

end UndirectedSSSP.NativeBoughtRoots
