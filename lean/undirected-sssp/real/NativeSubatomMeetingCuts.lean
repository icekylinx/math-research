import NativeScaleDivergence
import NativeSubatomSparseInput

/-! The meeting query of the sparse integer compiler is also the
first separating bridge of the supplied, unsorted-across-roots source
forest. Integer union replay may rotate ties but preserves all strict
cuts and their two endpoint classes. -/
namespace UndirectedSSSP.NativeSubatomMeetingCuts
open NativeScaleDivergence (Diverges)
open NativeMergeHierarchy (Tree Link Class)
open NativeIntegerRouting (state)
open Bottleneck (Path)
variable {n b : Nat} {I W : Type*}

def lift (val : W→Nat) : Tree n I W→Tree n I Nat
  | .leaf x => .leaf x
  | .join l e r => .join (lift val l) ⟨e.tail,e.head,e.id,val e.height⟩ (lift val r)

theorem leaves (val : W→Nat) (t : Tree n I W) : (lift val t).leaves=t.leaves := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp only [lift,Tree.leaves,il,ir]

theorem links (val : W→Nat) (t : Tree n I W) : (lift val t).links=t.links.map (fun e => ⟨e.tail,e.head,e.id,val e.height⟩) := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp only [lift,Tree.links,il,ir,List.map_cons,List.map_append]

theorem joined (val : W→Nat) (t : Tree n I W) (good : t.Joined) : (lift val t).Joined := by
  induction t with
  | leaf => trivial
  | join l e r il ir => exact ⟨(leaves val l).symm ▸ good.1,(leaves val r).symm ▸ good.2.1,il good.2.2.1,ir good.2.2.2⟩

theorem ordered [LinearOrder W] (val : W→Nat) (mono : Monotone val) (t : Tree n I W) (good : t.Ordered) : (lift val t).Ordered := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    refine ⟨il good.1,ir good.2.1,?_⟩
    intro f occurs
    rw [links,links,←List.map_append] at occurs
    obtain ⟨z,inside,rfl⟩ := List.mem_map.mp occurs
    exact mono (good.2.2 z inside)

theorem cut (val : W→Nat) (t : Tree n I W) (allow : Nat→Prop) (x y : Fin n) : (lift val t).Cut allow x y↔t.Cut (fun w => allow (val w)) x y := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp only [lift,Tree.Cut,il,ir,leaves]

theorem ends {t : Tree n I W} {x y : Fin n} {e} (d : Diverges x y t e) : x∈t.leaves ∧ y∈t.leaves := by
  induction d with
  | left _ ih => exact ⟨List.mem_append_left _ ih.1,List.mem_append_left _ ih.2⟩
  | right _ ih => exact ⟨List.mem_append_right _ ih.1,List.mem_append_right _ ih.2⟩
  | across a b => exact ⟨List.mem_append_left _ a,List.mem_append_right _ b⟩
  | back a b => exact ⟨List.mem_append_right _ a,List.mem_append_left _ b⟩

theorem divergence [LinearOrder W] {t : Tree n I W} {x y : Fin n} {e} (d : Diverges x y t e)
    (order : t.Ordered) (unique : t.leaves.Nodup) (allow : W→Prop) (down : ∀{a b},a≤b → allow b → allow a) :
    t.Cut allow x y↔allow e.height := by
  refine ⟨?_,d.cut allow⟩
  induction d with
  | left was ih =>
    obtain ⟨l,_,apart⟩ := List.nodup_append.mp unique
    rintro (cut|other|⟨top,_,_⟩)
    · exact ih order.1 l cut
    · exact (apart _ (ends was).1 _ (Tree.cut_inside _ _ other).1 rfl).elim
    · exact down (order.2.2 _ (List.mem_append_left _ was.member)) top
  | right was ih =>
    obtain ⟨_,r,apart⟩ := List.nodup_append.mp unique
    rintro (other|cut|⟨top,_,_⟩)
    · exact (apart _ (Tree.cut_inside _ _ other).1 _ (ends was).1 rfl).elim
    · exact ih order.2.1 r cut
    · exact down (order.2.2 _ (List.mem_append_right _ was.member)) top
  | across a b =>
    obtain ⟨_,_,apart⟩ := List.nodup_append.mp unique
    rintro (left|right|⟨top,_,_⟩)
    · exact (apart _ (Tree.cut_inside _ _ left).2 _ b rfl).elim
    · exact (apart _ a _ (Tree.cut_inside _ _ right).1 rfl).elim
    · exact top
  | back a b =>
    obtain ⟨_,_,apart⟩ := List.nodup_append.mp unique
    rintro (left|right|⟨top,_,_⟩)
    · exact (apart _ (Tree.cut_inside _ _ left).1 _ a rfl).elim
    · exact (apart _ b _ (Tree.cut_inside _ _ right).2 rfl).elim
    · exact top

variable (ts : List (Tree n I (Fin b))) (good : ∀t∈ts,t.Joined) (asc : ∀t∈ts,t.Ordered)
    (distinct : (ts.flatMap Tree.leaves).Perm (List.finRange n))
local notation "es" => ts.flatMap Tree.links
local notation "ts'" => ts.map (lift Fin.val)

include good asc distinct in
theorem replay (h : Nat) (x y : Fin n) : Class (state es) (·<h) x y ↔ ∃t∈ts,t.Cut (fun v => v.val<h) x y := by
  have all : ((ts').flatMap Tree.leaves).Perm (List.finRange n) := by simpa only [List.flatMap_map,Function.comp_def,leaves] using distinct
  have belongs (t) (mem : t∈ts') : t.Joined ∧ t.Ordered := by
    obtain ⟨u,inside,rfl⟩ := List.mem_map.mp mem
    exact ⟨joined _ _ (good u inside),ordered (Fin.val : Fin b→Nat) (fun _ _ le => le) u (asc u inside)⟩
  have allRows : (ts').flatMap Tree.links=(es).map (fun e => (⟨e.tail,e.head,e.id,e.height.val⟩:Link n I Nat)) := by
    simp only [List.flatMap_map,List.map_flatMap,links]
  rw [state,NativeIntegerMerge.exact _ _ NativeIntegerRouting.ascending _ (fun lo low => lo.trans_lt low)]
  have eq_ : ∀a z,NativeIntegerMerge.Step (NativeBucketQueries.levels b) es (·<h) a z ↔ NativeMergeHierarchy.Arc ((ts').flatMap Tree.links) (·<h) a z := by
    intro a z
    rw [allRows]
    constructor
    · rintro ⟨e,mem,low,ends⟩
      exact ⟨_,List.mem_map.mpr ⟨e,mem,rfl⟩,by simpa only [NativeBucketQueries.levels_read] using low,ends.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)⟩
    · rintro ⟨e,mem,low,ends⟩
      obtain ⟨f,keep,rfl⟩ := List.mem_map.mp mem
      exact ⟨f,keep,by simpa only [NativeBucketQueries.levels_read] using low,ends.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)⟩
  have paths : Path (NativeIntegerMerge.Step (NativeBucketQueries.levels b) es (·<h)) x y ↔ Path (NativeMergeHierarchy.Arc ((ts').flatMap Tree.links) (·<h)) x y :=
    ⟨Path.mono (fun m => (eq_ _ _).mp m),Path.mono (fun m => (eq_ _ _).mpr m)⟩
  rw [paths,NativeForestLinkCuts.exact _ (fun t m => (belongs t m).1) (fun t m => (belongs t m).2) all]
  constructor
  · rintro ⟨t,mem,c⟩
    obtain ⟨u,inside,rfl⟩ := List.mem_map.mp mem
    exact ⟨u,inside,(cut _ u _ _ _).mp c⟩
  · rintro ⟨t,mem,c⟩
    exact ⟨lift Fin.val t,List.mem_map.mpr ⟨t,mem,rfl⟩,(cut _ t _ _ _).mpr c⟩

end UndirectedSSSP.NativeSubatomMeetingCuts
