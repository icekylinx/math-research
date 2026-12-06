import NativeCappedRangeState

/-! Decode the physical saved roster one child at a time. A coherent
child has at most one record, so the regions of distinct input records
are disjoint. These properties apply to every output of a range scan. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedSavedRoster

open NativeColdOrder (Acc)
open NativeCappedFinalRoster (Piece area total Isolated)
open NativeCappedSpatial (projected Coherent MemoOK EqualAt Local)
open NativeCappedResidency (Cold)
open NativeCappedEffects (Band)

def Valid (owns : Fin (m+1) → A → Prop) (ok : MemoOK A M m) (xs : List (Piece M m)) (s : Acc A T g h m M) :=
  ∀i,Coherent owns ok i (NativeCappedSpatial.read xs i) s

def Pre (owns : Fin (m+1) → A → Prop) (ok : MemoOK A M m) (p : Piece M m) (s : Acc A T g h m M) :=
  match p with
  | .cold i j _ => ∀x,Band i j x → Cold owns x s
  | .hot i memo => s.opened.get i=true ∧ ok i memo s.state.store.machine.finished

theorem localPre (owns : Fin (m+1) → A → Prop) (ok : MemoOK A M m) (local_ : Local owns ok) {a b : Acc A T g h m M}
    (p : Piece M m) (old : Pre owns ok p a) (same : ∀i,area p i → EqualAt owns i a b) : Pre owns ok p b := by
  cases p with
  | cold i j ord => exact fun x h => NativeCappedResidency.cold_trans owns x (old x h) (same x h)
  | hot i mem =>
    have eq := same i rfl
    exact ⟨eq.1.trans old.1,local_ i mem _ _ eq.2 old.2⟩

theorem length {owns : Fin (m+1) → A → Prop} {ok : MemoOK A M m} {s : Acc A T g h m M} {i} (xs : List (Option M))
    (valid : Coherent owns ok i xs s) : xs.length≤1 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a xs => cases xs with
    | nil => simp
    | cons b bs => cases a <;> contradiction

private theorem located (p : Piece M m) (i : Fin (m+1)) (h : area p i) : ∃v,projected i p=[v] := by
  cases p with
  | cold l r ord => exact ⟨none,ite_eq_left h⟩
  | hot j mem => exact ⟨some mem,ite_eq_left h⟩

theorem read_mem (xs : List (Piece M m)) {p : Piece M m} (mem : p∈xs) (i : Fin (m+1)) {v : Option M}
    (at_ : projected i p=[v]) : v∈NativeCappedSpatial.read xs i :=
  List.mem_flatMap.mpr ⟨p,mem,at_ ▸ List.mem_singleton_self v⟩

theorem exclusive (xs : List (Piece M m)) (short : ∀i,(NativeCappedSpatial.read xs i).length≤1) : Isolated xs := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    have at_ (i) : (projected i p).length+(NativeCappedSpatial.read xs i).length≤1 := by
      simpa only [NativeCappedSpatial.read,List.flatMap_cons,List.length_append] using short i
    refine List.pairwise_cons.mpr ⟨?_,ih (fun i => (Nat.le_add_left ..).trans (at_ i))⟩
    intro q mem i part other
    obtain ⟨v,pLeaf⟩ := located p i part
    obtain ⟨u,qLeaf⟩ := located q i other
    have occurs := List.length_pos_of_mem (read_mem xs mem i qLeaf)
    have lim := at_ i
    rw [pLeaf] at lim
    simp only [List.length_singleton] at lim
    omega

theorem sole {xs : List (Option M)} {v : Option M} (len : xs.length≤1) (hit : v∈xs) : xs=[v] := by
  cases xs with
  | nil => contradiction
  | cons x xs => cases xs with
    | nil => exact congrArg (fun a => [a]) (List.mem_singleton.mp hit).symm
    | cons => simp at len

theorem one {owns : Fin (m+1) → A → Prop} {ok : MemoOK A M m} {a : Acc A T g h m M} {xs : List (Piece M m)}
    (valid : Valid owns ok xs a) (p : Piece M m) (mem : p∈xs) : Pre owns ok p a := by
  cases p with
  | cold l r order =>
    intro i h
    have inside : projected i (.cold l r order : Piece M m)=[none] := ite_eq_left h
    have eq := sole (length _ (valid i)) (read_mem xs mem i inside)
    have good := valid i
    rw [eq] at good
    exact good
  | hot i memo =>
    have inside : projected i (.hot i memo)=[some memo] := ite_eq_left rfl
    have eq := sole (length _ (valid i)) (read_mem xs mem i inside)
    have good := valid i
    rw [eq] at good
    exact good

theorem absent (xs : List (Piece M m)) (i : Fin (m+1)) (missing : ¬total xs i) : NativeCappedSpatial.read xs i=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hit
  obtain ⟨p,mem,atP⟩ := List.mem_flatMap.mp hit
  have clear := NativeCappedSpatial.empty p i (fun cover => missing ⟨p,mem,cover⟩)
  rw [clear] at atP;contradiction

end UndirectedSSSP.NativeCappedSavedRoster
