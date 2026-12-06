import NativeMergePointers

/-! A distinct pair's cached LCA key is precisely the bucket where its
two strict classes first meet, including tied merger keys. -/
namespace UndirectedSSSP.NativeMergeLCACuts
open NativeMergeHierarchy (Tree Link)
open NativeMergeLCA (shape name key)
open NativeMergePointers (name_mem)
open NativeVirtualRosters (lca)
open MarkTree (Site)
variable {n : Nat} {I : Type*}

theorem attained (t : Tree n I Nat) (x y : Site (shape t)) (different : name t x≠name t y) :
    ∃e∈t.links,key t (lca x y)=e.height := by
  induction t with
  | leaf => cases x; cases y; exact (different rfl).elim
  | join l e r il ir =>
    cases x with
    | left x =>
      cases y with
      | left y =>
        obtain ⟨f,mem,atF⟩ := il x y different
        exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_left _ mem),atF⟩
      | right y => exact ⟨e,List.mem_cons_self,rfl⟩
    | right x =>
      cases y with
      | left y => exact ⟨e,List.mem_cons_self,rfl⟩
      | right y =>
        obtain ⟨f,mem,atF⟩ := ir x y different
        exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_right _ mem),atF⟩

theorem exact (t : Tree n I Nat) (unique : t.leaves.Nodup) (ordered : t.Ordered)
    (allow : Nat → Prop) (down : ∀{a b},a≤b → allow b → allow a)
    (x y : Site (shape t)) (different : name t x≠name t y) :
    t.Cut allow (name t x) (name t y) ↔ allow (key t (lca x y)) := by
  induction t with
  | leaf => cases x; cases y; exact (different rfl).elim
  | join l e r il ir =>
    obtain ⟨ul,ur,apart⟩ := List.nodup_append.mp unique
    have leftOnly (u : Site (shape l)) : name l u∉r.leaves := by
      intro both
      exact apart _ (name_mem l u) _ both rfl
    have rightOnly (u : Site (shape r)) : name r u∉l.leaves := by
      intro both
      exact apart _ both _ (name_mem r u) rfl
    cases x with
    | left x =>
      cases y with
      | left y =>
        have child := il ul ordered.1 x y different
        change (l.Cut allow (name l x) (name l y) ∨ r.Cut allow (name l x) (name l y) ∨
          (allow e.height ∧ name l x∈l.leaves++r.leaves ∧ name l y∈l.leaves++r.leaves)) ↔
          allow (key l (lca x y))
        constructor
        · rintro (inside|outside|⟨whole,_,_⟩)
          · exact child.mp inside
          · exact (leftOnly x (r.cut_inside allow outside).1).elim
          · obtain ⟨f,mem,atF⟩ := attained l x y different
            rw [atF]
            exact down (ordered.2.2 f (List.mem_append_left _ mem)) whole
        · exact fun h => .inl (child.mpr h)
      | right y =>
        change (l.Cut allow (name l x) (name r y) ∨ r.Cut allow (name l x) (name r y) ∨
          (allow e.height ∧ name l x∈l.leaves++r.leaves ∧ name r y∈l.leaves++r.leaves)) ↔ allow e.height
        constructor
        · rintro (left|right|⟨whole,_,_⟩)
          · exact (rightOnly y (l.cut_inside allow left).2).elim
          · exact (leftOnly x (r.cut_inside allow right).1).elim
          · exact whole
        · intro whole
          exact .inr (.inr ⟨whole,List.mem_append_left _ (name_mem l x),List.mem_append_right _ (name_mem r y)⟩)
    | right x =>
      cases y with
      | left y =>
        change (l.Cut allow (name r x) (name l y) ∨ r.Cut allow (name r x) (name l y) ∨
          (allow e.height ∧ name r x∈l.leaves++r.leaves ∧ name l y∈l.leaves++r.leaves)) ↔ allow e.height
        constructor
        · rintro (left|right|⟨whole,_,_⟩)
          · exact (rightOnly x (l.cut_inside allow left).1).elim
          · exact (leftOnly y (r.cut_inside allow right).2).elim
          · exact whole
        · intro whole
          exact .inr (.inr ⟨whole,List.mem_append_right _ (name_mem r x),List.mem_append_left _ (name_mem l y)⟩)
      | right y =>
        have child := ir ur ordered.2.1 x y different
        change (l.Cut allow (name r x) (name r y) ∨ r.Cut allow (name r x) (name r y) ∨
          (allow e.height ∧ name r x∈l.leaves++r.leaves ∧ name r y∈l.leaves++r.leaves)) ↔
          allow (key r (lca x y))
        constructor
        · rintro (outside|inside|⟨whole,_,_⟩)
          · exact (rightOnly x (l.cut_inside allow outside).1).elim
          · exact child.mp inside
          · obtain ⟨f,mem,atF⟩ := attained r x y different
            rw [atF]
            exact down (ordered.2.2 f (List.mem_append_right _ mem)) whole
        · exact fun h => .inr (.inl (child.mpr h))

theorem boundary (t : Tree n I Nat) (unique : t.leaves.Nodup) (ordered : t.Ordered)
    (x y : Site (shape t)) (different : name t x≠name t y) :
    let h := NativeMergeLCA.query (NativeMergeLCA.prepare t) (NativeClockLCA.offset x) (NativeClockLCA.offset y)
    ¬t.Cut (·<h) (name t x) (name t y) ∧ t.Cut (·≤h) (name t x) (name t y) := by
  dsimp only
  rw [NativeMergeLCA.exact,exact t unique ordered _ (fun a b => a.trans_lt b) x y different,
    exact t unique ordered _ (fun a b => a.trans b) x y different]
  exact ⟨Nat.lt_irrefl _,le_rfl⟩

end UndirectedSSSP.NativeMergeLCACuts
