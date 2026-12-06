import EulerTree

/-! Structural ancestor semantics of the numbered rooted tree. -/
namespace UndirectedSSSP.EulerAncestors
open MSTTreeBuilder (Named Good)
open EulerTree (V)
variable {n m : Nat}

inductive Proper : Named n m → Prop where
  | leaf (v : V n) : Proper (.vertex v)
  | join {l r : Named n m} (d : TruncatedPrim.Dart m) (left : Proper l) (right : Proper r)
      (separate : Disjoint l.sites r.sites) : Proper (.join l d r)

theorem from_graph {t : Named n m} (cert : Good g ids t) : Proper t := by
  induction cert with
  | vertex v => exact .leaf v
  | join _ _ d _ _ _ sep il ir => exact .join d il ir sep

def Anc : Named n m → V n → V n → Prop
  | .vertex v,a,x => a=v ∧ x=v
  | .join l _ r,a,x => Anc l a x ∨ Anc r a x ∨ (a=l.root ∧ x∈r.sites)

def Lowest (t : Named n m) (a x y : V n) :=
  Anc t a x ∧ Anc t a y ∧ ∀ u, Anc t u x → Anc t u y → Anc t u a

theorem supports {t : Named n m} {a x : V n} (h : Anc t a x) : a∈t.sites ∧ x∈t.sites := by
  induction t with
  | vertex v => simpa [Anc,Named.sites] using h
  | join l d r il ir =>
    rcases h with ol | or | ⟨eq,rx⟩
    · exact ⟨Finset.mem_union_left _ (il ol).1,Finset.mem_union_left _ (il ol).2⟩
    · exact ⟨Finset.mem_union_right _ (ir or).1,Finset.mem_union_right _ (ir or).2⟩
    · exact ⟨Finset.mem_union_left _ (eq ▸ MSTTreeBuilder.root_mem l),Finset.mem_union_right _ rx⟩

theorem all_below {t : Named n m} {x : V n} (mem : x∈t.sites) : Anc t t.root x := by
  induction t with
  | vertex v => exact ⟨rfl,Finset.mem_singleton.mp mem⟩
  | join l d r il ir =>
    rcases Finset.mem_union.mp mem with a | b
    · exact .inl (il a)
    · exact .inr (.inr ⟨rfl,b⟩)

theorem left_only {l r : Named n m} {d : TruncatedPrim.Dart m} (sep : Disjoint l.sites r.sites)
    {a x : V n} (xlo : x∈l.sites) (p : Anc (.join l d r) a x) : Anc l a x := by
  rcases p with ol | or | ⟨_,hr⟩
  · exact ol
  · exact (Finset.disjoint_left.mp sep xlo (supports or).2).elim
  · exact (Finset.disjoint_left.mp sep xlo hr).elim

theorem right_only {l r : Named n m} {d : TruncatedPrim.Dart m} (sep : Disjoint l.sites r.sites)
    {a x : V n} (xr : x∈r.sites) (p : Anc (.join l d r) a x) : Anc r a x ∨ a=l.root := by
  rcases p with ol | or | ⟨eq,_⟩
  · exact (Finset.disjoint_left.mp sep (supports ol).2 xr).elim
  · exact .inl or
  · exact .inr eq

theorem above_root {t : Named n m} (good : Proper t) {a : V n} (p : Anc t a t.root) : a=t.root := by
  induction good with
  | leaf => exact p.1
  | join d _ _ separate il ir => exact il (left_only separate (MSTTreeBuilder.root_mem _) p)

theorem root_last {t : Named n m} {x : V n} (mem : x∈t.sites) :
    Lowest t t.root x t.root :=
  ⟨all_below mem,all_below (MSTTreeBuilder.root_mem _), fun _ _ atRoot => atRoot⟩

theorem crosses {l r : Named n m} {d : TruncatedPrim.Dart m} (sep : Disjoint l.sites r.sites)
    {x y : V n} (xl : x∈l.sites) (yr : y∈r.sites) :
    Lowest (.join l d r) l.root x y := by
  refine ⟨.inl (all_below xl),.inr (.inr ⟨rfl,yr⟩),fun a ax ay => ?_⟩
  rcases right_only sep yr ay with ar | eq
  · exact (Finset.disjoint_left.mp sep (supports (left_only sep xl ax)).1 (supports ar).1).elim
  · exact eq ▸ all_below (MSTTreeBuilder.root_mem (.join l d r))

theorem on_left {l r : Named n m} {d : TruncatedPrim.Dart m} (sep : Disjoint l.sites r.sites)
    {a x y : V n} (h : Lowest l a x y) : Lowest (.join l d r) a x y :=
  ⟨.inl h.1,.inl h.2.1,fun u ux uy => .inl (h.2.2 u (left_only sep (supports h.1).2 ux)
    (left_only sep (supports h.2.1).2 uy))⟩

theorem on_right {l r : Named n m} {d : TruncatedPrim.Dart m} (sep : Disjoint l.sites r.sites)
    {a x y : V n} (h : Lowest r a x y) : Lowest (.join l d r) a x y := by
  refine ⟨.inr (.inl h.1),.inr (.inl h.2.1),fun u ux uy => ?_⟩
  rcases right_only sep (supports h.1).2 ux with rx | eq
  · rcases right_only sep (supports h.2.1).2 uy with ry | eq
    · exact .inr (.inl (h.2.2 u rx ry))
    · exact .inr (.inr ⟨eq,(supports h.1).1⟩)
  · exact .inr (.inr ⟨eq,(supports h.1).1⟩)

end UndirectedSSSP.EulerAncestors
