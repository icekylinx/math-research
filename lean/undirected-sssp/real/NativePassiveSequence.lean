import NativePassiveContainers

/-! Stable root bins and child projections preserve the order of two actual
requests all the way to the numbered physical ports of their common bank. -/
noncomputable section
namespace UndirectedSSSP.NativePassiveSequence
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position site extreme)
open NativeLaneAnchors (tree point lift)
open NativeScopedPlacements (anchor lefts rights backs)
open NativePassiveFrames (assemble)
open AffordablePlacement (Container)
open NativeLaneForest (Request localRows)
open MarkTree (Site)
open OrderedCuts (rank)

def Ordered {α : Type*} (xs : List α) (x y : α) : Prop := xs.Pairwise fun a b => a=y → b≠x

theorem select {α β : Type*} (xs : List α) (f : α→Option β) (g : β→α)
    (inv : ∀ a b, f a=some b → a=g b) (x y : β) (ord : Ordered xs (g x) (g y)) :
    Ordered (xs.filterMap f) x y := by
  apply List.pairwise_filterMap.mpr
  exact ord.imp (by
    intro a b prior v hv w hw vy wx
    exact prior ((inv _ _ hv).trans (congrArg g vy)) ((inv _ _ hw).trans (congrArg g wx)))

theorem numbered {α : Type*} [DecidableEq α] (xs : List α) (x y : α) (hx : x∈xs) (hy : y∈xs)
    (ord : Ordered xs x y) : xs.idxOf x≤xs.idxOf y := by
  by_contra! opposite
  have impossible := List.pairwise_iff_getElem.mp ord _ _ (List.idxOf_lt_length_of_mem hy)
    (List.idxOf_lt_length_of_mem hx) opposite
  exact impossible (List.getElem_idxOf ..) (List.getElem_idxOf ..)

theorem root {trees : Nat→ClockTree} (count : Nat) (xs : List (Request trees)) (i : Nat) (x y : Position (trees i))
    (ord : Ordered xs ⟨i,x⟩ ⟨i,y⟩) : Ordered (localRows count xs i) x y := by
  unfold localRows
  split
  · apply select _ _ (fun a => ⟨i,a⟩)
    · rintro ⟨j,a⟩ b eq
      dsimp at eq
      split at eq
      · rename_i same
        subst j
        cases eq
        rfl
      · contradiction
    · rw [NativeLaneForest.bins,BusinessIndex.bucketed_at]
      exact ord.filter _
  · exact .nil

private theorem of_left {l r : ClockTree} {w : ℝ} (a : Position (.join l w r)) (x : Position l)
    (eq : lefts a=some x) : a=.left x := by cases a <;> simp_all [lefts]
private theorem of_right {l r : ClockTree} {w : ℝ} (a : Position (.join l w r)) (x : Position r)
    (eq : rights a=some x) : a=.right x := by cases a <;> simp_all [rights]
private theorem of_back {l r : ClockTree} {w : ℝ} (a : Position (.join l w r)) (x : Site (.join l w r))
    (eq : backs a=some x) : a=.last x := by cases a <;> simp_all [backs]

private theorem top (μ : ℝ) (t : ClockTree) (virt : Site t → Bool) (xs : List (Position t)) (x y : Site t)
    (vx : virt x=true) (vy : virt y=true) (hx : .last x∈xs) (hy : .last y∈xs) (ord : Ordered xs (.last x) (.last y)) :
    rank (site (assemble μ t virt xs) (.last x))≤rank (site (assemble μ t virt xs) (.last y)) := by
  cases t with
  | vertex => exact Nat.le_refl _
  | join l w r =>
    let localSites := xs.filterMap backs
    have a : x∈localSites := List.mem_filterMap.mpr ⟨.last x,hx,rfl⟩
    have b : y∈localSites := List.mem_filterMap.mpr ⟨.last y,hy,rfl⟩
    have banks := select xs backs Position.last of_back x y ord
    have filtered : Ordered (localSites.filter virt) x y := banks.filter virt
    have keys : Ordered ((localSites.filter virt).map rank) (rank x) (rank y) :=
      filtered.map rank (by
        intro a b h ay bx
        exact h (NativeFiberJobs.rank_injective _ ay) (NativeFiberJobs.rank_injective _ bx))
    have idx := numbered _ _ _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨a,vx⟩))
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨b,vy⟩)) keys
    have cmp : rank ((NativePassiveGroups.bank μ w virt localSites).slot x)≤rank ((NativePassiveGroups.bank μ w virt localSites).slot y) := by
      rwa [NativePassiveGroups.virtual_rank μ w virt _ a vx,NativePassiveGroups.virtual_rank μ w virt _ b vy]
    exact Nat.add_le_add_left (Nat.add_le_add_left cmp _) _

theorem rear (μ : ℝ) {t : ClockTree} (ν : ℝ) (virt : Site (tree ν t) → Bool) (xs : List (Position (tree ν t)))
    (c : Container t) (x y : Site t) (hx : c.Holds x) (hy : c.Holds y) (i j : Fin 16)
    (vx : virt (point ν x i)=true) (vy : virt (point ν y j)=true)
    (xmem : lift ν (extreme false c x hx) i∈xs) (ymem : lift ν (extreme false c y hy) j∈xs)
    (ord : Ordered xs (lift ν (extreme false c x hx) i) (lift ν (extreme false c y hy) j)) :
    rank (site (assemble μ _ virt xs) (lift ν (extreme false c x hx) i))≤
      rank (site (assemble μ _ virt xs) (lift ν (extreme false c y hy) j)) := by
  induction c generalizing ν with
  | here => exact top μ _ _ _ _ _ vx vy xmem ymem ord
  | @left l w r c ih =>
    cases x with
    | right => exact False.elim hx
    | left x =>
      cases y with
      | right => exact False.elim hy
      | left y =>
        have next := ih (min ν w) (fun x => virt (.left x)) (xs.filterMap lefts) x y hx hy vx vy
          (List.mem_filterMap.mpr ⟨_,xmem,rfl⟩) (List.mem_filterMap.mpr ⟨_,ymem,rfl⟩)
          (select xs lefts Position.left of_left _ _ ord)
        exact Nat.add_le_add_left next _
  | @right l w r c ih =>
    cases x with
    | left => exact False.elim hx
    | right x =>
      cases y with
      | left => exact False.elim hy
      | right y =>
        have next := ih (min ν w) (fun x => virt (.right x)) (xs.filterMap rights) x y hx hy vx vy
          (List.mem_filterMap.mpr ⟨_,xmem,rfl⟩) (List.mem_filterMap.mpr ⟨_,ymem,rfl⟩)
          (select xs rights Position.right of_right _ _ ord)
        exact Nat.add_le_add_left (Nat.add_le_add_left next _) _

end UndirectedSSSP.NativePassiveSequence
