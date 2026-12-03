import NativeBodyMemory

/-! Chronological spacing of the actual occupied bands. The memory selected
on a short step is nondecreasing, except on a paid downward reset. -/
namespace UndirectedSSSP.NativeMemoryOrder

open scoped NNReal
open MemoryBands (Band Entry Contains Follows twice)
open NativeBodyMemory (Cell radius fromGeometry bodyOrder choices native)

variable {n : Nat}

private theorem follows_growth {p q : Band ℝ} (positive : 0 < p.bottom) (step : Follows p q) :
    0 < q.bottom ∧ p.index < q.index ∧ p.segment ≤ q.segment ∧
      2*p.bottom ≤ q.bottom ∧ (p.segment < q.segment → 4*p.bottom ≤ q.bottom) := by
  rcases step with ⟨index,same | jump⟩
  · obtain ⟨segment,bottom⟩ := same
    rw [bottom]
    unfold twice
    refine ⟨by linarith,by omega,by omega,by linarith, ?_⟩
    omega
  · obtain ⟨segment,bottom⟩ := jump
    unfold twice at bottom
    exact ⟨by linarith,by omega,by omega,by linarith,fun _ => by linarith⟩

structure Growth (p q : Band ℝ) : Prop where
  positive : 0 < p.bottom
  index : p.index < q.index
  segment : p.segment ≤ q.segment
  double : 2*p.bottom ≤ q.bottom
  reset : p.index + 1 < q.index ∨ p.segment < q.segment → 4*p.bottom ≤ q.bottom

private theorem Growth.trans {p q r : Band ℝ} (h : Growth p q) (i : Growth q r) :
    Growth p r := by
  have quad : 4*p.bottom ≤ r.bottom := by linarith only [h.double,i.double]
  exact ⟨h.positive,h.index.trans i.index,h.segment.trans i.segment,
    by linarith only [h.positive,quad],fun _ => quad⟩

private theorem step_growth {p q : Band ℝ} (positive : 0 < p.bottom) (step : Follows p q) :
    0 < q.bottom ∧ Growth p q := by
  obtain ⟨pos,index,segment,double,jump⟩ := follows_growth positive step
  have single := step.1
  refine ⟨pos,positive,index,segment,double,?_⟩
  rintro (gap | large)
  · omega
  · exact jump large

private theorem chain_growth (p : Band ℝ) (tail : List (Band ℝ)) (positive : 0 < p.bottom)
    (chain : (p :: tail).IsChain Follows) : (p :: tail).Pairwise Growth := by
  induction tail generalizing p with
  | nil => simp
  | cons q tail ih =>
    obtain ⟨step, nextChain⟩ := List.isChain_cons_cons.1 chain
    obtain ⟨pos,grow⟩ := step_growth positive step
    have rest := ih q pos nextChain
    refine List.pairwise_cons.2 ⟨?_,rest⟩
    intro b inTail
    rcases List.mem_cons.1 inTail with rfl | later
    · exact grow
    · exact grow.trans ((List.pairwise_cons.1 rest).1 b later)

private theorem index_from_head (p : Band ℝ) (tail : List (Band ℝ)) (chain : (p :: tail).IsChain Follows)
    (i : Nat) (h : i < (p :: tail).length) : (p :: tail)[i].index = p.index + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have move := (List.isChain_iff_getElem.1 chain i h).1
    rw [move, ih (by omega)]
    rfl

noncomputable section

private theorem build_growth (xs : List (Fin n × ℝ)) (positive : ∀ a ∈ xs, 0 < a.2)
    (sorted : xs.Pairwise (fun x y => x.2 ≤ y.2)) :
    (MemoryBands.build xs).opened.Pairwise Growth ∧
      ∀ i (h : i < (MemoryBands.build xs).opened.length), (MemoryBands.build xs).opened[i].index = i := by
  have chain := (MemoryBands.build_bounds xs positive sorted).2
  cases xs with
  | nil => simp [MemoryBands.build]
  | cons row tail =>
    obtain ⟨x,r⟩ := row
    let first : Band ℝ := ⟨r,0,0⟩
    let rest := (MemoryBands.sweep first tail).opened
    change (first :: rest).IsChain Follows at chain
    change (first :: rest).Pairwise Growth ∧ ∀ i (h : i < (first :: rest).length),
      (first :: rest)[i].index = i
    refine ⟨chain_growth first rest (positive _ List.mem_cons_self) chain, ?_⟩
    intro i h
    simpa [first] using index_from_head first rest chain i h

private theorem index_growth {xs : List (Fin n × ℝ)} (positive : ∀ a ∈ xs, 0 < a.2)
    (sorted : xs.Pairwise (fun x y => x.2 ≤ y.2)) {p q : Band ℝ}
    (left : p ∈ (MemoryBands.build xs).opened) (right : q ∈ (MemoryBands.build xs).opened) :
    (p.index < q.index → Growth p q) ∧ (p.index = q.index → p = q) := by
  obtain ⟨i,hi,pi⟩ := List.mem_iff_getElem.1 left
  obtain ⟨j,hj,qj⟩ := List.mem_iff_getElem.1 right
  obtain ⟨pairwise, index⟩ := build_growth xs positive sorted
  have a := index i hi
  have b := index j hj
  rw [pi] at a
  rw [qj] at b
  constructor
  · intro order
    have smaller : i < j := by omega
    have grow := List.pairwise_iff_getElem.1 pairwise i j hi hj smaller
    rwa [pi,qj] at grow
  · intro same
    have equal : i = j := by omega
    exact pi.symm.trans (by simpa only [← equal] using qj)

private theorem opened_of_sweep (initial : Band ℝ) (xs : List (Fin n × ℝ)) {e : Entry (Fin n) ℝ}
    (mem : e ∈ (MemoryBands.sweep initial xs).assigned) :
    e.band ∈ initial :: (MemoryBands.sweep initial xs).opened := by
  induction xs generalizing initial with
  | nil => simp [MemoryBands.sweep] at mem
  | cons row tail ih =>
    obtain ⟨v,r⟩ := row
    let q := MemoryBands.place initial r
    change e ∈ ⟨v,r,q.1⟩ :: (MemoryBands.sweep q.1 tail).assigned at mem
    have inside : e.band ∈ q.1 :: (MemoryBands.sweep q.1 tail).opened := by
      rcases List.mem_cons.1 mem with rfl | later
      · exact List.mem_cons_self
      · exact ih q.1 later
    change e.band ∈ initial :: if q.2 then q.1 :: (MemoryBands.sweep q.1 tail).opened
      else (MemoryBands.sweep q.1 tail).opened
    cases added : q.2 with
    | false =>
      have stay : q.1 = initial := by
        by_cases first : r < twice initial.bottom
        · simp [q,MemoryBands.place,first]
        · by_cases second : r < twice (twice initial.bottom) <;>
            simp [q,MemoryBands.place,first,second] at added
      simpa [stay] using inside
    | true => exact List.mem_cons_of_mem _ inside

private theorem compiled_native {xs : List (Fin n × ℝ)} {c : Cell n ℝ}
    (mem : c ∈ MemoryBands.compile xs) :
    c.1 ∈ (MemoryBands.build xs).assigned ∧ c.1.band ∈ (MemoryBands.build xs).opened := by
  obtain ⟨e,entry,eq⟩ := List.mem_map.1 mem
  subst c
  refine ⟨entry,?_⟩
  cases xs with
  | nil => simp [MemoryBands.build] at entry
  | cons first rest =>
    obtain ⟨x,r⟩ := first
    let initial : Band ℝ := ⟨r,0,0⟩
    change e ∈ ⟨x,r,initial⟩ :: (MemoryBands.sweep initial rest).assigned at entry
    rcases List.mem_cons.1 entry with rfl | later
    · exact List.mem_cons_self
    · exact opened_of_sweep initial rest later

private theorem compiled_member {xs : List (Fin n × ℝ)} {c : Cell n ℝ}
    (mem : c ∈ MemoryBands.compile xs) {band : Band ℝ} (allowed : band ∈ c.2) :
    band ∈ (MemoryBands.build xs).opened := by
  have own := (compiled_native mem).2
  obtain ⟨e,_,eq⟩ := List.mem_map.1 mem
  subst c
  change _ ∈ e.band :: _ at allowed
  rcases List.mem_cons.1 allowed with rfl | next
  · exact own
  · apply List.mem_of_getElem?
    simpa only [List.getElem?_toArray] using
      (Option.filter_eq_some_iff.1 (Option.mem_toList.1 next)).1

variable {m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k}

private theorem body_positive (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    (j : Fin g.bodyCount) : ∀ a ∈ bodyOrder g j, 0 < a.2 := by
  intro a mem
  rw [bodyOrder, NativeBodyMemory.ordered, SSSP.OrderedGrouping.Costs.sort_correct,
    List.mem_mergeSort] at mem
  obtain ⟨v,member,eq⟩ := List.mem_map.1 mem
  rw [← eq]
  exact softPositive v j ((BodyAssembly.bodySites_mem _ _ _).1 member)

/-- Every remembered band available at either end of a same-body step is an
actual occupied band of the one indexed body. Higher ranks have strictly
larger bottoms and certified separation across skipped indices or segments. -/
theorem endpoints (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    {x y : Fin n} {j : Fin g.bodyCount}
    (ownerX : g.owner.get x = some j) (ownerY : g.owner.get y = some j)
    {old : Band ℝ} (own : some old ∈ choices (fromGeometry g) x) :
    ∃ c, (fromGeometry g).cells.get y = some c ∧ c.1.radius = radius g y ∧ Contains c.1 ∧
      (c.1.band.index < old.index → Growth c.1.band old) ∧
      (old.index < c.1.band.index → Growth old c.1.band) ∧
      (old.index = c.1.band.index → old = c.1.band) := by
  obtain ⟨a,read,_,_,memX⟩ := NativeBodyMemory.geometry_owned g x ownerX
  obtain ⟨c,atY,_,rad,memY⟩ := NativeBodyMemory.geometry_owned g y ownerY
  have aSlot : old ∈ a.2 := by simpa [choices,read] using own
  have aOcc := compiled_member memX aSlot
  obtain ⟨cEntry, cOcc⟩ := compiled_native memY
  have positive := body_positive g softPositive j
  have sorted := NativeBodyMemory.bodyOrder_sorted g j
  have inside := (MemoryBands.build_bounds _ positive sorted).1 c.1 cEntry
  exact ⟨c,atY,rad,inside,(index_growth positive sorted cOcc aOcc).1,
    (index_growth positive sorted aOcc cOcc).1, (index_growth positive sorted aOcc cOcc).2⟩

/-- A genuinely downward short reset pays at least twice the destination
radius from the old memory's bottom. The forward or backward step uses
the same statement with the endpoints in its selection order. -/
theorem short_downward (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    {x y : Fin n} {j : Fin g.bodyCount}
    (ownerX : g.owner.get x = some j) (ownerY : g.owner.get y = some j)
    {old nativeBand : Band ℝ} (own : some old ∈ choices (fromGeometry g) x)
    (new : native (fromGeometry g) y = some nativeBand) (down : nativeBand.index < old.index)
    (skips : nativeBand.index + 1 < old.index ∨ nativeBand.segment ≠ old.segment) :
    MemoryBands.advance old nativeBand false = nativeBand ∧ 2 * radius g y ≤ old.bottom := by
  obtain ⟨c,read,rad,⟨pos,low,up⟩,grows,_,_⟩ := endpoints g softPositive ownerX ownerY own
  simp only [native,read,Option.map_some,Option.some.injEq] at new
  subst nativeBand
  have motion := grows down
  obtain ⟨_,_,seg,_,gap⟩ := motion
  have bottom : 4 * c.1.band.bottom ≤ old.bottom := gap (skips.imp id (fun different =>
    lt_of_le_of_ne seg different))
  refine ⟨?_,?_⟩
  · rcases skips with large | segment
    · simp [MemoryBands.advance,large]
    · simp [MemoryBands.advance,Ne.symm segment]
  · unfold twice at up
    linarith only [up,rad,bottom]

/-- Every other short step has a nondecreasing memory bottom. In particular
an upward jump to a different segment remains forward in memory order. -/
theorem short_nondecrease (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    {x y : Fin n} {j : Fin g.bodyCount}
    (ownerX : g.owner.get x = some j) (ownerY : g.owner.get y = some j)
    {old nativeBand : Band ℝ} (own : some old ∈ choices (fromGeometry g) x)
    (new : native (fromGeometry g) y = some nativeBand)
    (noDrop : nativeBand.index < old.index →
      nativeBand.index + 1 ≥ old.index ∧ old.segment = nativeBand.segment) :
    old.bottom ≤ (MemoryBands.advance old nativeBand false).bottom := by
  obtain ⟨c,read,_,_,_,grows,same⟩ := endpoints g softPositive ownerX ownerY own
  simp only [native,read,Option.map_some,Option.some.injEq] at new
  subst nativeBand
  by_cases down : c.1.band.index < old.index
  · obtain ⟨close,segment⟩ := noDrop down
    simp [MemoryBands.advance,segment,not_lt.mpr close,down]
  · rcases lt_or_eq_of_le (le_of_not_gt down) with rises | equal
    · have increase := grows rises
      have le : old.bottom ≤ c.1.band.bottom := by linarith only [increase.positive,increase.double]
      unfold MemoryBands.advance
      split
      · exact le
      · simpa [down] using le
    · rw [same equal]
      simp [MemoryBands.advance]

/-- A remembered slot has a positive bottom and bounds its site's actual
native radius on both sides. -/
theorem available_window (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    (x : Fin n) {b : Band ℝ} (available : some b ∈ choices (fromGeometry g) x) :
    0 < b.bottom ∧ b.bottom / 2 ≤ radius g x ∧ radius g x < 2 * b.bottom := by
  cases owner : g.owner.get x with
  | none => simp [choices, NativeBodyMemory.geometry_absent g x owner] at available
  | some j =>
    obtain ⟨c,read,_,_,_,windows⟩ := NativeBodyMemory.geometry_window g softPositive x owner
    have present : b ∈ c.2 := by simpa [choices,read] using available
    obtain ⟨low,up⟩ := windows b present
    unfold twice at up
    have pos := softPositive x j owner
    exact ⟨by linarith,low,by linarith⟩

/-- The coefficient used for endpoint placement can always be bounded by
twice the endpoint radius times that coefficient. -/
theorem affordable_bounds (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    (x : Fin n) {b : Band ℝ} (available : some b ∈ choices (fromGeometry g) x)
    {ε : ℝ} (nonneg : 0 ≤ ε) :
    0 ≤ ε * b.bottom ∧ ε * b.bottom ≤ 2 * ε * radius g x := by
  obtain ⟨positive,low,_⟩ := available_window g softPositive x available
  have hb : b.bottom ≤ 2 * radius g x := by linarith
  have paid := mul_le_mul_of_nonneg_left hb nonneg
  exact ⟨mul_nonneg nonneg positive.le,by linarith only [paid]⟩

/-- Every short same-body step without a downward reset can afford the
pre-adjustment obstacle at the destination's selected memory. -/
theorem short_nondecrease_paid (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    {x y : Fin n} {j : Fin g.bodyCount}
    (ownerX : g.owner.get x = some j) (ownerY : g.owner.get y = some j)
    {old nativeBand : Band ℝ} (own : some old ∈ choices (fromGeometry g) x)
    (new : native (fromGeometry g) y = some nativeBand)
    (noDrop : nativeBand.index < old.index →
      nativeBand.index + 1 ≥ old.index ∧ old.segment = nativeBand.segment)
    {w δ ε obstacle : ℝ} (short : w ≤ 4 * max (radius g x) (radius g y))
    (nonnegative : 0 ≤ δ) (coefficient : 12 * δ ≤ ε)
    (support : obstacle ≤ δ * (w + radius g x + radius g y)) :
    old.bottom ≤ (MemoryBands.advance old nativeBand false).bottom ∧
      obstacle ≤ ε * (MemoryBands.advance old nativeBand false).bottom := by
  let chosen := MemoryBands.advance old nativeBand false
  have mono := short_nondecrease g softPositive ownerX ownerY own new noDrop
  obtain ⟨c,read,allowed,_,_⟩ := NativeBodyMemory.fromGeometry_advance g softPositive ownerX ownerY own false
  simp only [native,read,Option.map_some,Option.some.injEq] at new
  have slot : some chosen ∈ choices (fromGeometry g) y := by simpa only [chosen,← new] using allowed
  obtain ⟨pos,_,yr⟩ := available_window g softPositive y slot
  have xr := (available_window g softPositive x own).2.2
  have both : max (radius g x) (radius g y) ≤ 2 * chosen.bottom := by
    apply max_le
    · linarith only [xr,mono]
    · exact yr.le
  have travel : w + radius g x + radius g y ≤ 12 * chosen.bottom := by
    linarith only [short,both,xr,mono,yr]
  have low := mul_le_mul_of_nonneg_left travel nonnegative
  have up := mul_le_mul_of_nonneg_right coefficient pos.le
  exact ⟨mono,by linarith only [support,low,up]⟩

end

end UndirectedSSSP.NativeMemoryOrder
