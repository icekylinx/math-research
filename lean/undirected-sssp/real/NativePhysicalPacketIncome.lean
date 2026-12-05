import NativePhysicalPacketStreams
import NativePhysicalProgramIncome

/-! Bound the income of an actual materialized packet by the span of
its ordered real stream. The two charges are distinct: child radii and
the path through their first named anchors. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativePhysicalPacketIncome
open scoped NNReal BigOperators
open NativeColdGeometry (Tree)
open NativeColdFrontier (Child)
open NativeClockGaps (Anchors Leg)
open NativeReserveMetricBounds (span)
open NativePhysicalPackets (packet anchor)
open NativePhysicalReserveTree (bill)
open NativeCappedWaitingCash (income)
variable {A V I : Type} {G : OriginalOutput.Graph V ℝ≥0 I} {pts : Anchors A V}

theorem adjacent {X : Type} (f : X→X→ℝ≥0) (x : X) (xs : List X) :
    (∑i : Fin xs.length,f (x::xs)[i.val] (x::xs)[i.val+1])=span f (x::xs) := by
  induction xs generalizing x with
  | nil => simp [span]
  | cons y ys ih =>
    have split : (Finset.univ : Finset (Fin (ys.length+1)))=insert 0 (Finset.univ.image Fin.succ) := by
      ext i
      refine Fin.cases ?_ (fun e => ?_) i <;> simp
    have away : (0 : Fin (ys.length+1))∉Finset.univ.image Fin.succ := by simp
    change (∑i : Fin (ys.length+1),f (x::y::ys)[i.val] (x::y::ys)[i.val+1])=_
    rw [split,Finset.sum_insert away,Finset.sum_image (fun _ _ _ _ eq => Fin.succ_injective _ eq)]
    change f x y+(∑i : Fin ys.length,f (y::ys)[i.val] (y::ys)[i.val+1])=_
    rw [ih]
    rfl

theorem mapped_span {X : Type} (dist : A→A→ℝ≥0) (f : X→A) (xs : List X) :
    span (fun x y => dist (f x) (f y)) xs=span dist (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases xs with
    | nil => rfl
    | cons y ys => simpa only [span,List.map_cons] using congrArg (dist (f x) (f y)+·) ih

theorem firsts {X : Type} (rows : List X) (words : X→List A) (named : X→A)
    (first : ∀x∈rows,(words x).head?=some (named x)) :
    ((rows.map words).filterMap List.head?)=rows.map named := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.filterMap_cons,first x List.mem_cons_self]
    rw [ih (fun y mem => first y (List.mem_cons_of_mem _ mem))]

variable (dist : A→A→ℝ≥0) (triangle : ∀a b c,dist a c≤dist a b+dist b c)
variable (read : Nat→Option A) (fallback : A) (spare : Nat→ℝ≥0) (roads : ∀a b,Leg G pts a b)

include triangle in
theorem gaps {w : ℝ} {t : Tree} (hd : Child A w t) (tail : List (Child A w t))
    (words : Child A w t→List A)
    (first : ∀x∈hd::tail,(words x).head?=some (anchor read fallback x.head))
    (priced : ∀x∈hd::tail,∀y∈hd::tail,
      bill (roads (anchor read fallback x.head) (anchor read fallback y.head))=
        dist (anchor read fallback x.head) (anchor read fallback y.head)) :
    (∑i : Fin tail.length,((packet read fallback spare roads hd tail).paths.between i).cost)≤
      (span dist ((hd::tail).map words).flatten:ℝ) := by
  let named := fun x : Child A w t => anchor read fallback x.head
  have each (i : Fin tail.length) :
      ((packet read fallback spare roads hd tail).paths.between i).cost=
        (dist (named (hd::tail)[i.val]) (named (hd::tail)[i.val+1]):ℝ) := by
    let xs : Vector (Child A w t) (tail.length+1) := ⟨(hd::tail).toArray,by simp⟩
    let anchors := xs.map named
    change (bill (roads (anchors.get i.castSucc) (anchors.get i.succ)):ℝ)=_
    have left : anchors.get i.castSucc=named (hd::tail)[i.val] := Vector.getElem_map _ i.castSucc.isLt
    have right : anchors.get i.succ=named (hd::tail)[i.val+1] := Vector.getElem_map _ i.succ.isLt
    rw [left,right]
    exact congrArg (fun z : ℝ≥0 => (z:ℝ)) (priced _ (List.getElem_mem _) _ (List.getElem_mem _))
  rw [Finset.sum_congr rfl (fun i _ => each i),←NNReal.coe_sum,
    adjacent (fun x y => dist (named x) (named y)) hd tail,mapped_span dist named (hd::tail)]
  have below := NativePacketSpanBounds.heads dist triangle ((hd::tail).map words)
  rw [firsts (hd::tail) words named first] at below
  exact_mod_cast below

theorem radii {w : ℝ} {t : Tree} (hd : Child A w t) (tail : List (Child A w t))
    (words : Child A w t→List A)
    (bounded : ∀x∈hd::tail,spare x.head.id≤span dist (words x)) :
    (∑i : Fin (tail.length+1),(packet read fallback spare roads hd tail).paths.reserve.get i)≤
      (span dist ((hd::tail).map words).flatten:ℝ) := by
  let xs : Vector (Child A w t) (tail.length+1) := ⟨(hd::tail).toArray,by simp⟩
  have each (i : Fin (tail.length+1)) :
      (packet read fallback spare roads hd tail).paths.reserve.get i=(spare (xs.get i).head.id:ℝ) :=
    Vector.getElem_map _ i.isLt
  rw [Finset.sum_congr rfl (fun i _ => each i),
    NativePhysicalProgramIncome.vector_sum xs (fun x => (spare x.head.id:ℝ))]
  change ((hd::tail).map (fun x => (spare x.head.id:ℝ))).sum≤_
  have paid : ((hd::tail).map (fun x => (spare x.head.id:ℝ))).sum≤
      ((hd::tail).map (fun x => (span dist (words x):ℝ))).sum := by
    apply List.sum_le_sum
    intro y mem
    exact_mod_cast bounded y mem
  have divided := NativePacketSpanBounds.parts dist ((hd::tail).map words)
  have casted : ((hd::tail).map (fun x => (span dist (words x):ℝ))).sum≤
      (span dist ((hd::tail).map words).flatten:ℝ) := by
    simpa only [List.map_map,Function.comp_def,NNReal.coe_list_sum,List.map_map] using
      (NNReal.coe_le_coe.mpr divided)
  exact paid.trans casted

include triangle in
theorem local_income {w : ℝ} {t : Tree} (hd : Child A w t) (tail : List (Child A w t))
    (words : Child A w t→List A) (rad : ℝ)
    (parent : rad≤2*(span dist ((hd::tail).map words).flatten:ℝ))
    (bounded : ∀x∈hd::tail,spare x.head.id≤span dist (words x))
    (first : ∀x∈hd::tail,(words x).head?=some (anchor read fallback x.head))
    (priced : ∀x∈hd::tail,∀y∈hd::tail,
      bill (roads (anchor read fallback x.head) (anchor read fallback y.head))=
        dist (anchor read fallback x.head) (anchor read fallback y.head)) :
    income (packet read fallback spare roads hd tail).paths w rad≤
      6*(span dist ((hd::tail).map words).flatten:ℝ)+2*w+4*(tail.length+1:Nat)*w := by
  have rs := radii dist read fallback spare roads hd tail words bounded
  have gs := gaps dist triangle read fallback spare roads hd tail words first priced
  simp only [income,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change rad+2*w+2*((∑i : Fin (tail.length+1),(packet read fallback spare roads hd tail).paths.reserve.get i)+
    (tail.length+1:Nat)*(2*w))+2*(∑i : Fin tail.length,((packet read fallback spare roads hd tail).paths.between i).cost)≤_
  linarith only [parent,rs,gs]

end UndirectedSSSP.NativePhysicalPacketIncome
