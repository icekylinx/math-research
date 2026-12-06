import NativeHardening
import Mathlib.Data.List.Nodup

/-! Materialize the bags in a comparison grouping answer at their original
vertex addresses. Each tag consists of the row ordinal and optional native closer. -/

namespace UndirectedSSSP.GroupingTags

open scoped NNReal
open SSSP.OrderedGrouping
open NativeGrouping (hardeningInput number)

variable {n d m : Nat} {adj : Rows} {live : List Nat}

abbrev Slot (n : Nat) := Nat × Option (Fin n)
abbrev Slots (n : Nat) := Vector (Option (Slot n)) n
abbrev Row (n : Nat) := List (Fin n × Option (Fin n))

private def entries : Nat → List (Row n) → List (Fin n × Slot n)
  | _, [] => []
  | k, r::rs => (r.map fun (x,c) => (x,(k,c))) ++ entries (k+1) rs

private def collect : List (Fin n × Slot n) → Slots n
  | [] => Vector.replicate n none
  | (v,t)::rest => (collect rest).set v.val (some t) v.isLt

/-- One write per reported vertex. Absent vertices have empty entries. -/
def build (answer : Comparison.Answer (Fin n)) : Slots n :=
  collect (entries 0 answer.blocks)

def closer (slots : Slots n) (x : Fin n) : Option (Fin n) :=
  (slots.get x).bind Prod.snd

def sameBag (slots : Slots n) (x y : Fin n) : Bool :=
  match slots.get x, slots.get y with
  | some a, some b => decide (a=b)
  | _, _ => false

private theorem collect_get (es : List (Fin n × Slot n)) (nd : (es.map Prod.fst).Nodup)
    (x : Fin n) (t : Slot n) : (collect es).get x = some t ↔ (x,t)∈es := by
  induction es with
  | nil =>
    have read : (Vector.replicate n (none : Option (Slot n))).get x = none :=
      Vector.getElem_replicate x.isLt
    simp [collect,read]
  | cons e es ih =>
    obtain ⟨y,s⟩ := e
    obtain ⟨fresh,ndTail⟩ := List.nodup_cons.mp nd
    by_cases h : y=x
    · subst y
      have tail : (x,t)∉es := fun mem => fresh (List.mem_map.mpr ⟨_,mem,rfl⟩)
      have read : (collect ((x,s)::es)).get x = some s := Vector.getElem_set_self _
      simp [read,tail,eq_comm]
    · have read : (collect ((y,s)::es)).get x = (collect es).get x :=
        Vector.getElem_set_ne y.isLt x.isLt (fun eq => h (Fin.ext eq))
      simp [read,ih ndTail,Ne.symm h]

private theorem mem_entries (rows : List (Row n)) (base : Nat) (x : Fin n) (t : Slot n) :
    (x,t)∈entries base rows ↔
      ∃ i row, rows[i]? = some row ∧ t.1=base+i ∧ (x,t.2)∈row := by
  induction rows generalizing base with
  | nil => simp [entries]
  | cons row rows ih =>
    simp only [entries,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨⟨y,c⟩,mem,eq⟩ | ⟨i,r,atI,ord,mem⟩)
      · cases eq
        exact ⟨0,row,rfl,by simp,mem⟩
      · exact ⟨i+1,r,atI,by omega,mem⟩
    · rintro ⟨i,r,atI,ord,mem⟩
      cases i with
      | zero =>
        have eq : row=r := Option.some.inj atI
        subst r
        exact Or.inl ⟨(x,t.2),mem,by
          obtain ⟨t,c⟩ := t
          simp_all⟩
      | succ i => exact Or.inr ⟨i,r,atI,by omega,mem⟩

private theorem rank_entries (rank : Fin n → Nat) (base : Nat) (rows : List (Row n)) :
    (entries base rows).map (fun e => rank e.1) = rows.flatMap (List.map fun e => rank e.1) := by
  induction rows generalizing base with
  | nil => rfl
  | cons row rows ih => simp [entries,ih,List.map_map,Function.comp_def]

private theorem partition_of_rows (rank : Fin n → Nat) (rows : List (Row n)) (blocks : List Block)
    (size : rows.length = blocks.length)
    (same : ∀ (i : Nat) (r : Row n) (b : Block), rows[i]? = some r → blocks[i]? = some b →
      (r.map fun e => rank e.1).Perm b.sites) :
    (rows.flatMap (List.map fun e => rank e.1)).Perm (blocks.flatMap Block.sites) := by
  induction rows generalizing blocks with
  | nil =>
    cases blocks with
    | nil => exact .nil
    | cons b bs => simp at size
  | cons head tail ih =>
    cases blocks with
    | nil => simp at size
    | cons b bs =>
      have first := same 0 head b rfl rfl
      have rest := ih bs (Nat.succ.inj size) (fun i r next hr hb => same (i+1) r next hr hb)
      exact first.append rest

private theorem shared_site_index (blocks : List Block) (nd : (blocks.flatMap Block.sites).Nodup)
    {i j : Nat} {b c : Block} (atI : blocks[i]?=some b) (atJ : blocks[j]?=some c)
    {x : Nat} (xb : x∈b.sites) (xc : x∈c.sites) : i=j := by
  induction blocks generalizing i j with
  | nil => simp at atI
  | cons k ks ih =>
    have ndTail := (List.nodup_append.mp nd).2.1
    have disjoint := (List.nodup_append.mp nd).2.2
    cases i <;> cases j
    · rfl
    · have eq : k=b := Option.some.inj atI
      obtain ⟨h,eq'⟩ := List.getElem?_eq_some_iff.mp
        (show ks[_]?=some c from atJ)
      exact False.elim (disjoint x (eq ▸ xb) x
        (List.mem_flatMap.mpr ⟨c,List.mem_of_getElem eq',xc⟩) rfl)
    · have eq : k=c := Option.some.inj atJ
      obtain ⟨h,eq'⟩ := List.getElem?_eq_some_iff.mp
        (show ks[_]?=some b from atI)
      exact False.elim (disjoint x (eq ▸ xc) x
        (List.mem_flatMap.mpr ⟨b,List.mem_of_getElem eq',xb⟩) rfl)
    · exact congrArg Nat.succ (ih ndTail atI atJ)

private theorem home_mem (cover : Cover d n adj live) {x : Nat} (hx : x∈live) :
    cover.home x ∈ cover.blocks ∧ x∈(cover.home x).sites := by
  obtain ⟨b,hb,xb⟩ := List.mem_flatMap.mp (cover.partition.mem_iff.mpr hx)
  cases got : cover.blocks.find? (fun b => decide (x∈b.sites)) with
  | none => exact False.elim (List.find?_eq_none.mp got b hb (decide_eq_true xb))
  | some a =>
    have here := List.mem_of_find?_eq_some got
    have member : x∈a.sites := of_decide_eq_true (List.find?_some (p := fun (b : Block) => decide (x∈b.sites)) got)
    simpa [Cover.home,got] using And.intro here member

private theorem home_eq (cover : Cover d n adj live) (nd : live.Nodup) {i : Nat} {b : Block}
    (atI : cover.blocks[i]?=some b) {x : Nat} (xb : x∈b.sites) : cover.home x=b := by
  obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp atI
  have active := cover.partition.mem_iff.mp (List.mem_flatMap.mpr ⟨b,List.mem_of_getElem eq,xb⟩)
  obtain ⟨own,member⟩ := home_mem cover active
  obtain ⟨j,hj,atJ⟩ := List.mem_iff_getElem.mp own
  have atJ' : cover.blocks[j]? = some (cover.home x) := List.getElem?_eq_some_iff.mpr ⟨hj,atJ⟩
  have same := shared_site_index cover.blocks (cover.partition.nodup_iff.mpr nd) atI atJ' xb member
  subst j
  exact Option.some.inj (atJ'.symm.trans atI)

structure Semantics (rank : Fin n → Nat) (cover : Cover d n adj live) (slots : Slots n) : Prop where
  active : ∀ x, (slots.get x).isSome = true ↔ rank x∈live
  hit : ∀ {x i c}, slots.get x=some (i,c) →
    cover.blocks[i]?=some (cover.home (rank x)) ∧ c.map rank=cover.closer (rank x)

theorem semantics_of_rows (rank : Fin n → Nat) (injective : Function.Injective rank)
    (cover : Cover d n adj live) (nd : live.Nodup) (answer : Comparison.Answer (Fin n))
    (length : answer.blocks.length = cover.blocks.length)
    (same : ∀ (i : Nat) (row : Row n) (b : Block), answer.blocks[i]? = some row → cover.blocks[i]?=some b →
      (row.map fun e => rank e.1).Perm b.sites ∧
      ∀ (x : Fin n) (c : Option (Fin n)), (x,c)∈row → c.map rank=cover.closer (rank x)) :
    Semantics rank cover (build answer) := by
  let es := entries 0 answer.blocks
  have perm : (es.map fun e => rank e.1).Perm live := by
    rw [rank_entries]
    exact (partition_of_rows rank answer.blocks cover.blocks length (fun i r b hr hb =>
      (same i r b hr hb).1)).trans cover.partition
  have disjoint : (es.map Prod.fst).Nodup := by
    apply List.Nodup.of_map rank
    simpa [List.map_map,Function.comp_def] using perm.nodup_iff.mpr nd
  constructor
  · intro x
    constructor
    · intro active
      obtain ⟨tag,got⟩ := Option.isSome_iff_exists.mp active
      have mem := (collect_get es disjoint x tag).mp got
      exact perm.mem_iff.mp (List.mem_map.mpr ⟨_,mem,rfl⟩)
    · intro active
      obtain ⟨⟨y,t⟩,mem,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr active)
      have eq' : y=x := injective eq
      subst y
      have got := (collect_get es disjoint x t).mpr mem
      change ((collect es).get x).isSome = true
      rw [got]
      rfl
  · intro x k p hit
    have mem := (collect_get es disjoint x (k,p)).mp hit
    obtain ⟨i,r,atI,ordinal,mem⟩ := (mem_entries answer.blocks 0 x (k,p)).mp mem
    have ki : k=i := by simpa using ordinal
    subst k
    have ib : i < cover.blocks.length := by
      rw [←length]
      exact (List.getElem?_eq_some_iff.mp atI).choose
    let b := cover.blocks[i]'ib
    have atB : cover.blocks[i]?=some b := List.getElem?_eq_some_iff.mpr ⟨ib,rfl⟩
    obtain ⟨permBlock,exactCloser⟩ := same i r b atI atB
    have inside : rank x∈b.sites := permBlock.mem_iff.mp (List.mem_map.mpr ⟨_,mem,rfl⟩)
    exact ⟨(home_eq cover nd atB inside).symm ▸ atB,exactCloser x p mem⟩

theorem Semantics.closer_at {rank : Fin n → Nat} {cover : Cover d n adj live} {slots : Slots n}
    (spec : Semantics rank cover slots) {x : Fin n} (hx : rank x∈live) :
    (closer slots x).map rank = cover.closer (rank x) := by
  obtain ⟨⟨i,c⟩,got⟩ := Option.isSome_iff_exists.mp ((spec.active x).mpr hx)
  exact (show (closer slots x).map rank = c.map rank by simp [closer,got]).trans (spec.hit got).2

private theorem least_le_top (top : Nat) (xs : List Nat) : least top xs ≤ top := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.min_le_right _ _) ih

private theorem closer_numeric (cover : Cover d n adj live) (x : Nat) :
    (cover.closer x).getD n = (cover.tag x).2 := by
  have le : (cover.tag x).2 ≤ n := least_le_top n _
  unfold Cover.closer
  split
  · rfl
  · simp only [Option.getD_none]
    omega

theorem Semantics.tag_eq {rank : Fin n → Nat} {cover : Cover d n adj live} {slots : Slots n}
    (spec : Semantics rank cover slots) (injective : Function.Injective rank) (nd : live.Nodup)
    {x y : Fin n} {i j : Nat} {p q : Option (Fin n)}
    (gx : slots.get x=some (i,p)) (gy : slots.get y=some (j,q)) :
    (i,p)=(j,q) ↔ cover.tag (rank x)=cover.tag (rank y) := by
  obtain ⟨atI,cp⟩ := spec.hit gx
  obtain ⟨atJ,cq⟩ := spec.hit gy
  constructor
  · rintro ⟨rfl,rfl⟩
    have home := Option.some.inj (atI.symm.trans atJ)
    have cut := congrArg (fun c : Option Nat => c.getD n) (cp.symm.trans cq)
    rw [closer_numeric,closer_numeric] at cut
    exact Prod.ext home cut
  · intro tags
    have home : cover.home (rank x)=cover.home (rank y) := congrArg Prod.fst tags
    have active : rank x∈live := (spec.active x).mp (by simp [gx])
    have hx := (home_mem cover active).2
    have ordinal := shared_site_index cover.blocks (cover.partition.nodup_iff.mpr nd)
      atI atJ hx (home ▸ hx)
    have close : cover.closer (rank x)=cover.closer (rank y) := by simp [Cover.closer,tags]
    exact Prod.ext ordinal ((Option.map_injective injective) (cp.trans (close.trans cq.symm)))

theorem Semantics.sameBag_iff {rank : Fin n → Nat} {cover : Cover d n adj live} {slots : Slots n}
    (spec : Semantics rank cover slots) (injective : Function.Injective rank) (nd : live.Nodup)
    {x y : Fin n} (hx : rank x∈live) (hy : rank y∈live) :
    sameBag slots x y = true ↔ cover.tag (rank x)=cover.tag (rank y) := by
  obtain ⟨⟨i,p⟩,atI⟩ := Option.isSome_iff_exists.mp ((spec.active x).mpr hx)
  obtain ⟨⟨j,q⟩,atJ⟩ := Option.isSome_iff_exists.mp ((spec.active y).mpr hy)
  simpa only [sameBag,atI,atJ,decide_eq_true_eq] using spec.tag_eq injective nd atI atJ

variable (es : NativeHardening.Edges n m) (prices : Fin n → ℝ≥0) (k d : Nat) (hd : 0 < d)
  (G A : ℝ≥0) (M H₀ : ℝ)

local notation "I" => hardeningInput es prices k d hd G A M H₀
local notation "answer" => NativeHardening.grouping es prices k d G A

private theorem live_nodup : (I).live.Nodup := by
  unfold RealGroupingGuard.Input.live
  exact ((I).enumerates.nodup_iff.mpr List.nodup_range).filter _

/-- The literal native grouping answer supplies the declarative guard tags. -/
theorem grouping_semantics : Semantics (number prices) (I).cover (build answer) := by
  obtain ⟨_,bs,blocks,rows,correct⟩ := NativeHardening.grouping_certificate es prices k d hd G A M H₀
  let f := number prices
  let finishBlock := Comparison.finishBlock Refinement.natLT (adjacency (I).pairs) (I).live bs
  change (answer).blocks.map (List.map fun p => (f p.1,p.2.map f)) = bs.map finishBlock at rows
  have length₁ : (answer).blocks.length = bs.length := by
    have eq := congrArg List.length rows
    simpa [Comparison.Answer.rename] using eq
  have length₂ : bs.length = (I).cover.blocks.length := by
    simpa using congrArg List.length blocks
  apply semantics_of_rows f (NativeGrouping.number_injective prices) (I).cover
    (live_nodup es prices k d hd G A M H₀) answer (length₁.trans length₂)
  intro i row b native semantic
  have ib : i<bs.length := length₁ ▸ (List.getElem?_eq_some_iff.mp native).choose
  let raw := bs[i]'ib
  have atI : bs[i]?=some raw := List.getElem?_eq_some_iff.mpr ⟨ib,rfl⟩
  have inBs : raw∈bs := List.getElem_mem _
  have relation : (row.map fun p => (f p.1,p.2.map f)) = finishBlock raw := by
    have eq := congrArg (fun rs => rs[i]?) rows
    simpa [native,atI] using eq
  have block : Refinement.readBlock n raw=b := by
    have eq := congrArg (fun items => items[i]?) blocks
    simpa [atI,semantic] using eq
  obtain ⟨perm,close⟩ := correct raw inBs
  constructor
  · change ((finishBlock raw).map Prod.fst).Perm raw.members at perm
    rw [←relation,List.map_map] at perm
    simpa [←block,Refinement.readBlock,Function.comp_def] using perm
  · intro x p mem
    apply close (f x) (p.map f)
    change (f x,p.map f) ∈ finishBlock raw
    rw [←relation]
    exact List.mem_map.mpr ⟨(x,p),mem,rfl⟩

theorem grouping_closer {x : Fin n} (hx : number prices x∈(I).live) :
    (closer (build answer) x).map (number prices) = (I).cover.closer (number prices x) :=
  (grouping_semantics es prices k d hd G A M H₀).closer_at hx

theorem grouping_sameBag {x y : Fin n} (hx : number prices x∈(I).live) (hy : number prices y∈(I).live) :
    sameBag (build answer) x y = true ↔ (I).cover.tag (number prices x)=(I).cover.tag (number prices y) :=
  (grouping_semantics es prices k d hd G A M H₀).sameBag_iff
    (NativeGrouping.number_injective prices) (live_nodup es prices k d hd G A M H₀) hx hy

end UndirectedSSSP.GroupingTags
