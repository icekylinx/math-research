import NativeAssignedAnchorShortcuts
import NativeMixedJobBoundaries

/-! A completed leaf tape retains every occurrence of a repeated anchor.
A callback reads the register's original physical rank. Gaps on the
completed tape are charged the actual purchased road between the two
consecutive occurrences, with its native LCA denominator. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedMixedAnchorSheet
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeClockGaps (Anchors)
open NativeCertificateRouter (Quote)
open NativeColdLeaves (listed)
open NativeRetimeMixedService (sheet stops pos reader)
open NativeAdjacentBoundaries (edges)
open NativeAssignedAnchorShortcuts (cost)
open NativeReserveMetricBounds (names)
open MarkTree (Site)
open OrderedCuts (rank)
open OriginalOutput (Graph)
variable {H : Type} {V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors H V}

def marked {t : ClockTree} (label : Site t→Option H) (x : Site t) : Option (Site t) :=
  (label x).map (fun _ => x)

def resolve {t : ClockTree} (label : Site t→Option H) (seed : H) (x : Site t) := (label x).getD seed

private def ix (t : ClockTree) (label : Site t→A) (x : Site t) : Fin (listed t label).length :=
  ⟨rank x,by rw [NativeColdLeaves.size];exact OrderedCuts.rank_lt x⟩

private def point (t : ClockTree) (label : Site t→A) (i : Fin (listed t label).length) : Site t :=
  NativeColdLeaves.decode t ⟨i.val,by simpa only [NativeColdLeaves.size] using i.isLt⟩

private def move (t : ClockTree) (from_ : Site t→A) (to_ : Site t→B)
    (i : Fin (listed t from_).length) : Fin (listed t to_).length :=
  ⟨i.val,by simpa only [NativeColdLeaves.size] using i.isLt⟩

private theorem entry (t : ClockTree) (label : Site t→A) (i : Fin (listed t label).length) :
    (listed t label).get i=label (point t label i) := by
  have seen := NativeColdLeaves.reads t label (point t label i)
  have num : rank (point t label i)=i.val := NativeColdLeaves.numbered t ⟨i.val,by simpa only [NativeColdLeaves.size] using i.isLt⟩
  let j : Fin (listed t label).length := ⟨rank (point t label i),by rw [NativeColdLeaves.size];exact OrderedCuts.rank_lt _⟩
  have same : j=i := Fin.ext num
  exact (congrArg (listed t label).get same.symm).trans seen

variable (t : ClockTree) (page : Site t→Option H) (seed : H) (road : ∀a b,Quote G pts a b)
local notation "raw" => listed t page
local notation "marks" => marked page
local notation "stamped" => listed t marks
local notation "S" => sheet seed raw road

def date (x : Site t) := (S).times.get (ix t page x).succ

def distance (x y : Site t) : ℝ≥0 :=
  ⟨|date t page seed road x-date t page seed road y|,abs_nonneg _⟩

theorem triangle (x y z : Site t) :
    distance t page seed road x z≤distance t page seed road x y+distance t page seed road y z := by
  change |date t page seed road x-date t page seed road z|≤ |date t page seed road x-date t page seed road y|+|date t page seed road y-date t page seed road z|
  exact abs_sub_le _ _ _

private theorem identify {x : Site t} (i : Fin (stamped).length) (read : (stamped).get i=some x) :
    ∃a,page x=some a ∧ i.val=rank x := by
  have found := (entry t marks i).symm.trans read
  obtain ⟨a,at_,same⟩ := Option.map_eq_some_iff.mp found
  change point t marks i=x at same
  subst x
  exact ⟨a,at_,(NativeColdLeaves.numbered t ⟨i.val,by simpa only [NativeColdLeaves.size] using i.isLt⟩).symm⟩

private theorem bare_gap (i j : Fin (stamped).length) (empty : NativeMixedGapRead.Gap stamped i j) :
    NativeMixedGapRead.Gap raw (move t marks page i) (move t marks page j) := by
  refine ⟨empty.1,?_⟩
  intro k left right
  have gap := empty.2 (move t page marks k) left right
  rw [entry] at gap ⊢
  change (page (point t page k)).map (fun _ => point t page k)=none at gap
  cases found : page (point t page k) with
  | none => rfl
  | some a => rw [found] at gap;contradiction

theorem consecutive (zero : ∀a,(road a a).amount=0) (e : ℝ×Site t×Site t)
    (hit : e∈edges t marks) :
    distance t page seed road e.2.1 e.2.2=
      (road (resolve page seed e.2.1) (resolve page seed e.2.2)).amount := by
  have present : e.2∈((stamped).filterMap id).zip ((stamped).filterMap id).tail := by
    change e.2∈(names t marks).zip (names t marks).tail
    rw [←NativeAdjacentBoundaries.partition]
    exact List.mem_map.mpr ⟨e,hit,rfl⟩
  obtain ⟨i,j,one,two,empty⟩ := NativeMixedJobBoundaries.gap stamped _ _ present
  obtain ⟨a,atA,numberA⟩ := identify t page i one
  obtain ⟨b,atB,numberB⟩ := identify t page j two
  have ni : move t marks page i=ix t page e.2.1 := Fin.ext numberA
  have nj : move t marks page j=ix t page e.2.2 := Fin.ext numberB
  have first : (raw).get (move t marks page i)=some a := by rw [ni];exact (NativeColdLeaves.reads ..).trans atA
  have last : (raw).get (move t marks page j)=some b := by rw [nj];exact (NativeColdLeaves.reads ..).trans atB
  have bought := NativeMixedGapRead.amount seed raw road _ _ first last (bare_gap t page i j empty) (zero a)
  rw [ni,nj] at bought
  rw [show resolve page seed e.2.1=a from by simp [resolve,atA],
    show resolve page seed e.2.2=b from by simp [resolve,atB]]
  apply NNReal.coe_injective
  exact bought

private theorem relabeled {A B : Type} (f : A→B) (fee : B→B→ℝ≥0) (label : Site t→Option A) :
    cost (fun x y => fee (f x) (f y)) t label=cost fee t (fun x => (label x).map f) := by
  simp only [cost,←NativeAssignedAnchorShortcuts.map_edges,List.map_map,Function.comp_def]

private theorem priced {A : Type} (label : Site t→Option A) (f g : A→A→ℝ≥0)
    (same : ∀e∈edges t label,f e.2.1 e.2.2=g e.2.1 e.2.2) : cost f t label=cost g t label := by
  unfold cost
  apply congrArg List.sum
  exact List.map_congr_left (fun e hit => congrArg (fun v : ℝ≥0 => v/e.1.toNNReal) (same e hit))

private theorem recover (active : Site t→Option H) (covers : ∀x a,active x=some a → page x=some a) :
    (fun x => (marked active x).map (resolve page seed))=active := by
  funext x
  cases found : active x with
  | none => simp [marked,found]
  | some a => simp [marked,resolve,found,covers x a found]

theorem completed (zero : ∀a,(road a a).amount=0) :
    cost (distance t page seed road) t marks=cost (fun a b => (road a b).amount) t page := by
  calc
    _=cost (fun x y => (road (resolve page seed x) (resolve page seed y)).amount) t marks :=
      priced t marks _ _ (consecutive t page seed road zero)
    _=_ := (relabeled t (resolve page seed) (fun a b => (road a b).amount) marks).trans
      (congrArg (cost (fun a b => (road a b).amount) t) (recover t page seed page (fun _ _ h => h)))

variable [DecidableEq H] (base : ∀a b,Quote G pts a b) (slot : H→Nat)
local notation "read" => reader S slot base

theorem callback (x y : Site t) (a b : H) (one : page x=some a) (two : page y=some b)
    (ia : slot a=rank x) (ib : slot b=rank y) :
    (read a b).amount=distance t page seed road x y := by
  have index (u : Site t) (h : H) (same : slot h=rank u) : pos S slot h=(ix t page u).succ := by
    apply Fin.ext
    change min (slot h+1) (raw).length=rank u+1
    rw [same]
    exact min_eq_left (Nat.succ_le_of_lt (ix t page u).isLt)
  have mark (u : Site t) (a : H) (on : page u=some a) (same : slot a=rank u) :
      (S).labels.get (pos S slot a)=a := by
    rw [index u a same]
    change (stops seed raw).get (ix t page u).succ=a
    rw [NativeMixedGapRead.step,show (raw).get (ix t page u)=some a from (NativeColdLeaves.reads ..).trans on]
    rfl
  rw [NativeRetimeMixedService.valid S slot base a b (mark _ _ one ia) (mark _ _ two ib)]
  apply NNReal.coe_injective
  change |(S).times.get (pos S slot a)-(S).times.get (pos S slot b)|=_
  rw [index x a ia,index y b ib]
  rfl

theorem weighted (shape : BarrierOrder.HeightOrdered t) (widths : CompleteNativeGrid.PositiveWidths t)
    (zero : ∀a,(road a a).amount=0) (active : Site t→Option H)
    (covers : ∀x a,active x=some a → page x=some a)
    (registered : ∀x a,active x=some a → slot a=rank x) :
    cost (fun a b => (read a b).amount) t active≤cost (fun a b => (road a b).amount) t page := by
  have extend (x k : Site t) (old : marked active x=some k) : marks x=some k := by
    obtain ⟨a,hit,rfl⟩ := Option.map_eq_some_iff.mp old
    simp [marked,covers x a hit]
  calc
    _=cost (fun x y => (read (resolve page seed x) (resolve page seed y)).amount) t (marked active) := by
      exact ((relabeled t (resolve page seed) (fun a b => (read a b).amount) (marked active)).trans
        (congrArg (cost (fun a b => (read a b).amount) t) (recover t page seed active covers))).symm
    _=cost (distance t page seed road) t (marked active) := by
      apply priced
      intro e seen
      obtain ⟨x,y,hi,hj,_⟩ := NativeAssignedAnchorShortcuts.edge_sites t (marked active) e seen
      obtain ⟨a,left,ex⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨b,right,ey⟩ := Option.map_eq_some_iff.mp hj
      change x=e.2.1 at ex
      change y=e.2.2 at ey
      rw [←ex,←ey]
      have one := covers _ _ left
      have two := covers _ _ right
      rw [show resolve page seed x=a from by simp [resolve,one],
        show resolve page seed y=b from by simp [resolve,two]]
      exact callback t page seed road base slot x y a b one two (registered _ _ left) (registered _ _ right)
    _≤cost (distance t page seed road) t marks :=
      NativeAssignedAnchorShortcuts.completed _ (triangle t page seed road) t shape widths (marked active) marks extend
    _=_ := completed t page seed road zero

end UndirectedSSSP.NativeAssignedMixedAnchorSheet
