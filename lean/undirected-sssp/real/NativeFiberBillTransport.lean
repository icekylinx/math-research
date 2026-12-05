import NativeMountedShellCharges
import NativeFiberRefinement

/-! Expanding a marked physical site into a fiber of equal coordinates
preserves its entire width-weighted adjacent bill, even when the graft
builder caps every subtree at its parent. -/
noncomputable section
set_option maxHeartbeats 1100000
namespace UndirectedSSSP.NativeFiberBillTransport
open NativeCappedForest (ClockTree cap capSite graft inject)
open NativeAdjacentBoundaries (edges boundary)
open NativeReserveMetricBounds (names)
open MarkTree (Site)
open OrderedCuts (Hierarchy Below)
variable {A : Type*}

def pay (fee : ℝ→A×A→ℝ) (t : ClockTree) (obs : Site t→Option A) :=
  ((edges t obs).map (fun e => fee e.1 e.2)).sum

theorem fork (fee : ℝ→A×A→ℝ) (l r : ClockTree) (h : ℝ) (obs : Site (.join l h r)→Option A) :
    pay fee (.join l h r) obs=pay fee l (obs ∘ Site.left)+
      ((boundary (names l (obs ∘ Site.left)) (names r (obs ∘ Site.right))).map (fee h)).sum+
      pay fee r (obs ∘ Site.right) := by simp only [pay,edges,List.map_append,List.sum_append,List.map_map,Function.comp_def]

theorem capNames (h : ℝ) (t : ClockTree) (obs : Site (cap h t)→Option A) :
    names (cap h t) obs=names t (obs ∘ capSite h) := by
  induction t with
  | vertex => rfl
  | join l w r il ir =>
    have sub (l r : ClockTree) (w : ℝ) (m : Site (.join l w r)→Option A) :
        names (.join l w r) m=names l (m ∘ Site.left)++names r (m ∘ Site.right) := List.filterMap_append
    change names (.join (cap h l) (min h w) (cap h r)) obs=_
    erw [sub (cap h l) (cap h r) (min h w) obs,sub l r w,il,ir]
    rfl

theorem capPay (fee : ℝ→A×A→ℝ) (h : ℝ) (t : ClockTree) (obs : Site (cap h t)→Option A) :
    pay fee (cap h t) obs=pay (fun w => fee (min h w)) t (obs ∘ capSite h) := by
  induction t with
  | vertex => rfl
  | join l w r il ir =>
    change pay fee (.join (cap h l) (min h w) (cap h r)) obs=_
    erw [fork fee (cap h l) (cap h r) (min h w) obs,fork _ l r w,il,ir,capNames,capNames]
    rfl

theorem units (h : ℝ) (t : ClockTree) (small : Below h t) (obs : Site t→Option A) (e) (found : e∈edges t obs) : e.1≤h := by
  induction t with
  | vertex => contradiction
  | join l w r il ir =>
    rcases List.mem_append.mp found with found|found
    · rcases List.mem_append.mp found with found|found
      · exact il small.2.1 _ found
      · obtain ⟨xy,_,rfl⟩ := List.mem_map.mp found;exact small.1
    · exact ir small.2.2 _ found

theorem under (fee : ℝ→A×A→ℝ) (h : ℝ) (t : ClockTree) (small : Below h t) (obs : Site t→Option A) :
    pay (fun w => fee (min h w)) t obs=pay fee t obs := by
  apply congrArg List.sum
  exact List.map_congr_left (fun e found => congrArg (fun w => fee w e.2) (min_eq_right (units h t small obs e found)))

structure Equivalent (xs ys : List A) : Prop where
  first : xs.head?=ys.head?
  last : xs.getLast?=ys.getLast?

theorem Equivalent.append {a b c d : List A} (L : Equivalent a b) (R : Equivalent c d) : Equivalent (a++c) (b++d) :=
  ⟨by simp only [List.head?_append,L.first,R.first],by simp only [List.getLast?_append,L.last,R.last]⟩

theorem Equivalent.boundary {a b c d : List A} (L : Equivalent a b) (R : Equivalent c d) : boundary a c=boundary b d := by
  simp only [NativeAdjacentBoundaries.boundary,L.last,R.first]

def Constant (v : Option A) (xs : List A) := xs.head?=v ∧ ∀x∈xs,some x=v

theorem constantEnds {a : Option A} {xs : List A} (same : Constant a xs) : Equivalent xs a.toList := by
  obtain ⟨hd,atAll⟩ := same
  cases hs : xs.getLast? with
  | none =>
    have empty : xs=[] := List.getLast?_eq_none_iff.mp hs
    subst xs
    cases hd
    constructor <;> rfl
  | some y =>
    have mem := List.mem_of_mem_getLast? (show y∈xs.getLast? from hs)
    rw [←atAll y mem] at hd ⊢
    exact ⟨hd,hs⟩

private theorem constantPay (fee : ℝ→A×A→ℝ) (free : ∀u a,fee u (a,a)=0) (t : ClockTree)
    (obs : Site t→Option A) (a : Option A) (same : Constant a (names t obs)) : pay fee t obs=0 := by
  apply List.sum_eq_zero
  intro v hit
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp hit
  have both : e.2∈(names t obs).zip (names t obs).tail :=
    (NativeAdjacentBoundaries.partition t obs) ▸ List.mem_map.mpr ⟨e,found,rfl⟩
  have x := same.2 e.2.1 ((List.of_mem_zip both).1)
  have y := same.2 e.2.2 (List.mem_of_mem_tail ((List.of_mem_zip both).2))
  have eq := Option.some.inj (x.trans y.symm)
  change fee e.1 (e.2.1,e.2.2)=0
  rw [←eq];exact free _ _

theorem actual (t : ClockTree) (inside : Site t→ClockTree) (shape : Hierarchy t)
    (mark : Site t→Option A) (obs : Site (graft t inside)→Option A)
    (local_ : ∀x,Constant (mark x) (names (inside x) (obs ∘ inject inside x)))
    (fee : ℝ→A×A→ℝ) (free : ∀u a,fee u (a,a)=0) :
    Equivalent (names (graft t inside) obs) (names t mark) ∧ pay fee (graft t inside) obs=pay fee t mark := by
  induction t generalizing fee with
  | vertex x =>
    have empty := constantPay fee free _ _ _ (local_ (.vertex x))
    have stem := constantEnds (local_ (.vertex x))
    cases h : mark (.vertex x) <;> simp [names,NativeColdLeaves.listed,h] at stem ⊢ <;> exact ⟨stem,empty⟩
  | join l w r il ir =>
    let L := fun x : Site l => inside (.left x)
    let R := fun x : Site r => inside (.right x)
    let obsL := fun x : Site (graft l L) => obs (.left (capSite w x))
    let obsR := fun x : Site (graft r R) => obs (.right (capSite w x))
    let priced := fun u => fee (min w u)
    have ⟨hdL,billL⟩ := il L shape.2.2.1 (mark ∘ Site.left) obsL (fun x => local_ (.left x)) priced (fun u => free _)
    have ⟨hdR,billR⟩ := ir R shape.2.2.2 (mark ∘ Site.right) obsR (fun x => local_ (.right x)) priced (fun u => free _)
    have wL : names (cap w (graft l L)) (obs ∘ Site.left)=names (graft l L) obsL := capNames ..
    have wR : names (cap w (graft r R)) (obs ∘ Site.right)=names (graft r R) obsR := capNames ..
    have eL : Equivalent (names (cap w (graft l L)) (obs ∘ Site.left)) (names l (mark ∘ Site.left)) := wL ▸ hdL
    have eR : Equivalent (names (cap w (graft r R)) (obs ∘ Site.right)) (names r (mark ∘ Site.right)) := wR ▸ hdR
    constructor
    · have joined (l r : ClockTree) (u : ℝ) (m : Site (.join l u r)→Option A) :
          names (.join l u r) m=names l (m ∘ Site.left)++names r (m ∘ Site.right) := List.filterMap_append
      change Equivalent (names (.join (cap w (graft l L)) w (cap w (graft r R))) obs) _
      erw [joined _ _ _ obs,joined l r w mark];exact eL.append eR
    · change pay fee (.join (cap w (graft l L)) w (cap w (graft r R))) obs=_
      erw [fork fee _ _ _ obs,fork _ l r w mark,eL.boundary eR,capPay,capPay]
      change pay priced (graft l L) obsL+_+pay priced (graft r R) obsR=_
      rw [billL,billR,under fee w l shape.1,under fee w r shape.2.1]

theorem namesJoin (l r : ClockTree) (w : ℝ) (tag : Site (.join l w r)→Option A) :
    names (.join l w r) tag=names l (tag ∘ Site.left)++names r (tag ∘ Site.right) := List.filterMap_append

theorem namesMap {B : Type*} (f : A→B) (t : ClockTree) (obs : Site t→Option A) :
    names t (fun x => (obs x).map f)=(names t obs).map f := by
  induction t with
  | vertex b => cases h : obs (.vertex b) <;> simp [names,NativeColdLeaves.listed,h]
  | join l w r il ir =>
    rw [namesJoin l r w (fun x => (obs x).map f),namesJoin l r w obs,List.map_append]
    exact congrArg₂ List.append (il (obs ∘ Site.left)) (ir (obs ∘ Site.right))

theorem payMap {B : Type*} (f : A→B) (fee : ℝ→B×B→ℝ) (t : ClockTree) (obs : Site t→Option A) :
    pay fee t (fun x => (obs x).map f)=pay (fun w xy => fee w (f xy.1,f xy.2)) t obs := by
  have endpoints (l r : List A) : boundary (l.map f) (r.map f)=(boundary l r).map (fun xy => (f xy.1,f xy.2)) := by
    simp only [boundary,List.head?_map,List.getLast?_map]
    cases l.getLast? <;> cases r.head? <;> rfl
  induction t with
  | vertex => rfl
  | join l w r il ir =>
    rw [fork fee l r w,fork _ l r w obs]
    change pay fee l (fun x => (obs (.left x)).map f)+((boundary (names l (fun x => (obs (.left x)).map f))
      (names r (fun x => (obs (.right x)).map f))).map (fee w)).sum+pay fee r (fun x => (obs (.right x)).map f)=_
    erw [il (obs ∘ Site.left),ir (obs ∘ Site.right),namesMap,namesMap,endpoints,List.map_map]
    rfl

theorem named {t : ClockTree} (obs : Site t→Option A) (a : A) : a∈names t obs ↔ ∃x,obs x=some a := by
  constructor
  · intro present
    obtain ⟨off,inside,h⟩ := List.mem_filterMap.mp present
    change off=some a at h
    obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp inside
    let j : Fin (OrderedCuts.rank.lpack t) := ⟨i,by rwa [NativeColdLeaves.size] at hi⟩
    let x := NativeColdLeaves.decode t j
    have num : OrderedCuts.rank x=i := NativeColdLeaves.numbered _ j
    have atX := NativeColdLeaves.reads t obs x
    simp only [num] at atX
    exact ⟨x,atX.symm.trans (read.trans h)⟩
  · rintro ⟨x,eq⟩
    apply List.mem_filterMap.mpr
    exact ⟨obs x,NativeColdLeaves.reads t obs x ▸ List.getElem_mem _,eq⟩

end UndirectedSSSP.NativeFiberBillTransport
