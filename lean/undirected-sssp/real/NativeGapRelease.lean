import NativeClockGaps

/-! Registered adjacent representatives are addressed by their original
consecutive child indices. A first child opening sends to the two still
unopened neighbors, using their individual path certificates. Actual
messages, coordinate gaps and probe credits are billed at that opening. -/

noncomputable section
namespace UndirectedSSSP.NativeGapRelease

open scoped NNReal BigOperators
open NativeClockGaps (Leg Anchors)
open NativeClockMachine (Frame)
open NativePhysicalCalendar (State)
open NativeLocalCursor (Grid)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Children (G : Graph V ℝ≥0 I) (points : Anchors A V) (m : Nat) where
  anchor : Vector A (m+1)
  reserve : Vector ℝ (m+1)
  nonnegative : ∀i,0≤reserve.get i
  between : ∀ (e : Fin m), Leg G points (anchor.get e.castSucc) (anchor.get e.succ)

variable {G : Graph V ℝ≥0 I} {points : Anchors A V}
variable (c : Children G points m)

structure Send (i : Fin (m+1)) where
  target : Fin (m+1)
  gap : Leg G points (c.anchor.get i) (c.anchor.get target)

def before : (i : Fin (m+1)) → Option (Send c i) :=
  Fin.cases none (fun e => some ⟨e.castSucc,(c.between e).back⟩)

def after : (i : Fin (m+1)) → Option (Send c i) :=
  Fin.lastCases none (fun e => some ⟨e.succ,c.between e⟩)

def available {i} (opened : Vector Bool (m+1)) (request : Option (Send c i)) :=
  request.filter (fun x => !opened.get x.target)

def issued (opened : Vector Bool (m+1)) (i : Fin (m+1)) : List (Send c i) :=
  if opened.get i then [] else
    (available c opened (before c i)).toList++(available c opened (after c i)).toList

def mark (opened : Vector Bool (m+1)) (i : Fin (m+1)) := opened.set i.val true i.isLt

structure StateAt (A T : Type*) (tree : MarkTree.Tree ℝ) (m : Nat) where
  physical : State A T tree
  opened : Vector Bool (m+1)

def release [DecidableEq A] {tree : MarkTree.Tree ℝ} {w : ℝ} (p : Frame w) (i : Fin (m+1)) (z : ℝ)
    (s : StateAt A T tree m) : StateAt A T tree m :=
  let sends := issued c s.opened i
  ⟨sends.foldl (fun t q => NativeClockGaps.install t (c.anchor.get q.target) p z (c.reserve.get i) q.gap.cost) s.physical,
    mark s.opened i⟩

theorem once [DecidableEq A] {tree : MarkTree.Tree ℝ} {w : ℝ} (p : Frame w) (i : Fin (m+1)) (z : ℝ)
    (s : StateAt A T tree m) :
    (release c p i z s).opened.get i=true ∧ issued c (release c p i z s).opened i=[] := by
  have read : (mark s.opened i).get i = true := Vector.getElem_set_self i.isLt
  exact ⟨read,by simp [release,issued,read]⟩

private theorem request_le {B : Type*} (p : B → Bool) (val : B → ℝ) (nn : ∀ x,0≤val x) (o : Option B) :
    (((o.filter p).toList.map val).sum)≤(o.map val).getD 0 := by
  cases o with
  | none => simp
  | some x => cases h : p x <;> simp [Option.filter,h,nn]

def fee {i} (w : ℝ) (q : Send c i) := c.reserve.get i+q.gap.cost+2*w

def allowance (w : ℝ) (i : Fin (m+1)) :=
  ((before c i).map (fee c w)).getD 0+((after c i).map (fee c w)).getD 0

def bank (w : ℝ) (opened : Vector Bool (m+1)) :=
  ∑ i : Fin (m+1),if opened.get i then 0 else allowance c w i

private theorem paid (w : ℝ) (positive : 0<w) (opened : Vector Bool (m+1)) (i : Fin (m+1)) :
    ((issued c opened i).map (fee c w)).sum+bank c w (mark opened i)≤bank c w opened := by
  have nn (q : Send c i) : 0≤fee c w q := by
    have gap : 0≤q.gap.cost := add_nonneg q.gap.horizontal.coe_nonneg q.gap.vertical.coe_nonneg
    unfold fee;linarith [c.nonnegative i]
  have atI : (mark opened i).get i=true := Vector.getElem_set_self i.isLt
  have same (x : Fin (m+1)) (different : x≠i) : (mark opened i).get x=opened.get x :=
    Vector.getElem_set_ne i.isLt x.isLt (fun eq => different (Fin.ext eq.symm))
  have old := Finset.sum_erase_add (Finset.univ : Finset (Fin (m+1)))
    (fun x => if opened.get x then (0:ℝ) else allowance c w x) (Finset.mem_univ i)
  have fresh := Finset.sum_erase_add (Finset.univ : Finset (Fin (m+1)))
    (fun x => if (mark opened i).get x then (0:ℝ) else allowance c w x) (Finset.mem_univ i)
  have outside : (∑ x∈Finset.univ.erase i,if (mark opened i).get x then (0:ℝ) else allowance c w x)=
      ∑ x∈Finset.univ.erase i,if opened.get x then 0 else allowance c w x :=
    Finset.sum_congr rfl fun x mem => by rw [same x (Finset.mem_erase.mp mem).1]
  unfold bank
  rw [←old,←fresh,outside,atI,ite_eq_left rfl,add_zero]
  cases was : opened.get i with
  | true => simp [issued,was]
  | false =>
    have l := request_le (fun q : Send c i => !opened.get q.target) (fee c w) nn (before c i)
    have r := request_le (fun q : Send c i => !opened.get q.target) (fee c w) nn (after c i)
    simp only [issued,was,Bool.false_eq_true,↓reduceIte,List.map_append,List.sum_append,available,allowance]
    linarith

/-- Every actual emitted neighbor message inherits the cost of its own
gap. Empty requests, repeated openings and already opened neighbors are
included in the same accounting. -/
theorem released {w : ℝ} (p : Frame w) (i : Fin (m+1)) (z : ℝ) (inside : p.slice.Contains z)
    (opened : Vector Bool (m+1)) :
    let probes := fun q : Send c i =>
      NativeLocalCursor.credit (⟨w,p.positive,NativeClockGaps.quote p z (c.reserve.get i) q.gap.cost⟩ : Grid)
        (some (p.nominal+w))
    ((((issued c opened i).map probes).sum:Nat):ℝ)*w+bank c w (mark opened i)≤bank c w opened := by
  let probe := fun q : Send c i => NativeLocalCursor.credit
    (⟨w,p.positive,NativeClockGaps.quote p z (c.reserve.get i) q.gap.cost⟩ : Grid) (some (p.nominal+w))
  have total (xs : List (Send c i)) : (((xs.map probe).sum:Nat):ℝ)*w≤(xs.map (fee c w)).sum := by
    induction xs with
    | nil => simp
    | cons q tail ih =>
      have b := NativeClockGaps.bridge_credit q.gap p inside (c.nonnegative i)
      change (probe q:ℝ)*w≤fee c w q at b
      simpa [add_mul] using add_le_add b ih
  exact (add_le_add_left (total (issued c opened i)) _).trans (by simpa [add_comm] using paid c w p.positive opened i)

def leftGap (c : Children G points m) : Fin (m+1) → ℝ := Fin.cases 0 (fun e => (c.between e).cost)
def rightGap (c : Children G points m) : Fin (m+1) → ℝ := Fin.lastCases 0 (fun e => (c.between e).cost)

private theorem individual (w : ℝ) (positive : 0<w) (i : Fin (m+1)) :
    allowance c w i≤2*(c.reserve.get i+2*w)+leftGap c i+rightGap c i := by
  have left : ((before c i).map (fee c w)).getD 0≤c.reserve.get i+2*w+leftGap c i := by
    refine Fin.cases ?_ (fun e => ?_) i
    · simp only [before,Fin.cases_zero,Option.map_none,Option.getD_none,leftGap]
      simp
      linarith [c.nonnegative 0]
    · simp [before,fee,leftGap,NativeClockGaps.Leg.back,NativeClockGaps.Leg.cost];ring_nf; rfl
  have right : ((after c i).map (fee c w)).getD 0≤c.reserve.get i+2*w+rightGap c i := by
    refine Fin.lastCases ?_ (fun e => ?_) i
    · simp only [after,Fin.lastCases_last,Option.map_none,Option.getD_none,rightGap]
      simp
      linarith [c.nonnegative (Fin.last m)]
    · simp [after,fee,rightGap];ring_nf;rfl
  unfold allowance
  linarith

/-- Across any sequence of first activations the initial bank contains
each actual consecutive gap at most twice, independent of their order. -/
theorem initial_budget (w : ℝ) (positive : 0<w) :
    bank c w (Vector.replicate (m+1) false)≤2*(∑i : Fin (m+1), (c.reserve.get i+2*w))+
      2*(∑e : Fin m,(c.between e).cost) := by
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => individual c w positive i)
  have l : (∑i : Fin (m+1),leftGap c i)=∑e : Fin m,(c.between e).cost := by
    have split : (Finset.univ : Finset (Fin (m+1)))=insert 0 (Finset.univ.image Fin.succ) := by
      ext i
      refine Fin.cases ?_ (fun e => ?_) i <;> simp
    have away : (0 : Fin (m+1))∉Finset.univ.image Fin.succ := by simp
    rw [split,Finset.sum_insert away,Finset.sum_image (fun _ _ _ _ eq => Fin.succ_injective _ eq)]
    simp [leftGap]
  have r : (∑i : Fin (m+1),rightGap c i)=∑e : Fin m,(c.between e).cost := by
    have split : (Finset.univ : Finset (Fin (m+1)))=insert (Fin.last m) (Finset.univ.image Fin.castSucc) := by
      ext i
      refine Fin.lastCases ?_ (fun e => ?_) i <;> simp
    have away : Fin.last m∉Finset.univ.image Fin.castSucc := by
      intro mem
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
      exact Fin.castSucc_ne_last i eq
    rw [split,Finset.sum_insert away,Finset.sum_image (fun _ _ _ _ eq => Fin.castSucc_injective _ eq)]
    simp [rightGap]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,l,r] at bound
  unfold bank
  simp only [show ∀ i : Fin (m+1),(Vector.replicate (m+1) false).get i=false from fun i => Vector.getElem_replicate i.isLt,
    Bool.false_eq_true,↓reduceIte]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  linarith

end UndirectedSSSP.NativeGapRelease
