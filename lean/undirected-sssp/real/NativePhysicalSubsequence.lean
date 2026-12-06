import NativeFinishTimeline

/-! Keep a physical subsequence of children when virtual-only subtrees
are removed. Every new adjacency contains every intervening old path.
Its scalar quote needs two stored finish times, and the sum of quotes
over the surviving group does not increase. -/

noncomputable section
set_option maxHeartbeats 900000
namespace UndirectedSSSP.NativePhysicalSubsequence
open scoped NNReal BigOperators
open NativeClockGaps (Leg Anchors)
open NativeGapRelease (Children)
open NativeCertificateTrace (stationary join)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {m k : Nat}
variable (c : Children G pts m)

def steps (a : Fin (m+1)) : (len : Nat) → (room : a.val+len<m+1) →
    Leg G pts (c.anchor.get a) (c.anchor.get ⟨a.val+len,room⟩)
  | 0,_ => stationary _
  | len+1,room =>
    let e : Fin m := ⟨a.val+len,by omega⟩
    join (steps a len (by omega)) (c.between e)

def segment (a b : Fin (m+1)) (before : a≤b) : Leg G pts (c.anchor.get a) (c.anchor.get b) :=
  have index : a.val+(b.val-a.val)=b.val := by change a.val≤b.val at before;omega
  let stop : Fin (m+1) := ⟨a.val+(b.val-a.val),by rw [index];exact b.isLt⟩
  NativeFinishTimeline.transport (steps c a (b.val-a.val) stop.isLt) rfl (congrArg c.anchor.get (Fin.ext index : stop=b))

variable (dates : Vector ℝ (m+1)) (dated : ∀e,(c.between e).cost=dates.get e.castSucc-dates.get e.succ)

include dated in
theorem steps_cost (a : Fin (m+1)) (len : Nat) (room : a.val+len<m+1) :
    (steps c a len room).cost=dates.get a-dates.get ⟨a.val+len,room⟩ := by
  induction len with
  | zero => simp [steps]
  | succ len ih =>
    let e : Fin m := ⟨a.val+len,by omega⟩
    change (join (steps c a len (by omega)) (c.between e)).cost=_
    rw [NativeCertificateTrace.join_cost,ih,dated]
    change dates.get a-dates.get e.castSucc+(dates.get e.castSucc-dates.get e.succ)=dates.get a-dates.get e.succ
    ring

include dated in
theorem cost (a b : Fin (m+1)) (before : a≤b) :
    (segment c a b before).cost=dates.get a-dates.get b := by
  unfold segment
  rw [NativeFinishTimeline.transport_cost,steps_cost c dates dated]
  apply congrArg (fun j => dates.get a-dates.get j)
  apply Fin.ext
  change a.val+(b.val-a.val)=b.val
  change a.val≤b.val at before
  omega

include dated in
theorem decreasing (a b : Fin (m+1)) (before : a≤b) : dates.get b≤dates.get a := by
  have positive := NativeCertificateTrace.nonneg (segment c a b before)
  rw [cost c dates dated] at positive
  linarith

variable (take : Vector (Fin (m+1)) (k+1)) (ordered : StrictMono take.get)

def select : Children G pts k where
  anchor := Vector.ofFn (fun i => c.anchor.get (take.get i))
  reserve := Vector.ofFn (fun i => c.reserve.get (take.get i))
  nonnegative i := by rw [show (Vector.ofFn (fun j => c.reserve.get (take.get j))).get i=c.reserve.get (take.get i) from Vector.getElem_ofFn i.isLt];exact c.nonnegative _
  between e :=
    let a := take.get e.castSucc
    let b := take.get e.succ
    NativeFinishTimeline.transport (segment c a b (ordered (Fin.castSucc_lt_succ (i:=e))).le)
      (show (Vector.ofFn (fun i => c.anchor.get (take.get i))).get e.castSucc=c.anchor.get a from
        Vector.getElem_ofFn e.castSucc.isLt).symm
      (show (Vector.ofFn (fun i => c.anchor.get (take.get i))).get e.succ=c.anchor.get b from
        Vector.getElem_ofFn e.succ.isLt).symm

include dated in
theorem selected_cost (i : Fin k) : ((select c take ordered).between i).cost=
    dates.get (take.get i.castSucc)-dates.get (take.get i.succ) := by
  exact (NativeFinishTimeline.transport_cost ..).trans (cost c dates dated _ _ _)

theorem telescope {z : Nat} (a : Fin (z+1)→ℝ) :
    (∑i : Fin z, (a i.castSucc-a i.succ))=a 0-a (Fin.last z) := by
  have front : (Finset.univ : Finset (Fin (z+1)))=insert 0 (Finset.univ.image Fin.succ) := by
    ext i
    refine Fin.cases ?_ (fun e => ?_) i <;> simp
  have rear : (Finset.univ : Finset (Fin (z+1)))=insert (Fin.last z) (Finset.univ.image Fin.castSucc) := by
    ext i
    refine Fin.lastCases ?_ (fun e => ?_) i <;> simp
  have noFirst : (0 : Fin (z+1))∉Finset.univ.image Fin.succ := by simp
  have noLast : Fin.last z∉Finset.univ.image Fin.castSucc := by simp
  have first : (∑i,a i)=a 0+∑i : Fin z,a i.succ := by
    rw [front,Finset.sum_insert noFirst,Finset.sum_image (fun _ _ _ _ eq => Fin.succ_injective _ eq)]
  have last_ : (∑i,a i)=a (Fin.last z)+∑i : Fin z,a i.castSucc := by
    rw [rear,Finset.sum_insert noLast,Finset.sum_image (fun _ _ _ _ eq => Fin.castSucc_injective _ eq)]
  rw [Finset.sum_sub_distrib]
  linarith

include dated in
theorem budget : (∑i,((select c take ordered).between i).cost)≤(∑e,(c.between e).cost) := by
  simp_rw [selected_cost c dates dated,dated]
  rw [telescope (fun i => dates.get (take.get i)),telescope dates.get]
  have front := decreasing c dates dated 0 (take.get 0) (Fin.zero_le _)
  have rear := decreasing c dates dated (take.get (Fin.last k)) (Fin.last m) (Fin.le_last _)
  linarith

/-- Only two array reads and a subtraction are needed for an individual
skipped-range quotation from the stored dates. -/
def quote (i : Fin k) := dates.get (take.get i.castSucc)-dates.get (take.get i.succ)

include dated in
theorem quote_exact (i : Fin k) : quote dates take i=((select c take ordered).between i).cost :=
  (selected_cost c dates dated take ordered i).symm

end UndirectedSSSP.NativePhysicalSubsequence
