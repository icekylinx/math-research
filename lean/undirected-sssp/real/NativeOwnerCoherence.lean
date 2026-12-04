import NativeCohortGrowth

/-! A single serial allocator suffices for every active route in a body. All live
tickets held by a given owner share one historical path. The proof constructs that
path from actual transfers, so no source words are required by the runner. -/

namespace UndirectedSSSP.NativeOwnerCoherence

open HandledHeap (Site)
open NativeOwnerLedger (Route Hook Stop dispatch deliver)
open NativeDonorLedger (Fresh)
open NativeCohortGrowth (hist)

variable {n : Nat}

structure Coherent (s : Vector Route n) (pool : Finset (Site n)) (serial : Nat) : Prop where
  fresh : Fresh s pool serial
  paths : ∃ path : Nat → List Stop, ∀ x ∈ pool, (s.get x).ready=false →
    (s.get x).owner<serial ∧ hist s x=path (s.get x).owner

theorem initial {g : MarkTree.Tree ℝ} (idx : NativeCutPatches.Index g) (addresses : Site n → MarkTree.Site g)
    (root lo : Nat) (pool : Finset (Site n)) :
    Coherent (NativeOwnerLedger.seed idx addresses root lo) pool (root+1) := by
  have read (x : Site n) :
      (NativeOwnerLedger.seed idx addresses root lo).get x =
        ⟨NativeWarmPaths.lightChildren idx (addresses x) lo,[],root,false⟩ := Vector.getElem_ofFn x.isLt
  exact ⟨by simp [Fresh,read],⟨fun _ => [],by simp [hist,read]⟩⟩

theorem still_active (h : Hook n) (x : Site n) (s : Route) (active : (dispatch h x s).ready=false) :
    (dispatch h x s = s ∧ s.ready=false) ∨
    (s.ready=false ∧ s.owner=h.parent ∧ (dispatch h x s).owner=h.child ∧
      (dispatch h x s).history=.child h.child::s.history) := by
  by_cases retired : s.ready=true
  · simp [dispatch,retired] at active
  have open_ : s.ready=false := Bool.eq_false_iff.mpr retired
  by_cases atOwner : s.owner=h.parent
  · cases row : s.remaining with
    | nil => simp [dispatch,open_,atOwner,row] at active
    | cons a tail =>
      by_cases descend : a=h.interval ∧ h.readyNow x=false
      · exact .inr ⟨open_,atOwner,by simp [dispatch,open_,atOwner,row,descend],by simp [dispatch,open_,atOwner,row,descend]⟩
      · simp [dispatch,open_,atOwner,row,descend] at active
  · exact .inl ⟨by simp [dispatch,open_,atOwner],open_⟩

theorem advance {s : Vector Route n} {pool : Finset (Site n)} (h : Hook n) (unique : h.handles.Nodup)
    (valid : Coherent s pool h.child) : Coherent (deliver s h) pool (h.child+1) := by
  obtain ⟨path,located⟩ := valid.paths
  refine ⟨NativeCohortGrowth.advance h unique valid.fresh,?_,?_⟩
  · exact fun parent => if parent=h.child then .child h.child :: path h.parent else path parent
  · intro x reg active
    rw [NativeDonorLedger.deliver_read h unique] at active
    change ((deliver s h).get x).owner<_ ∧ ((deliver s h).get x).history=_
    rw [NativeDonorLedger.deliver_read h unique]
    by_cases moved : x∈h.handles
    · simp only [moved,↓reduceIte] at active ⊢
      rcases still_active h x _ active with ⟨same,alive⟩ | ⟨alive,owner,here,history⟩
      · obtain ⟨past,word⟩ := located x reg alive
        rw [same]
        exact ⟨by omega,by simpa [hist,past.ne] using word⟩
      · have word := (located x reg alive).2
        simp [here,history,owner] at word ⊢
        exact word
    · simp only [moved,↓reduceIte] at active ⊢
      obtain ⟨past,word⟩ := located x reg active
      exact ⟨by omega,by simpa [hist,past.ne] using word⟩

/-- A donor's parent tag and live ownership suffice to recover the full common
cohort path. The physical donor carries only this tag and its own live count. -/
theorem source {W : Type*} [LinearOrder W] {s : Vector Route n} {pool : Finset (Site n)} {serial : Nat}
    (valid : Coherent s pool serial) (q : HandledHeap.Queue n W) (parent : Nat)
    (residents : ∀ x ∈ HandledHeap.liveSet q.forest, x∈pool ∧ (s.get x).ready=false ∧ (s.get x).owner=parent) :
    ∃ w, NativeDonorLedger.Owns s pool q parent w := by
  obtain ⟨path,located⟩ := valid.paths
  refine ⟨path parent,?_⟩
  intro x inside
  obtain ⟨reg,alive,owner⟩ := residents x inside
  exact ⟨reg,alive,owner,owner ▸ (located x reg alive).2⟩

end UndirectedSSSP.NativeOwnerCoherence
