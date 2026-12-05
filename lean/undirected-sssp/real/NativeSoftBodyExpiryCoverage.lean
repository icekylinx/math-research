import NativeSoftBodyExpiryDonors

/-! Exact membership of a fixed-cut donor across both physical batches.
A later offer below the fixed cut is either already marked or transferred
at that offer. Every qualifying original handle is consequently reported. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyExpiryCoverage
open NativeCuts (Cut)
open NativeDonorBank (Bin Local)
open NativeSoftBodyLiveTransfer (rule)
open HeapDonorOccurrence (Opened Holds)
open HandledHeap (liveSet)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

private theorem now (test : ℝ→Bool) (down : HeapThresholdReport.Downward test)
    (s : Opened n ℝ) {active : Finset (Fin n)} (h : Holds s test active)
    (x : Fin n) (k : ℝ) (live : x∈active) (yes : test k=true) :
    x∈s.cleanup ∨ (HeapDonorOccurrence.offer test s x k).moved=some (x,k) := by
  cases mark : s.marked.get x with
  | true => exact .inl ((h.bits x).mp mark)
  | false =>
    have listed : x∈liveSet s.donor.forest := h.members.symm ▸ live
    have on : s.donor.forest.live.get x=true := by simpa [liveSet] using listed
    obtain ⟨old,read⟩ := (h.valid.keyLive x).mp on
    have outside := h.outside x old read
    have cheaper : k<old := by
      by_contra no
      have inside := down old k (le_of_not_gt no) yes
      rw [outside] at inside
      contradiction
    exact .inr (by simp [HeapDonorOccurrence.offer,mark,read,cheaper,yes])

private theorem later (test : ℝ→Bool) (down : HeapThresholdReport.Downward test)
    (s : Opened n ℝ) {active : Finset (Fin n)} (h : Holds s test active)
    (xs : List (Fin n × ℝ)) (x : Fin n) (k : ℝ) (live : x∈active)
    (written : (x,k)∈xs) (yes : test k=true) :
    x∈s.cleanup ∨ x∈(HeapDonorOccurrence.updates test s xs).moves.map Prod.fst := by
  induction xs generalizing s with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨i,v⟩ := a
    let edit := HeapDonorOccurrence.offer test s i v
    let rest := HeapDonorOccurrence.updates test edit.opened xs
    change x∈s.cleanup ∨ x∈(edit.moved.toList++rest.moves).map Prod.fst
    rw [List.map_append]
    rcases List.mem_cons.mp written with first|tail
    · have hi : i=x := (congrArg Prod.fst first).symm
      have hv : v=k := (congrArg Prod.snd first).symm
      subst i
      subst v
      rcases now test down s h x k live yes with found|found
      · exact .inl found
      · exact .inr (List.mem_append_left _ (by simp [edit,found]))
    · obtain ⟨new,notes,_⟩ := HeapDonorOccurrence.offer_step h i v
      rcases ih edit.opened new tail with stamped|found
      · rw [show edit.opened.cleanup=edit.moved.toList.map Prod.fst++s.cleanup from notes] at stamped
        rcases List.mem_append.mp stamped with current|old
        · exact .inr (List.mem_append_left _ current)
        · exact .inl old
      · exact .inr (List.mem_append_right _ found)

def Due (b : Bin n ℝ) (cap : Cut ℝ) (xs : List (Fin n × ℝ)) (x : Fin n) : Prop :=
  ∃old,b.donor.key.get x=some old ∧
    (cap.Admits old ∨ ∃v,(x,v)∈xs ∧ cap.Admits v)

theorem exact_batch (b : Bin n ℝ) (ok : Local b) (cap : Cut ℝ) (xs : List (Fin n × ℝ)) (x : Fin n) :
    x∈(NativeSoftBodyOpenOccurrence.expire
      (NativeSoftBodyOpenOccurrence.feed (NativeSoftBodyOpenOccurrence.begin_ b (rule cap)) xs)).released ↔
      Due b cap xs x := by
  let test := rule cap
  have down : HeapThresholdReport.Downward test := by
    intro u v le passed
    exact (NativeSoftBodyExpiryDonors.admitted cap u).mpr
      (cap.downward le ((NativeSoftBodyExpiryDonors.admitted cap v).mp passed))
  let first := HeapDonorOccurrence.start b.count b.donor test b.marks
  let active := liveSet b.donor.forest \ first.released.toFinset
  let mid := HeapDonorOccurrence.updates test first.opened xs
  have seed := HeapDonorOccurrence.start_holds ok.valid ok.cert down b.count ok.count.le b.marks ok.free
  constructor
  · intro found
    obtain ⟨v,attained,inside⟩ := NativeSoftBodyExpiryDonors.released b ok cap xs x found
    have all_ := NativeSoftBodyOpenOccurrence.account b ok test down xs
    have mem := all_.2.1 (List.mem_toFinset.mpr found)
    have on : b.donor.forest.live.get x=true := by simpa [liveSet] using mem
    obtain ⟨old,key⟩ := (ok.valid.keyLive x).mp on
    refine ⟨old,key,?_⟩
    rcases attained with initial|later_
    · rw [key] at initial
      exact .inl ((Option.some.inj initial).symm ▸ inside)
    · exact .inr ⟨v,later_,inside⟩
  · rintro ⟨old,stored,accepted⟩
    rw [NativeSoftBodyOpenOccurrence.matched]
    change x∈first.released++mid.moves.map Prod.fst
    by_cases taken : x∈first.released
    · exact List.mem_append_left _ taken
    · rcases accepted with initially|⟨v,written,late⟩
      · exact (taken ((seed.2.2 x).mpr ⟨old,stored,(NativeSoftBodyExpiryDonors.admitted cap old).mpr initially⟩)).elim
      · have on := (ok.valid.keyLive x).mpr ⟨old,stored⟩
        have present : x∈liveSet b.donor.forest := by simpa [liveSet] using on
        have remain : x∈active := Finset.mem_sdiff.mpr ⟨present,by simpa using taken⟩
        rcases later test down first.opened seed.1 xs x v remain written
          ((NativeSoftBodyExpiryDonors.admitted cap v).mpr late) with stale|found
        · change x∈([] : List (Fin n)) at stale
          contradiction
        · exact List.mem_append_right _ found

end UndirectedSSSP.NativeSoftBodyExpiryCoverage
