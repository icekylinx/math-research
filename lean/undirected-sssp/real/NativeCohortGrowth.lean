import NativeDonorLedger

/-! Aggregate accounting on the evolving physical route table. A fresh occurrence
prepends its own serial to delivered tickets. Every older nonempty cohort, and its
denominator, therefore already has its final population. -/

namespace UndirectedSSSP.NativeCohortGrowth

open HandledHeap (Site)
open NativeOwnerLedger (Route Hook Stop members unit branches ledger deliver)
open NativeDonorLedger (Fresh number)

variable {n : Nat}

def hist (s : Vector Route n) (x : Site n) := (s.get x).history

def older (word : List Stop) (serial : Nat) : Prop := ∀ a ∈ word, number a < serial

def fee (pool : Finset (Site n)) (s : Vector Route n) (w : List Stop) :=
  (members pool (hist s) w).card * unit pool (hist s) w

private theorem dispatch_stamp (h : Hook n) (x : Site n) (s : Route) :
    (NativeOwnerLedger.dispatch h x s).history=s.history ∨
      ∃ tag, number tag=h.child ∧ (NativeOwnerLedger.dispatch h x s).history=tag::s.history := by
  unfold NativeOwnerLedger.dispatch
  split
  · exact .inl rfl
  · cases row : s.remaining with
    | nil => exact .inr ⟨.ready h.child,rfl,rfl⟩
    | cons a tail =>
      by_cases crosses : a=h.interval ∧ h.readyNow x=false
      · exact .inr ⟨.child h.child,rfl,by simp [crosses]⟩
      · exact .inr ⟨.ready h.child,rfl,by simp [crosses]⟩

theorem stamp (h : Hook n) (unique : h.handles.Nodup) (s : Vector Route n) (x : Site n) :
    hist (deliver s h) x=hist s x ∨ ∃ tag, number tag=h.child ∧ hist (deliver s h) x=tag::hist s x := by
  simp only [hist,NativeDonorLedger.deliver_read h unique]
  by_cases moved : x ∈ h.handles
  · simpa only [moved,↓reduceIte] using dispatch_stamp h x (s.get x)
  · simp [moved]

theorem advance {s : Vector Route n} {pool : Finset (Site n)} (h : Hook n) (unique : h.handles.Nodup)
    (fresh : Fresh s pool h.child) : Fresh (deliver s h) pool (h.child+1) := by
  intro x inside tag present
  change tag ∈ hist (deliver s h) x at present
  rcases stamp h unique s x with same | ⟨latest,new,shift⟩
  · rw [same] at present
    exact (fresh x inside tag present).trans (Nat.lt_succ_self _)
  · rw [shift,List.mem_cons] at present
    rcases present with rfl | old
    · omega
    · exact (fresh x inside tag old).trans (Nat.lt_succ_self _)

private theorem mem_iff (pool : Finset (Site n)) (s : Vector Route n) (w : List Stop) (x : Site n) :
    x ∈ members pool (hist s) w ↔ x∈pool ∧ w <:+ hist s x := by simp [members]

/-- An old branch cannot acquire a new member after its physical transfer. -/
theorem frozen (h : Hook n) (unique : h.handles.Nodup) (s : Vector Route n) (pool : Finset (Site n))
    (w : List Stop) (past : older w h.child) :
    members pool (hist (deliver s h)) w = members pool (hist s) w := by
  ext x
  rw [mem_iff,mem_iff]
  rcases stamp h unique s x with same | ⟨tag,fresh,new⟩
  · rw [same]
  · rw [new,List.suffix_cons_iff]
    have different : w≠tag::hist s x := by
      intro eq
      have late := past tag (eq ▸ List.mem_cons_self)
      omega
    simp [different]

private theorem tailOlder {a w serial} (valid : older (a::w) serial) : older w serial :=
  fun x hx => valid x (List.mem_cons_of_mem a hx)

theorem fee_frozen (h : Hook n) (unique : h.handles.Nodup) (s : Vector Route n) (pool : Finset (Site n))
    (w : List Stop) (past : older w h.child) : fee pool (deliver s h) w=fee pool s w := by
  cases w with
  | nil => simp [fee,unit]
  | cons a w => simp only [fee,unit,frozen h unique s pool (a::w) past,frozen h unique s pool w (tailOlder past)]

private theorem nodes_iff (w path : List Stop) : w ∈ NativeOwnerLedger.nodes path ↔ w≠[] ∧ w <:+ path := by
  induction path with
  | nil => simp [NativeOwnerLedger.nodes]
  | cons x xs ih =>
    simp only [NativeOwnerLedger.nodes,List.mem_cons,ih,List.suffix_cons_iff]
    constructor
    · rintro (rfl | ⟨ne,suffix⟩)
      · exact ⟨by simp,.inl rfl⟩
      · exact ⟨ne,.inr suffix⟩
    · rintro ⟨ne,same | old⟩
      · exact .inl same
      · exact .inr ⟨ne,old⟩

private theorem branches_iff (pool : Finset (Site n)) (s : Vector Route n) (w : List Stop) :
    w∈branches pool (hist s) ↔ w≠[] ∧ (members pool (hist s) w).Nonempty := by
  simp only [branches,Finset.mem_biUnion,List.mem_toFinset,nodes_iff,Finset.Nonempty,mem_iff]
  grind

private theorem zero_fee {pool : Finset (Site n)} {s : Vector Route n} {w : List Stop}
    (out : w ∉ branches pool (hist s)) : fee pool s w=0 := by
  by_cases empty : w=[]
  · simp [fee,empty,unit]
  · have absent : members pool (hist s) w=∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun inhabited => out ((branches_iff ..).mpr ⟨empty,inhabited⟩))
    simp [fee,absent]

private theorem historical {pool : Finset (Site n)} {s : Vector Route n} {serial : Nat} (fresh : Fresh s pool serial)
    {w : List Stop} (exists_ : w∈branches pool (hist s)) : older w serial := by
  obtain ⟨x,belongs⟩ := ((branches_iff ..).mp exists_).2
  obtain ⟨inside,suffix⟩ := (mem_iff ..).mp belongs
  exact fun tag had => fresh x inside tag (suffix.sublist.subset had)

/-- Both terms used by the local donor charge occupy separate, new slots in the
same evolving aggregate ledger. An empty branch contributes zero automatically. -/
theorem growth (h : Hook n) (unique : h.handles.Nodup) (s : Vector Route n) (pool : Finset (Site n))
    (fresh : Fresh s pool h.child) (source : List Stop) :
    let next := deliver s h
    ledger pool (hist s) + fee pool next (.child h.child::source) + fee pool next (.ready h.child::source) ≤
      ledger pool (hist next) := by
  let next := deliver s h
  let prior := branches pool (hist s)
  let after := branches pool (hist next)
  let L := Stop.child h.child :: source
  let R := Stop.ready h.child :: source
  let account := fee pool next
  have notL : L∉prior := by
    intro present
    have lt := historical fresh present (Stop.child h.child) List.mem_cons_self
    exact Nat.lt_irrefl h.child lt
  have notR : R∉prior := by
    intro present
    have lt := historical fresh present (Stop.ready h.child) List.mem_cons_self
    exact Nat.lt_irrefl h.child lt
  have separate : R≠L := by simp [R,L]
  let all := insert R (insert L prior)
  have left : ledger pool (hist s) + account L + account R = all.sum account := by
    rw [show all=insert R (insert L prior) from rfl,
      Finset.sum_insert (by simp [notR,separate]),Finset.sum_insert notL]
    have frozenSum : prior.sum account=ledger pool (hist s) := by
      apply Finset.sum_congr rfl
      intro w used
      exact fee_frozen h unique s pool w (historical fresh used)
    change ledger pool (hist s) + account L + account R = account R + (account L + prior.sum account)
    rw [frozenSum]
    omega
  have included : all∩after ⊆ after := Finset.inter_subset_right
  have bounded := Finset.sum_le_sum_of_subset_of_nonneg (f:=account) included (fun _ _ _ => Nat.zero_le _)
  have erase : (all∩after).sum account = all.sum account := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro w mem absent
    apply zero_fee
    exact fun inside => absent (Finset.mem_inter.mpr ⟨mem,inside⟩)
  exact left.le.trans (erase ▸ bounded)

end UndirectedSSSP.NativeCohortGrowth
