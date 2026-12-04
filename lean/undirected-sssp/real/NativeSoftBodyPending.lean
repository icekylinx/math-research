import NativeCoalescedReceipts

/-! Direct-address notifications are coalesced separately for each soft
body. Taking one body's list advances its generation in constant time.
A later receipt at that same address can immediately re-register it. -/
namespace UndirectedSSSP.NativeSoftBodyPending
open NativeDonorBank (set read_set)
structure Bank (n b : Nat) where
  stamps : Vector Nat n
  epoch : Vector Nat b
  pending : Vector (List (Fin n)) b

def empty (n b : Nat) : Bank n b := ⟨Vector.replicate n 0,Vector.replicate b 1,Vector.replicate b []⟩

variable (owner : Fin n→Option (Fin b))
structure Good (s : Bank n b) : Prop where
  unique : ∀j,(s.pending.get j).Nodup
  before : ∀i j,owner i=some j → s.stamps.get i≤s.epoch.get j
  marked : ∀i j,i∈s.pending.get j ↔ owner i=some j ∧ s.stamps.get i=s.epoch.get j

theorem empty_good : Good owner (empty n b) := by
  constructor <;> simp [empty,Vector.get]

def offer (s : Bank n b) (i : Fin n) : Bank n b :=
  match owner i with
  | none => s
  | some j =>
    let tag := s.epoch.get j
    if s.stamps.get i=tag then s else
      ⟨set s.stamps i tag,s.epoch,set s.pending j (i::s.pending.get j)⟩

theorem offered (s : Bank n b) (good : Good owner s) (i : Fin n) :
    Good owner (offer owner s i) ∧ ∀k j,k∈(offer owner s i).pending.get j ↔
      (k=i ∧ owner i=some j) ∨ k∈s.pending.get j := by
  cases home : owner i with
  | none => simp [offer,home,good]
  | some body =>
    by_cases old : s.stamps.get i=s.epoch.get body
    · simp only [offer,home,old,↓reduceIte]
      refine ⟨good,fun k j => ⟨Or.inr,?_⟩⟩
      rintro (⟨rfl,eq⟩|found)
      · obtain rfl := Option.some.inj eq
        exact (good.marked ..).mpr ⟨home,old⟩
      · exact found
    · simp only [offer,home,old,↓reduceIte]
      have absent : i∉s.pending.get body := fun found => old ((good.marked ..).mp found).2
      have hit (k j) : k∈(set s.pending body (i::s.pending.get body)).get j ↔ (k=i ∧ owner i=some j) ∨ k∈s.pending.get j := by
        rw [read_set]
        by_cases same : j=body
        · subst j;simp [home]
        · simp [same,home,Ne.symm same]
      refine ⟨⟨?_,?_,?_⟩,by simpa only [home] using hit⟩
      · intro j
        rw [read_set]
        split
        · exact List.nodup_cons.mpr ⟨absent,good.unique _⟩
        · exact good.unique _
      · intro k j owned
        rw [read_set]
        split
        · rename_i same;subst k;obtain rfl := Option.some.inj (home.symm.trans owned);exact le_rfl
        · exact good.before k j owned
      · intro k j
        rw [hit,read_set,good.marked]
        by_cases eq : k=i
        · subst k
          by_cases same : body=j
          · subst j;simp [home]
          · simp [home,same]
        · simp [eq]

def take (s : Bank n b) (j : Fin b) : List (Fin n) × Bank n b :=
  (s.pending.get j,⟨s.stamps,set s.epoch j (s.epoch.get j+1),set s.pending j []⟩)

theorem taken (s : Bank n b) (good : Good owner s) (j : Fin b) :
    Good owner (take s j).2 ∧ ∀i k,i∈(take s j).2.pending.get k ↔ k≠j ∧ i∈s.pending.get k := by
  simp only [take]
  constructor
  · constructor
    · intro k;rw [read_set];split
      · exact .nil
      · exact good.unique _
    · intro i k owned;rw [read_set];split
      · rename_i eq;subst k;exact (good.before i j owned).trans (Nat.le_succ _)
      · exact good.before i k owned
    · intro i k;rw [read_set,read_set]
      by_cases same : k=j
      · subst k
        have smaller : owner i=some j → s.stamps.get i≠s.epoch.get j+1 := fun own => (Nat.lt_succ_of_le (good.before i j own)).ne
        simpa using smaller
      · simp [same,good.marked]
  · intro i k;by_cases eq : k=j <;> simp [read_set,eq]

def volume (s : Bank n b) := ∑j,(s.pending.get j).length

private theorem replace (table : Vector (List (Fin n)) b) (j : Fin b) (xs : List (Fin n)) :
    (∑k,((set table j xs).get k).length)+(table.get j).length=(∑k,(table.get k).length)+xs.length := by
  let F := fun k => ((set table j xs).get k).length
  let G := fun k => (table.get k).length
  have eq : ∑ k∈Finset.univ.erase j,F k=∑ k∈Finset.univ.erase j,G k :=
    Finset.sum_congr rfl (fun k mem => by simp [F,G,read_set,(Finset.mem_erase.mp mem).1])
  have a := Finset.sum_erase_add (s:=Finset.univ) F (Finset.mem_univ j)
  have b := Finset.sum_erase_add (s:=Finset.univ) G (Finset.mem_univ j)
  have change_ : F j=xs.length := by simp [F,read_set]
  change (∑k,F k)+G j=(∑k,G k)+xs.length
  omega

theorem offer_work (s : Bank n b) (i : Fin n) : volume (offer owner s i)≤volume s+1 := by
  unfold offer;split
  · omega
  · rename_i j _;dsimp only;split
    · omega
    · have bill := replace s.pending j (i::s.pending.get j)
      simp only [List.length_cons] at bill
      unfold volume;dsimp only;omega

theorem take_work (s : Bank n b) (j : Fin b) :
    volume (take s j).2+(take s j).1.length=volume s := by
  simpa only [take,volume,List.length_nil,Nat.add_zero] using replace s.pending j []

end UndirectedSSSP.NativeSoftBodyPending
