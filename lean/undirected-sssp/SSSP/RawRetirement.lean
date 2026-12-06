import SSSP.Hardening

/-! The physical-key priority decision at an actual chronological callback.
A selected tight path, original-edge raw writes, a fixed admission predicate
and its predecessor-closure law are explicit inputs. The scan implements the
same selection as a minimum heap, without asserting the grouped heap's cost. -/
namespace UndirectedSSSP.RawRetirement
open UndirectedSSSP.Hardening (Length)

variable {T : Type t} {D : Type d} [Length D]

/-- A deterministic physical minimum. The earlier listed ticket wins a tie. -/
def minimum [DecidableRel (fun (a b : D) => a ≤ b)] (price : T → Option D) :
    List T → Option (T × D)
  | [] => none
  | i :: rest =>
    match price i, minimum price rest with
    | none, result => result
    | some p, none => some (i, p)
    | some p, some (j, q) => if p ≤ q then some (i, p) else some (j, q)

def MinimumSpec (price : T → Option D) (sites : List T) : Option (T × D) → Prop
  | none => ∀ i ∈ sites, price i = none
  | some (i, z) => i ∈ sites ∧ price i = some z ∧
    ∀ j ∈ sites, ∀ q, price j = some q → z ≤ q

theorem minimum_spec [DecidableRel (fun (a b : D) => a ≤ b)] (price : T → Option D)
    (sites : List T) : MinimumSpec price sites (minimum price sites) := by
  induction sites with
  | nil => simp [MinimumSpec, minimum]
  | cons i rest ih =>
    cases he : price i with
    | none =>
      cases hr : minimum price rest with
      | none =>
        simp only [minimum, he, hr, MinimumSpec, List.mem_cons]
        intro j hj
        rcases hj with rfl | hj
        · exact he
        · exact (show MinimumSpec price rest none by simpa [hr] using ih) j hj
      | some pair =>
        obtain ⟨j,z⟩ := pair
        have hs : MinimumSpec price rest (some (j,z)) := by simpa [hr] using ih
        simp only [minimum, he, hr, MinimumSpec, List.mem_cons]
        refine ⟨Or.inr hs.1, hs.2.1, ?_⟩
        intro k hk q hp
        rcases hk with rfl | hk
        · simp [he] at hp
        · exact hs.2.2 k hk q hp
    | some p =>
      cases hr : minimum price rest with
      | none =>
        have hs : MinimumSpec price rest none := by simpa [hr] using ih
        simp only [minimum, he, hr, MinimumSpec, List.mem_cons]
        refine ⟨Or.inl trivial, trivial, ?_⟩
        intro k hk q hp
        rcases hk with rfl | hk
        · exact (Option.some.inj (he.symm.trans hp)) ▸ Length.refl _
        · simp [hs k hk] at hp
      | some pair =>
        obtain ⟨j,z⟩ := pair
        have hs : MinimumSpec price rest (some (j,z)) := by simpa [hr] using ih
        by_cases order : p ≤ z
        · simp only [minimum, he, hr, if_pos order, MinimumSpec, List.mem_cons]
          refine ⟨Or.inl trivial, trivial, ?_⟩
          intro k hk q hp
          rcases hk with rfl | hk
          · exact (Option.some.inj (he.symm.trans hp)) ▸ Length.refl _
          · exact Length.trans order (hs.2.2 k hk q hp)
        · simp only [minimum, he, hr, if_neg order, MinimumSpec, List.mem_cons]
          refine ⟨Or.inr hs.1, hs.2.1, ?_⟩
          intro k hk q hp
          rcases hk with rfl | hk
          · have h := (Length.total p z).resolve_left order
            exact (Option.some.inj (he.symm.trans hp)) ▸ h
          · exact hs.2.2 k hk q hp

structure Bank (T : Type t) (D : Type d) where
  raw : T → Option D
  done : T → Option D

def Covers (slot : Option D) (upper : D) : Prop := ∃ z, slot = some z ∧ z ≤ upper

/-- An entry into a selected physical path or one of its successive actual
tight rows. The predicate can select multiple paths in one graph. -/
inductive Protected (seed : T → Prop) (leg : T → D → T → Prop) : T → Prop where
  | entry {v} (h : seed v) : Protected seed leg v
  | step {u v w} (before : Protected seed leg u) (row : leg u w v) : Protected seed leg v

def eligible (bank : Bank T D) (admit : T → D → Prop)
    [∀ i p, Decidable (admit i p)] (i : T) : Option D :=
  match bank.done i, bank.raw i with
  | none, some p => if admit i p then some p else none
  | _, _ => none

omit [Length D] in
theorem eligible_some {bank : Bank T D} {admit : T → D → Prop}
    [∀ i p, Decidable (admit i p)] {i p} :
    eligible bank admit i = some p ↔ bank.done i = none ∧ bank.raw i = some p ∧ admit i p := by
  cases hd : bank.done i <;> cases hr : bank.raw i <;> simp [eligible, hd, hr]
  rename_i z
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact ⟨h,rfl⟩

variable {seed : T → Prop} {leg : T → D → T → Prop} {truth : T → D}
  {admit : T → D → Prop} {bank : Bank T D}

/-- The fields describe the raw banks and real writes at one instant. A
retired predecessor need only have offered its *stored* price plus the
original edge weight. The result below proves accuracy of the next retirement. -/
structure ReadyState (bank : Bank T D) (seed : T → Prop) (leg : T → D → T → Prop)
    (truth : T → D) (admit : T → D → Prop) : Prop where
  feasible : ∀ {i z}, bank.raw i = some z → truth i ≤ z
  previous : ∀ {i z}, Protected seed leg i → bank.done i = some z → z = truth i
  seedWritten : ∀ {i}, seed i → admit i (truth i) → bank.done i = none →
    Covers (bank.raw i) (truth i)
  relaxed : ∀ {u v z w}, leg u w v → bank.done u = some z → bank.done v = none →
    Covers (bank.raw v) (z+w)
  tight : ∀ {u w v}, leg u w v → truth u + w = truth v
  closure : ∀ {u w v}, leg u w v → admit v (truth v) → admit u (truth u)
  down : ∀ {i d z}, d ≤ z → admit i z → admit i d

variable (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b)

include antisymm

private theorem exact_of_cover (st : ReadyState bank seed leg truth admit) {i : T}
    (h : Covers (bank.raw i) (truth i)) : bank.raw i = some (truth i) := by
  obtain ⟨z, hz, hb⟩ := h
  exact (antisymm hb (st.feasible hz)) ▸ hz

/-- Find an exact live predecessor (possibly the endpoint itself) on the
actual selected path before a due protected receipt is retired. -/
theorem exact_frontier (st : ReadyState bank seed leg truth admit) {v : T}
    (path : Protected seed leg v) (due : admit v (truth v)) (live : bank.done v = none) :
    ∃ u, Protected seed leg u ∧ bank.done u = none ∧ bank.raw u = some (truth u) ∧
      admit u (truth u) ∧ truth u ≤ truth v := by
  induction path with
  | @entry i origin =>
    exact ⟨i, .entry origin, live,
      exact_of_cover antisymm st (st.seedWritten origin due live), due, Length.refl _⟩
  | @step u v w before row ih =>
    cases hold : bank.done u with
    | none =>
      obtain ⟨x, hx, hl, he, ha, hb⟩ := ih (st.closure row due) hold
      have cost : truth u ≤ truth v := by
        rw [← st.tight row]
        have h := Length.add_mono (Length.refl (truth u)) (Length.nonneg w)
        simpa only [Length.add_zero] using h
      exact ⟨x, hx, hl, he, ha, Length.trans hb cost⟩
    | some z =>
      have hz := st.previous before hold
      have hcover := st.relaxed row hold live
      rw [hz, st.tight row] at hcover
      exact ⟨v, .step before row, live, exact_of_cover antisymm st hcover, due, Length.refl _⟩

section Selection
variable [DecidableRel (fun (a b : D) => a ≤ b)] [∀ i p, Decidable (admit i p)]

/-- The genuine priority decision, from the raw bank to a physical price
at an admitted ticket. The optimized data structure must refine this result. -/
theorem selected_exact (st : ReadyState bank seed leg truth admit) (sites : List T)
    (represents : ∀ x, Protected seed leg x → x ∈ sites)
    {v z} (path : Protected seed leg v)
    (selected : minimum (eligible bank admit) sites = some (v,z)) : z = truth v := by
  have h : MinimumSpec (eligible bank admit) sites (some (v,z)) := by
    simpa only [selected] using (minimum_spec (eligible bank admit) sites)
  obtain ⟨live, raw, eligibleAt⟩ := eligible_some.mp h.2.1
  have lower := st.feasible raw
  obtain ⟨u, pu, lu, ru, au, before⟩ := exact_frontier antisymm st path
    (st.down lower eligibleAt) live
  have upper := h.2.2 u (represents u pu) (truth u) (eligible_some.mpr ⟨lu,ru,au⟩)
  exact antisymm (Length.trans upper before) lower

/-- An emptied chronological closure has retired every due protected receipt
and stored its exact physical cost. -/
theorem deadline_when_drained (st : ReadyState bank seed leg truth admit) (sites : List T)
    (represents : ∀ x, Protected seed leg x → x ∈ sites)
    (empty : minimum (eligible bank admit) sites = none)
    {v} (path : Protected seed leg v) (due : admit v (truth v)) :
    bank.done v = some (truth v) := by
  have h : MinimumSpec (eligible bank admit) sites none := by
    simpa only [empty] using (minimum_spec (eligible bank admit) sites)
  cases hv : bank.done v with
  | none =>
    obtain ⟨u, pu, lu, ru, au, _⟩ := exact_frontier antisymm st path due hv
    have he := eligible_some.mpr ⟨lu,ru,au⟩
    have hn := h u (represents u pu)
    simp [hn] at he
  | some z => exact (st.previous path hv) ▸ rfl

end Selection
section PhysicalWrites
variable [DecidableEq T] [DecidableRel (fun (a b : D) => a ≤ b)]

def improved (old : Option D) (new : D) : Option D :=
  match old with
  | none => some new
  | some value => if value ≤ new then some value else some new

def write (raw : T → Option D) (i : T) (z : D) (j : T) : Option D :=
  if j = i then improved (raw j) z else raw j

def relax (raw : T → Option D) (sender : D) : List (T × D) → T → Option D
  | [] => raw
  | (v,w) :: rest => relax (write raw v (sender+w)) sender rest

def mark (done : T → Option D) (v : T) (z : D) (i : T) : Option D :=
  if i = v then some z else done i

def retire (bank : Bank T D) (rows : T → List (T × D)) (v : T) (z : D) : Bank T D :=
  ⟨relax bank.raw z (rows v), mark bank.done v z⟩

omit antisymm in
theorem improved_new (old : Option D) (z : D) : Covers (improved old z) z := by
  cases old with
  | none => exact ⟨z, rfl, Length.refl _⟩
  | some y =>
    by_cases h : y ≤ z
    · exact ⟨y, by simp [improved, h], h⟩
    · exact ⟨z, by simp [improved, h], Length.refl _⟩

omit antisymm in
theorem improved_old {old : Option D} {upper : D} (z : D) (h : Covers old upper) :
    Covers (improved old z) upper := by
  obtain ⟨x, rfl, hx⟩ := h
  by_cases hw : x ≤ z
  · exact ⟨x, by simp [improved, hw], hx⟩
  · exact ⟨z, by simp [improved, hw], Length.trans ((Length.total x z).resolve_left hw) hx⟩

omit antisymm in
theorem relax_preserves {raw : T → Option D} {i upper} (h : Covers (raw i) upper)
    (z : D) (edges : List (T × D)) : Covers (relax raw z edges i) upper := by
  induction edges generalizing raw with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨v,w⟩ := e
    apply ih
    by_cases eq : i = v
    · simpa [write, eq] using improved_old (z+w) h
    · simpa [write, eq] using h

omit antisymm in
theorem covers_all_rows (raw : T → Option D) (z : D) (edges : List (T × D)) {v w}
    (mem : (v,w) ∈ edges) : Covers (relax raw z edges v) (z+w) := by
  induction edges generalizing raw with
  | nil => simp at mem
  | cons e es ih =>
    obtain ⟨x,k⟩ := e
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      exact relax_preserves (raw := write raw v (z+w))
        (by simpa [write] using (improved_new (raw v) (z+w))) z es
    · exact ih (write raw x (z+k)) later

omit antisymm in
theorem relax_feasible {raw : T → Option D} (truth : T → D) (z : D)
    (edges : List (T × D)) (old : ∀ i p, raw i = some p → truth i ≤ p)
    (honest : ∀ i w, (i,w) ∈ edges → truth i ≤ z+w) :
    ∀ i p, relax raw z edges i = some p → truth i ≤ p := by
  induction edges generalizing raw with
  | nil => exact old
  | cons e es ih =>
    obtain ⟨v,k⟩ := e
    intro i p hp
    apply ih (raw := write raw v (z+k)) _ (fun i w h => honest i w (List.mem_cons_of_mem _ h)) i p hp
    intro j q hq
    by_cases h : j = v
    · subst j
      have newOK := honest v k (List.mem_cons_self ..)
      cases hold : raw v with
      | none =>
        have eq : z+k = q := Option.some.inj (by simpa [write, improved, hold] using hq)
        simpa [← eq] using newOK
      | some x =>
        by_cases hx : x ≤ z+k
        · have eq : x = q := Option.some.inj (by simpa [write, improved, hold, hx] using hq)
          exact eq ▸ old v x hold
        · have eq : z+k = q := Option.some.inj (by simpa [write, improved, hold, hx] using hq)
          simpa [← eq] using newOK
    · exact old j q (by simpa [write, h] using hq)

variable [∀ i p, Decidable (admit i p)]

/-- Ordinary Bellman inequalities on every physical row guarantee feasibility.
The row list must contain each designated tight row, including rows relaxed
during the callback. -/
theorem retire_preserves (st : ReadyState bank seed leg truth admit) (sites : List T)
    (represents : ∀ x, Protected seed leg x → x ∈ sites) (rows : T → List (T × D))
    (includes : ∀ {x w y}, leg x w y → (y,w) ∈ rows x)
    (bellman : ∀ x y w, (y,w) ∈ rows x → truth y ≤ truth x+w)
    {v z} (selected : minimum (eligible bank admit) sites = some (v,z)) :
    ReadyState (retire bank rows v z) seed leg truth admit := by
  have hs : MinimumSpec (eligible bank admit) sites (some (v,z)) := by
    simpa only [selected] using minimum_spec (eligible bank admit) sites
  obtain ⟨_, raw, _⟩ := eligible_some.mp hs.2.1
  have zr := st.feasible raw
  have exactIf := fun (p : Protected seed leg v) =>
    selected_exact antisymm st sites represents p selected
  have oldLive {i : T} (hn : (retire bank rows v z).done i = none) : bank.done i = none := by
    by_cases he : i = v
    · simp [retire, mark, he] at hn
    · simpa [retire, mark, he] using hn
  refine ⟨?_, ?_, ?_, ?_, st.tight, st.closure, st.down⟩
  · intro i p hp
    apply relax_feasible truth z (rows v) (fun j q h => st.feasible h) _ i p hp
    intro j w hm
    exact Length.trans (bellman v j w hm) (Length.add_mono zr (Length.refl _))
  · intro i p prot done
    by_cases he : i = v
    · subst i
      have heq : z = p := Option.some.inj (by simpa [retire, mark] using done)
      exact heq ▸ exactIf prot
    · apply st.previous prot
      simpa [retire, mark, he] using done
  · intro i origin due hn
    exact relax_preserves (st.seedWritten origin due (oldLive hn)) z (rows v)
  · intro u dest p w e hd hl
    by_cases he : u = v
    · subst u
      have heq : z = p := Option.some.inj (by simpa [retire, mark] using hd)
      subst p
      exact covers_all_rows bank.raw z (rows v) (includes e)
    · have oldu : bank.done u = some p := by simpa [retire, mark, he] using hd
      exact relax_preserves (st.relaxed e oldu (oldLive hl)) z (rows v)

/-- A direct executable implementation of one entire callback, including new
offers at the current observation before the following minimum extraction. -/
def run (admit : T → D → Prop) [∀ i p, Decidable (admit i p)]
    (rows : T → List (T × D)) (sites : List T) : Nat → Bank T D → Bank T D
  | 0, b => b
  | n+1, b =>
    match minimum (eligible b admit) sites with
    | none => b
    | some (v,z) => run admit rows sites n (retire b rows v z)

/-- Number of still-live entries. This counts duplicates in the site list too,
so no distinctness assumption is required for termination. -/
def liveCount (done : T → Option D) : List T → Nat
  | [] => 0
  | i::rest => (done i).isNone.toNat + liveCount done rest

omit antisymm [DecidableRel (fun (a b : D) => a ≤ b)] [Length D] in
private theorem marked_count_le (done : T → Option D) (v : T) (z : D) (sites : List T) :
    liveCount (mark done v z) sites ≤ liveCount done sites := by
  induction sites with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    by_cases he : i = v
    · subst i
      simp only [liveCount, mark, if_pos rfl, if_true, Option.isNone_some, Bool.toNat_false, Nat.zero_add]
      omega
    · simpa [liveCount, mark, he] using Nat.add_le_add_left ih (done i).isNone.toNat

omit antisymm [DecidableRel (fun (a b : D) => a ≤ b)] [Length D] in
private theorem marked_count_lt (done : T → Option D) (v : T) (z : D) (sites : List T)
    (member : v ∈ sites) (live : done v = none) :
    liveCount (mark done v z) sites < liveCount done sites := by
  induction sites with
  | nil => simp at member
  | cons i rest ih =>
    by_cases he : i = v
    · subst i
      have count := marked_count_le done v z rest
      simp only [liveCount, mark, if_pos rfl, if_true, Option.isNone_some, Bool.toNat_false,
        Nat.zero_add, live, Option.isNone_none, Bool.toNat_true]
      omega
    · have tail : v ∈ rest := (List.mem_cons.mp member).resolve_left (Ne.symm he)
      simpa [liveCount, mark, he] using Nat.add_lt_add_left (ih tail) (done i).isNone.toNat

omit antisymm [DecidableEq T] [DecidableRel (fun (a b : D) => a ≤ b)] [Length D] in
private theorem count_le_length (done : T → Option D) (sites : List T) :
    liveCount done sites ≤ sites.length := by
  induction sites with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    cases he : done i <;> simp [liveCount, he] <;> omega

omit antisymm in
theorem run_drains (rows : T → List (T × D)) (sites : List T)
    (n : Nat) (bank : Bank T D) (enough : liveCount bank.done sites ≤ n) :
    minimum (eligible (run admit rows sites n bank) admit) sites = none := by
  induction n generalizing bank with
  | zero =>
    cases h : minimum (eligible bank admit) sites with
    | none => exact h
    | some pair =>
      obtain ⟨v,z⟩ := pair
      have hs : MinimumSpec (eligible bank admit) sites (some (v,z)) := by
        simpa only [h] using minimum_spec (eligible bank admit) sites
      have dec := marked_count_lt bank.done v z sites hs.1 (eligible_some.mp hs.2.1).1
      omega
  | succ n ih =>
    cases h : minimum (eligible bank admit) sites with
    | none => simp only [run, h]
    | some pair =>
      obtain ⟨v,z⟩ := pair
      have hs : MinimumSpec (eligible bank admit) sites (some (v,z)) := by
        simpa only [h] using minimum_spec (eligible bank admit) sites
      have dec := marked_count_lt bank.done v z sites hs.1 (eligible_some.mp hs.2.1).1
      have nextBound : liveCount (retire bank rows v z).done sites ≤ n := by
        change liveCount (mark bank.done v z) sites ≤ n
        omega
      simpa only [run, h] using ih (retire bank rows v z) nextBound

theorem run_preserves (sites : List T) (represents : ∀ x, Protected seed leg x → x ∈ sites)
    (rows : T → List (T × D)) (includes : ∀ {x w y}, leg x w y → (y,w) ∈ rows x)
    (bellman : ∀ x y w, (y,w) ∈ rows x → truth y ≤ truth x+w) (n : Nat) (bank : Bank T D)
    (st : ReadyState bank seed leg truth admit) :
    ReadyState (run admit rows sites n bank) seed leg truth admit := by
  induction n generalizing bank with
  | zero => exact st
  | succ n ih =>
    cases h : minimum (eligible bank admit) sites with
    | none => simpa [run, h] using st
    | some pair =>
      obtain ⟨v,z⟩ := pair
      simpa only [run, h] using ih (retire bank rows v z)
        (retire_preserves antisymm st sites represents rows includes bellman h)

/-- Output of the full finite callback. Every protected ticket it retires has
its exact price, and it retires every protected ticket due at this callback. -/
theorem callback_exact (sites : List T) (represents : ∀ x, Protected seed leg x → x ∈ sites)
    (rows : T → List (T × D)) (includes : ∀ {x w y}, leg x w y → (y,w) ∈ rows x)
    (bellman : ∀ x y w, (y,w) ∈ rows x → truth y ≤ truth x+w)
    (st : ReadyState bank seed leg truth admit) :
    let result := run admit rows sites sites.length bank
    (∀ {v z}, Protected seed leg v → result.done v = some z → z = truth v) ∧
    (∀ {v}, Protected seed leg v → admit v (truth v) → result.done v = some (truth v)) := by
  let result := run admit rows sites sites.length bank
  have valid : ReadyState result seed leg truth admit :=
    run_preserves antisymm sites represents rows includes bellman sites.length bank st
  have drained : minimum (eligible result admit) sites = none :=
    run_drains rows sites sites.length bank (count_le_length bank.done sites)
  exact ⟨fun {_ _} p h => valid.previous p h,
    fun {_} p h => deadline_when_drained antisymm valid sites represents drained p h⟩

/-- Seed the raw bank from a literal list of recorded external offers. -/
def initial (offers : List (T × D)) : Bank T D :=
  ⟨relax (fun _ => none) 0 offers, fun _ => none⟩

omit antisymm [∀ i p, Decidable (admit i p)] in
theorem initial_state (offers : List (T × D))
    (honest : ∀ i z, (i,z) ∈ offers → truth i ≤ z)
    (released : ∀ i, seed i → admit i (truth i) → (i,truth i) ∈ offers)
    (tight : ∀ {u w v}, leg u w v → truth u+w = truth v)
    (closure : ∀ {u w v}, leg u w v → admit v (truth v) → admit u (truth u))
    (down : ∀ {i a z}, a ≤ z → admit i z → admit i a) :
    ReadyState (initial offers) seed leg truth admit := by
  refine ⟨?_, ?_, ?_, ?_, tight, closure, down⟩
  · intro i z he
    apply relax_feasible truth 0 offers (by simp) _ i z he
    intro j w hm
    simpa only [Length.zero_add] using honest j w hm
  · intro i z _ h
    simp [initial] at h
  · intro i hi ha _
    have h := covers_all_rows (fun _ : T => none) (0 : D) offers (released i hi ha)
    simpa only [initial, Length.zero_add] using h
  · intro u v z w _ h
    simp [initial] at h

/-- A complete callback starting from external offers and actual graph rows.
The input hypotheses are row-cost feasibility, valid tight causal legs, and
arrival of the registered exterior seeds that the actual cut admits. -/
theorem callback_from_writes (sites : List T) (represents : ∀ x, Protected seed leg x → x ∈ sites)
    (rows : T → List (T × D)) (includes : ∀ {x w y}, leg x w y → (y,w) ∈ rows x)
    (bellman : ∀ x y w, (y,w) ∈ rows x → truth y ≤ truth x+w)
    (offers : List (T × D)) (honest : ∀ i z, (i,z) ∈ offers → truth i ≤ z)
    (released : ∀ i, seed i → admit i (truth i) → (i,truth i) ∈ offers)
    (tight : ∀ {u w v}, leg u w v → truth u+w = truth v)
    (closure : ∀ {u w v}, leg u w v → admit v (truth v) → admit u (truth u))
    (down : ∀ {i a z}, a ≤ z → admit i z → admit i a) :
    let result := run admit rows sites sites.length (initial offers)
    (∀ {v z}, Protected seed leg v → result.done v = some z → z = truth v) ∧
    (∀ {v}, Protected seed leg v → admit v (truth v) → result.done v = some (truth v)) :=
  callback_exact antisymm sites represents rows includes bellman
    (initial_state offers honest released tight closure down)

omit antisymm in
theorem run_keeps {i : T} {upper : D} (admit : T → D → Prop) [∀ i p, Decidable (admit i p)]
    (rows : T → List (T × D)) (sites : List T) (n : Nat) (b : Bank T D)
    (cover : Covers (b.raw i) upper) : Covers ((run admit rows sites n b).raw i) upper := by
  induction n generalizing b with
  | zero => exact cover
  | succ n ih =>
    cases h : minimum (eligible b admit) sites with
    | none => simpa only [run, h] using cover
    | some pair =>
      obtain ⟨v,z⟩ := pair
      simpa only [run, h] using ih (retire b rows v z) (relax_preserves cover z (rows v))

structure Event (T : Type t) (D : Type d) where
  incoming : List (T × D)
  gate : T → D → Bool

def InCut (e : Event T D) (i : T) (z : D) : Prop := e.gate i z = true

instance (e : Event T D) (i : T) (z : D) : Decidable (InCut e i z) :=
  inferInstanceAs (Decidable (e.gate i z = true))

def receive (b : Bank T D) (offers : List (T × D)) : Bank T D :=
  ⟨relax b.raw 0 offers, b.done⟩

def observe (b : Bank T D) (rows : T → List (T × D)) (sites : List T) (e : Event T D) :
    Bank T D := run (InCut e) rows sites sites.length (receive b e.incoming)

/-- Store actual post-callback bank states for checking every observation. -/
def stream (rows : T → List (T × D)) (sites : List T) : List (Event T D) → Bank T D →
    List (Event T D × Bank T D)
  | [], _ => []
  | e :: tail, b =>
    let next := observe b rows sites e
    (e,next) :: stream rows sites tail next

/-- All external writes received so far are remembered, even when a seed
arrived several callbacks before its first eligible observation. -/
structure PhysicalState (b : Bank T D) (writes : List (T × D)) (seed : T → Prop)
    (leg : T → D → T → Prop) (truth : T → D) : Prop where
  feasible : ∀ {i z}, b.raw i = some z → truth i ≤ z
  exactDone : ∀ {i z}, Protected seed leg i → b.done i = some z → z = truth i
  relaxed : ∀ {u v z w}, leg u w v → b.done u = some z → b.done v = none →
    Covers (b.raw v) (z+w)
  retained : ∀ {i z}, (i,z) ∈ writes → Covers (b.raw i) z

def ValidStream (seed : T → Prop) (leg : T → D → T → Prop) (truth : T → D) :
    List (T × D) → List (Event T D) → Prop
  | _, [] => True
  | previous, e :: tail =>
    (∀ i z, (i,z) ∈ e.incoming → truth i ≤ z) ∧
    (∀ i, seed i → InCut e i (truth i) → (i,truth i) ∈ previous ++ e.incoming) ∧
    (∀ {u w v}, leg u w v → InCut e v (truth v) → InCut e u (truth u)) ∧
    (∀ {i a z}, a ≤ z → InCut e i z → InCut e i a) ∧
    ValidStream seed leg truth (previous ++ e.incoming) tail

omit antisymm in
theorem receive_state {b : Bank T D} {writes : List (T × D)}
    (st : PhysicalState b writes seed leg truth) (offers : List (T × D))
    (honest : ∀ i w, (i,w) ∈ offers → truth i ≤ w) :
    PhysicalState (receive b offers) (writes ++ offers) seed leg truth := by
  refine ⟨?_, st.exactDone, ?_, ?_⟩
  · intro i p hp
    apply relax_feasible truth 0 offers (fun _ _ he => st.feasible he) _ i p hp
    intro j w hm
    simpa only [Length.zero_add] using honest j w hm
  · intro u v z w row done live
    exact relax_preserves (st.relaxed row done live) 0 offers
  · intro i z hm
    rcases List.mem_append.mp hm with old | new
    · exact relax_preserves (st.retained old) 0 offers
    · simpa only [receive, Length.zero_add] using
        (covers_all_rows b.raw (0 : D) offers new)

def Postcondition (seed : T → Prop) (leg : T → D → T → Prop) (truth : T → D)
    (e : Event T D) (b : Bank T D) : Prop :=
  (∀ {v z}, Protected seed leg v → b.done v = some z → z = truth v) ∧
  (∀ {v}, Protected seed leg v → InCut e v (truth v) → b.done v = some (truth v))

/-- Execution of an arbitrary finite sequence of callbacks, with writes
between them, propagation during each callback, and permanent retirement. -/
theorem stream_correct (sites : List T) (represents : ∀ x, Protected seed leg x → x ∈ sites)
    (rows : T → List (T × D)) (includes : ∀ {x w y}, leg x w y → (y,w) ∈ rows x)
    (bellman : ∀ x y w, (y,w) ∈ rows x → truth y ≤ truth x+w)
    (tight : ∀ {u w v}, leg u w v → truth u+w = truth v)
    (events : List (Event T D)) (b : Bank T D) (writes : List (T × D))
    (st : PhysicalState b writes seed leg truth) (calendar : ValidStream seed leg truth writes events) :
    ∀ e out, (e,out) ∈ stream rows sites events b → Postcondition seed leg truth e out := by
  induction events generalizing b writes with
  | nil => simp [stream]
  | cons e tail ih =>
    obtain ⟨honest, available, closure, down, future⟩ := calendar
    let received := receive b e.incoming
    have base : PhysicalState received (writes ++ e.incoming) seed leg truth :=
      receive_state st e.incoming honest
    have ready : ReadyState received seed leg truth (InCut e) :=
      ⟨base.feasible, base.exactDone, fun {i} hi ha _ => base.retained (available i hi ha),
       base.relaxed, tight, closure, down⟩
    have valid : ReadyState (observe b rows sites e) seed leg truth (InCut e) :=
      run_preserves antisymm sites represents rows includes bellman sites.length received ready
    have post : Postcondition seed leg truth e (observe b rows sites e) :=
      callback_exact antisymm sites represents rows includes bellman ready
    have persistent : PhysicalState (observe b rows sites e) (writes ++ e.incoming) seed leg truth :=
      ⟨valid.feasible, valid.previous, valid.relaxed, fun {_ _} hm =>
        run_keeps (InCut e) rows sites sites.length received (base.retained hm)⟩
    intro c out hm
    rcases List.mem_cons.mp hm with eq | later
    · cases eq
      exact post
    · exact ih (observe b rows sites e) (writes ++ e.incoming) persistent future c out later

def emptyBank (T : Type t) (D : Type d) : Bank T D := ⟨fun _ => none, fun _ => none⟩

omit antisymm [DecidableEq T] [DecidableRel (fun (a b : D) => a ≤ b)] in
theorem empty_physical : PhysicalState (emptyBank T D) [] seed leg truth := by
  constructor <;> simp [emptyBank]

/-- Exactness at each callback of a stream executed from empty raw and
retired banks. Only the true exterior writes that have already arrived can
serve as initial data for a selected path. -/
theorem stream_from_empty (sites : List T) (represents : ∀ x, Protected seed leg x → x ∈ sites)
    (rows : T → List (T × D)) (includes : ∀ {x w y}, leg x w y → (y,w) ∈ rows x)
    (bellman : ∀ x y w, (y,w) ∈ rows x → truth y ≤ truth x+w)
    (tight : ∀ {u w v}, leg u w v → truth u+w = truth v)
    (events : List (Event T D)) (calendar : ValidStream seed leg truth [] events)
    {e out} (observed : (e,out) ∈ stream rows sites events (emptyBank T D)) :
    Postcondition seed leg truth e out :=
  stream_correct antisymm sites represents rows includes bellman tight events
    (emptyBank T D) [] empty_physical calendar e out observed

end PhysicalWrites
end UndirectedSSSP.RawRetirement
