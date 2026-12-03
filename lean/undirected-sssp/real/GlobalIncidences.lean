import ExecutionBridge
import GraphForest

/-! Counting the writes made by successful raw retirements. The counted
procedure follows the actual minimum-selection recursion and logs the selected
copies. These counts do not assign the scan the cost of an efficient heap. -/
namespace UndirectedSSSP.GlobalIncidences

open scoped NNReal
open Hardening (Length)
open RawRetirement (Bank eligible minimum mark retire)
open LocalCopies (Copy Mesh Arc)
open OriginalSSSP (Edges)

section Raw
variable {T : Type*} {D : Type*} [Length D] [DecidableEq T]
  [DecidableRel (fun (a b : D) => a ≤ b)]

/-- The exact raw callback with a log of its successful extractions. -/
def logged (admit : T → D → Prop) [∀ i z, Decidable (admit i z)]
    (rows : T → List (T × D)) (sites : List T) : Nat → Bank T D → Bank T D × List T
  | 0, b => (b, [])
  | fuel+1, b =>
    match minimum (eligible b admit) sites with
    | none => (b, [])
    | some (v,z) =>
      let result := logged admit rows sites fuel (retire b rows v z)
      (result.1, v::result.2)

theorem logged_bank (admit : T → D → Prop) [∀ i z, Decidable (admit i z)]
    (rows : T → List (T × D)) (sites : List T) (fuel : Nat) (bank : Bank T D) :
    (logged admit rows sites fuel bank).1 = RawRetirement.run admit rows sites fuel bank := by
  induction fuel generalizing bank with
  | zero => rfl
  | succ fuel ih =>
    cases result : minimum (eligible bank admit) sites with
    | none => simp only [logged, RawRetirement.run, result]
    | some pair =>
      obtain ⟨v,z⟩ := pair
      simp only [logged, RawRetirement.run, result, ih]

theorem logged_facts (admit : T → D → Prop) [∀ i z, Decidable (admit i z)]
    (rows : T → List (T × D)) (sites : List T) (fuel : Nat) (bank : Bank T D) :
    let result := logged admit rows sites fuel bank
    result.2.Nodup ∧ result.2 ⊆ sites ∧
      (∀ v, v ∈ result.2 ↔ bank.done v = none ∧ result.1.done v ≠ none) ∧
      (∀ v, bank.done v ≠ none → result.1.done v = bank.done v) := by
  induction fuel generalizing bank with
  | zero => simp [logged]
  | succ fuel ih =>
    cases result : minimum (eligible bank admit) sites with
    | none => simp [logged, result]
    | some pair =>
      obtain ⟨v,z⟩ := pair
      have least := RawRetirement.minimum_spec (eligible bank admit) sites
      rw [result] at least
      have fresh := (RawRetirement.eligible_some.mp least.2.1).1
      let next := retire bank rows v z
      let after := logged admit rows sites fuel next
      obtain ⟨unique, listed, just, kept⟩ := ih next
      have atV : next.done v = some z := by simp [next, retire, mark]
      have other (w : T) (ne : w ≠ v) : next.done w = bank.done w := by simp [next, retire, mark, ne]
      have noRepeat : v ∉ after.2 := by
        intro was
        have contra := atV.symm.trans ((just v).mp was).1
        contradiction
      simp only [logged, result]
      change (v::after.2).Nodup ∧ (v::after.2) ⊆ sites ∧
        (∀ w, w ∈ v::after.2 ↔ bank.done w = none ∧ after.1.done w ≠ none) ∧
        (∀ w, bank.done w ≠ none → after.1.done w = bank.done w)
      refine ⟨List.nodup_cons.mpr ⟨noRepeat,unique⟩, ?_, ?_, ?_⟩
      · intro w chosen
        rcases List.mem_cons.mp chosen with rfl | tail
        · exact least.1
        · exact listed tail
      · intro w
        by_cases equal : w = v
        · subst w
          have h : after.1.done v ≠ none := by
            rw [kept v (by rw [atV]; simp), atV]
            simp
          simp [fresh, h]
        · simpa only [List.mem_cons, equal, false_or, other w equal] using just w
      · intro w already
        have ne : w ≠ v := fun eq => already (eq ▸ fresh)
        rw [kept w (by simpa only [other w ne] using already), other w ne]

/-- Each registered row of the selected copy is visited once by
`RawRetirement.relax`, including writes that do not improve their slot. -/
def rowVisits (rows : T → List (T × D)) (retired : List T) : Nat :=
  (retired.map (fun v => (rows v).length)).sum

/-- The weight of still-unvisited rows at the current stage of retirement. -/
def remaining (rows : T → List (T × D)) (sites : List T) (done : T → Option D) : Nat :=
  rowVisits rows (sites.filter (fun t => (done t).isNone))

theorem logged_rows (admit : T → D → Prop) [∀ i z, Decidable (admit i z)]
    (rows : T → List (T × D)) (sites : List T) (distinct : sites.Nodup)
    (fuel : Nat) (bank : Bank T D) :
    let result := logged admit rows sites fuel bank
    rowVisits rows result.2 + remaining rows sites result.1.done =
      remaining rows sites bank.done := by
  dsimp only
  obtain ⟨unique,listed,just,kept⟩ := logged_facts admit rows sites fuel bank
  let result := logged admit rows sites fuel bank
  let live := sites.filter (fun t => (result.1.done t).isNone)
  let original := sites.filter (fun t => (bank.done t).isNone)
  have separated : List.Disjoint result.2 live := by
    intro v removed staying
    have gone := ((just v).mp removed).2
    exact gone (Option.isNone_iff_eq_none.mp (List.mem_filter.mp staying).2)
  have noDuplicates : (result.2 ++ live).Nodup :=
    List.nodup_append.mpr ⟨unique, distinct.filter _, fun a ha b hb same => by subst b; exact separated ha hb⟩
  have same : List.Perm (result.2 ++ live) original := by
    apply (List.perm_ext_iff_of_nodup noDuplicates (distinct.filter _)).mpr
    intro v
    rw [List.mem_append, show v ∈ result.2 ↔ bank.done v = none ∧ result.1.done v ≠ none from just v]
    simp only [live, List.mem_filter, Option.isNone_iff_eq_none]
    constructor
    · rintro (removed | ⟨atSite,staying⟩)
      · exact ⟨listed ((just v).mpr removed),removed.1⟩
      · refine ⟨atSite,?_⟩
        by_contra settled
        exact settled ((kept v settled).symm.trans staying)
    · rintro ⟨atSite,openAtStart⟩
      by_cases stayed : result.1.done v = none
      · exact .inr ⟨atSite,stayed⟩
      · exact .inl ⟨openAtStart,stayed⟩
  simpa only [rowVisits, remaining, result, live, original, List.map_append, List.sum_append]
    using (same.map (fun t => (rows t).length)).sum_eq

/-- The list-scan implementation reads every candidate slot on each minimum
search. This is a separate operation from the raw writes counted above. -/
def searchReads (admit : T → D → Prop) [∀ i z, Decidable (admit i z)]
    (rows : T → List (T × D)) (sites : List T) : Nat → Bank T D → Nat
  | 0, _ => 0
  | fuel+1, bank => sites.length +
    match minimum (eligible bank admit) sites with
    | none => 0
    | some (v,z) => searchReads admit rows sites fuel (retire bank rows v z)

theorem search_reads_ge (admit : T → D → Prop) [∀ i z, Decidable (admit i z)]
    (rows : T → List (T × D)) (sites : List T) (fuel : Nat) (bank : Bank T D) :
    (logged admit rows sites fuel bank).2.length * sites.length ≤ searchReads admit rows sites fuel bank := by
  induction fuel generalizing bank with
  | zero => simp [logged, searchReads]
  | succ fuel ih =>
    cases selected : minimum (eligible bank admit) sites with
    | none => simp [logged, searchReads, selected]
    | some pair =>
      obtain ⟨x,z⟩ := pair
      simpa only [logged, searchReads, selected, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] using
        Nat.add_le_add_left (ih (retire bank rows x z)) sites.length

end Raw

section Numbered
open ExecutionBridge
variable {n m : Nat}

/-- The executable table has one slot for each of the four distinct copies of
a vertex. -/
theorem tickets_nodup (n : Nat) : (tickets n).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro v hv
    simp [LocalCopies.copies, LocalCopies.native, LocalCopies.Copy.mk.injEq]
  · apply (List.nodup_finRange n).imp
    intro u v ne x xu xv
    exact ne ((LocalCopies.copies_mem u x).mp xu |>.symm.trans ((LocalCopies.copies_mem v x).mp xv))

private theorem table_push_mass (es : Edges n m) (sites : List (Copy n))
    (distinct : sites.Nodup) (t : Rows n) (a : Arc n m) :
    rowVisits (fun c => (push es t a).get (index c)) sites =
      rowVisits (fun c => t.get (index c)) sites + (if a.tail ∈ sites then 1 else 0) := by
  induction sites with
  | nil => simp [rowVisits]
  | cons c rest ih =>
    have ndup := List.nodup_cons.mp distinct
    simp only [rowVisits, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih ndup.2, push_get]
    by_cases eq : a.tail = c
    · subst c
      simp [ndup.1, Nat.add_assoc, Nat.add_comm]
    · simp [eq, Nat.add_assoc]

private theorem table_fold_mass (es : Edges n m) (as : List (Arc n m)) (t : Rows n) :
    rowVisits (fun c => (as.foldl (push es) t).get (index c)) (tickets n) =
      rowVisits (fun c => t.get (index c)) (tickets n) + as.length := by
  induction as generalizing t with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih, table_push_mass es _ (tickets_nodup n)]
    simp [ticket_complete, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Exact list mass of the actual row vector, retaining repeated physical edge
IDs and both orientations. No unique-edge assumption is used. -/
theorem internal_row_mass (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) :
    rowVisits (internal es g mac) (tickets n) = (arcs es g mac).length := by
  have h := table_fold_mass es (arcs es g mac) (Vector.replicate (4*n) [])
  have empty : (fun c : Copy n => (Vector.replicate (4*n) ([] : List (Copy n × ℝ≥0))).get (index c)) =
      fun _ => [] := by
    funext c
    exact Vector.getElem_replicate (index c).isLt
  rw [empty] at h
  simpa [internal, table, rowVisits] using h

end Numbered

section Forest
open PhysicalBusiness (GraphRows Body Batch)
open ClosedPhysicalRoot (Book Ports)
open ProxyCalendar (Fire)
open NativeCuts (Cut)
open OriginalOutput (Graph)

noncomputable section
variable {T A V Id : Type*} [DecidableEq T] [DecidableEq A]
  {g : Graph V ℝ≥0 Id} {point : T → V}

private def arrived (sites : List T) (before after : T → Option ℝ≥0) : List T :=
  sites.filter (fun i => (before i).isNone && (after i).isSome)

private theorem newly_retired (p : GraphRows g point) (unique : p.tickets.Nodup)
    (gate : Fire → T → ℝ≥0 → Bool) (c : Fire) (body : Body T) :
    let e : RawRetirement.Event T ℝ≥0 := ⟨[],gate c⟩
    let run := logged (RawRetirement.InCut e) p.internal p.tickets p.tickets.length body.bank
    List.Perm (arrived p.tickets body.bank.done (p.passive gate c body).bank.done) run.2 ∧
      (∀ i, body.bank.done i ≠ none → (p.passive gate c body).bank.done i = body.bank.done i) := by
  let e : RawRetirement.Event T ℝ≥0 := ⟨[],gate c⟩
  let run := logged (RawRetirement.InCut e) p.internal p.tickets p.tickets.length body.bank
  obtain ⟨once, site, retired, preserved⟩ := logged_facts (RawRetirement.InCut e) p.internal p.tickets
    p.tickets.length body.bank
  have projection : run.1 = (p.passive gate c body).bank :=
    logged_bank (RawRetirement.InCut e) p.internal p.tickets p.tickets.length body.bank
  change List.Perm _ run.2 ∧ _
  refine ⟨(List.perm_ext_iff_of_nodup (unique.filter _) once).mpr ?_, ?_⟩
  · intro i
    rw [← projection, List.mem_filter, show i ∈ run.2 ↔ _ from retired i]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]
    exact ⟨And.right, fun h => ⟨site ((retired i).mpr h), h⟩⟩
  · rw [← projection]
    exact preserved

/-- The first component of each recorded snapshot's row charge is its actual
callback serial. The second contains the tickets retired during that callback. -/
def charges (sites : List T) (initial : T → Option ℝ≥0) : List (Fire × Body T) → List (Nat × List T)
  | [] => []
  | (c,b)::tail =>
    let before := (tail.head?.map (fun s => s.2.bank.done)).getD initial
    (c.serial,arrived sites before b.bank.done)::charges sites initial tail

private def lastBank (initial : T → Option ℝ≥0) (records : List (Fire × Body T)) : T → Option ℝ≥0 :=
  (records.head?.map (fun s => s.2.bank.done)).getD initial

def chargedTickets (sites : List T) (initial : T → Option ℝ≥0) (history : List (Fire × Body T)) : List T :=
  (charges sites initial history).flatMap Prod.snd

omit [DecidableEq T] in
theorem charges_serials (sites : List T) (initial : T → Option ℝ≥0) (history : List (Fire × Body T)) :
    (charges sites initial history).map Prod.fst = history.map (fun rec => rec.1.serial) := by
  induction history with
  | nil => rfl
  | cons head tail ih => simp [charges, ih]

/-- Business rows write receipt, direct, or exterior slots and scalar
proposals. They do not change the set or value of raw retirements. -/
private theorem deliver_done (p : GraphRows g point) (c : Fire) (front : Fire → Cut ℝ) (b : Body T) :
    (p.deliver c front b).1.bank.done = b.bank.done := by
  have row_done {x : T} (z : ℝ≥0) (rs : List (PhysicalBusiness.Row g point x))
      (acc : Body T × List ScalarExecution.Proposal) :
      (rs.foldl (fun a r => PhysicalBusiness.row z front r a) acc).1.bank.done = acc.1.bank.done := by
    induction rs generalizing acc with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons, ih]
      cases r with
      | physical y id w edge order => cases order <;> rfl
      | scalar | hostWake => rfl
  have all (bs : List (Batch g point)) (acc : Body T × List ScalarExecution.Proposal) :
      (bs.foldl (PhysicalBusiness.send c b front) acc).1.bank.done = acc.1.bank.done := by
    induction bs generalizing acc with
    | nil => rfl
    | cons batch rest ih =>
      rw [List.foldl_cons, ih]
      unfold PhysicalBusiness.send
      cases PhysicalBusiness.source batch c b acc.1 with
      | none => rfl
      | some pair =>
        obtain ⟨z,flags⟩ := pair
        exact row_done z batch.rows _
  exact all p.batches (b, [])

/-- Invariants for the actual snapshot list maintained by the calendar. -/
structure History (p : GraphRows g point) (initial : T → Option ℝ≥0) (book : Book A T) : Prop where
  newest : lastBank initial book.samples = book.physical.bank.done
  serials : (book.samples.map (fun r => r.1.serial)).Pairwise (· > ·)
  earlier : ∀ s ∈ book.samples, s.1.serial < book.next
  distinct : (chargedTickets p.tickets initial book.samples).Nodup
  registered : chargedTickets p.tickets initial book.samples ⊆ p.tickets
  settled : ∀ i ∈ chargedTickets p.tickets initial book.samples, book.physical.bank.done i ≠ none

omit [DecidableEq A] in
private theorem commit (p : GraphRows g point) (nd : p.tickets.Nodup) (initial : T → Option ℝ≥0)
    (ports : Ports A T) (cuts : A → Cut ℝ) (address : A) (key : ℝ) (b : Book A T)
    (history : History p initial b) : History p initial (ClosedPhysicalRoot.work ports p cuts address key b).1 := by
  let c := ClosedPhysicalRoot.event ports address key b.next
  let gate := ClosedPhysicalRoot.gate ports cuts
  let snap := p.passive gate c b.physical
  let front := fun y => cuts (ports.destination y)
  let newTickets := arrived p.tickets b.physical.bank.done snap.bank.done
  have readDone : (p.deliver c front snap).1.bank.done = snap.bank.done := deliver_done p c front snap
  have commits := newly_retired p nd gate c b.physical
  have ledger : chargedTickets p.tickets initial ((c,snap)::b.samples) =
      newTickets ++ chargedTickets p.tickets initial b.samples := by
    simp only [chargedTickets, charges, List.flatMap_cons]
    have source := history.newest
    change (b.samples.head?.map (fun s => s.2.bank.done)).getD initial = _ at source
    rw [source]
  have fresh (i : T) (h : i ∈ newTickets) : i ∈ p.tickets ∧ b.physical.bank.done i = none ∧
      snap.bank.done i ≠ none := by
    simpa only [newTickets, arrived, List.mem_filter, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Option.isSome_iff_ne_none] using h
  constructor
  · exact readDone.symm
  · change (b.next::b.samples.map (fun r => r.1.serial)).Pairwise (· > ·)
    refine List.pairwise_cons.mpr ⟨?_, history.serials⟩
    intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact history.earlier r hr
  · intro sample seen
    change sample ∈ (c,snap)::b.samples at seen
    rcases List.mem_cons.mp seen with rfl | old
    · exact Nat.lt_succ_self _
    · exact (history.earlier sample old).trans (Nat.lt_succ_self _)
  · change (chargedTickets p.tickets initial ((c,snap)::b.samples)).Nodup
    rw [ledger]
    refine List.nodup_append.mpr ⟨nd.filter _,history.distinct,?_⟩
    intro i hi j hj eq
    subst j
    exact history.settled i hj (fresh i hi).2.1
  · intro i seen
    change i ∈ chargedTickets p.tickets initial ((c,snap)::b.samples) at seen
    rw [ledger, List.mem_append] at seen
    exact seen.elim (fun h => (fresh i h).1) (fun h => history.registered h)
  · intro i seen verdict
    change i ∈ chargedTickets p.tickets initial ((c,snap)::b.samples) at seen
    change (p.deliver c front snap).1.bank.done i = none at verdict
    rw [ledger, List.mem_append] at seen
    rw [readDone] at verdict
    rcases seen with h | old
    · exact (fresh i h).2.2 verdict
    · exact history.settled i old ((commits.2 i (history.settled i old)).symm.trans verdict)

theorem actual_history (p : GraphRows g point) (nd : p.tickets.Nodup) (seeds : List Nat)
    (roots : List (GraphForest.Root A T)) (source : T) :
    History p (fun _ => none) (GraphForest.run p seeds roots (GraphForest.initial source)) := by
  have run (rs : List (GraphForest.Root A T)) (b : Book A T) (old : History p (fun _ => none) b) :
      History p (fun _ => none) (GraphForest.run p seeds rs b) := by
    induction rs generalizing b with
    | nil => exact old
    | cons root rest ih =>
      by_cases enabled : GraphForest.rootEnabled seeds b root.ports.root
      · have next : History p (fun _ => none) (root.run p b) :=
          GraphForest.pass root.ports p (commit p nd _ root.ports) _ id _ old
        simpa [GraphForest.run, enabled] using ih _ next
      · simpa [GraphForest.run, enabled] using ih b old
  exact run roots _ ⟨rfl, List.Pairwise.nil, by simp [GraphForest.initial], List.Pairwise.nil,
    by simp [GraphForest.initial, chargedTickets, charges], by simp [GraphForest.initial, chargedTickets, charges]⟩

omit [DecidableEq A] in
/-- The raw visits inferred from a callback's before and after snapshots are
exactly the visits counted by its successful extractions. -/
theorem callback_raw_charge (p : GraphRows g point) (unique : p.tickets.Nodup)
    (gate : Fire → T → ℝ≥0 → Bool) (c : Fire) (body : Body T) :
    let e : RawRetirement.Event T ℝ≥0 := ⟨[],gate c⟩
    let run := logged (RawRetirement.InCut e) p.internal p.tickets p.tickets.length body.bank
    rowVisits p.internal (arrived p.tickets body.bank.done (p.passive gate c body).bank.done) =
      rowVisits p.internal run.2 := by
  exact (((newly_retired p unique gate c body).1).map (fun t => (p.internal t).length)).sum_eq

omit [DecidableEq T] in
private theorem row_subset {D : Type*} (rows : T → List (T × D)) {selected all : List T}
    (nd : selected.Nodup) (sub : selected ⊆ all) : rowVisits rows selected ≤ rowVisits rows all := by
  have count {a b : List Nat} (smaller : a.Sublist b) : a.sum ≤ b.sum := by
    induction smaller with
    | slnil => rfl
    | cons c h ih => exact ih.trans (Nat.le_add_left _ c)
    | cons_cons c h ih => exact Nat.add_le_add_left ih c
  obtain ⟨other, same, subset⟩ := List.subperm_iff.mp (nd.subperm sub)
  exact (count (subset.map (fun t => (rows t).length))).trans_eq
    ((same.map (fun t => (rows t).length)).sum_eq)

/-- Each serial is a real executed callback. No ticket is charged at two
callbacks, and the total number of raw write attempts uses the original
compiled row table exactly once per retired copy. -/
theorem forest_compiled_row_visits {n m : Nat} (es : Edges n m) (mesh : Mesh n) (mac : Fin m → Bool)
    (business : List (Batch (ExecutionBridge.augmented es) (Copy.site (n := n))))
    (seeds : List Nat) (roots : List (GraphForest.Root A (Copy n))) (source : Copy n) :
    let p := ExecutionBridge.rows es mesh mac business
    let book := GraphForest.run p seeds roots (GraphForest.initial source)
    let byCallback := charges p.tickets (fun _ => none) book.samples
    (byCallback.map Prod.fst).Pairwise (· > ·) ∧
      byCallback.Pairwise (fun a b => List.Disjoint a.2 b.2) ∧
      rowVisits p.internal (byCallback.flatMap Prod.snd) ≤ 8*m+4*n := by
  let p := ExecutionBridge.rows es mesh mac business
  let book := GraphForest.run p seeds roots (GraphForest.initial source)
  let byCallback := charges p.tickets (fun _ => none) book.samples
  have checked := actual_history p (tickets_nodup n) seeds roots source
  change (byCallback.map Prod.fst).Pairwise (· > ·) ∧
    byCallback.Pairwise (fun a b => List.Disjoint a.2 b.2) ∧
    rowVisits p.internal (byCallback.flatMap Prod.snd) ≤ _
  refine ⟨?_, (List.nodup_flatMap.mp checked.distinct).2, ?_⟩
  · unfold byCallback
    rw [charges_serials]
    exact checked.serials
  · have charged := row_subset p.internal checked.distinct checked.registered
    have all : rowVisits p.internal p.tickets ≤ 8*m+4*n :=
      (internal_row_mass es mesh mac).trans_le (ExecutionBridge.arcs_length es mesh mac)
    exact charged.trans all

omit [DecidableEq T] in
/-- A direct donor can be selected at each callback to the same address.
The running spent set is returned unchanged, even after a successful send. -/
theorem direct_donor_repeats (batch : Batch g point) (address : Nat)
    (kind : batch.donor = .direct address) (a b : Fire)
    (first : a.address = address) (later : b.address = address)
    (snap next running finished : Body T) (z q : ℝ≥0)
    (value : snap.direct batch.ticket = some z) (newValue : next.direct batch.ticket = some q) :
    PhysicalBusiness.source batch a snap running = some (z,running.spent) ∧
      PhysicalBusiness.source batch b next finished = some (q,finished.spent) := by
  simp only [PhysicalBusiness.source, kind, first, later, ite_true, value, newValue, Option.map_some, and_self]

omit [DecidableEq T] in
/-- A terminal donor can also send again from its retired slot at a later
callback to the same native address. -/
theorem terminal_donor_repeats (batch : Batch g point) (address : Nat)
    (kind : batch.donor = .terminal address) (a b : Fire)
    (first : a.address = address) (later : b.address = address)
    (snap next running finished : Body T) (z q : ℝ≥0)
    (value : snap.bank.done batch.ticket = some z) (newValue : next.bank.done batch.ticket = some q) :
    PhysicalBusiness.source batch a snap running = some (z,running.spent) ∧
      PhysicalBusiness.source batch b next finished = some (q,finished.spent) := by
  simp only [PhysicalBusiness.source, kind, first, later, ite_true, value, newValue, Option.map_some, and_self]

end
end Forest

end UndirectedSSSP.GlobalIncidences
