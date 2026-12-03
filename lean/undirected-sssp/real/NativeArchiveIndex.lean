import ArchiveRoot

/-! Direct-address views of the scalar archive. A forward offer opens its
target root. The address table keeps the least quote written to each role
under that role's assigned root. Only newly written offers are replayed. -/
namespace UndirectedSSSP.NativeArchiveIndex

open ProxyCalendar (Offer)
open ClosedPhysicalRoot (Book Ports)

variable {r d : Nat}

structure Tables (r d : Nat) where
  incoming : Vector Bool r
  minimum : Vector (Option ℝ) d

def empty (r d : Nat) : Tables r d := ⟨Vector.replicate r false,Vector.replicate d none⟩

private def write (a : Vector X n) (slot : Fin n) (value : X) : Vector X n :=
  a.set slot.val value slot.isLt

private theorem write_get (a : Vector X n) (slot j : Fin n) (value : X) :
    (write a slot value).get j=if j=slot then value else a.get j := by
  by_cases same : j=slot
  · subst j; exact (Vector.getElem_set_self slot.isLt).trans (by simp)
  · have apart : slot.val≠j.val := fun e => same (Fin.ext e.symm)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne slot.isLt j.isLt apart

/-- An executable real comparison is supplied by the comparison model. -/
def lesser (compare : DecidableLE ℝ) (a b : ℝ) : ℝ :=
  @ite ℝ (a≤b) (compare a b) a b

theorem lesser_eq (compare : DecidableLE ℝ) (a b : ℝ) : lesser compare a b=min a b := by
  by_cases h : a≤b
  · simp [lesser,h]
  · simp [lesser,h,min_eq_right (le_of_not_ge h)]

def lower (compare : DecidableLE ℝ) (value : ℝ) : Option ℝ → Option ℝ
  | none => some value
  | some old => some (lesser compare value old)

private def setFlag (a : Vector Bool n) (i : Nat) : Vector Bool n :=
  if valid : i<n then write a ⟨i,valid⟩ true else a

private theorem setFlag_get (bits : Vector Bool n) (i : Nat) (j : Fin n) :
    (setFlag bits i).get j=if i=j.val then true else bits.get j := by
  unfold setFlag
  by_cases valid : i<n
  · simp only [dite_eq_left valid,write_get]
    have same : j=⟨i,valid⟩ ↔ i=j.val := ⟨fun e => (congrArg Fin.val e).symm,fun e => Fin.ext e.symm⟩
    simp [same]
  · have apart : i≠j.val := fun e => valid (e.symm ▸ j.isLt)
    simp [valid,apart]

private def flagOffer (a : Vector Bool r) (o : Offer) : Vector Bool r :=
  if o.sourceRoot<o.targetRoot then setFlag a o.targetRoot else a

private theorem flagOffer_get (a : Vector Bool r) (o : Offer) (i : Fin r) :
    (flagOffer a o).get i=if o.targetRoot=i.val ∧ o.sourceRoot<i.val then true else a.get i := by
  by_cases same : o.targetRoot=i.val
  · by_cases crosses : o.sourceRoot<i.val <;> simp [flagOffer,same,crosses,setFlag_get]
  · by_cases crosses : o.sourceRoot<o.targetRoot <;> simp [flagOffer,same,crosses,setFlag_get]

private def absorb (compare : DecidableLE ℝ) (addrRoot : Vector Nat d)
    (a : Vector (Option ℝ) d) (o : Offer) : Vector (Option ℝ) d :=
  if fits : o.destination<d then
    let i : Fin d := ⟨o.destination,fits⟩
    if o.targetRoot=addrRoot.get i then write a i (lower compare o.scalar (a.get i)) else a
  else a

private theorem absorb_get (compare : DecidableLE ℝ) (addrRoot : Vector Nat d)
    (a : Vector (Option ℝ) d) (o : Offer) (i : Fin d) :
    (absorb compare addrRoot a o).get i = if o.destination=i.val ∧ o.targetRoot=addrRoot.get i
      then lower compare o.scalar (a.get i) else a.get i := by
  by_cases fits : o.destination<d
  · let actual : Fin d := ⟨o.destination,fits⟩
    by_cases same : i=actual
    · subst i
      by_cases root : o.targetRoot=addrRoot.get ⟨o.destination,fits⟩ <;>
        simp [absorb,actual,fits,root,write_get]
    · have apart : o.destination≠i.val := fun eq => same (Fin.ext eq.symm)
      by_cases root : o.targetRoot=addrRoot.get actual <;>
        simp [absorb,actual,fits,root,write_get,same,apart]
  · have apart : o.destination≠i.val := fun e => fits (e.symm ▸ i.isLt)
    simp [absorb,fits,apart]

def feedOne (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (tables : Tables r d) (o : Offer) : Tables r d :=
  ⟨flagOffer tables.incoming o,absorb compare addrRoot tables.minimum o⟩

/-- The original archive prepends this prefix. The fold inserts precisely
those records, independent of the length of the prior archive. -/
def feedWritten (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (tables : Tables r d)
    (added : List Offer) : Tables r d :=
  added.foldr (fun o next => feedOne compare addrRoot next o) tables

noncomputable def minimumOf (root address : Nat) : List Offer → Option ℝ
  | [] => none
  | o::later =>
    let old := minimumOf root address later
    if o.destination=address ∧ o.targetRoot=root then
      some (old.elim o.scalar (min o.scalar))
    else old

structure Agrees (addrRoot : Vector Nat d) (tables : Tables r d) (archive : List Offer) : Prop where
  incoming : ∀ i : Fin r, tables.incoming.get i=true ↔
    ∃ o∈archive, o.targetRoot=i.val ∧ o.sourceRoot<i.val
  minimum : ∀ i : Fin d, tables.minimum.get i=minimumOf (addrRoot.get i) i.val archive

theorem empty_agrees (addrRoot : Vector Nat d) : Agrees addrRoot (empty r d) [] := by
  constructor <;> simp [empty,minimumOf,Vector.get]

theorem feedOne_agrees (compare : DecidableLE ℝ) {addrRoot : Vector Nat d} {tables : Tables r d}
    {archive : List Offer} (good : Agrees addrRoot tables archive) (o : Offer) :
    Agrees addrRoot (feedOne compare addrRoot tables o) (o::archive) := by
  constructor
  · intro i
    change (flagOffer tables.incoming o).get i=true ↔ _
    rw [flagOffer_get]
    by_cases hit : o.targetRoot=i.val ∧ o.sourceRoot<i.val
    · simp [hit]
    · simp only [hit,ite_false,good.incoming,List.mem_cons]
      constructor
      · rintro ⟨p,seen,arrives⟩
        exact ⟨p,Or.inr seen,arrives⟩
      · rintro ⟨p,rfl | seen,arrives⟩
        · exact (hit arrives).elim
        · exact ⟨p,seen,arrives⟩
  · intro i
    change (absorb compare addrRoot tables.minimum o).get i=minimumOf (addrRoot.get i) i.val (o::archive)
    rw [absorb_get,good.minimum]
    by_cases hit : o.destination=i.val ∧ o.targetRoot=addrRoot.get i
    · simp only [minimumOf,ite_eq_left hit]
      cases minimumOf (addrRoot.get i) i.val archive <;> simp [lower,lesser_eq]
    · simp only [minimumOf,ite_eq_right hit]

theorem feedWritten_agrees (compare : DecidableLE ℝ) {addrRoot : Vector Nat d} {tables : Tables r d}
    {archive : List Offer} (good : Agrees addrRoot tables archive) (added : List Offer) :
    Agrees addrRoot (feedWritten compare addrRoot tables added) (added++archive) := by
  induction added with
  | nil => exact good
  | cons o rest ih => exact feedOne_agrees compare ih o

/-- Build once when starting with an already populated ledger. -/
def build (compare : DecidableLE ℝ) (r : Nat) (addrRoot : Vector Nat d) (archive : List Offer) : Tables r d :=
  feedWritten compare addrRoot (empty r d) archive

theorem build_agrees (compare : DecidableLE ℝ) (r : Nat) (addrRoot : Vector Nat d) (archive : List Offer) :
    Agrees addrRoot (build compare r addrRoot archive) archive := by
  simpa only [build,List.append_nil] using feedWritten_agrees compare (empty_agrees (r := r) addrRoot) archive

def seeds (r : Nat) (sources : List Nat) : Vector Bool r :=
  sources.foldr (fun root a => setFlag a root) (Vector.replicate r false)

theorem seed_present (sources : List Nat) (i : Fin r) : (seeds r sources).get i=true ↔ i.val∈sources := by
  induction sources with
  | nil => simp [seeds,Vector.get]
  | cons j js ih =>
    change (setFlag (seeds r js) j).get i=true ↔ i.val∈j::js
    rw [setFlag_get]
    by_cases matchId : j=i.val
    · simp [matchId]
    · simp [matchId,Ne.symm matchId,ih]

def enabled (initial : Vector Bool r) (tables : Tables r d) (i : Fin r) : Bool :=
  initial.get i || tables.incoming.get i

theorem enabled_exact {A T : Type*} {addrRoot : Vector Nat d} {tables : Tables r d} (sourceRoots : List Nat)
    (book : Book A T) (good : Agrees addrRoot tables book.offers) (i : Fin r) :
    enabled (seeds r sourceRoots) tables i=GraphForest.rootEnabled sourceRoots book i.val := by
  apply Bool.eq_iff_iff.mpr
  simp [enabled,seed_present,good.incoming,GraphForest.rootEnabled]

def quote (compare : DecidableLE ℝ) (tables : Tables r d) (force : ℝ) (i : Fin d) : ℝ :=
  match tables.minimum.get i with
  | none => force
  | some written => lesser compare written force

private theorem current_minimum (compare : DecidableLE ℝ) (root address : Nat) (forcing : ℝ)
    (offers : List Offer) :
    ScalarExecution.current address forcing (offers.filter (fun o => o.targetRoot==root)) =
      match minimumOf root address offers with
      | none => forcing
      | some value => lesser compare value forcing := by
  induction offers with
  | nil => rfl
  | cons o rest ih =>
    by_cases target : o.targetRoot=root
    · by_cases receiver : o.destination=address
      · cases found : minimumOf root address rest <;>
          simp [minimumOf,ScalarExecution.current,target,receiver,ih,found,lesser_eq,min_assoc]
      · simp [minimumOf,ScalarExecution.current,target,receiver,ih]
    · simp [minimumOf,target,ih]

theorem quote_exact {A T : Type*} (compare : DecidableLE ℝ) {addrRoot : Vector Nat d}
    {tables : Tables r d} (p : Ports A T) (force : Book A T → A → ℝ)
    (book : Book A T) (good : Agrees addrRoot tables book.offers) (a : A)
    (i : Fin d) (address : i.val=(p.template a).address) (root : addrRoot.get i=p.root) :
    quote compare tables (force book a) i=ArchiveRoot.key p force book a := by
  unfold quote ArchiveRoot.key
  rw [good.minimum i,root,address,current_minimum compare]

section Callback

open scoped NNReal
open NativeCuts (Cut Clock)
open PhysicalBusiness (GraphRows)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

structure Result (A T : Type*) (r d : Nat) where
  book : Book A T
  localRows : List (WindowExhaustion.Offer A)
  tables : Tables r d

/-- Supply the physical delivery implementation for events constructed by
these ports. The passive retirement still belongs to the closed root. -/
structure Dispatch (p : Ports A T) (rows : GraphRows g point) where
  deliver : A → ProxyCalendar.Fire → PhysicalBusiness.Body T →
    (ProxyCalendar.Fire → Cut ℝ) → PhysicalBusiness.Body T × List ScalarExecution.Proposal
  exact_delivery : ∀ a key serial snapshot front,
    deliver a (ClosedPhysicalRoot.event p a key serial) snapshot front =
      rows.deliver (ClosedPhysicalRoot.event p a key serial) front snapshot

noncomputable def Dispatch.reference (p : Ports A T) (rows : GraphRows g point) : Dispatch p rows :=
  ⟨fun _ fire snap front => rows.deliver fire front snap,fun _ _ _ _ _ => rfl⟩

/-- Use a single physical delivery for the book and local rows. Index only
its newly written log before returning the next tables. -/
noncomputable def workWith (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) {p : Ports A T} {rows : GraphRows g point}
    (dispatch : Dispatch p rows)
    (cuts : A → Cut ℝ) (a : A) (key : ℝ) (book : Book A T) (tables : Tables r d) : Result A T r d :=
  let fire := ClosedPhysicalRoot.event p a key book.next
  let snapshot := rows.passive (ClosedPhysicalRoot.gate p cuts) fire book.physical
  let result := dispatch.deliver a fire snapshot (fun y => cuts (p.destination y))
  let added := result.2.map (ScalarExecution.Proposal.written fire)
  let localRows := result.2.filter (fun proposal => proposal.target.root == p.root)
  ⟨⟨result.1,book.next+1,(a,fire)::book.events,added++book.offers,(fire,snapshot)::book.samples⟩,
    localRows.map (fun proposal => ⟨p.destination proposal.target,proposal.scalar,proposal.frontier.endpoint⟩),
    feedWritten compare addrRoot tables added⟩

noncomputable def work (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (p : Ports A T) (rows : GraphRows g point)
    (cuts : A → Cut ℝ) (a : A) (key : ℝ) (book : Book A T) (tables : Tables r d) : Result A T r d :=
  workWith compare addrRoot (Dispatch.reference p rows) cuts a key book tables

theorem workWith_eq (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) {p : Ports A T} {rows : GraphRows g point}
    (dispatch : Dispatch p rows) (cuts : A → Cut ℝ) (a : A) (key : ℝ) (book : Book A T)
    (tables : Tables r d) :
    workWith compare addrRoot dispatch cuts a key book tables = work compare addrRoot p rows cuts a key book tables := by
  simp only [workWith,work,dispatch.exact_delivery a key book.next,Dispatch.reference]

theorem work_projection (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (p : Ports A T) (rows : GraphRows g point)
    (cuts : A → Cut ℝ) (a : A) (key : ℝ) (book : Book A T) (tables : Tables r d) :
    let result := work compare addrRoot p rows cuts a key book tables
    (result.book,result.localRows)=ClosedPhysicalRoot.work p rows cuts a key book := rfl

theorem work_agrees (compare : DecidableLE ℝ) {addrRoot : Vector Nat d} (p : Ports A T) (rows : GraphRows g point)
    (cuts : A → Cut ℝ) (a : A) (key : ℝ) (book : Book A T) {tables : Tables r d}
    (good : Agrees addrRoot tables book.offers) :
    let result := work compare addrRoot p rows cuts a key book tables
    Agrees addrRoot result.tables result.book.offers :=
  feedWritten_agrees compare good _

end Callback

end UndirectedSSSP.NativeArchiveIndex
